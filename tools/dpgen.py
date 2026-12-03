r"""dpgen.py -- the discrete programme behind the middle-range DP rows: a family of nodes and its
grid tables, the backward recursion, and an independent re-check of the checker's inequalities.

`dpmid.py` imports this module and installs the dimension-generic closed forms (`Zd`, `cap`,
`cap_density`, `T_d`, the floor `eps_dp`) and the scale `P` before any family is built; the
placeholders below refuse until then.

The choices, for a family (d, L, J, step):

  * C~ = C_d, shipped as enclosures of the grid table Cbar[m] = C_d(m pi/J), m = 0..J;
  * nodes on the grid, x_i = m_i h, h = pi/J: m_0 = floor(gamma0/(2h)) (so x_0 <= gamma0/2),
    then every grid point up to J/2 (x = pi/2), then J (x = pi); one band [pi/2, pi] with b = 1;
  * b_i = min(L/(2 cos x_i), sqrt 2, 1/sin x_{i+1})^d on bands below pi/2 (rounded down);
  * s = k (L/2)^d tan^{d-1}(x_0) / ((d-1) Z_d) (rounded down);
  * D = {i : i >= i_theta}, i_theta the least index with x_i >= theta0 up to the enclosure
    (chosen so that x_{i_theta - 1} < theta0 is certified).

Every literal is an Int at scale 2^P. The backward recursion is run in exact integer arithmetic
with floor rounding, so the emitted P, S satisfy the checker's (E), (S1), (S2), (B) by
construction; `check_cert` re-verifies them independently of the recursion before anything is
written.
"""
import mpmath as mp

mp.mp.dps = 40
P = 40                      # scale of every shipped literal (dpmid.install sets it)
ULP = 4                     # outward margin (in units of 2^-P) on every enclosure/bound
NSUB = 64
TWO_P = 1 << P


def _not_installed(*_args):
    raise RuntimeError("dpgen: closed forms not installed (call dpmid.install first)")


Zd = Z_lower = cap = cap_density = T_d = T_d_hi = eps_dp = _not_installed


def t_hole(L):
    return (2 / mp.sqrt(3) - 1) / L


GAMMA0 = mp.acos(mp.mpf(3) / 4)


def lo_int(v):   # a literal <= v at scale 2^P, with margin
    return int(mp.floor(v * TWO_P)) - ULP


def hi_int(v):
    return int(mp.ceil(v * TWO_P)) + ULP


def encl(v, clamp01=False):
    lo, hi = lo_int(v), hi_int(v)
    if clamp01:
        lo, hi = max(lo, 0), min(hi, TWO_P)
    return lo, hi


# ---- a family: (d, L, J, step) ---------------------------------------------------------------
class Family:
    def __init__(self, d, L, J, step):
        from fractions import Fraction
        self.d, self.L, self.J, self.step = d, Fraction(L), J, step
        self.Lm = mp.mpf(self.L.numerator) / self.L.denominator
        self.h = mp.pi / J
        self.m0 = int(mp.floor(GAMMA0 / (2 * self.h)))
        assert self.m0 >= 1 and 2 * self.m0 + 2 <= J
        # x_0 <= gamma0/2 <= x_1, certified via cos(2 m0 h) >= 3/4 >= cos((2 m0 + 2) h)
        assert mp.cos(2 * self.m0 * self.h) >= mp.mpf(3) / 4 >= mp.cos((2 * self.m0 + 2) * self.h)
        half = J // 2
        assert 2 * half == J
        nodes = list(range(self.m0, half, step))
        if nodes[-1] != half:
            nodes.append(half)
        nodes.append(J)
        self.m = nodes                        # m_0 < ... < m_n = J
        self.n = len(nodes) - 1
        self.x = [mi * self.h for mi in nodes]
        # the grid tables
        self.Cbar = [encl(cap(d, mm * self.h), clamp01=True) for mm in range(J + 1)]
        self.Cbar[J] = (TWO_P - ULP, TWO_P)   # C_d(pi) = 1 exactly
        self.cosT = [encl(mp.cos(mm * self.h)) for mm in range(J + 1)]
        self.sinT = [encl(mp.sin(mm * self.h)) for mm in range(J + 1)]
        # b_i
        self.b = []
        for i in range(self.n):
            if self.m[i + 1] <= half:
                r = min(self.Lm / (2 * mp.cos(self.x[i])), mp.sqrt(2), 1 / mp.sin(self.x[i + 1]))
                # the Lean side recomputes this from the shipped cos/sin enclosures in interval
                # arithmetic; (1 - d 2^-36) covers that loss (ULP-wide inputs, d-th power)
                self.b.append(lo_int(r ** d * (1 - d * mp.mpf(2) ** -36)))
            else:
                self.b.append(TWO_P)
        # s per unit k: (L/2)^d tan^{d-1}(x_0) / ((d-1) Z_d)
        self.sInt = lo_int((self.Lm / 2) ** d * mp.tan(self.x[0]) ** (d - 1) / ((d - 1) * Zd(d))
                           * (1 - d * mp.mpf(2) ** -36))
        # i_theta: least i with cosT[m_i].lo <= t.hi (x_i >= theta0 up to the enclosure)
        self.tI = encl(t_hole(self.Lm))
        self.itheta = next(i for i in range(1, self.n + 1) if self.cosT[self.m[i]][0] <= self.tI[1])
        assert self.cosT[self.m[self.itheta - 1]][0] > self.tI[1]
        self.TV = 2 * abs(self.b[0]) + sum(abs(self.b[i - 1] - self.b[i]) for i in range(1, self.n))
        # h / Z_d, rounded up
        self.hZ_hi = hi_int(self.h / Zd(d))
        self.name = "D%d_J%d_S%d_L%s" % (d, J, step, ("%.2f" % float(self.L)).replace(".", "p"))

    def G(self, i, j):
        return self.Cbar[min(j + self.m[i], self.J)]

    def dp(self, r):
        """The backward recursion in exact integer arithmetic (floor rounding): P_i, S_i."""
        n, J = self.n, self.J
        Pt = [None] * n
        St = [None] * n
        b = self.b
        # last band: (E) only (n in D always: itheta <= n)
        assert r["inD"][n]
        i = n - 1
        Pt[i] = [(b[i] * TWO_P - b[i] * self.G(i, j)[1]) // TWO_P for j in range(J + 1)]
        for i in range(n - 2, -1, -1):
            a1, c1, inD1 = r["a"][i + 1], r["c"][i + 1], r["inD"][i + 1]
            T = [None] * (J + 1)
            for j in range(a1, c1 + 1):
                T[j] = (b[i] * self.G(i + 1, j)[0] + Pt[i + 1][j] * TWO_P) // TWO_P
            S = [None] * (J + 1)
            cur = None
            for j in range(J, -1, -1):
                if T[j] is not None:
                    cur = T[j] if cur is None else min(cur, T[j])
                S[j] = cur
            # every j must have some admissible j' >= j: S[J] is defined iff c1 = J
            if S[J] is None:
                # no admissible cell at j > c1: the checker never reads S there through (S1), but
                # (B) does; use the last admissible value (a valid lower bound only if no path
                # exists from there; such cells get P = (E)-only below).
                for j in range(J, -1, -1):
                    if S[j] is None:
                        S[j] = S[c1] if j > c1 else S[j]
            Pi = []
            for j in range(J + 1):
                v = (S[j] * TWO_P - b[i] * self.G(i, j)[1]) // TWO_P
                if inD1:
                    v = min(v, (b[i] * TWO_P - b[i] * self.G(i, j)[1]) // TWO_P)
                Pi.append(v)
            Pt[i], St[i] = Pi, S
        St[n - 1] = []
        return Pt, St


# ---- an independent re-check of the checker's inequalities -----------------------------------
def check_cert(fam, r, Pt, St, target=None):
    n, J, b = fam.n, fam.J, fam.b
    tgt = r["target"] if target is None else target
    if len(Pt[0]) != J + 1 or not (0 <= r["js"] <= J):
        return False, "shape"
    if not (tgt <= r["s"] + Pt[0][r["js"]] - r["deltaHi"]):
        return False, "verdict"
    for i in range(n):
        last = (i == n - 1)
        inD = r["inD"][n] if last else r["inD"][i + 1]
        for j in range(J + 1):
            g = fam.G(i, j)
            if inD and not (Pt[i][j] * TWO_P <= b[i] * TWO_P - b[i] * g[1]):
                return False, "E %d %d" % (i, j)
            if last:
                continue
            g1 = fam.G(i + 1, j)
            if r["a"][i + 1] <= j <= r["c"][i + 1] and not (
                    St[i][j] * TWO_P <= b[i] * g1[0] + Pt[i + 1][j] * TWO_P):
                return False, "S1 %d %d" % (i, j)
            if j < J and not (St[i][j] <= St[i][j + 1]):
                return False, "S2 %d %d" % (i, j)
            if not (Pt[i][j] * TWO_P <= St[i][j] * TWO_P - b[i] * g[1]):
                return False, "B %d %d" % (i, j)
    return True, "ok"
