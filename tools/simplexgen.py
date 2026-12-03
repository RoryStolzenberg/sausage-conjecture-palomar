#!/usr/bin/env python3
r"""simplexgen.py -- the regular-simplex cap-union tables: exact integer tables of
F_d^p(cos gamma_0, cos x) on a grid, in the shape the Lean checker `SausageLean/Simplex/Core.lean`
verifies cell by cell, and their emission as the `SimplexData` and `SimplexChk` modules of one
cell `D<d>P<p>M<M>`.

The floor G_{S_p(gamma_0)}(x) = 1 - F_d^p(3/4, cos x) of the sub-code comparison is evaluated
through the recursion in the angle variable (nodes x_m = m pi / M, m = 0..M, the same grid at
every level):

    F_n^k(rho, cos X) = 1 - k int_0^X F_{n-1}^{k-1}(rho/(1+rho), c cot x) C_n'(x) dx,
    c = sqrt((1-rho)/(1+rho)),   rho_j = 3/(4+3j),   c_j^2 = (1+3j)/(7+3j),

whose integrand is non-increasing in x. Level j = 0..p-1 has (n, k) = (d-j, p-j). Two one-sided
tables per level are computed here (U_j >= F, L_j <= F at the nodes) so that the achieved width
is printed; the kernel checks only the side the chain needs (U at even j, L at odd j; the level-0
upper table gives a lower bound on the floor). Every operation below is the integer operation of
Core.lean, with the same rounding, so the emitted tables pass the checker by construction; the
re-verification `self_check` restates the checker and plants one error per table, each of which
must be rejected.

Scales: tables at 2^P (P = 64), running sums at 2^{2P}. Trig nodes by the angle-addition
recurrence from one enclosure of (cos h, sin h), h = pi/M; the Lean side re-derives
(cos h, sin h), c_j and 1/pi and checks that they are contained in the shipped literals, so those
three carry a few ulps of padding.

Usage:
  python3 -u simplexgen.py table  <d> <p> [--M 24000]            tables, widths and self-check
  python3 -u simplexgen.py tables <d> <p> [--M 24000] [--out DIR]
      writes DIR/SimplexData/D<d>P<p>M<M>_{trig,L<j>}.lean and
             DIR/SimplexChk/D<d>P<p>M<M>_{trig,L<j>,glue}.lean
  (`simplex_regen.py` runs `tables` for the cells of the rows of one dimension.)
"""
import argparse
import hashlib
import os
import sys

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import leanfile  # noqa: E402

P = 64
TWO_P = 1 << P
TWO_2P = 1 << (2 * P)
W = 1000          # cells per piece (one kernel declaration)
PAD = 64          # ulps of padding on the three Lean-recomputed constants
mp.mp.dps = 50


def content_hash():
    """sha256 of this file and `leanfile.py`, 16-hex prefix."""
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), leanfile.__file__):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ---- the integer interval arithmetic of Core.lean (identical rounding) -------------------------
def fdiv(n, d):
    return n // d                       # Python floor division == Int./ for d > 0


def cdiv(n, d):
    return -((-n) // d)


def iv_add(I, J):
    return (I[0] + J[0], I[1] + J[1])


def iv_sub(I, J):
    return (I[0] - J[1], I[1] - J[0])


def iv_ofint(n):
    return (n * TWO_P, n * TWO_P)


def iv_ofrat(num, den):
    return (fdiv(num * TWO_P, den), cdiv(num * TWO_P, den))


def iv_divnat(I, n):
    return (fdiv(I[0], n), cdiv(I[1], n))


def iv_scale(k, I):
    return (k * I[0], k * I[1])


def corners_lo(I, J):
    return min(I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1])


def corners_hi(I, J):
    return max(I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1])


def iv_mul(I, J):
    return (fdiv(corners_lo(I, J), TWO_P), cdiv(corners_hi(I, J), TWO_P))


def iv_pow(I, n):
    R = iv_ofint(1)
    for _ in range(n):
        R = iv_mul(R, I)
    return R


def capN(M, n, m, invPi, c, s):
    """C_n(m pi/M) from (cos, sin) enclosures and m/M -- Core.capN verbatim (same product order)."""
    if n == 2:
        return iv_ofrat(m, M)
    if n == 3:
        return iv_divnat(iv_sub(iv_ofint(1), c), 2)
    if n == 4:
        return iv_sub(iv_ofrat(m, M), iv_mul(iv_mul(s, c), invPi))
    if n == 5:
        c2 = iv_mul(c, c)
        return iv_divnat(iv_add(iv_sub(iv_ofint(2), iv_scale(3, c)), iv_mul(c2, c)), 4)
    if n == 6:
        sc = iv_mul(s, c)
        s2 = iv_mul(s, s)
        return iv_sub(iv_ofrat(m, M),
                      iv_divnat(iv_mul(iv_add(iv_scale(3, sc), iv_scale(2, iv_mul(s2, sc))), invPi), 3))
    if n == 7:
        c2 = iv_mul(c, c)
        c3 = iv_mul(c2, c)
        return iv_divnat(iv_sub(iv_add(iv_sub(iv_ofint(8), iv_scale(15, c)), iv_scale(10, c3)),
                                iv_scale(3, iv_mul(c3, c2))), 16)
    if 8 <= n <= 13:
        # Core.capN's arms 8..13: C_n = C_{n-2} - cos x sin^{n-3} x r_n from C_6 / C_7, subtracted in
        # increasing n (Simplex/CapForms.lean `capMeasure_step`); r_n = num/den, times 1/pi for even n
        R = capN(M, 6 if n % 2 == 0 else 7, m, invPi, c, s)
        for nn in range(8 if n % 2 == 0 else 9, n + 1, 2):
            R = iv_sub(R, cap_term(invPi, c, s, nn))
        return R
    raise ValueError(n)


CAP_STEP = {8: (8, 15, True), 9: (5, 32, False), 10: (16, 35, True), 11: (35, 256, False),
            12: (128, 315, True), 13: (63, 512, False)}


def cap_term(invPi, c, s, n):
    """Core.capTerm: num/den * cos x * sin^{n-3} x (* 1/pi for even n), outward."""
    num, den, even = CAP_STEP[n]
    t = iv_mul(c, iv_pow(s, n - 3))
    if even:
        t = iv_mul(t, invPi)
    return iv_divnat(iv_scale(num, t), den)


def mul_nn_lo(a, b):
    return a[0] * b[0] if b[0] >= 0 else a[1] * b[0]


def mul_nn_hi(a, b):
    return a[1] * b[1] if b[1] >= 0 else a[0] * b[1]


def lookup_le(cj, cr, cq, sq):
    return sq[0] > 0 and cj[0] >= 0 and mul_nn_hi(sq, cr) <= mul_nn_lo(cj, cq)


def lookup_ge(cj, cr, cq, sq):
    return sq[0] > 0 and cj[0] >= 0 and mul_nn_hi(cj, cq) <= mul_nn_lo(sq, cr)


# ---- the constants the Lean side recomputes (padded so that its enclosure is contained) --------
def padded(v):
    return (int(mp.floor(v * TWO_P)) - PAD, int(mp.ceil(v * TWO_P)) + PAD)


def trig_consts(M):
    h = mp.pi / M
    return padded(mp.cos(h)), padded(mp.sin(h))


def cj_const(j):
    return padded(mp.sqrt(mp.mpf(1 + 3 * j) / (7 + 3 * j)))


def invpi_const():
    return padded(1 / mp.pi)


# ---- the trig table ---------------------------------------------------------------------------
def trig_table(M, Ch, Sh):
    cos = [(TWO_P, TWO_P)]
    sin = [(0, 0)]
    for m in range(M):
        c, s = cos[m], sin[m]
        cos.append(iv_sub(iv_mul(c, Ch), iv_mul(s, Sh)))
        sin.append(iv_add(iv_mul(s, Ch), iv_mul(c, Sh)))
    return cos, sin


# ---- the levels -------------------------------------------------------------------------------
class Tables:
    """All tables of one cell (d, p) at grid M: trig, per level (U_j, L_j) and the pointer/sum
    columns of the side the kernel checks."""

    def __init__(self, d, p, M, verbose=True):
        assert 1 <= p <= d and d >= 3
        self.d, self.p, self.M = d, p, M
        self.Ch, self.Sh = trig_consts(M)
        self.invPi = invpi_const()
        self.cos, self.sin = trig_table(M, self.Ch, self.Sh)
        self.cj = [cj_const(j) for j in range(p)]
        self.U = [None] * p
        self.L = [None] * p
        self.A = [None] * p          # running sums of the kernel-checked side
        self.D = [None] * p          # pointer advances of the kernel-checked side
        self.cap = {}
        self.width = [None] * p
        for j in range(p - 1, -1, -1):
            n, k = d - j, p - j
            if k == 1:
                self.base(j, n)
            else:
                self.upper(j, n, k)
                self.lower(j, n, k)
            self.width[j] = max(self.U[j][m] - self.L[j][m] for m in range(M + 1)) / TWO_P
            if verbose:
                print("  level %d (n=%d k=%d): max width %.3e; U[M/4]=%.6f L[M/4]=%.6f"
                      % (j, n, k, self.width[j], self.U[j][M // 4] / TWO_P, self.L[j][M // 4] / TWO_P))
                sys.stdout.flush()

    def capn(self, n, m):
        key = (n, m)
        v = self.cap.get(key)
        if v is None:
            v = capN(self.M, n, m, self.invPi, self.cos[m], self.sin[m])
            self.cap[key] = v
        return v

    def base(self, j, n):
        M = self.M
        if n == 1:
            self.U[j] = [TWO_P] + [TWO_P // 2] * M
            self.L[j] = list(self.U[j])
        else:
            self.U[j] = [TWO_P - self.capn(n, m)[0] for m in range(M + 1)]
            self.L[j] = [TWO_P - self.capn(n, m)[1] for m in range(M + 1)]
        self.cap.clear()

    def upper(self, j, n, k):
        """U_j from L_{j+1}: cell m uses the lookup at the panel's right end x_{m+1}."""
        M, cj, Lk = self.M, self.cj[j], self.L[j + 1]
        U = [TWO_P]
        A = [0]
        D = []
        r = 0
        for m in range(M):
            cap0, cap1 = self.capn(n, m), self.capn(n, m + 1)
            muLo = max(0, cap1[0] - cap0[1])
            c1, s1 = self.cos[m + 1], self.sin[m + 1]
            # the smallest r >= previous with cos x_r <= c cot x_{m+1} certified
            rr = r
            while rr <= M and not lookup_le(cj, self.cos[rr], c1, s1):
                rr += 1
            if rr <= M:
                alpha = max(0, Lk[rr])
                D.append(rr - r)
                r = rr
            else:
                alpha = 0          # sigma below every node (x_{m+1} = pi): alpha = 0, r stays
                D.append(0)
            A1 = A[m] + alpha * muLo
            A.append(A1)
            U.append(max(0, cdiv(TWO_2P - k * A1, TWO_P)))
        self.U[j] = U
        if j % 2 == 0:
            self.A[j], self.D[j] = A, D

    def lower(self, j, n, k):
        """L_j from U_{j+1}: cell m uses the lookup at the panel's left end x_m (beta = 1 at m = 0)."""
        M, cj, Uk = self.M, self.cj[j], self.U[j + 1]
        L = [TWO_P]
        B = [0]
        D = []
        r = 0
        for m in range(M):
            cap0, cap1 = self.capn(n, m), self.capn(n, m + 1)
            muHi = cap1[1] - cap0[0]
            cm, sm = self.cos[m], self.sin[m]
            beta = TWO_P
            rprev = r
            if m >= 1:
                # the largest r >= previous with cos x_r >= c cot x_m certified
                if lookup_ge(cj, self.cos[r], cm, sm):
                    while r + 1 <= M and lookup_ge(cj, self.cos[r + 1], cm, sm):
                        r += 1
                    beta = min(TWO_P, Uk[r])
            D.append(r - rprev)
            B1 = B[m] + beta * muHi
            B.append(B1)
            L.append(max(0, fdiv(TWO_2P - k * B1, TWO_P)))
        self.L[j] = L
        if j % 2 == 1:
            self.A[j], self.D[j] = B, D
        self.cap.clear()


# ---- re-verification in the checker's own terms, with planted errors -------------------------
def verify_trig(M, Ch, Sh, cos, sin):
    if cos[0] != (TWO_P, TWO_P) or sin[0] != (0, 0):
        return False
    for m in range(M):
        c1 = iv_sub(iv_mul(cos[m], Ch), iv_mul(sin[m], Sh))
        s1 = iv_add(iv_mul(sin[m], Ch), iv_mul(cos[m], Sh))
        if not (cos[m + 1][0] <= c1[0] and c1[1] <= cos[m + 1][1]
                and sin[m + 1][0] <= s1[0] and s1[1] <= sin[m + 1][1]):
            return False
    return True


def verify_level(T, upper, M, n, k, cj, invPi, cos, sin, Tk, A, D):
    """Core.levelWalk re-stated: True iff every cell passes."""
    if upper and not (TWO_P <= T[0]):
        return False
    if (not upper) and not (T[0] <= TWO_P):
        return False
    r = 0
    cap0 = capN(M, n, 0, invPi, cos[0], sin[0])
    for m in range(M):
        if D[m] < 0:
            return False
        r += D[m]
        if r > M:
            return False
        cap1 = capN(M, n, m + 1, invPi, cos[m + 1], sin[m + 1])
        if upper:
            muLo = max(0, cap1[0] - cap0[1])
            alpha = max(0, Tk[r]) if lookup_le(cj, cos[r], cos[m + 1], sin[m + 1]) else 0
            if not (A[m + 1] <= A[m] + alpha * muLo):
                return False
            if not (TWO_2P - k * A[m + 1] <= T[m + 1] * TWO_P):
                return False
        else:
            muHi = cap1[1] - cap0[0]
            beta = min(TWO_P, Tk[r]) if (m >= 1 and lookup_ge(cj, cos[r], cos[m], sin[m])) else TWO_P
            if not (A[m] + beta * muHi <= A[m + 1]):
                return False
            if not (T[m + 1] <= 0 or T[m + 1] * TWO_P <= TWO_2P - k * A[m + 1]):
                return False
        cap0 = cap1
    return True


def verify_base(T, upper, M, n, invPi, cos, sin):
    for m in range(M + 1):
        if n == 1:
            v = TWO_P if m == 0 else TWO_P // 2
            ok = (v <= T[m]) if upper else (T[m] <= v)
        else:
            cap = capN(M, n, m, invPi, cos[m], sin[m])
            ok = (TWO_P - cap[0] <= T[m]) if upper else (T[m] <= TWO_P - cap[1])
        if not ok:
            return False
    return True


def self_check(tb):
    """Verify every kernel-checked table, then plant one error per level and demand a failure."""
    d, p, M = tb.d, tb.p, tb.M
    if not verify_trig(M, tb.Ch, tb.Sh, tb.cos, tb.sin):
        raise SystemExit("REFUSED: the trig table does not verify")
    bad = list(tb.cos)
    bad[M // 2] = (bad[M // 2][0] + 1, bad[M // 2][1] - 1)
    if verify_trig(M, tb.Ch, tb.Sh, bad, tb.sin):
        raise SystemExit("REFUSED: plant in the trig table not detected")
    report = ["trig: verified; plant (one node narrowed by 1 ulp) FAILED as required"]
    for j in range(p):
        n, k = d - j, p - j
        upper = (j % 2 == 0)
        T = tb.U[j] if upper else tb.L[j]
        if k == 1:
            if not verify_base(T, upper, M, n, tb.invPi, tb.cos, tb.sin):
                raise SystemExit("REFUSED: base level %d does not verify" % j)
            T2 = list(T)
            T2[M // 3] += (-1 if upper else 1)
            if verify_base(T2, upper, M, n, tb.invPi, tb.cos, tb.sin):
                raise SystemExit("REFUSED: plant in base level %d not detected" % j)
            report.append("level %d base (n=%d): verified; plant (T moved 1 ulp the wrong way) FAILED" % (j, n))
        else:
            Tk = tb.L[j + 1] if upper else tb.U[j + 1]
            if not verify_level(T, upper, M, n, k, tb.cj[j], tb.invPi, tb.cos, tb.sin, Tk, tb.A[j], tb.D[j]):
                raise SystemExit("REFUSED: level %d does not verify" % j)
            T2 = list(T)
            T2[M // 3] += (-1 if upper else 1)
            if verify_level(T2, upper, M, n, k, tb.cj[j], tb.invPi, tb.cos, tb.sin, Tk, tb.A[j], tb.D[j]):
                raise SystemExit("REFUSED: plant in level %d not detected" % j)
            D2 = list(tb.D[j])
            # a pointer moved one node too far at the first cell whose pointer is strictly inside
            mm = next((m for m in range(M) if 0 < sum(D2[:m + 1]) < M), None)
            if mm is not None:
                D2[mm] += (-1 if upper else 1)
                D2[mm + 1] -= (-1 if upper else 1)
                det = not verify_level(T, upper, M, n, k, tb.cj[j], tb.invPi, tb.cos, tb.sin, Tk, tb.A[j], D2)
                report.append("level %d (n=%d k=%d): verified; plant T FAILED; plant pointer at cell %d %s"
                              % (j, n, k, mm, "FAILED as required" if det else "not detected (a slack pointer: "
                                 "the moved pointer still certifies; the T plant is the discriminating one)"))
            else:
                report.append("level %d (n=%d k=%d): verified; plant T FAILED" % (j, n, k))
    return report


# ---- emission: data modules (int_list_def) + piece theorems (decide +kernel) -------------------
OUT = os.path.join(os.path.dirname(HERE), "Certificates")


def ints(xs):
    return " ".join(str(int(v)) for v in xs)


def pairs(xs):
    return " ".join("%d %d" % (a, b) for a, b in xs)


def chunks0(xs):
    """0-aligned chunks of W: xs[0..W-1], xs[W..2W-1], ... (the last may be shorter)."""
    return [xs[i:i + W] for i in range(0, len(xs), W)]


def pieces(M):
    """(q, m0, length) for the cells m0 .. m0 + length - 1, m0 = qW."""
    return [(q, q * W, min(W, M - q * W)) for q in range((M + W - 1) // W)]


def write(path, text):
    return leanfile.write_module(path, text)


def header(what, tb):
    return ("/-! GENERATED by tools/simplexgen.py (CONTENT-HASH %s): %s of the regular-simplex "
            "cap-union tables\n`D%dP%dM%d` (d = %d, p = %d, grid M = %d, scale 2^%d, pieces of %d cells). "
            "Do not edit; regenerate. -/\n" % (content_hash(), what, tb.d, tb.p, tb.M, tb.d, tb.p, tb.M, P, W))


def cell_name(tb):
    return "D%dP%dM%d" % (tb.d, tb.p, tb.M)


def iv_lit(I):
    return "(%d, %d)" % I


def st_lit(tb, n, m, A, r):
    return "⟨⟨%d, %s, %s⟩, %s, %d, %d⟩" % (m, iv_lit(tb.cos[m]), iv_lit(tb.sin[m]),
                                          iv_lit(capN(tb.M, n, m, tb.invPi, tb.cos[m], tb.sin[m])), A, r)


def emit_trig(tb, outdir):
    name = cell_name(tb)
    s = ["import SausageLean.Simplex.Core\nimport SausageLean.Small.IntLit\n", header("the trig table", tb),
         "namespace Sausage.Simplex.Data.%s\nopen Sausage.Simplex.Core\n" % name,
         "def P : Nat := %d\ndef M : Nat := %d\ndef W : Nat := %d\n" % (P, tb.M, W),
         "def Ch : IV := %s\ndef Sh : IV := %s\ndef invPi : IV := %s\n" % (iv_lit(tb.Ch), iv_lit(tb.Sh), iv_lit(tb.invPi))]
    cc, sc = chunks0(tb.cos), chunks0(tb.sin)
    for q, c in enumerate(cc):
        s.append('int_pair_list_def cos_c%d := "%s"' % (q, pairs(c)))
    for q, c in enumerate(sc):
        s.append('int_pair_list_def sin_c%d := "%s"' % (q, pairs(c)))
    s.append("noncomputable def cosC : List (List IV) := [%s]" % ", ".join("cos_c%d" % q for q in range(len(cc))))
    s.append("noncomputable def sinC : List (List IV) := [%s]" % ", ".join("sin_c%d" % q for q in range(len(sc))))
    # the piece start nodes of the trig walk (q W for q = 0 .. Q)
    nds = []
    for q, m0, ln in pieces(tb.M):
        nds.append("⟨%d, %s, %s⟩" % (m0, iv_lit(tb.cos[m0]), iv_lit(tb.sin[m0])))
    nds.append("⟨%d, %s, %s⟩" % (tb.M, iv_lit(tb.cos[tb.M]), iv_lit(tb.sin[tb.M])))
    s.append("def nds : List Node := [%s]" % ", ".join(nds))
    s.append("\nend Sausage.Simplex.Data.%s\n" % name)
    return write(os.path.join(outdir, "SimplexData", name + "_trig.lean"), "\n".join(s))


def emit_level_data(tb, j, outdir):
    name = cell_name(tb)
    n, k = tb.d - j, tb.p - j
    upper = (j % 2 == 0)
    T = tb.U[j] if upper else tb.L[j]
    s = ["import SausageLean.Simplex.Core\nimport SausageLean.Small.IntLit\n", header("level %d (n = %d, k = %d)" % (j, n, k), tb),
         "namespace Sausage.Simplex.Data.%s.L%d\nopen Sausage.Simplex.Core\n" % (name, j),
         "def n : Nat := %d\ndef k : Nat := %d\ndef upper : Bool := %s\n" % (n, k, "true" if upper else "false")]
    tc = chunks0(T)
    for q, c in enumerate(tc):
        s.append('int_list_def t_c%d := "%s"' % (q, ints(c)))
    s.append("noncomputable def T : List (List Int) := [%s]" % ", ".join("t_c%d" % q for q in range(len(tc))))
    if k >= 2:
        A, D = tb.A[j], tb.D[j]
        s.append("def cj : IV := %s\ndef par : Par := ⟨%d, %d, %d, %d, cj, %s⟩" % (iv_lit(tb.cj[j]), P, tb.M, n, k, iv_lit(tb.invPi)))
        for q, m0, ln in pieces(tb.M):
            s.append('int_list_def a_p%d := "%s"' % (q, ints(A[m0 + 1:m0 + ln + 1])))
            s.append('int_list_def d_p%d := "%s"' % (q, ints(D[m0:m0 + ln])))
        s.append("noncomputable def aLL : List (List Int) := [%s]" % ", ".join("a_p%d" % q for q, _, _ in pieces(tb.M)))
        s.append("noncomputable def dLL : List (List Int) := [%s]" % ", ".join("d_p%d" % q for q, _, _ in pieces(tb.M)))
        r = 0
        sts = [st_lit(tb, n, 0, 0, 0)]
        for q, m0, ln in pieces(tb.M):
            r += sum(D[m0:m0 + ln])
            sts.append(st_lit(tb, n, m0 + ln, A[m0 + ln], r))
        for q, lit in enumerate(sts):
            s.append("def st%d : St := %s" % (q, lit))
        s.append("def stsL : List St := [%s]" % ", ".join("st%d" % q for q in range(len(sts))))
    s.append("\nend Sausage.Simplex.Data.%s.L%d\n" % (name, j))
    return write(os.path.join(outdir, "SimplexData", "%s_L%d.lean" % (name, j)), "\n".join(s))


def emit_level_chk(tb, j, outdir):
    """The piece theorems of level j: every slice is `take W` of the `dropChunked` suffix."""
    name = cell_name(tb)
    n, k = tb.d - j, tb.p - j
    upper = (j % 2 == 0)
    T = tb.U[j] if upper else tb.L[j]
    imports = ["SimplexData.%s_trig" % name, "SimplexData.%s_L%d" % (name, j)]
    if k >= 2:
        imports.append("SimplexData.%s_L%d" % (name, j + 1))
    s = ["\n".join("import " + i for i in imports) + "\n", header("the piece theorems of level %d" % j, tb),
         "set_option maxHeartbeats 0\n\nnamespace Sausage.Simplex.Chk.%s.L%d\n"
         "open Sausage.Simplex.Core Sausage.Simplex.Data.%s Sausage.Simplex.Data.%s.L%d\n" % (name, j, name, name, j)]
    up = "true" if upper else "false"
    if k >= 2:
        s.append("theorem head : levelHead P %s %d = true := by decide +kernel" % (up, T[0]))
        for q, m0, ln in pieces(tb.M):
            s.append("theorem p%d : levelPiece par %s W Sausage.Simplex.Data.%s.L%d.T cosC st%d "
                     "((dropChunked T W %d).take W) a_p%d d_p%d ((dropChunked cosC W %d).take W) "
                     "((dropChunked sinC W %d).take W) = some st%d := by decide +kernel"
                     % (q, up, name, j + 1, q, m0 + 1, q, q, m0 + 1, m0 + 1, q + 1))
    else:
        for q, m0, ln in pieces(tb.M + 1):
            end = min((q + 1) * W, tb.M + 1)
            if n == 1:
                s.append("theorem p%d : baseWalkOne P %s %d ((dropChunked T W %d).take W) = some %d := by decide +kernel"
                         % (q, up, m0, m0, end))
            else:
                s.append("theorem p%d : baseWalk P M %d invPi %s %d ((dropChunked T W %d).take W) "
                         "((dropChunked cosC W %d).take W) ((dropChunked sinC W %d).take W) = some %d := by decide +kernel"
                         % (q, n, up, m0, m0, m0, m0, end))
    s.append("\nend Sausage.Simplex.Chk.%s.L%d\n" % (name, j))
    return write(os.path.join(outdir, "SimplexChk", "%s_L%d.lean" % (name, j)), "\n".join(s))


def emit_trig_chk(tb, outdir):
    name = cell_name(tb)
    s = ["import SimplexData.%s_trig\n" % name, header("the trig-table piece theorems", tb),
         "set_option maxHeartbeats 0\n\nnamespace Sausage.Simplex.Chk.%s.Trig\n"
         "open Sausage.Simplex.Core Sausage.Simplex.Data.%s\n" % (name, name),
         "theorem head : trigHead P %s %s = true := by decide +kernel" % (iv_lit(tb.cos[0]), iv_lit(tb.sin[0]))]
    for q, m0, ln in pieces(tb.M):
        s.append("theorem p%d : trigWalk P Ch Sh ⟨%d, %s, %s⟩ ((dropChunked cosC W %d).take W) "
                 "((dropChunked sinC W %d).take W) = some ⟨%d, %s, %s⟩ := by decide +kernel"
                 % (q, m0, iv_lit(tb.cos[m0]), iv_lit(tb.sin[m0]), m0 + 1, m0 + 1,
                    m0 + ln, iv_lit(tb.cos[m0 + ln]), iv_lit(tb.sin[m0 + ln])))
    s.append("\nend Sausage.Simplex.Chk.%s.Trig\n" % name)
    return write(os.path.join(outdir, "SimplexChk", name + "_trig.lean"), "\n".join(s))


def match_pieces(Q, prefix):
    """`fun q hq => match q, hq with | 0, _ => p0 | ... | n + Q, h => absurd h (by omega)`."""
    arms = "".join("\n    | %d, _ => %s.p%d" % (q, prefix, q) for q in range(Q))
    return "(fun q hq => match q, hq with%s\n    | n + %d, h => absurd h (by omega))" % (arms, Q)


def emit_glue(tb, outdir):
    """The cell's assembly: trig table, the levels from the base up, `upper0 : UpperTab … (cos γ₀)`."""
    name = cell_name(tb)
    d, p, M = tb.d, tb.p, tb.M
    Qn = len(pieces(M))
    Qb = len(pieces(M + 1))
    imports = ["SausageLean.Simplex.Sound", "SausageLean.Simplex.Glue", "SausageLean.Simplex.Floor",
               "SimplexData.%s_trig" % name, "SimplexChk.%s_trig" % name]
    for j in range(p):
        imports += ["SimplexData.%s_L%d" % (name, j), "SimplexChk.%s_L%d" % (name, j)]
    s = ["\n".join("import " + i for i in imports) + "\n", header("the assembly of the cell", tb),
         "set_option maxHeartbeats 0\n\nnamespace Sausage.Simplex.Cell.%s\n"
         "open Sausage.Simplex Sausage.Simplex.Core Sausage.Simplex.Data.%s\n" % (name, name),
         "theorem hM : 0 < M := by decide\ntheorem hW : 0 < W := by decide",
         "theorem hMW : M + 1 ≤ %d * W := by decide\ntheorem hMW' : M ≤ %d * W := by decide" % (Qb, Qn),
         "theorem shape_cos : ChunkShape W cosC := ⟨by decide +kernel, by decide +kernel⟩",
         "theorem shape_sin : ChunkShape W sinC := ⟨by decide +kernel, by decide +kernel⟩",
         "theorem len_cos : cosC.flatten.length = M + 1 := by decide +kernel",
         "theorem len_sin : sinC.flatten.length = M + 1 := by decide +kernel",
         "theorem hCh : Mem P Ch (Real.cos (Real.pi / M)) := mem_Ch hM 3 (by decide +kernel)",
         "theorem hSh : Mem P Sh (Real.sin (Real.pi / M)) := mem_Sh hM 3 (by decide +kernel)",
         "theorem hinvPi : Mem P invPi (1 / Real.pi) := mem_invPi (by decide +kernel) (by decide +kernel)",
         "theorem trig_walk : trigWalk P Ch Sh (nds.getD 0 ⟨0, (0, 0), (0, 0)⟩) ((cosC.flatten.drop 1).take (%d * W))\n"
         "    ((sinC.flatten.drop 1).take (%d * W)) = some (nds.getD %d ⟨0, (0, 0), (0, 0)⟩) :=\n"
         "  (trigWalk_of_pieces P Ch Sh hW shape_cos shape_sin (fun q => nds.getD q ⟨0, (0, 0), (0, 0)⟩) %d\n"
         "    %s).1" % (Qn, Qn, Qn, Qn, match_pieces(Qn, "Sausage.Simplex.Chk.%s.Trig" % name)),
         "theorem trig_head : trigHead P (cosC.flatten.getD 0 (0, 0)) (sinC.flatten.getD 0 (0, 0)) = true := by\n"
         "  decide +kernel\n"
         "theorem nd0_eq : nds.getD 0 ⟨0, (0, 0), (0, 0)⟩ = ⟨0, cosC.flatten.getD 0 (0, 0), sinC.flatten.getD 0 (0, 0)⟩ := by\n"
         "  decide +kernel",
         "theorem trig_tab : TrigTab P M cosC.flatten sinC.flatten := by\n"
         "  have h := trig_walk\n"
         "  rw [List.take_of_length_le (by rw [List.length_drop, len_cos]; have := hMW'; omega),\n"
         "    List.take_of_length_le (by rw [List.length_drop, len_sin]; have := hMW'; omega)] at h\n"
         "  exact trig_sound_of_walk hM hCh hSh len_cos trig_head nd0_eq h"]
    for j in range(p - 1, -1, -1):
        n, k = d - j, p - j
        upper = (j % 2 == 0)
        up = "true" if upper else "false"
        pred = "UpperTab" if upper else "LowerTab"
        Dj = "Sausage.Simplex.Data.%s.L%d" % (name, j)
        Cj = "Sausage.Simplex.Chk.%s.L%d" % (name, j)
        s.append("theorem shape_T%d : ChunkShape W %s.T := ⟨by decide +kernel, by decide +kernel⟩" % (j, Dj))
        s.append("theorem len_T%d : %s.T.flatten.length = M + 1 := by decide +kernel" % (j, Dj))
        if k == 1:
            if n == 1:
                s.append("theorem walk%d : baseWalkOne P %s 0 (%s.T.flatten.take (%d * W)) = some (min (%d * W) (M + 1)) :=\n"
                         "  baseWalkOne_of_pieces P %s hW shape_T%d len_T%d %d %s"
                         % (j, up, Dj, Qb, Qb, up, j, j, Qb, match_pieces(Qb, Cj)))
                s.append("theorem tab%d : %s P M 1 1 (rhoJ %d) %s.T.flatten := by\n"
                         "  have h := walk%d\n"
                         "  rw [List.take_of_length_le (by rw [len_T%d]; have := hMW; omega), Nat.min_eq_right (by have := hMW; omega)] at h\n"
                         "  exact (base_one_sound (P := P) (M := M) (Tf := %s.T.flatten) hM (by decide) %s len_T%d h).%s rfl"
                         % (j, pred, j, Dj, j, j, Dj, up, j, "1" if upper else "2"))
            else:
                s.append("theorem walk%d : baseWalk P M %d invPi %s 0 (%s.T.flatten.take (%d * W)) (cosC.flatten.take (%d * W))\n"
                         "    (sinC.flatten.take (%d * W)) = some (min (%d * W) (M + 1)) :=\n"
                         "  (baseWalk_of_pieces P M %d invPi %s hW shape_T%d shape_cos shape_sin len_T%d %d %s).1"
                         % (j, n, up, Dj, Qb, Qb, Qb, Qb, n, up, j, j, Qb, match_pieces(Qb, Cj)))
                s.append("theorem tab%d : %s P M %d 1 (rhoJ %d) %s.T.flatten := by\n"
                         "  have h := walk%d\n"
                         "  rw [List.take_of_length_le (by rw [len_T%d]; have := hMW; omega), List.take_of_length_le (by rw [len_cos]; have := hMW; omega),\n"
                         "    List.take_of_length_le (by rw [len_sin]; have := hMW; omega), Nat.min_eq_right (by have := hMW; omega)] at h\n"
                         "  exact (base_two_sound (P := P) (M := M) (cosF := cosC.flatten) (sinF := sinC.flatten) (Tf := %s.T.flatten) hM (by decide) (by decide) hinvPi trig_tab %s len_T%d h).%s rfl"
                         % (j, pred, n, j, Dj, j, j, Dj, up, j, "1" if upper else "2"))
        else:
            Dj1 = "Sausage.Simplex.Data.%s.L%d" % (name, j + 1)
            nxt = "LowerTab" if upper else "UpperTab"
            thm = "level_upper_sound" if upper else "level_lower_sound"
            s.append("theorem walk%d : levelWalk %s.par %s (%s.stsL.getD 0 %s.st0) ((%s.T.flatten.drop 1).take (%d * W))\n"
                     "    (flatPieces (fun q => %s.aLL.getD q []) %d) (flatPieces (fun q => %s.dLL.getD q []) %d)\n"
                     "    ((cosC.flatten.drop 1).take (%d * W)) ((sinC.flatten.drop 1).take (%d * W)) %s.T.flatten cosC.flatten =\n"
                     "    some (%s.stsL.getD %d %s.st0) :=\n"
                     "  (levelWalk_of_pieces %s.par %s hW shape_T%d shape_T%d shape_cos shape_sin (fun q => %s.stsL.getD q %s.st0)\n"
                     "    (fun q => %s.aLL.getD q []) (fun q => %s.dLL.getD q []) rfl %d %s).1"
                     % (j, Dj, up, Dj, Dj, Dj, Qn, Dj, Qn, Dj, Qn, Qn, Qn, Dj1, Dj, Qn, Dj,
                        Dj, up, j, j + 1, Dj, Dj, Dj, Dj, Qn, match_pieces(Qn, Cj)))
            s.append("theorem head%d : levelHead P %s (%s.T.flatten.getD 0 0) = true := by decide +kernel\n"
                     "theorem st0_%d : %s.stsL.getD 0 %s.st0 = ⟨⟨0, cosC.flatten.getD 0 (0, 0), sinC.flatten.getD 0 (0, 0)⟩,\n"
                     "    capN %s.par.p %s.par.M %s.par.n 0 %s.par.invPi (cosC.flatten.getD 0 (0, 0)) (sinC.flatten.getD 0 (0, 0)),\n"
                     "    0, 0⟩ := by decide +kernel" % (j, up, Dj, j, Dj, Dj, Dj, Dj, Dj, Dj))
            s.append("theorem tab%d : %s P M %d %d (rhoJ %d) %s.T.flatten := by\n"
                     "  have h := walk%d\n"
                     "  rw [List.take_of_length_le (by rw [List.length_drop, len_T%d]; have := hMW'; omega),\n"
                     "    List.take_of_length_le (by rw [List.length_drop, len_cos]; have := hMW'; omega),\n"
                     "    List.take_of_length_le (by rw [List.length_drop, len_sin]; have := hMW'; omega)] at h\n"
                     "  have hnext : %s P M %d %d (rhoJ %d / (1 + rhoJ %d)) %s.T.flatten := by\n"
                     "    rw [rhoJ_succ]; exact tab%d\n"
                     "  exact %s (n := %d) (k := %d) (P := P) (M := M) (par := %s.par) (cosF := cosC.flatten) (sinF := sinC.flatten)\n"
                     "    (%s := %s.T.flatten) (Tf := %s.T.flatten) hM (by decide) (rhoJ_pos %d) (rhoJ_lt_one %d) ⟨rfl, rfl, rfl, rfl⟩\n"
                     "    (by decide) (mem_cj %d (by decide +kernel)) hinvPi trig_tab hnext len_T%d len_T%d head%d st0_%d h"
                     % (j, pred, n, k, j, Dj, j, j, nxt, n - 1, k - 1, j, j, Dj1, j + 1,
                        thm, n - 1, k - 1, Dj, "Lf" if upper else "Uf", Dj1, Dj, j, j, j, j + 1, j, j, j))
    s.append("/-- The level-`0` table bounds `F_d^p(cos γ₀, cos x_m)` from above at every grid node. -/\n"
             "theorem upper0 : UpperTab P M %d %d (Real.cos gamma0) Sausage.Simplex.Data.%s.L0.T.flatten := by\n"
             "  rw [← rhoJ_zero]; exact tab0" % (d, p, name))
    s.append("\nend Sausage.Simplex.Cell.%s\n" % name)
    return write(os.path.join(outdir, "SimplexChk", name + "_glue.lean"), "\n".join(s))


def emit_tables(tb, outdir=OUT):
    """Every module of the cell: the trig table and its piece theorems, per level the data and the
    piece theorems, and the assembly `SimplexChk.<cell>_glue`."""
    out = [emit_trig(tb, outdir), emit_trig_chk(tb, outdir)]
    for j in range(tb.p):
        out.append(emit_level_data(tb, j, outdir))
        out.append(emit_level_chk(tb, j, outdir))
    out.append(emit_glue(tb, outdir))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("mode", choices=["table", "tables"])
    ap.add_argument("d", type=int)
    ap.add_argument("p", type=int)
    ap.add_argument("--M", type=int, default=24000)
    ap.add_argument("--out", default=OUT)
    args = ap.parse_args()
    print("# simplexgen.py CONTENT-HASH %s  mode=%s d=%d p=%d M=%d  HELD: P=%d W=%d PAD=%d "
          "rho_0=3/4 exactly, grid uniform in the angle, one-sided tables (U at even levels, L at odd)"
          % (content_hash(), args.mode, args.d, args.p, args.M, P, W, PAD))
    tb = Tables(args.d, args.p, args.M)
    for line in self_check(tb):
        print("  " + line)
    if args.mode == "tables":
        for pth in emit_tables(tb, os.path.abspath(args.out)):
            print("wrote", pth)


if __name__ == "__main__":
    main()
