#!/usr/bin/env python3
r"""dpmid.py -- the middle-range DP rows: the DP lower bound for 8 <= d <= 41, 4 <= k <= m*_d - 1.

The discrete programme is `dpgen.py`'s, with:

  * the closed forms (Z_d, C_d, C_d', T_d) taken d-generic in mpmath (Z_d = int_0^pi sin^{d-2};
    C_d by the regularised incomplete beta function);
  * the target (1 + eps) T_d with the uniform floor eps = 2.6e-4 (`Sausage.AllD.epsDPfloor`);
  * the literal scale P a parameter (default 48), and a precision-free start: j_s is the
    certified largest j with C(x_0 + j h) <= k C(x_0) when the 2^-P table certifies it, else
    j_s = 0 (always admissible: a_0 = 0 <= 0 <= u_0/h); ubar0 = j_u h with j_u the least j whose
    table entry certifies C(x_0 + j h) >= k C(x_0); g_0 = (j_u - j_s) h sup_{[x_0, x_0 + j_u h]} C_d';
  * the Theorem FW floor from a J-independent table per d of pieces [y_q, y_{q+1}] between dyadic
    points y_q = y0 + q 2^-LOGDELTA (FwTab), consumed at the nodes in order (fw_floor).

Every row is re-verified by `dpgen.check_cert` before it is written, and an orientation gate
(a target one unit above the certified value must be rejected as "verdict") runs on every row.
The emitted headers carry the content hash of this file, `dpgen.py` and `leanfile.py`
(sha256 of their concatenation, 16-hex prefix).

Usage (`tools/regenerate.py` runs `fw` and `emit` for a whole dimension):
  python3 -u dpmid.py fw <d> [--out DIR]
      writes DIR/MidFW/D<d>.lean (the FW piece table of d, its block theorems, tabCheck_ok).
  python3 -u dpmid.py emit <d> <k>[,<k>...] --J <J> [--out DIR]
      writes DIR/MidFam/D<d>_J<J>.lean and DIR/MidRow/R_D<d>_J<J>_K<k>.lean per k.
  python3 -u dpmid.py measure <d> [<k>[,<k>...]|all] [--J 600] [--step 1] [--nsub 64] [--P 48]
      prints, per k, the certified value against (1 + 2.6e-4) T_d and whether the row clears.
"""
import argparse, hashlib, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mpmath as mp  # noqa: E402
import dpgen  # noqa: E402  (its closed forms are installed by `install` below)
import leanfile  # noqa: E402

EPS = Fraction(26, 100000)          # the uniform floor: eps_{d,k} = 2.6e-4 for every pair

MSTAR = {5: 36, 6: 39, 7: 39, 8: 37, 9: 35, 10: 34, 11: 32, 12: 31, 13: 29, 14: 28, 15: 28,
         16: 27, 17: 26, 18: 26, 19: 26, 20: 25, 21: 25, 22: 25}


def mstar(d):
    """`Sausage.mstar` (the table for d <= 22, d + 1 at d >= 23)."""
    return d + 1 if d >= 23 else MSTAR[d]


# The pairs (d, k) whose row needs the simplex floor beside the FW floor; their rows are not
# produced by this generator.
SUBM = {(8, 4), (8, 5), (8, 6), (9, 4), (9, 5), (9, 6), (10, 4), (10, 5), (11, 4), (12, 4), (13, 4)}


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), dpgen.__file__, leanfile.__file__):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ---- d-generic analytic objects ----------------------------------------------------------------
def Zd(d):
    """int_0^pi sin^{d-2} = sqrt(pi) Gamma((d-1)/2) / Gamma(d/2)."""
    return mp.sqrt(mp.pi) * mp.gamma(mp.mpf(d - 1) / 2) / mp.gamma(mp.mpf(d) / 2)


def cap(d, t):
    """C_d(t) = int_0^t sin^{d-2} / Z_d, by the regularised incomplete beta function."""
    t = mp.mpf(t)
    if t <= 0:
        return mp.mpf(0)
    if t >= mp.pi:
        return mp.mpf(1)
    if t <= mp.pi / 2:
        return mp.betainc(mp.mpf(d - 1) / 2, mp.mpf(1) / 2, 0, mp.sin(t) ** 2, regularized=True) / 2
    return 1 - cap(d, mp.pi - t)


def T_d(d):
    """T_d = 2 / K_d with K_d = int_0^pi sin^d = Z_{d+2}."""
    return 2 / Zd(d + 2)


def install(P, nsub):
    """Install the scale and the d-generic closed forms in `dpgen`."""
    dpgen.P = P
    dpgen.TWO_P = 1 << P
    dpgen.NSUB = nsub
    dpgen.Zd = Zd
    dpgen.Z_lower = lambda d: Zd(d - 1)
    dpgen.cap = cap
    dpgen.cap_density = lambda d, t: mp.sin(t) ** (d - 2) / Zd(d)
    dpgen.T_d = T_d
    dpgen.T_d_hi = T_d
    dpgen.eps_dp = lambda d, k: EPS
    mp.mp.dps = max(40, P // 3 + 20)


# ---- the FW piece table: J-independent, one per d ----------------------------------------------
S64 = 1 << 64
PI_LO64 = (314159265358979323846 * S64) // 10 ** 20     # (piI 64).lo of Cert/Dyadic.lean, exactly
LOGDELTA = 14                                            # piece width 2^-LOGDELTA rad (every installed table)
ODD_PAD = mp.mpf(2) ** -48                               # odd d: th and [sl, sh] pads (FwTab docstring)
_FW = {}


class FwTab:
    """The Theorem FW pieces [y_q, y_{q+1}], y_q = y0 + q dl at scale 2^64 (dyadic POINTS), q < Q;
    y0 >= gamma0/2 (+ margin over the Lean enclosure of gamma0/2), 2 y_Q < pi. Per piece, at scale
    2^P: A[q] <= C_d'(y_q) and B[q] >= C_{d-1}(arccos z), z = tan(gamma0/2)/tan y_{q+1}; for odd d
    (d - 3 even) also th[q] >= arccos z and [sl, sh] around sqrt(1 - z^2) at scale 2^64. The
    relative margins (2^-30) and the absolute pads cover the Lean side's interval recomputation.

    Odd d: the Lean side (jsEven) runs the reduction formula from the shipped th with sin and cos at
    the TRUE point (sl and its enclosure of z), so its upper end exceeds C_{d-1}(th) by about
    ((th - theta) + (s - sl))/pi ~ ODD_PAD (1 + 1.5/sin theta)/pi, largest at y_0 (sin theta ~ 0.019).
    At ODD_PAD = 2^-40 that is ~2.3e-11, above the 2^-36 pad of B: q = 0, 1 failed. ODD_PAD only
    has to exceed the Lean enclosure widths of z, cos th and 1 - z^2 (a few thousand 2^-64 units)."""

    def __init__(self, d, logdelta=LOGDELTA):
        P, TWO_P = dpgen.P, dpgen.TWO_P
        self.d, self.logdelta = d, logdelta
        self.dl = 1 << (64 - logdelta)
        self.y0 = int(mp.ceil(dpgen.GAMMA0 / 2 * S64)) + (1 << 26)
        Q = 0
        while 2 * (self.y0 + (Q + 1) * self.dl) < PI_LO64 - (1 << 30):
            Q += 1
        self.Q = Q
        tg = mp.sqrt(mp.mpf(1) / 7)
        m = mp.mpf(2) ** -30
        odd = (d - 3) % 2 == 0     # n = d - 3 even <=> jsEven: theta and s are needed
        self.odd = odd
        A, B, TH, SL, SH = [], [], [], [], []
        Zl = Zd(d - 1)
        for q in range(Q):
            ya = mp.mpf(self.y0 + q * self.dl) / S64
            yb = mp.mpf(self.y0 + (q + 1) * self.dl) / S64
            A.append(max(0, int(mp.floor(mp.sin(ya) ** (d - 2) / Zd(d) * (1 - m) * TWO_P)) - 4))
            z = tg / mp.tan(yb)
            assert z < 1
            if odd:
                th = mp.acos(z - ODD_PAD) + ODD_PAD
                thI = int(mp.ceil(th * S64))
                sl = int(mp.floor(mp.sqrt(max(mp.mpf(0), 1 - z * z - ODD_PAD)) * S64))
                sh = int(mp.ceil(mp.sqrt(1 - z * z + ODD_PAD) * S64))
                v = cap(d - 1, mp.mpf(thI) / S64)
                TH.append(thI); SL.append(sl); SH.append(sh)
            else:
                v = cap(d - 1, mp.acos(z))
                TH.append(0); SL.append(0); SH.append(0)
            B.append(int(mp.ceil(v * (1 + m) * TWO_P + mp.mpf(2) ** -36 * TWO_P)) + 64)
        self.A, self.B, self.TH, self.SL, self.SH = A, B, TH, SL, SH

    def y(self, q):
        return self.y0 + q * self.dl

    def term(self, k, q):
        TWO_P = dpgen.TWO_P
        return (self.dl * k * self.A[q] * max(0, TWO_P - (k - 1) * self.B[q])) // (S64 * TWO_P)


def ints(xs):
    return " ".join(str(int(v)) for v in xs)


def encl64(v, pad=256):
    """An enclosure of v at scale 2^64, with an outward pad (in units of 2^-64)."""
    return (int(mp.floor(v * S64)) - pad, int(mp.ceil(v * S64)) + pad)


def fw_blocks(W, bsize):
    """The block boundaries [(q0, q1)] of table W, bsize pieces per block."""
    return [(q, min(q + bsize, W.Q)) for q in range(0, W.Q, bsize)]


def fw_lean(W, ns, bsize):
    """The `FwG` literal of table W in namespace ns: per block b the lists A<b>, B<b>, TH<b>, SL<b>,
    SH<b> (int_list_def), and W itself. Data only; the block theorems are separate."""
    tg = encl64(mp.sqrt(mp.mpf(1) / 7), 4)
    izd = encl64(1 / Zd(W.d))
    izl = encl64(1 / Zd(W.d - 1))
    out = ["namespace %s" % ns]
    bl = fw_blocks(W, bsize)
    for b, (q0, q1) in enumerate(bl):
        for nm, L in (("A", W.A), ("B", W.B), ("TH", W.TH), ("SL", W.SL), ("SH", W.SH)):
            out.append('int_list_def %s%d := "%s"' % (nm, b, ints(L[q0:q1])))
    def lst(nm):
        return "[" + ", ".join("%s%d" % (nm, b) for b in range(len(bl))) + "]"
    out.append("noncomputable def W : Sausage.AllD.DPMid.FwG := ⟨%d, %d, %d, %d, %s, %s, %s, %s, %s, "
               "(%d, %d), (%d, %d), (%d, %d)⟩" % (W.d, W.y0, W.dl, W.Q, lst("A"), lst("B"), lst("TH"),
                                                  lst("SL"), lst("SH"), tg[0], tg[1], izd[0], izd[1],
                                                  izl[0], izl[1]))
    out.append("end %s" % ns)
    return "\n".join(out), bl


def fwtab(d, logdelta=LOGDELTA):
    key = (d, logdelta, dpgen.P)
    if key not in _FW:
        _FW[key] = FwTab(d, logdelta)
    return _FW[key]


class FamilyMid(dpgen.Family):
    """dpgen.Family with the precision-free start and the J-independent dyadic FW table (see the
    module docstring)."""

    logdelta = LOGDELTA

    def fw_floor(self, k):
        """f_i at scale 2^P exactly as the Lean row walk replays it: f_0 = 0; at node i >= 1 the
        pieces q with y_{q+1} J <= m_i (piI 64).lo not yet consumed are consumed (cnt_i of them),
        acc += their exact integer terms, f_i = min(acc, 2^P); acc starts at k Cbar[m0].lo."""
        W = fwtab(self.d, self.logdelta)
        TWO_P = dpgen.TWO_P
        acc = k * self.Cbar[self.m0][0]
        f, cnt, q = [0], [0], 0
        for i in range(1, self.n + 1):
            c = 0
            while q < W.Q and W.y(q + 1) * self.J <= self.m[i] * PI_LO64:
                acc += W.term(k, q)
                q += 1
                c += 1
            cnt.append(c)
            f.append(min(acc, TWO_P))
        self.last_cnt = cnt
        return f

    def row(self, k, fw=True):
        TWO_P, J, d = dpgen.TWO_P, self.J, self.d
        r = {"k": k}
        kClo = k * self.Cbar[self.m0][0]
        js = 0
        while self.m0 + js + 1 <= J and self.Cbar[self.m0 + js + 1][1] <= kClo:
            js += 1
        # js > 0 only when certified: C(x_0 + js h) <= Cbar[m0+js].hi <= k Cbar[m0].lo <= k C(x_0)
        r["js"] = js
        ju = js + 1
        while self.m0 + ju <= J and self.Cbar[self.m0 + ju][0] < k * self.Cbar[self.m0][1]:
            ju += 1
        assert self.m0 + ju <= J, "no certified ubar0"
        r["ju"] = ju
        assert k * self.Cbar[self.m0 + 1][1] < TWO_P, "k C_d(gamma0/2) >= 1: not a DP row"
        if fw:
            f = self.fw_floor(k)
            a = []
            for i in range(self.n + 1):
                ai = 0
                while self.m[i] + ai + 1 <= J and self.Cbar[self.m[i] + ai + 1][1] <= f[i]:
                    ai += 1
                a.append(ai)
            r["f"] = f
        else:
            a = [0] * (self.n + 1)
        r["a"] = a
        c, M, gi = [J] * (self.n + 1), [J] * (self.n + 1), []
        for i in range(self.n + 1):
            kC = k * self.Cbar[self.m[i]][1]
            if kC < TWO_P:
                Mi = self.m[i]
                while self.Cbar[Mi][0] < kC:
                    Mi += 1
                M[i] = Mi
                c[i] = min(J, Mi - self.m[i])
            top = min(self.m0 + ju, J // 2) if i == 0 else min(M[i], J // 2)
            gi.append(dpgen.hi_int(self.h * mp.sin(top * self.h) ** (d - 2) / Zd(d) * (1 + d * 2 ** -36)))
        # Delta = |b_0| g_0 + sum_{i>=1} |b_{i-1} - b_i| g_i, g_0 = (ju - js) h sup C'
        delta = (abs(self.b[0]) * (ju - js) * gi[0]
                 + sum(abs(self.b[i - 1] - self.b[i]) * gi[i] for i in range(1, self.n)))
        r["deltaHi"] = -((-delta) // TWO_P) + dpgen.ULP
        r["c"], r["M"], r["g"] = c, M, gi
        r["inD"] = [i >= self.itheta for i in range(self.n + 1)]
        r["s"] = k * self.sInt
        tgt = (1 + mp.mpf(EPS.numerator) / EPS.denominator) * T_d(d)
        r["target"] = int(mp.ceil(tgt * TWO_P)) + 1
        return r


def measure_rows(d, ks, J, step, P, nsub):
    install(P, nsub)
    fam = FamilyMid(d, 2, J, step)
    TP = dpgen.TWO_P
    out = []
    for k in ks:
        r = fam.row(k, fw=True)
        Pt, St = fam.dp(r)
        ok, why = dpgen.check_cert(fam, r, Pt, St)
        v = r["s"] + Pt[0][r["js"]] - r["deltaHi"]
        T = T_d(d)
        margin = (mp.mpf(v - r["target"]) / TP) / T
        g1, _ = dpgen.check_cert(fam, r, Pt, St, target=r["target"] + 10 ** 9 * TP)
        g2, _ = dpgen.check_cert(fam, r, Pt, St, target=r["target"] - 10 ** 9 * TP)
        gate = (not g1) and g2
        out.append((k, ok, why, float(margin), float(mp.mpf(r["deltaHi"]) / TP / T), r["js"], r["ju"], gate))
    return fam, out


# ---- emission (Lean modules under the certificate tree) ----------------------------------------
OUT = os.path.join(os.path.dirname(HERE), "Certificates")
FWBLOCK = 256                 # FW pieces per block theorem


WRITTEN = []                  # every path written by `_write`, in order


def _write(path, text):
    WRITTEN.append(path)
    return leanfile.write_module(path, text)


def _header(what):
    return ("/-! GENERATED by tools/dpmid.py (CONTENT-HASH %s): %s Do not edit; regenerate. -/\n"
            % (content_hash(), what))


def nat_list(xs):
    return " ".join(str(int(v)) for v in xs)


def pairs(xs):
    return " ".join("%d %d" % (a, b) for (a, b) in xs)


def fam_name(fam):
    return "D%d_J%d" % (fam.d, fam.J)


def emit_fw(d, logdelta=LOGDELTA, out=OUT):
    """MidFW.D<d>: the FW table of d (FwG `W`, blocks of FWBLOCK pieces), one `blockOk` theorem
    per block, and `tabCheck_ok`."""
    W = fwtab(d, logdelta)
    ns = "Sausage.AllD.DPMid.FWT.D%d" % d
    data, bl = fw_lean(W, ns, FWBLOCK)
    s = ["import SausageLean.DPMid.FW\nimport SausageLean.Small.IntLit\n",
         _header("the Theorem FW piece table of d = %d: Q = %d pieces of width 2^-%d from y0 = %d/2^64, "
                 "%d blocks of %d." % (d, W.Q, logdelta, W.y0, len(bl), FWBLOCK)),
         "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n",
         data, "", "namespace %s\nopen Sausage.AllD.DPMid\n" % ns]
    for b, (q0, q1) in enumerate(bl):
        s.append("theorem b%d : W.blockOk %d A%d B%d TH%d SL%d SH%d = true := by decide +kernel"
                 % (b, q0, b, b, b, b, b))
    s.append("\ntheorem head_ok : W.head = true := by decide +kernel\n")
    s.append("theorem tabCheck_ok : W.tabCheck = true := by")
    s.append("  unfold FwG.tabCheck")
    s.append("  rw [head_ok, Bool.true_and]")
    s.append("  change W.allBlocks 0 [%s] [%s] [%s] [%s] [%s] = true" % tuple(
        ", ".join("%s%d" % (nm, b) for b in range(len(bl))) for nm in ("A", "B", "TH", "SL", "SH")))
    for b, (q0, q1) in enumerate(bl):
        s.append("  refine (W.allBlocks_cons_iff (q := %d)).2 ⟨b%d, ?_⟩" % (q0, b))
    s.append("  exact W.allBlocks_nil (by decide)\n")
    s.append("end %s\n" % ns)
    return _write(os.path.join(out, "MidFW", "D%d.lean" % d), "\n".join(s)), W


def gtab(fam):
    """gTab[m] >= h sin^{d-2}(m h)/Z_d for m <= J/2 (upper, at scale 2^P)."""
    d = fam.d
    return [dpgen.hi_int(fam.h * mp.sin(m * fam.h) ** (d - 2) / Zd(d) * (1 + d * 2 ** -36))
            for m in range(fam.J // 2 + 1)]


def emit_family(fam, out=OUT):
    """MidFam.D<d>_J<J>: the FamG `F` and `famCheck_ok`."""
    name = fam_name(fam)
    ns = "Sausage.AllD.DPMid.Fam.%s" % name
    izd = encl64(1 / Zd(fam.d))
    s = ["import SausageLean.DPMid.FamShape\nimport SausageLean.Small.IntLit\nimport SausageLean.DPMid.NatLit\n",
         _header("the family d = %d, J = %d (L = 2, step %d): n = %d bands, m_0 = %d, i_theta = %d, scale 2^%d."
                 % (fam.d, fam.J, fam.step, fam.n, fam.m0, fam.itheta, dpgen.P)),
         "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n",
         "namespace %s\nopen Sausage.AllD.DPMid\n" % ns,
         'nat_list_def nodes := "%s"' % nat_list(fam.m),
         'int_pair_list_def Cbar := "%s"' % pairs(fam.Cbar),
         'int_pair_list_def cosT := "%s"' % pairs(fam.cosT),
         'int_pair_list_def sinT := "%s"' % pairs(fam.sinT),
         'int_list_def bL := "%s"' % ints(fam.b),
         'int_list_def gTab := "%s"' % ints(gtab(fam)),
         "noncomputable def F : FamG := ⟨%d, %d, 2, 1, nodes, Cbar, cosT, sinT, bL, %d, %d, gTab, (%d, %d)⟩"
         % (fam.d, fam.J, fam.sInt, fam.itheta, izd[0], izd[1]),
         ]
    if fam.J < CHUNKJ:
        # the strictly-increasing nodes by one pass (sortedLt), not by the quadratic Pairwise decide
        s.append("\ntheorem famCheck_ok : F.famCheck = true :=\n  famCheck_of_sorted (by decide +kernel) "
                 "(by decide +kernel)\n")
    else:
        s[0] = s[0] + "import SausageLean.DPMid.Split\n"
        s[3] = s[3].replace("open Sausage.AllD.DPMid", "open Sausage.AllD.DPMid Sausage.Small.DP")
        s += family_parts(fam)
    s.append("end %s\n" % ns)
    return _write(os.path.join(out, "MidFam", name + ".lean"), "\n".join(s))


CHUNKJ = 800                  # families/rows at J >= CHUNKJ check their gates in parts
GRIDW, BANDW, GTABW = 200, 100, 300


def _chain(kind, starts, w, last_stmt_fn, part_name, all_name, split_lemma, lists):
    """A downward chain h_i : <walk from start_i> for the take/drop split lemmas."""
    out = []
    L = len(starts) - 1
    out.append("theorem %s : %s := by" % (all_name, last_stmt_fn(0)))
    out.append("  have h%d : %s := %s_last" % (L, last_stmt_fn(starts[L]), kind))
    for i in range(L - 1, -1, -1):
        out.append("  have h%d : %s := %s %d (by decide) %s%d (by rw [%s]; exact h%d)"
                   % (i, last_stmt_fn(starts[i]), split_lemma, w, part_name, i,
                      ", ".join(["List.drop_drop"] * lists), i + 1))
    out.append("  simpa using h0\n")
    return out


def family_parts(fam):
    J, n = fam.J, fam.n
    s = []
    # the grid walk
    gstarts = list(range(0, J + 1, GRIDW))
    def gstmt(a):
        return ("gridCheckG F.d F.J F.IZ %d (F.Cbar.drop %d) (F.cosT.drop %d) (F.sinT.drop %d) = true" % (a, a, a, a))
    for i, a in enumerate(gstarts[:-1]):
        s.append("theorem gp%d : gridPartG F.d F.J F.IZ %d ((F.Cbar.drop %d).take %d) ((F.cosT.drop %d).take %d) "
                 "((F.sinT.drop %d).take %d) = true := by decide +kernel" % (i, a, a, GRIDW, a, GRIDW, a, GRIDW))
    s.append("theorem grid_last : %s := by decide +kernel" % gstmt(gstarts[-1]))
    s += _chain("grid", gstarts, GRIDW, gstmt, "gp", "grid_ok", "gridCheckG_split", 3)
    # the slope walk
    tstarts = list(range(0, J // 2 + 1, GTABW))
    def tstmt(a):
        return "FamG.gTabWalk F.d F.J F.IZM %d (F.gTab.drop %d) (F.sinT.drop %d) = true" % (a, a, a)
    for i, a in enumerate(tstarts[:-1]):
        s.append("theorem tp%d : gTabPart F.d F.J F.IZM %d ((F.gTab.drop %d).take %d) (F.sinT.drop %d) = true := "
                 "by decide +kernel" % (i, a, a, GTABW, a))
    s.append("theorem gtab_last : %s := by decide +kernel" % tstmt(tstarts[-1]))
    s += _chain("gtab", tstarts, GTABW, tstmt, "tp", "gtab_ok", "gTabWalk_split", 2)
    # the band coefficients
    bstarts = list(range(0, n, BANDW))
    for i, a in enumerate(bstarts):
        s.append("theorem bc%d : allRange F.bCheckAt %d %d = true := by decide +kernel" % (i, a, min(BANDW, n - a)))
    proof = "bc0"
    tot = min(BANDW, n)
    for i, a in enumerate(bstarts[1:], 1):
        k = min(BANDW, n - a)
        proof = "allRange_split' (%s) bc%d rfl (rfl : %d = %d + %d)" % (proof, i, tot + k, tot, k)
        tot += k
    s.append("theorem bands_ok : allRange F.bCheckAt 0 %d = true :=\n  %s" % (n, proof))
    s.append("theorem famCheck_ok : F.famCheck = true :=\n  famCheck_of_parts "
             "(shapeCheck_of_sorted (by decide +kernel) (by decide +kernel))\n"
             "    (by decide +kernel) grid_ok bands_ok (by decide +kernel) (by decide +kernel) gtab_ok\n")
    return s


def row_gates(fam, n, d, k, J):
    """The row's gate theorems and `dp_row` (in parts at J >= CHUNKJ)."""
    g = []
    if J < CHUNKJ:
        g.append("theorem rowCheck_ok : R.rowCheck F = true := by decide +kernel")
        g.append("theorem bandsMatch_ok : bandsMatch F R cert = true := by decide +kernel")
    else:
        for nm, fn, N in (("rb", "(R.bandCheckAt F)", n + 1), ("bm", "(bandsMatchAt F R cert)", n)):
            starts = list(range(0, N, BANDW))
            for i, a in enumerate(starts):
                g.append("theorem %s%d : allRange %s %d %d = true := by decide +kernel" % (nm, i, fn, a, min(BANDW, N - a)))
            proof, tot = nm + "0", min(BANDW, N)
            for i, a in enumerate(starts[1:], 1):
                kk = min(BANDW, N - a)
                proof = "allRange_split' (%s) %s%d rfl (rfl : %d = %d + %d)" % (proof, nm, i, tot + kk, tot, kk)
                tot += kk
            g.append("theorem %s_all : allRange %s 0 %d = true :=\n  %s" % (nm, fn, N, proof))
        g.append("theorem rowCheck_ok : R.rowCheck F = true :=\n  rowCheck_of_parts (by decide +kernel) rb_all "
                 "(by decide +kernel)")
        g.append("theorem bandsMatch_ok : bandsMatch F R cert = true :=\n  bandsMatch_of_parts (by decide +kernel) bm_all")
    g.append("theorem fwRow_ok : fwRowCheck F R W = true := by decide +kernel")
    g.append("theorem target_ok : targetCheck %d R.target = true := by decide +kernel\n" % d)
    g.append("/-- The middle-range DP lower bound at `(d, k) = (%d, %d)`, against the uniform floor `2.6·10⁻⁴`. -/"
             % (d, k))
    g.append("theorem dp_row : ∀ Ecode : Finset (E %d), Ecode.card = %d → (∀ η ∈ Ecode, ‖η‖ = 1) →\n"
             "    Separated Ecode gamma0 → zeta Ecode ≤ tHole 2 →\n"
             "    (1 + AllD.epsDPfloor) * T %d ≤ ∫ u, wKernel %d 2 (alphaE Ecode (u : E %d)) ∂(omega %d) :=\n"
             "  dp_row_of_checks (F := F) (R := R) (W := W) (C := cert) rfl rfl (by decide) famCheck_ok\n"
             "    rowCheck_ok bandsMatch_ok rfl dpCheck_ok tabCheck_ok fwRow_ok target_ok\n"
             % (d, k, d, d, d, d))
    return g


def emit_row_single(fam, r, Pt, St, out=OUT):
    """MidRow.R_D<d>_J<J>_K<k>: the RowG `R`, the DPCertBar `cert` (one `cellsFull` theorem per band),
    the gates, and `dp_row`, the row's instance of `dp_bounds_mid`."""
    n, J, d, k = fam.n, fam.J, fam.d, r["k"]
    name = "R_%s_K%d" % (fam_name(fam), k)
    ns = "Sausage.AllD.DPMid.Row.%s" % name
    lastInD = "true" if r["inD"][n] else "false"
    gL = [g for g in r["g"]]
    s = ["import SausageLean.DPMid.Target\nimport SausageLean.Small.IntLit\nimport SausageLean.DPMid.NatLit\n"
         "import MidFam.%s\nimport MidFW.D%d\n" % (fam_name(fam), d),
         _header("row d = %d, k = %d, J = %d: the data, the DP certificate (`DPCertBar`, one `cellsFull` "
                 "theorem per band), the gates, and `dp_row` (`dp_bounds_mid` at (d, k))." % (d, k, J)),
         "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n",
         "namespace %s\nopen Sausage Sausage.Small.DP Sausage.AllD.DPMid Fam.%s FWT.D%d\n" % (ns, fam_name(fam), d),
         'nat_list_def ML := "%s"' % nat_list(r["M"]),
         'nat_list_def aL := "%s"' % nat_list(r["a"]),
         'nat_list_def cnt := "%s"' % nat_list(fam.last_cnt),
         'int_list_def fL := "%s"' % ints(r["f"]),
         'int_list_def gL := "%s"' % ints(gL),
         "noncomputable def R : RowG := ⟨%d, %d, %d, ML, aL, fL, gL, %d, %d, cnt⟩"
         % (k, r["js"], r["ju"], r["deltaHi"], r["target"])]
    for i in range(n):
        s.append('int_list_def P%d := "%s"' % (i, ints(Pt[i])))
        if i < n - 1:
            s.append('int_list_def S%d := "%s"' % (i, ints(St[i])))
    for i in range(n):
        s.append("noncomputable def B%d : BandBar := ⟨%d, %d, P%d, %s, %d, %d, %s⟩"
                 % (i, fam.b[i], fam.m[i], i, ("S%d" % i) if i < n - 1 else "[]", r["a"][i], r["c"][i],
                    "true" if r["inD"][i] else "false"))
    s.append("noncomputable def cert : DPCertBar := ⟨%d, %d, %d, %d, %d, %d, Cbar, [%s], %s⟩"
             % (dpgen.P, J, r["js"], r["s"], r["deltaHi"], r["target"], ", ".join("B%d" % i for i in range(n)),
                lastInD))
    s.append("def tp : Int := ((2 ^ %d : Nat) : Int)\n" % dpgen.P)
    for i in range(n - 1):
        s.append("theorem w%d : cellsFull tp B%d.b B%d.a B%d.c B%d.inD 0\n    (bandG Cbar B%d.m) B%d.P B%d.S "
                 "(bandG Cbar B%d.m) B%d.P = true := by decide +kernel"
                 % (i, i, i + 1, i + 1, i + 1, i, i, i, i + 1, i + 1))
    s.append("theorem wEnd : cellsEnd tp B%d.b %s (bandG Cbar B%d.m) B%d.P = true := by decide +kernel"
             % (n - 1, lastInD, n - 1, n - 1))
    s.append("theorem walk_ok : walk tp %s (B0.toBand Cbar) [%s] = true := by"
             % (lastInD, ", ".join("B%d.toBand Cbar" % i for i in range(1, n))))
    for i in range(n - 1):
        s.append("  refine (walk_cons_iff ..).2 ⟨w%d, ?_⟩" % i)
    s.append("  exact wEnd")
    s.append("theorem dpCheck_ok : dpCheckBar cert = true :=\n"
             "  dpCheckBar_of_walk cert rfl (by decide +kernel) (by decide +kernel) walk_ok\n")
    if J >= CHUNKJ:
        s[0] = s[0] + "import SausageLean.DPMid.Split\n"
    s += row_gates(fam, n, d, k, J)
    s.append("end %s\n" % ns)
    return _write(os.path.join(out, "MidRow", name + ".lean"), "\n".join(s)), name



SPLIT_BYTES = 40 * 10 ** 6    # a row whose single module would exceed this is emitted in parts
PART_BYTES = 20 * 10 ** 6     # target size of one part module (every file stays <= 50 MB)


def emit_row(fam, r, Pt, St, out=OUT):
    """A row module, or -- when its single-module text would exceed SPLIT_BYTES -- the row in parts:
    MidRow.<name>_p<g> (the potentials P_i, S_i and bands B_i of a run of bands, and the cell
    theorems that read them; each part imports the previous one), and MidRow.<name> (the row
    literals, `cert`, `walk_ok`, `dpCheck_ok`, the gates, `dp_row`), importing the last part."""
    n = fam.n
    est = sum(len(ints(Pt[i])) + (len(ints(St[i])) if i < n - 1 else 0) for i in range(n))
    if est <= SPLIT_BYTES:
        return emit_row_single(fam, r, Pt, St, out)
    J, d, k = fam.J, fam.d, r["k"]
    name = "R_%s_K%d" % (fam_name(fam), k)
    ns = "Sausage.AllD.DPMid.Row.%s" % name
    lastInD = "true" if r["inD"][n] else "false"
    opn = "namespace %s\nopen Sausage Sausage.Small.DP Sausage.AllD.DPMid Fam.%s FWT.D%d\n" % (ns, fam_name(fam), d)
    # the parts import no FW table (MidFW.D<d> enters at the row module), so they do not open FWT.D<d>
    opn_part = "namespace %s\nopen Sausage Sausage.Small.DP Sausage.AllD.DPMid Fam.%s\n" % (ns, fam_name(fam))
    # cut the bands into runs of about PART_BYTES of literal text
    groups, cur, size = [], [], 0
    for i in range(n):
        b = len(ints(Pt[i])) + (len(ints(St[i])) if i < n - 1 else 0)
        if cur and size + b > PART_BYTES:
            groups.append(cur); cur, size = [], 0
        cur.append(i); size += b
    groups.append(cur)
    paths = []

    def theorem_w(i):
        return ("theorem w%d : cellsFull tp B%d.b B%d.a B%d.c B%d.inD 0\n    (bandG Cbar B%d.m) B%d.P B%d.S "
                "(bandG Cbar B%d.m) B%d.P = true := by decide +kernel"
                % (i, i, i + 1, i + 1, i + 1, i, i, i, i + 1, i + 1))
    for g, bands in enumerate(groups):
        imp = ("import SausageLean.Small.DPCertBarDefs\nimport SausageLean.Small.IntLit\nimport MidFam.%s\n"
               % fam_name(fam)) if g == 0 else "import MidRow.%s_p%d\nimport SausageLean.Small.IntLit\n" % (name, g - 1)
        t = [imp, _header("row d = %d, k = %d, J = %d, part %d of %d: the potentials and bands %d..%d and the "
                          "cell theorems that read them." % (d, k, J, g, len(groups), bands[0], bands[-1])),
             "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n", opn_part]
        if g == 0:
            t.append("def tp : Int := ((2 ^ %d : Nat) : Int)" % dpgen.P)
        for i in bands:
            t.append('int_list_def P%d := "%s"' % (i, ints(Pt[i])))
            if i < n - 1:
                t.append('int_list_def S%d := "%s"' % (i, ints(St[i])))
            t.append("noncomputable def B%d : BandBar := ⟨%d, %d, P%d, %s, %d, %d, %s⟩"
                     % (i, fam.b[i], fam.m[i], i, ("S%d" % i) if i < n - 1 else "[]", r["a"][i], r["c"][i],
                        "true" if r["inD"][i] else "false"))
        for i in range(max(0, bands[0] - 1), bands[-1]):
            t.append(theorem_w(i))
        if bands[-1] == n - 1:
            t.append("theorem wEnd : cellsEnd tp B%d.b %s (bandG Cbar B%d.m) B%d.P = true := by decide +kernel"
                     % (n - 1, lastInD, n - 1, n - 1))
        t.append("\nend %s\n" % ns)
        paths.append(_write(os.path.join(out, "MidRow", "%s_p%d.lean" % (name, g)), "\n".join(t)))
    a = ["import SausageLean.DPMid.Target\nimport SausageLean.Small.IntLit\nimport SausageLean.DPMid.NatLit\n"
         "import MidFam.%s\nimport MidFW.D%d\nimport MidRow.%s_p%d\n" % (fam_name(fam), d, name, len(groups) - 1)
         + ("import SausageLean.DPMid.Split\n" if J >= CHUNKJ else ""),
         _header("row d = %d, k = %d, J = %d (bands in %d part modules): the row literals, the DP certificate, "
                 "the gates, and `dp_row` (`dp_bounds_mid` at (d, k))." % (d, k, J, len(groups))),
         "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n", opn,
         'nat_list_def ML := "%s"' % nat_list(r["M"]),
         'nat_list_def aL := "%s"' % nat_list(r["a"]),
         'nat_list_def cnt := "%s"' % nat_list(fam.last_cnt),
         'int_list_def fL := "%s"' % ints(r["f"]),
         'int_list_def gL := "%s"' % ints(r["g"]),
         "noncomputable def R : RowG := ⟨%d, %d, %d, ML, aL, fL, gL, %d, %d, cnt⟩"
         % (k, r["js"], r["ju"], r["deltaHi"], r["target"]),
         "noncomputable def cert : DPCertBar := ⟨%d, %d, %d, %d, %d, %d, Cbar, [%s], %s⟩"
         % (dpgen.P, J, r["js"], r["s"], r["deltaHi"], r["target"], ", ".join("B%d" % i for i in range(n)),
            lastInD),
         "theorem walk_ok : walk tp %s (B0.toBand Cbar) [%s] = true := by"
         % (lastInD, ", ".join("B%d.toBand Cbar" % i for i in range(1, n)))]
    for i in range(n - 1):
        a.append("  refine (walk_cons_iff ..).2 ⟨w%d, ?_⟩" % i)
    a.append("  exact wEnd")
    a.append("theorem dpCheck_ok : dpCheckBar cert = true :=\n"
             "  dpCheckBar_of_walk cert rfl (by decide +kernel) (by decide +kernel) walk_ok\n")
    a += row_gates(fam, n, d, k, J)
    a.append("end %s\n" % ns)
    paths.append(_write(os.path.join(out, "MidRow", name + ".lean"), "\n".join(a)))
    return paths[-1], name


def emit(d, ks, J, logdelta=LOGDELTA, out=OUT):
    """Family + rows (each re-verified by dpgen.check_cert and the orientation gate before writing).
    The FW table of d is written by emit_fw separately (once per d)."""
    FamilyMid.logdelta = logdelta
    bad = [k for k in ks if (d, k) in SUBM]
    if bad:
        raise SystemExit("REFUSED d = %d k = %s: these rows need the simplex floor, which this generator "
                         "does not produce" % (d, bad))
    fam = FamilyMid(d, 2, J, 1)
    paths = [emit_family(fam, out)]
    for k in ks:
        r = fam.row(k, fw=True)
        Pt, St = fam.dp(r)
        ok, why = dpgen.check_cert(fam, r, Pt, St)
        v = r["s"] + Pt[0][r["js"]] - r["deltaHi"]
        bad, why_bad = dpgen.check_cert(fam, r, Pt, St, target=v + 1)
        if not ok or bad or why_bad != "verdict":
            print("REFUSED d = %d k = %d J = %d: %s (gate %s)" % (d, k, J, why, why_bad))
            continue
        paths.append(emit_row(fam, r, Pt, St, out)[0])
    return paths


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["measure", "emit", "fw"])
    ap.add_argument("d", type=int)
    ap.add_argument("ks", nargs="?", default="all")
    ap.add_argument("--J", type=int, default=600)
    ap.add_argument("--step", type=int, default=1)
    ap.add_argument("--nsub", type=int, default=64)
    ap.add_argument("--P", type=int, default=48)
    ap.add_argument("--logdelta", type=int, default=LOGDELTA)
    ap.add_argument("--out", default=OUT, help="the certificate tree (default: Certificates/)")
    a = ap.parse_args()
    FamilyMid.logdelta = a.logdelta
    ks = list(range(4, mstar(a.d))) if a.ks == "all" else [int(x) for x in a.ks.split(",")]
    print("# dpmid.py CONTENT-HASH %s (self + dpgen.py + leanfile.py); d = %d, J = %d, step = %d, NSUB = %d, P = %d"
          % (content_hash(), a.d, a.J, a.step, a.nsub, a.P))
    print("# HELD: L = 2, FW ON, hole t(2), lever b ON, Boole ceiling ON, ULP = %d, eps = 2.6e-4 (uniform)"
          % dpgen.ULP)
    print("# tested inequality, in words: CLEARS iff s + P_0(j_s) - Delta >= ceil((1 + 2.6e-4) T_d) at "
          "scale 2^P; margin = (value - target)/T_d")
    if a.mode == "fw":
        install(a.P, a.nsub)
        print("fw:", emit_fw(a.d, a.logdelta, a.out)[0])
        return
    if a.mode == "emit":
        install(a.P, a.nsub)
        for p in emit(a.d, ks, a.J, a.logdelta, a.out):
            print("wrote:", p)
        return
    install(a.P, a.nsub)
    for d0, f0 in ((5, lambda c, t: (2 - 3 * c + c ** 3) / 4), (7, lambda c, t: (8 - 15 * c + 10 * c ** 3 - 3 * c ** 5) / 16)):
        for t in ("0.5", "2.5"):
            tt = mp.mpf(t)
            print("# RULER C_%d(%s): generic %.15f closed %.15f" % (d0, t, float(cap(d0, tt)), float(f0(mp.cos(tt), tt))))
    fam, out = measure_rows(a.d, ks, a.J, a.step, a.P, a.nsub)
    print("# family n = %d bands, m0 = %d, itheta = %d" % (fam.n, fam.m0, fam.itheta))
    for (k, ok, why, mar, dl, js, ju, gate) in out:
        print("ROW d=%d k=%d J=%d step=%d nsub=%d P=%d margin=%+.5f delta=%.5f js=%d ju=%d %s recheck=%s gate=%s%s"
              % (a.d, k, a.J, a.step, a.nsub, a.P, mar, dl, js, ju, "CLEARS" if ok else "fails", why,
                 "FIRES" if gate else "DEAD", " SUBM" if (a.d, k) in SUBM else ""))
        if not gate:
            print("# ORIENTATION GATE DEAD -- REFUSE")
            sys.exit(2)
    print("# END")


if __name__ == "__main__":
    main()
