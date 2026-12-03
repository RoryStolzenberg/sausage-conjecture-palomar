#!/usr/bin/env python3
"""gen_phi.py -- the low-range Phi certificate at one dimension 8 <= d <= 41.

Writes PhiLow/D<d>.lean, the kernel certificate of 0 < Phi_d on [arccos t(2), R_max(m*_d, gamma0)]
(theorem `Sausage.AllD.PhiCert.Low.D<d>.pos`), on the d-generic panel checker
`Cert1D/PhiGen.lean` (checkPhiRange; phiStartGuard at d = 8, 9) and the glue of
`AllD/PhiCertK.lean` (KgenDI, inclDI, twoThirdsGuard, endGuard, phi_block_int, phi_join,
Phi_pos_head_low). The grid is planned on the model `phi_model.py`, then emitted; both steps are
deterministic.

The cover. At d >= 10 the interval up to 2pi/3 is covered by hand (the left-end bound on
(pi/4, pi/2] and regime (i) of the right-end bound on [pi/2, 2pi/3], valid once X_d < 1/6, i.e.
d >= 10), and the panels start at R_s = floor(2pi/3 2^10)/2^10 (twoThirdsGuard). At d = 8, 9
they start at R_s = floor(arccos t(2) 2^10)/2^10 (phiStartGuard). They end at the first grid point
>= pi + g_hi/2 - r0 >= R_max (endGuard: gamma0 in [g_lo, g_hi] by two cos checks, and
C_d(r0) <= m C_d(g_lo/2) at the dyadic point r0, compared as the unnormalized Jsin integrals, at a
scale 2^pe that resolves C_d(gamma0/2) ~ 0.35^d with 48 + log2 d bits to spare).

The grid. Scale 2^p with p = max(48, 40 + ceil(d/2)) (the panel bound A(a) - I(b) is a difference
of terms of size up to 2^(d/2)); m = the least number of term pairs with (4m+1)! > 2^(p+8) (the
sin/cos brackets of `Cert/Trig.lean` on [0, 1]). Panels [i, i+1] 2^-k with k in [KMIN, KMAX],
chosen greedily from the left end on the model of the checker's own quantity
(phi_model.Dim.panel_lb = A(a) - I(b)): the widest aligned panel (left end a multiple of 2^-k,
k at most 2 below the previous panel's) whose model bound is >= MARGIN * Phi_d(a) and >= 2^-20.
Runs of equal width are blocks; each block is cut into checkPhiRange declarations of at most
nmax(d) panels (the kernel's retained memory grows with the panels of one declaration and is
released between declarations). K_d enters every panel as the literal KL = KgenDI p d (an exact
Python mirror), checked once per d (K_incl).

The emitted header carries the content hash of this file, `phi_model.py` and `leanfile.py`.

Usage: python3 -u gen_phi.py [--out DIR] d [d ...]
"""
import argparse
import hashlib
import math
import os
import sys

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import leanfile  # noqa: E402
import phi_model as pm  # noqa: E402

OUT = os.path.join(os.path.dirname(HERE), "Certificates")

KMIN, KMAX = 4, 24
MARGIN = mp.mpf("0.2")
ABS_FLOOR = mp.mpf(2) ** -20
KSTART = 10          # alignment level of the left end
FUEL = 64
LOW = range(8, 42)
HEAD_FROM = 10       # from d = 10 on, [R_*, 2pi/3] is covered by hand (PhiCertK.Phi_pos_head_*)


def content_hash():
    h = hashlib.sha256()
    for f in ("gen_phi.py", "phi_model.py", "leanfile.py"):
        with open(os.path.join(HERE, f), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def params(d):
    p = max(48, 40 + (d + 1) // 2)
    return p, mterms(p)


def nmax(d):
    return max(8, int(2500 // (60 + 0.95 * d)))


def kwallis(d):
    """Python mirror of PhiCertK.kWallis."""
    if d <= 2:
        return [(1, 1), (2, 1), (1, 2)][d]
    a, b = kwallis(d - 2)
    return a * (d - 1), b * d


def kd_literal(d, p):
    """Python mirror of `PhiCertK.KgenDI p d` (`Cert.DI`'s ofRat, mul and piI, exact integer
    operations), so KL = KgenDI p d and K_incl holds with equality; checked against the mpmath K_d."""
    num, den = kwallis(d)
    tp = 2 ** p
    q = ((num * tp) // den, (num * tp + den - 1) // den)
    if d % 2 == 1:
        lo, hi = q
    else:
        pi = ((314159265358979323846 * tp) // 10 ** 20, (314159265358979323847 * tp + 10 ** 20 - 1) // 10 ** 20)
        prods = [x * y for x in pi for y in q]
        lo, hi = min(prods) // tp, (max(prods) + tp - 1) // tp
    K = pm.Dim(d).K * tp
    if not lo <= K <= hi:
        raise SystemExit(f"REFUSED: the KgenDI mirror does not contain K_{d}")
    return lo, hi


def mterms(p):
    m = 1
    while math.factorial(4 * m + 1) <= 2 ** (p + 8):
        m += 1
    return m


def kind_of(d):
    return "lowfull" if d < HEAD_FROM else ("low" if d <= 41 else "high")


def plan(d):
    D = pm.Dim(d)
    kind = kind_of(d)
    p, m = params(d)
    mst = pm.mstar(d) if d <= 41 else d + 1
    R_lo = pm.RSTAR if kind == "lowfull" else 2 * pm.PI / 3
    rmax = D.Rmax(mst)
    # end guard: scale pe resolves C_d(gamma0/2) with 48 + log2(d) bits to spare
    cg = D.C(pm.G0 / 2)
    pe = max(p, int(mp.ceil(-mp.log(cg, 2))) + 48 + int(mp.ceil(mp.log(d, 2))))
    me = mterms(pe)
    with mp.workdps(pe // 3 + 40):      # gamma0 to well below 2^-pe
        g0 = mp.acos(mp.mpf(3) / 4)
        glo = int(mp.floor((g0 - mp.mpf(2) ** -(pe - 16)) * 2 ** pe))
        ghi = int(mp.ceil((g0 + mp.mpf(2) ** -(pe - 16)) * 2 ** pe))
    target = mst * D.C(mp.mpf(glo) / 2 ** pe / 2) * (1 - mp.mpf(2) ** -30)
    r0 = int(mp.floor(D.Cinv(target) * 2 ** pe))
    if not D.C(mp.mpf(r0) / 2 ** pe) <= target:
        raise SystemExit("REFUSED: r0")
    Rend = pm.PI + mp.mpf(ghi) / 2 ** (pe + 1) - mp.mpf(r0) / 2 ** pe   # >= R_max
    unit = mp.mpf(2) ** -KMAX
    i = int(mp.floor(R_lo * 2 ** KSTART)) * 2 ** (KMAX - KSTART)
    end = Rend + mp.mpf(2) ** -40
    panels = []           # (index at level KMAX, k, model lb, model Phi(a))
    kprev = KSTART
    while i * unit < end:
        a = i * unit
        phia = D.Phi(a)
        k = max(KMIN, kprev - 2)
        while True:
            if k > KMAX:
                raise RuntimeError(f"d={d}: no panel width works at R={a}")
            if i % (2 ** (KMAX - k)) == 0:
                lb = D.panel_lb(a, a + mp.mpf(2) ** -k)
                if lb >= MARGIN * phia and lb >= ABS_FLOOR:
                    break
            k += 1
        panels.append((i, k, lb, phia))
        i += 2 ** (KMAX - k)
        kprev = k
    blocks = []           # [k, lo, hi] in level-k panel indices
    for (i2, k, _, _) in panels:
        j = i2 >> (KMAX - k)
        if blocks and blocks[-1][0] == k and blocks[-1][2] == j:
            blocks[-1][2] = j + 1
        else:
            blocks.append([k, j, j + 1])
    klo, khi = kd_literal(d, p)
    worst = min(panels, key=lambda t: t[2] / t[3])
    return dict(
        d=d, kind=kind, p=p, m=m, mst=mst, klo=klo, khi=khi, pe=pe, me=me,
        glo=glo, ghi=ghi, r0=r0, Rmax=mp.nstr(rmax, 12), Rend=mp.nstr(Rend, 12),
        nmax=nmax(d), blocks=blocks, panels=len(panels), last=i,
        min_lb=mp.nstr(min(t[2] for t in panels), 6), min_ratio=mp.nstr(worst[2] / worst[3], 4),
        min_phi=mp.nstr(min(t[3] for t in panels), 6),
        tight=[[t[0], t[1], mp.nstr(t[2], 6)] for t in sorted(panels, key=lambda t: t[2])[:4]],
        generator_hash=content_hash())


def decls_of(pl):
    """[(block number, W, [(name, a, b)])] -- checkPhiRange declarations per block."""
    out = []
    for bn, (k, lo, hi) in enumerate(pl["blocks"], 1):
        W = 2 ** (pl["p"] - k)
        pieces, a, j = [], lo, 1
        while a < hi:
            b = min(a + pl["nmax"], hi)
            pieces.append((f"b{bn}_{j}", a, b))
            a, j = b, j + 1
        out.append((bn, W, pieces))
    return out


def emit(pl, h):
    d, p, m = pl["d"], pl["p"], pl["m"]
    kind = pl["kind"]
    low = kind != "high"
    sub = "Low" if low else "High"
    ns = f"Sausage.AllD.PhiCert.{sub}.D{d}"
    blocks = decls_of(pl)
    A0 = pl["blocks"][0][1] * 2 ** (p - pl["blocks"][0][0])
    ends = [hi * 2 ** (p - k) for (k, lo, hi) in pl["blocks"]]
    B = ends[-1]
    L = ["import SausageLean.AllD.PhiCertK\n"]
    if low:
        title = f"`Φ_{{{d}}} > 0` on `[arccos t(2), R_max(m*_{{{d}}}, γ₀)]`"
    else:
        raise SystemExit("REFUSED: only the low range 8 <= d <= 41 is generated here")
    if kind == "lowfull":
        cover = "The panels cover\n`[R_s, B]` with `R_s ≤ arccos t(2)` (`phiStartGuard`)."
    elif kind == "low":
        cover = ("`[R_*, 2π/3]` is\ncovered by hand (`Phi_pos_head_low`: the left-end bound and regime (i) "
                 "of the right-end\nbound, valid at `d ≥ 10`); the panels cover `[R_s, B]` with "
                 "`R_s ≤ 2π/3` (`twoThirdsGuard`).")
    npan = sum(hi - lo for (k, lo, hi) in pl["blocks"])
    ndecl = sum(len(pc) for (_, _, pc) in blocks)
    L.append(f"""/-!
# The kernel-checked certificate: {title}

GENERATED by tools/gen_phi.py (CONTENT-HASH {h}). Do not edit; regenerate. Consumed form:
`0 < Φ_d`. {cover}
The panel checker is `Cert1D.checkPhiRange` (`Φ_d = A − I`, both monotone in `R`, in closed
form); a panel `[a, b]` is certified when the lower end of the enclosure of
`A(a) − I(b)` is positive.

Scale `2^{p}`, `m = {m}` term pairs, `sin` with two halvings. {npan} panels in {len(pl["blocks"])}
blocks of widths `2^-k`, {ndecl} `checkPhiRange` declarations of at most {pl["nmax"]} panels.
`R_max = {pl["Rmax"]}` (rad) `≤ π + g_hi/2 − r₀ = {pl["Rend"]} ≤ B/2^{p}` by `endGuard` at scale
`2^{pl["pe"]}` (`m = {pl["me"]}`, `γ₀ ∈ [g_lo, g_hi]`, `C_d(r₀) ≤ {pl["mst"]} C_d(g_lo/2)`). Planned least
panel bound `{pl["min_lb"]}`, least ratio of panel bound to `Φ_d` at the panel's left end
`{pl["min_ratio"]}` (mpmath model of the checker's quantity).

Deliverable: `pos`, the low-range `Φ` certificate at `d = {d}`.
-/
""")
    L.append("-- `decide +kernel` on the guards and on each panel tree runs past the default heartbeat")
    L.append("-- budget.")
    L.append("set_option maxHeartbeats 0\n")
    L.append("open Real Sausage Sausage.Cert Sausage.Cert.DI Sausage.Cert1D Sausage.AllD.PhiCert\n")
    L.append(f"namespace {ns}\n")
    L.append(f"/-- `K_{{{d}}}` at scale `2^{p}`: a literal superset of `KgenDI {p} {d}` (`K_incl`). -/")
    L.append(f"def KL : DI := ⟨{pl['klo']}, {pl['khi']}⟩\n")
    L.append(f"theorem K_incl : inclDI (KgenDI {p} {d}) KL = true := by decide +kernel\n")
    if kind == "lowfull":
        L.append(f"theorem start : phiStartGuard {p} {m} {A0} = true := by decide +kernel\n")
    else:
        L.append(f"theorem start : twoThirdsGuard {p} {A0} = true := by decide +kernel\n")
    L.append(f"theorem endg : endGuard {pl['pe']} {pl['me']} {d} {pl['mst']}")
    L.append(f"    {pl['glo']}")
    L.append(f"    {pl['ghi']}")
    L.append(f"    {pl['r0']}")
    L.append(f"    {p} {B} = true := by")
    L.append("  decide +kernel\n")
    L.append(f"theorem hK : Mem {p} KL (Sausage.K {d}) :=")
    L.append(f"  mem_of_inclDI (mem_KgenDI {p} (by norm_num)) K_incl\n")
    L.append(f"theorem hT : T {d} ≤ √2 ^ {d} := (T_lt_sqrt_two_pow (by norm_num)).le\n")
    # one checkPhiRange declaration per piece; each piece is turned into an interval of R
    # (phi_block_int) and joined to the cover so far (phi_join), so every item has a fixed shape
    pieces = [(name, W, a, b) for (bn, W, pc) in blocks for (name, a, b) in pc]
    prev, acc = A0, None
    for (name, W, a, b) in pieces:
        A, Bp = a * W, b * W
        L.append(f"theorem {name} : checkPhiRange {p} {m} {d} KL {W} {FUEL} {a} {b} = true := by")
        L.append("  decide +kernel\n")
        L.append(f"theorem c_{name} : ∀ R : ℝ, ({A} : ℝ) / 2 ^ {p} ≤ R →")
        L.append(f"    R ≤ ({Bp} : ℝ) / 2 ^ {p} → 0 < Phi {d} R :=")
        L.append(f"  phi_block_int (by norm_num) hK hT (by norm_num) (by norm_num)")
        L.append(f"    (checkPhiRange_sound {FUEL} {a} {b} {name}) (by norm_num) (by norm_num)\n")
        if A != prev:
            raise SystemExit("REFUSED: the panels do not join")
        if acc is None:
            acc = f"c_{name}"
        else:
            L.append(f"theorem u_{name} : ∀ R : ℝ, ({A0} : ℝ) / 2 ^ {p} ≤ R →")
            L.append(f"    R ≤ ({Bp} : ℝ) / 2 ^ {p} → 0 < Phi {d} R :=")
            L.append(f"  phi_join {acc} c_{name}\n")
            acc = f"u_{name}"
        prev = Bp
    if prev != B:
        raise SystemExit("REFUSED: the panels do not reach B")
    L.append(f"/-- The panels: `0 < Φ_{{{d}}}` on `[R_s, B] / 2^{p}`. -/")
    L.append(f"theorem panels : ∀ R : ℝ, ({A0} : ℝ) / 2 ^ {p} ≤ R →")
    L.append(f"    R ≤ ({B} : ℝ) / 2 ^ {p} → 0 < Phi {d} R :=")
    L.append(f"  {acc}\n")
    if low:
        L.append(f"/-- **The low-range `Φ` certificate at `d = {d}`**, in the form `Dim.lean` consumes. -/")
        L.append("theorem pos {R : ℝ} (h1 : Real.arccos (tHole 2) ≤ R)")
        L.append(f"    (h2 : R ≤ Rmax {d} (mstar {d}) gamma0) : 0 < Phi {d} R := by")
        L.append(f"  have hm : mstar {d} = {pl['mst']} := by decide")
        L.append("  rw [hm] at h2")
    else:
        raise SystemExit("REFUSED: high range")
    L.append("  have hB := h2.trans (endGuard_sound (by norm_num) endg)")
    if kind == "lowfull":
        L.append("  exact panels R ((phiStartGuard_sound start).trans h1) hB")
    else:
        L.append("  rcases le_total R (2 * π / 3) with h | h")
        head = "Phi_pos_head_low" if low else "Phi_pos_head_high"
        L.append(f"  · exact {head} (by norm_num) h1 h")
        L.append("  · exact panels R ((twoThirdsGuard_sound start).trans h) hB")
    L.append("")
    if low:
        L.append(f"/-- The statement of `pos`, as a type check. -/")
        L.append(f"example : ∀ {{R : ℝ}} (_ : Real.arccos (tHole 2) ≤ R)")
        L.append(f"    (_ : R ≤ Rmax {d} (mstar {d}) gamma0),")
        L.append(f"    0 < Phi {d} R := @pos\n")
    else:
        raise SystemExit("REFUSED: high range")
    L.append(f"end {ns}")
    return "\n".join(L) + "\n"


def regenerate(d, out=OUT):
    """Plan and write PhiLow/D<d>.lean under `out`; return its path."""
    if d not in LOW:
        raise SystemExit(f"REFUSED: d = {d} outside [8, 41]")
    return leanfile.write_module(os.path.join(out, "PhiLow", f"D{d}.lean"), emit(plan(d), content_hash()))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ds", type=int, nargs="+")
    ap.add_argument("--out", default=OUT)
    a = ap.parse_args()
    for d in a.ds:
        print("wrote", regenerate(d, a.out))


if __name__ == "__main__":
    main()
