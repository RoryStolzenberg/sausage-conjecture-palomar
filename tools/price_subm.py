#!/usr/bin/env python3
r"""price_subm.py -- float pricing of the DP rows that use the regular-simplex floor.

The rows of the 11 pairs (d, k) of `dpmid.SUBM` (d = 8..13, k <= 6) take, node by node, the
larger of the Theorem FW floor and the floor of the sub-code comparison with the regular simplex
(`simplexgen.Tables` at p = min(k, d)). This tool prices one such row at several grid sizes J,
with each floor alone and with both:
the DP is `dpmid.py`'s (`FamilyMid`, `install`, the dyadic FW table at piece width 2^-LOGDELTA),
against its target at its scale 2^P (P = 48). The simplex floor is read at that scale:
f = (2^64 - U_0[Q]) >> (64 - P), Q = m M / J, so M must be a multiple of J.

Usage: python3 -u price_subm.py <d> <k> [--J 300,600,1200,2400] [--M 24000] [--logdelta 14]
Prints one PRICE line per J with the margins FW only / SUB only / FW+SUB, in units of T_d, against
(1 + 2.6e-4) T_d (a row clears iff its margin is >= 0), and the orientation gate of every DP it
ran. `simplex_regen.py` uses `sub_floors` to emit the rows.
"""
import argparse, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import simplexgen as SG  # noqa: E402
import dpmid             # noqa: E402  (install() sets dpgen's scale and closed forms in this process)
import dpgen             # noqa: E402

P = 48


def sub_floors(tb, nodes, J, PP):
    """fSub[i] at scale 2^PP, fSub * 2^(64 - PP) <= 2^64 - U_0[Q_i], Q_i = floor(m_i M / J)."""
    if tb.M % J:
        raise SystemExit("REFUSED: the simplex grid M = %d is not a multiple of J = %d" % (tb.M, J))
    return [(SG.TWO_P - tb.U[0][m * tb.M // J]) >> (SG.P - PP) for m in nodes]


def a_from_f(fam, f):
    """a_i: the number of grid steps above m_i whose upper cap table entry is <= f_i."""
    a = []
    for i in range(fam.n + 1):
        ai = 0
        while fam.m[i] + ai + 1 <= fam.J and fam.Cbar[fam.m[i] + ai + 1][1] <= f[i]:
            ai += 1
        a.append(ai)
    return a


def run(d, k, J, tb, logdelta):
    dpmid.install(P, 64)
    fam = dpmid.FamilyMid(d, 2, J, 1)
    fam.logdelta = logdelta
    TP = dpgen.TWO_P
    r = fam.row(k, fw=True)
    f_fw = list(r["f"])
    fsub = sub_floors(tb, fam.m, J, P)
    cap = [fam.Cbar[min(fam.m[i] + r["c"][i], J)][1] for i in range(fam.n + 1)]
    out, gates = {}, []
    for mode in ("FW only", "SUB only", "FW+SUB"):
        if mode == "FW only":
            f = f_fw
        elif mode == "SUB only":
            f = [min(cap[i], max(0, fsub[i])) for i in range(fam.n + 1)]
            f[0] = 0
        else:
            f = [min(cap[i], max(f_fw[i], fsub[i])) for i in range(fam.n + 1)]
            f[0] = 0
        r2 = dict(r)
        r2["f"] = f
        r2["a"] = a_from_f(fam, f)
        Pt, St = fam.dp(r2)
        ok, why = dpgen.check_cert(fam, r2, Pt, St)
        v = r2["s"] + Pt[0][r2["js"]] - r2["deltaHi"]
        g1, _ = dpgen.check_cert(fam, r2, Pt, St, target=v + 1)
        g2, _ = dpgen.check_cert(fam, r2, Pt, St, target=v)
        gates.append((not g1) and g2)
        out[mode] = float((v - r2["target"]) / TP / dpmid.T_d(d))
    nmax = max(range(fam.n + 1), key=lambda i: fsub[i] - f_fw[i])
    print("PRICE d=%d k=%d p=%d J=%d step=1 (n=%d bands) M=%d P=%d logdelta=%d: TESTED 'margin = (value - target)/T_d, "
          "target = (1 + 2.6e-4) T_d, clears iff >= 0': FW only %+.5f | SUB only %+.5f | FW+SUB %+.5f; orientation "
          "gate (value+1 FAILS, value PASSES) %s; largest SUB - FW gain %.5f at node %d"
          % (d, k, min(k, d), J, fam.n, tb.M, P, logdelta, out["FW only"], out["SUB only"], out["FW+SUB"],
             "FIRES" if all(gates) else "DID NOT FIRE", (fsub[nmax] - f_fw[nmax]) / TP, nmax))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("d", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("--J", default="300,600,1200,2400")
    ap.add_argument("--M", type=int, default=24000)
    ap.add_argument("--logdelta", type=int, default=14)
    args = ap.parse_args()
    d, k = args.d, args.k
    print("# price_subm.py d=%d k=%d M=%d HELD: step 1, L = 2, P = %d, NSUB 64 (unused by the dyadic FW), simplexgen "
          "P=%d (tables), rho_0 = 3/4, Boole cap, f_0 = 0" % (d, k, args.M, P, SG.P))
    tb = SG.Tables(d, min(k, d), args.M)
    for line in SG.self_check(tb):
        print("  " + line)
    for J in (int(x) for x in args.J.split(",")):
        run(d, k, J, tb, args.logdelta)


if __name__ == "__main__":
    main()
