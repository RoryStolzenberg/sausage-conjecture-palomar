#!/usr/bin/env python3
r"""simplex_regen.py -- the DP rows that use the regular-simplex floor, and their simplex cells.

For the pairs (d, k) of `dpmid.SUBM` (d = 8..13, k <= 6) the row of the middle-range DP lower
bound takes, at each node x_i, the larger of two certified floors of G_E(x_i): the Theorem FW
floor (`dpmid.py`) and the floor of the sub-code comparison with the regular simplex
S_p(gamma_0), p = min(k, d), read from the level-0 upper table of the simplex cell
D<d>P<p>M<M> (`simplexgen.py`). `regenerate(d, rows, out)` writes, under `out`:

  SimplexData/<cell>_{trig,L<j>}.lean, SimplexChk/<cell>_{trig,L<j>,glue}.lean
                        every module of each cell the rows name (simplexgen.emit_tables)
  MidRow/R_D<d>_J<J>_K<k>.lean (and its part modules MidRow/R_D<d>_J<J>_K<k>_p<g>.lean when
                        the row is emitted in parts), one row per (k, J, cell)
  MidFam/D<d>_J<J>.lean the family of a row, when no row of `data/dp_rows.tsv` without a simplex
                        cell has the same (d, J), so that `dpmid.emit` does not write it

A row ships three floor lists: fFW (checked by the FW walk), fSub (checked by the simplex floor
walk) and fL = min(Boole cap, max(fFW, fSub)) node by node (f_0 = 0), the floors the DP uses.
Before a row is written its DP certificate is re-verified by `dpgen.check_cert`, and a target one
unit above the certified value must be rejected as "verdict" (the orientation gate). Before a
cell is written, `simplexgen.self_check` re-verifies its tables and plants one error per table.

The row text is `dpmid.emit_row`'s, with the simplex imports added, fFW and fSub inserted, and the
final theorems replaced by the checks of the three floor lists and `dp_row` through
`dp_row_subm_of_checks`. Its header names both generators: `tools/dpmid.py` with dpmid's content
hash, and this file with the content hash of this file and every tools-local module it imports.

Usage: python3 -u simplex_regen.py <d> [--out DIR]   (the rows of d with a simplex cell, from
       data/dp_rows.tsv; `regenerate.py` calls `regenerate` for the whole dimension)
"""
import argparse, hashlib, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import leanfile    # noqa: E402
import dpgen       # noqa: E402
import dpmid       # noqa: E402
import simplexgen  # noqa: E402
import price_subm  # noqa: E402

ROWS = os.path.join(HERE, "data", "dp_rows.tsv")
CELL = re.compile(r"D(\d+)P(\d+)M(\d+)$")


def content_hash():
    """sha256 of this file and every tools-local module it imports, 16-hex prefix."""
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), simplexgen.__file__, price_subm.__file__, dpmid.__file__,
              dpgen.__file__, leanfile.__file__):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def plain_js(d):
    """The grid sizes J of the rows of d without a simplex cell (`dpmid.emit` writes their families)."""
    out = set()
    with open(ROWS) as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            dd, _k, J, cell = line.split()
            if int(dd) == d and cell == "-":
                out.add(int(J))
    return out


def parse_cell(cell, d, k):
    m = CELL.match(cell)
    if not m:
        raise SystemExit("REFUSED: unexpected simplex cell name %r" % cell)
    cd, p, M = (int(x) for x in m.groups())
    if cd != d or p != min(k, d):
        raise SystemExit("REFUSED: cell %s does not belong to (d, k) = (%d, %d)" % (cell, d, k))
    return p, M


def row_texts(fam, r, Pt, St, out):
    """`dpmid.emit_row`'s files for this row as (path, plain text) pairs, in emission order, without
    writing them: emit_row writes through `dpmid._write`, which is replaced for the call."""
    got = []
    saved = dpmid._write
    dpmid._write = lambda path, text: (got.append((path, text)), path)[1]
    try:
        main_path, name = dpmid.emit_row(fam, r, Pt, St, out)
    finally:
        dpmid._write = saved
    if not got or got[-1][0] != main_path:
        raise SystemExit("REFUSED: dpmid.emit_row did not end with the row module")
    return got, name


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise SystemExit("REFUSED: expected exactly one %r in a row text" % old)
    return text.replace(old, new)


def emit_subm_row(d, k, J, tb, out):
    """The row (d, k) at grid J with the floor of the cell `tb`; returns the paths written."""
    p, M = tb.p, tb.M
    cell = simplexgen.cell_name(tb)
    fam = dpmid.FamilyMid(d, 2, J, 1)
    r = fam.row(k, fw=True)
    fFW = list(r["f"])
    cntFW = list(fam.last_cnt)
    fSub = price_subm.sub_floors(tb, fam.m, J, dpgen.P)
    cap = [fam.Cbar[min(fam.m[i] + r["c"][i], J)][1] for i in range(fam.n + 1)]
    f = [min(cap[i], max(fFW[i], fSub[i])) for i in range(fam.n + 1)]
    f[0] = 0
    r["f"], r["a"] = f, price_subm.a_from_f(fam, f)
    Pt, St = fam.dp(r)
    ok, why = dpgen.check_cert(fam, r, Pt, St)
    v = r["s"] + Pt[0][r["js"]] - r["deltaHi"]
    bad, why_bad = dpgen.check_cert(fam, r, Pt, St, target=v + 1)
    margin = float((dpmid.mp.mpf(v - r["target"]) / dpgen.TWO_P) / dpmid.T_d(d))
    if not ok or bad or why_bad != "verdict":
        raise SystemExit("REFUSED row d = %d k = %d J = %d with %s: %s (gate %s), margin %+.5f"
                         % (d, k, J, cell, why, why_bad, margin))
    print("row d=%d k=%d J=%d cell %s: margin %+.5f T_d against (1 + 2.6e-4) T_d (clears iff >= 0); "
          "orientation gate (target value+1 rejected as verdict) FIRES" % (d, k, J, cell, margin), file=sys.stderr)
    fam.last_cnt = cntFW
    texts, name = row_texts(fam, r, Pt, St, out)
    stamp = "tools/dpmid.py (CONTENT-HASH %s)" % dpmid.content_hash()
    both = "%s and tools/simplex_regen.py (CONTENT-HASH %s)" % (stamp, content_hash())
    paths = []
    for path, text in texts[:-1]:
        # the part modules: dpmid's text, with the header naming both generators
        paths.append(leanfile.write_module(path, replace_once(text, stamp, both)))
    path, text = texts[-1]
    text = replace_once(text, stamp, both)
    text = replace_once(text, "import MidFW.D%d\n" % d,
                        "import MidFW.D%d\nimport SausageLean.DPMid.SubM\nimport SimplexChk.%s_glue\n" % (d, cell))
    extra = ['int_list_def fFW := "%s"' % dpmid.ints(fFW), 'int_list_def fSub := "%s"' % dpmid.ints(fSub)]
    text = replace_once(text, "noncomputable def R : RowG", "\n".join(extra) + "\nnoncomputable def R : RowG")
    a0 = text.index("theorem fwRow_ok")
    a1 = text.index("end Sausage.AllD.DPMid.Row.")
    data = "Sausage.Simplex.Data.%s" % cell
    tail = ["theorem fwRow_ok : fwRowCheck F { R with fL := fFW } W = true := by decide +kernel",
            "theorem sub_ok : Simplex.Core.floorWalk 64 PM %s.M F.J %s.W %s.L0.T F.nodes fSub = true := by "
            "decide +kernel" % (data, data, data),
            "theorem max_ok : maxCheck R.fL fFW fSub = true := by decide +kernel",
            "theorem target_ok : targetCheck %d R.target = true := by decide +kernel\n" % d,
            "/-- The middle-range DP lower bound at `(d, k) = (%d, %d)`, against the uniform floor `2.6·10⁻⁴`, "
            "with the regular-simplex floor of the sub-code comparison beside the Theorem FW floor. -/" % (d, k),
            "theorem dp_row : ∀ Ecode : Finset (E %d), Ecode.card = %d → (∀ η ∈ Ecode, ‖η‖ = 1) →\n"
            "    Separated Ecode gamma0 → zeta Ecode ≤ tHole 2 →\n"
            "    (1 + AllD.epsDPfloor) * T %d ≤ ∫ u, wKernel %d 2 (alphaE Ecode (u : E %d)) ∂(omega %d) :=\n"
            "  dp_row_subm_of_checks (F := F) (R := R) (W := W) (C := cert) rfl rfl (by decide) famCheck_ok\n"
            "    rowCheck_ok bandsMatch_ok rfl dpCheck_ok tabCheck_ok (by decide) fwRow_ok\n"
            "    Sausage.Simplex.Cell.%s.hM Sausage.Simplex.Cell.%s.hW Sausage.Simplex.Cell.%s.shape_T0\n"
            "    Sausage.Simplex.Cell.%s.upper0 sub_ok max_ok target_ok\n" % (d, k, d, d, d, d, cell, cell, cell, cell)]
    text = text[:a0] + "\n".join(tail) + "\n" + text[a1:]
    paths.append(leanfile.write_module(path, text))
    return paths


def regenerate(d, rows, out):
    """Write every simplex module and SUB-m row of dimension d under `out`; `rows` = [(k, J, cell)].
    Returns the paths written, in order."""
    dpmid.install(48, 64)
    dpmid.FamilyMid.logdelta = dpmid.LOGDELTA
    for k, J, cell in rows:
        if (d, k) not in dpmid.SUBM:
            raise SystemExit("REFUSED: (d, k) = (%d, %d) is not a pair whose row uses the simplex floor" % (d, k))
    written, tables = [], {}
    for k, J, cell in sorted(rows):
        p, M = parse_cell(cell, d, k)
        if cell not in tables:
            tb = simplexgen.Tables(d, p, M, verbose=False)
            for line in simplexgen.self_check(tb):
                print("cell %s: %s" % (cell, line), file=sys.stderr)
            written += simplexgen.emit_tables(tb, out)
            tables[cell] = tb
    plain = plain_js(d)
    for J in sorted(set(J for _, J, _ in rows) - plain):
        written.append(dpmid.emit_family(dpmid.FamilyMid(d, 2, J, 1), out))
    for k, J, cell in sorted(rows):
        written += emit_subm_row(d, k, J, tables[cell], out)
    return written


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("d", type=int)
    ap.add_argument("--out", default=os.path.join(os.path.dirname(HERE), "Certificates"))
    a = ap.parse_args()
    rows = []
    with open(ROWS) as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            dd, k, J, cell = line.split()
            if int(dd) == a.d and cell != "-":
                rows.append((int(k), int(J), cell))
    if not rows:
        raise SystemExit("no row of d = %d uses the simplex floor" % a.d)
    print("# simplex_regen.py CONTENT-HASH %s; dpmid CONTENT-HASH %s; simplexgen CONTENT-HASH %s"
          % (content_hash(), dpmid.content_hash(), simplexgen.content_hash()))
    for p in regenerate(a.d, rows, os.path.abspath(a.out)):
        print("wrote", p)


if __name__ == "__main__":
    main()
