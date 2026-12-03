#!/usr/bin/env python3
"""set_dim.py -- set the repository to one dimension d.

  python3 tools/set_dim.py --dim D

For 8 <= D <= 41 this fills the placeholders `{{name}}` of the templates `tools/<file>.in` and
writes Dim.lean, Challenge.lean, Solution.lean, README.md and formalization.yaml at the repository
root, then runs `tools/regenerate.py --dim D --clean`, which rewrites `Certificates/`. At D = 24
every file it writes is the committed one, byte for byte.

The dimension-specific values are read from the repository, not typed in:

  m*_D           from `def mstar` in `SausageLean/Kernel.lean`;
  the DP rows    from `tools/data/dp_rows.tsv` (the table `regenerate.py` reads), which must list
                 exactly the arities 4 .. m*_D - 1, and whose simplex cells, if any, must belong
                 to the arities 4 .. K for one K.

The script refuses, before writing anything, if a template names a placeholder it does not define,
or defines one no template uses. It runs `regenerate.py` as a separate process and imports no
certificate generator, and no generator imports it, so it is not part of any certificate's
content hash. Python 3 standard library only (`regenerate.py` itself needs `requirements.txt`).
"""
import argparse, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
KERNEL = os.path.join(ROOT, "SausageLean", "Kernel.lean")
ROWS = os.path.join(HERE, "data", "dp_rows.tsv")
TEMPLATES = ["Dim.lean", "Challenge.lean", "Solution.lean", "README.md", "formalization.yaml"]
PLACEHOLDER = re.compile(r"\{\{(\w+)\}\}")
# The dimensions whose builds the README reports (its Building section).
BUILT = [8, 14, 24, 39]


def mstar(d):
    """m*_d, read from `def mstar` in Kernel.lean: `if 23 <= d then d + 1 else match d with ...`."""
    with open(KERNEL, encoding="utf-8") as f:
        src = f.read()
    m = re.search(r"def mstar \(d : ℕ\) : ℕ :=\n  if (\d+) ≤ d then d \+ 1 else\n  match d with\n"
                  r"((?:  \|.*\n)+)", src)
    if m is None:
        raise SystemExit("REFUSED: `def mstar` in %s is not in the expected form" % KERNEL)
    if d >= int(m.group(1)):
        return d + 1, int(m.group(1))
    table = dict((int(a), int(b)) for a, b in re.findall(r"\| (\d+) => (\d+)", m.group(2)))
    if d not in table:
        raise SystemExit("REFUSED: `def mstar` has no table value at d = %d" % d)
    return table[d], int(m.group(1))


def rows(d):
    """[(k, cell or None)] of dimension d from dp_rows.tsv, in increasing k."""
    out = []
    with open(ROWS, encoding="utf-8") as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            dd, k, _J, cell = line.split()
            if int(dd) == d:
                out.append((int(k), None if cell == "-" else cell))
    return sorted(out)


def values(d):
    ms, regime = mstar(d)
    rs = rows(d)
    ks = [k for k, _ in rs]
    if ks != list(range(4, ms)):
        raise SystemExit("REFUSED: the DP rows of d = %d are k = %s, not 4 .. m*_d - 1 = %d"
                         % (d, ks, ms - 1))
    sks = [k for k, cell in rs if cell is not None]
    if sks != list(range(4, 4 + len(sks))):
        raise SystemExit("REFUSED: the simplex rows of d = %d are k = %s, not 4 .. K" % (d, sks))
    if any(not cell.startswith("D%dP" % d) for _, cell in rs if cell is not None):
        raise SystemExit("REFUSED: a simplex cell of d = %d is not named D%dP*" % (d, d))
    if d >= regime:
        mstar_clause = "`m*_d = d + 1` for `d ≥ %d`, so `m*_%d = %d`" % (regime, d, ms)
    else:
        mstar_clause = "`m*_d` is tabulated for `5 ≤ d ≤ %d`, and `m*_%d = %d`" % (regime - 1, d, ms)
    simplex_sentence = ""
    if sks:
        which = "`k = 4`" if sks == [4] else "`k ≤ %d`" % max(sks)
        simplex_sentence = (" For %s the certificate also uses a lower bound from a comparison"
                            " with the regular simplex, whose tables are in the modules"
                            " `SimplexData.D%dP*` and `SimplexChk.D%dP*`." % (which, d, d))
    others = [b for b in BUILT if b != d]
    other_builds = "`d = %d`, %s and %d" % (others[0], ", ".join(map(str, others[1:-1])), others[-1])
    return {
        "d": str(d),
        "d_minus_1": str(d - 1),
        "mstar_clause": mstar_clause,
        "simplex_sentence": simplex_sentence,
        # The measured regeneration time is for d = 24 only.
        "regen_time": ", in about 10 s" if d == 24 else "",
        "other_builds": other_builds,
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--dim", type=int, required=True)
    d = ap.parse_args().dim
    if not 8 <= d <= 41:
        raise SystemExit("REFUSED: the generators cover 8 <= d <= 41")
    vals = values(d)
    texts, used = {}, set()
    for name in TEMPLATES:
        with open(os.path.join(HERE, name + ".in"), encoding="utf-8", newline="") as f:
            src = f.read()
        names = set(PLACEHOLDER.findall(src))
        if names - set(vals):
            raise SystemExit("REFUSED: %s.in names undefined placeholders %s"
                             % (name, sorted(names - set(vals))))
        used |= names
        texts[name] = PLACEHOLDER.sub(lambda m: vals[m.group(1)], src)
        if "{{" in texts[name] or "}}" in texts[name]:
            raise SystemExit("REFUSED: %s still contains a brace pair after substitution" % name)
    if set(vals) - used:
        raise SystemExit("REFUSED: placeholders %s are used by no template" % sorted(set(vals) - used))
    for name in TEMPLATES:
        with open(os.path.join(ROOT, name), "w", encoding="utf-8", newline="") as f:
            f.write(texts[name])
        print("wrote", name)
    rc = subprocess.call([sys.executable, os.path.join(HERE, "regenerate.py"), "--dim", str(d),
                          "--clean"], cwd=ROOT)
    if rc != 0:
        raise SystemExit("FAILED: regenerate.py --dim %d --clean exited with %d" % (d, rc))
    print("SET_DIM OK d=%d" % d)


if __name__ == "__main__":
    main()
