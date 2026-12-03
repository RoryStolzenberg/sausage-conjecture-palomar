# The sausage conjecture in dimension 24, in Lean

A Lean 4 and Mathlib proof of L. Fejes Tóth's sausage conjecture in dimension 24, with the
equality case.

## Statement

Let `C ⊂ ℝ^24` be the set of centers of `n ≥ 1` non-overlapping unit balls, so that distinct
centers are at distance at least 2, and let `B^24` be the closed unit ball. Then

    vol(conv C + B^24) ≥ 2(n − 1) κ_23 + κ_24,

where `κ_m` is the volume of the unit ball in `ℝ^m`. The right-hand side is the volume of
`conv C + B^24` when the centers are equally spaced on a line at distance 2 (a *sausage*).
Equality holds if and only if `C` is a sausage.

In Lean these are `Standalone.Challenge.sausage_inequality` and
`Standalone.Challenge.sausage_equality_iff`, stated in `Challenge.lean` with the hypothesis
`d = 24` and proved in `Solution.lean`. `Challenge.lean` imports Mathlib only and documents every
definition the statements use.

## Scope

This entry proves the two theorems above for `d = 24`. The repository can produce the corresponding
entry for each dimension `8 ≤ d ≤ 41` (see Building). This entry covers a single dimension,
`d = 24`, because a Palomar verification job has a budget of 19 800 s. The certificates for `d ≤ 7`
alone take several thousand hours of single-threaded kernel replay, and although each dimension
`8 ≤ d ≤ 41` fits on its own, they do not all fit in one job. Fejes Tóth (1975) conjectured the
statement for every `d ≥ 5`. Betke and Henk (1998) proved the conjecture, in its inequality form,
for `d ≥ 42`, and Chun (2026), in joint work with Henk, proved it with its equality case for
`d ≥ 40`. The proof here is the case `d = 24` of a complete formalization for every `d ≥ 5`, to be
released with a forthcoming paper; neither has been refereed. The verification of this entry does
not depend on it. Comments that refer to "the paper" mean that forthcoming paper.

## Proof outline

Collinear center sets are handled directly (`SausageLean/Capsule.lean`). Otherwise an identity over
the Voronoi cells of the centers and the normal cones of their convex hull reduces the inequality to
a local inequality `μ_c ≥ 0` at every center `c` (`SausageLean/Cells.lean`). The proof of `μ_c ≥ 0`
(`FixedDim/Spine.lean`) separates cases by the depth of `c` in the hull and by the number `k` of
centers that share a facet of the Voronoi cell of `c` and lie within distance `2√2` of it, against a
threshold `m*_d` (`SausageLean/Kernel.lean`; `m*_d = d + 1` for `d ≥ 23`, so `m*_24 = 25`). Deep
cells are bounded analytically. Large `k ≥ m*_d` uses a Lévy-type isoperimetric comparison together
with the low-range `Φ` certificate (`PhiLow.D24`). `k ≤ 1` is elementary, given that the
configuration is not collinear; `k = 2` uses a closed form, and `k = 3` the triple-arity certificate
(`Gamma3All.D24`). `4 ≤ k ≤ m*_d − 1` uses one dynamic-programming certificate per `k`:
`MidRow.R_D24_J*_K<k>`, over the families `MidFam.D24_J*` and the table `MidFW.D24`, dispatched by
`MidRow.DispD24`. For the equality case, equality forces `μ_c = 0` at every center, but a
non-collinear configuration has a vertex `c` of its hull with at least two facet neighbors, and
there the same case analysis gives `μ_c > 0`. Every certificate is checked in the kernel by
`decide +kernel`.

## Building

The toolchain is `leanprover/lean4:v4.35.0-rc3` with Mathlib `v4.35.0-rc3`.

    lake exe cache get
    lake build
    lake comparator --config comparator.json

`Solution.lean` ends with `#print axioms` checks that fail the build unless both theorems depend on
exactly `propext`, `Classical.choice` and `Quot.sound`. `comparator.json` registers no external
kernel; Palomar adds NanoDa and con-ron itself.

The certificate modules under `Certificates/` are written by `tools/regenerate.py` (Python 3 with
the packages in `tools/requirements.txt`). Each file's header names its generator and the
generator's content hash. `python3 tools/regenerate.py --dim 24 --clean` rewrites them byte for
byte, in about 10 s.

`FixedDim/Spine.lean` is written for any dimension `D ≥ 8`, and the generators cover
`8 ≤ d ≤ 41`; `Dim.lean` sets `D` and imports the certificates of that dimension. To build the
proof at another `d` in that range:

1. replace every 24 in `Dim.lean` by the new dimension;
2. replace 24 by the new dimension in the hypothesis `d = 24` of the two statements in
   `Challenge.lean` and of the two in `Solution.lean`;
3. run `python3 tools/regenerate.py --dim <d> --clean`, then `lake build`.

`tools/regenerate.py` completes at every `d` in the range. We built the proof in this way at
`d = 8`, 14 and 39; these builds are not part of this entry. Generation takes 10–30 s and under
0.5 GB of memory in each of these dimensions. Summed over modules, building the certificate
modules took about 2 h at `d = 24`, 3 h at `d = 14`, 4 h at `d = 39` and 9 h at `d = 8`; Lake
builds them in parallel.

## Layout

| path | contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements, each ending in `sorry`; the same theorems, proved |
| `Dim.lean` | the dimension `D = 24` and the imports of its certificates |
| `FixedDim/` | the definitions of `Challenge.lean`, verbatim, and the proof at the dimension `D` |
| `SausageLean/` | the proof development: geometry, analysis, and the verified checkers |
| `Certificates/` | generated certificate data, checked by `decide +kernel` |
| `tools/` | the certificate generators and `regenerate.py` |

## Provenance

The mathematics, the Lean code, the certificate generators and this text were produced by AI systems
(Claude models, Anthropic) run as agents in Claude Code, under the direction of Rory Stolzenberg,
who is responsible for this entry but did not check the mathematics or the Lean proofs line by line.
No human mathematician has reviewed the proof. AI agents in sessions separate from the authoring
ones read its components for correctness. Lean's kernel checks the proofs against the statements in
`Challenge.lean`, and Palomar replays them through NanoDa and attempts con-ron. The statements'
agreement with the Statement section above was checked by AI review, not by a kernel. Models, cost
and process are recorded in `formalization.yaml`.

## References

- L. Fejes Tóth, Research problem 13, Period. Math. Hungar. 6 (1975) 197–199,
  DOI 10.1007/BF02018822. The bound is printed there as 2kκ_{d−1} + κ_d for k balls; the sausage
  of k balls has volume 2(k − 1)κ_{d−1} + κ_d (Betke–Henk 1998, p. 199).
- U. Betke, P. Gritzmann, J. M. Wills, Slices of L. Fejes Tóth's sausage conjecture, Mathematika
  29 (1982) 194–201, DOI 10.1112/S0025579300012286.
- U. Betke, P. Gritzmann, Über L. Fejes Tóths Wurstvermutung in kleinen Dimensionen, Acta Math.
  Hungar. 43 (1984) 299–307, DOI 10.1007/BF01958027.
- U. Betke, M. Henk, Finite packings of spheres, Discrete Comput. Geom. 19 (1998) 197–227,
  DOI 10.1007/PL00009341.
- M. Henk, J. M. Wills, Packings, sausages and catastrophes, Beitr. Algebra Geom. 62 (2021)
  265–280, DOI 10.1007/s13366-020-00502-x.
- J. H. Chun, On finite sphere packings and coverings, doctoral thesis, TU Berlin (2026),
  DOI 10.14279/depositonce-25312.

## License

Apache License 2.0; see `LICENSE`.
