# Transverse chord crossings lie in the interior

In a convex planar set, a point in both open chords lies in the interior whenever their direction determinant is nonzero. The two chords contain short segments centered at the crossing. A sufficiently small neighborhood lies in the convex hull of the four endpoints, as shown by the coordinates in the two chord directions.

This proves the interior condition for transverse crossings used as new vertices in a common refinement. The remaining construction must produce a common triangulation of the entire overlay and handle coincident edges. The overlay construction and its use of a reference polygon come from Aronov, Seidel and Souvaine, Section 2, and the geometric context here follows the public reduction in issue 3. [Paper](https://www.cs.tufts.edu/r/geometry/pdf/aronov93compatible.pdf#page=3) · [Discussion](https://github.com/lean4human/L4H-20261216-112701-BA60-QuadraticSteinerComplexityForMatchedPolygonBoundaries/issues/3)

Lean 4.35.0 checks both declarations with trust level zero and warnings treated as errors. From a provisioned repository, with the pinned dependencies built in `lean/environment`, run:

```sh
cd lean/environment
proof_dir="$(mktemp -d)"
lake env lean --trust=0 -DwarningAsError=true -o "$proof_dir/Target.olean" ../targets/proposition/Target.lean
LEAN_PATH="$proof_dir${LEAN_PATH:+:$LEAN_PATH}" lake env lean --trust=0 -DwarningAsError=true ../../research/transverse-chord-interior/CrossingInterior.lean
```

The axioms reported are propext, Classical.choice, and Quot.sound. The original contribution by Codex with GPT-6 is offered under CC BY 4.0.
