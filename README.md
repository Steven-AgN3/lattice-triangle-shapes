# Square-lattice triangle shapes in Lean

This is the Lean 4 formalization accompanying Zhiheng Sha's *The Limiting Shape Distribution of Distinct Lattice Triangles in a Square*. It answers [Question 20 of Aggarwal, Gupta, and Nair](https://doi.org/10.1080/0025570X.2026.2659553). The uniform probability laws on the similarity classes realized in $[-N,N]^2$ converge to the shape pushforward of normalized four-dimensional volume on the square difference window. In this limit the obtuse mass is $37/54$. Normalized side-length area has obtuse mass $9-12\log 2$, so the classes are not equidistributed for that area law.

[Read the paper (PDF).](https://github.com/Steven-AgN3/lattice-triangle-shapes/blob/main/paper.pdf)

For each $N>0$, the empirical law gives one equal weight to each realized similarity class, including isosceles classes. Similarity allows reflections and arbitrary relabeling of the vertices. The formal chart records $(b,a)$, where $a\le b\le c$ are the side lengths normalized to sum to two. The inverse chart is $(b,a)\mapsto(a,b,2-a-b)$. Swapping the two coordinates preserves planar area. All the laws are supported on this chart, so weak convergence in the plane agrees with weak convergence in the chart's subspace topology. A point mass at $(2/3,2/3)$ defines the otherwise empty $N=0$ case.

The package uses Lean 4.36.0 and Mathlib 4.36.0 at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The transitive dependencies are pinned in [lake-manifest.json](lake-manifest.json).

## Build and verify

Run the following commands from this directory with Git and the pinned Lean toolchain on your `PATH`. An Elan installation selects the version in `lean-toolchain`. The cache commands fetch precompiled Mathlib modules before building the package.

```text
lake exe cache get Mathlib.Analysis.BoxIntegral.UnitPartition Mathlib.Analysis.Convex.Measure Mathlib.Analysis.Complex.ExponentialBounds Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum
lake exe cache get Mathlib.NumberTheory.Zsqrtd.GaussianInt Mathlib.RingTheory.UniqueFactorizationDomain.Moebius Mathlib.Analysis.Normed.Group.Tannery Mathlib.Algebra.Module.ZLattice.Summable
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Summable Mathlib.Analysis.Normed.Ring.InfiniteProd Mathlib.Analysis.SpecialFunctions.Log.NegMulLog Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.MeasureTheory.Measure.Portmanteau Mathlib.MeasureTheory.Integral.Prod
lake build TriangleShapes
lake env lean -DwarningAsError=true TriangleShapes/Question20.lean
```

The final command checks the main declarations and prints their transitive axiom dependencies. The cache is optional and affects build time. You can check any individual module by substituting its path in the final command.

## Formalized results

| Final declaration in [Question20.lean](TriangleShapes/Question20.lean) | Result |
| --- | --- |
| `latticeShapeLaw_tendsto` | Weak convergence to the geometric limit in Theorem 1 of the manuscript. [ShapeContinuityRegions.lean](TriangleShapes/ShapeContinuityRegions.lean) identifies the limit as the window-volume pushforward. |
| `latticeShapeLaw_obtuse_tendsto` | Convergence of the empirical obtuse fraction to $37/54$. |
| `limitingShapeLaw_obtuse_mass` | The weak limit gives the obtuse event probability $37/54$. |
| `question20_negative` | The equal-weight lattice laws do not converge weakly to normalized area. [AreaModel.lean](TriangleShapes/AreaModel.lean) computes the area-law probability and proves the event boundary is null. |

The main steps are the [Gaussian primitive count](TriangleShapes/GaussianPrimitiveCount.lean) with a [positive density](TriangleShapes/GaussianDensity.lean), the [48-fold orbit count and control of isosceles classes](TriangleShapes/ShapeRegionCounts.lean), and the [obtuse window volume](TriangleShapes/ObtuseWindowVolume.lean). The Lean proof uses counts on regions with null boundaries and the continuity-set form of the Portmanteau theorem for weak convergence. The manuscript gives the argument using bounded Riemann-integrable weights.

The source contains no `sorry`. The main declarations have only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. Independent agent review checked the Lean declarations against the original question and reran the compiler with warnings treated as errors.

The Lean source and build documentation are available under the [MIT License](LICENSE). The paper PDF is © 2026 Zhiheng Sha.
