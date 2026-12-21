/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Trees
public import BGW.Spine.ShapeLocalLimit
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Laws of trees and of statistics

* `sizeBiasedPoissonOne`: the law of `1 + Poisson(1)` on `ℕ`.
* `pointedELabelledTrees n`: the set `𝓔_n` of pointed non-plane trees with `n` vertices whose edge
  labels are `1, …, n - 1`, each used once (Propositions 2.2 and 2.3).
* `conditionedShapeLaw n`: the law of `Shape(𝒯^e_n)`, the Poisson(1) BGW tree conditioned to have
  `n` vertices with a uniform random ordering `1, …, n - 1` of its edges, without plane order
  (Propositions 2.1 and 2.3). The library's `scaledUniformEdgeOrderPoissonShapeLaw m` is the law
  of `(1/(m+1)) · Shape(𝒯^e_{m+1})`.
* `kestenShapeLaw`: the law of `Shape(𝒯^u_∞)`, Kesten's tree for the Poisson(1) offspring law
  with i.i.d. uniform edge labels on `[0, 1]`, without plane order.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine

namespace MinimalFactorizationTrajectories

/-- The law of `1 + Poisson(1)`. -/
noncomputable def sizeBiasedPoissonOne : ProbabilityMeasure ℕ :=
  ProbabilityMeasure.map ⟨poissonMeasure 1, inferInstance⟩ (fun j : ℕ => j + 1)

/-- The set `𝓔_n` of pointed non-plane trees with `n` vertices whose genuine edge labels are
exactly `1, …, n - 1`, each carried by one edge. -/
def pointedELabelledTrees (n : ℕ) : Set (PointedEdgeMarkedTree ℝ) :=
  {q | ∃ x : EdgeMarkedTree ℝ, pointedShape x = q ∧ FiniteVertices x.1 ∧ vertexCount x.1 = n ∧
    Set.BijOn x.2 {u | u ≠ [] ∧ Present x.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}}

/-- The law of `Shape(𝒯^e_n)`, `n ≥ 1`: the library's law of `(1/n) · Shape(𝒯^e_n)`, with every
edge label multiplied back by `n`. -/
noncomputable def conditionedShapeLaw (n : ℕ) : ProbabilityMeasure (PointedEdgeMarkedTree ℝ) :=
  (scaledUniformEdgeOrderPoissonShapeLaw (n - 1)).map (pointedScale n)

/-- The law of `Shape(𝒯^u_∞)`. -/
noncomputable def kestenShapeLaw : ProbabilityMeasure (PointedEdgeMarkedTree ℝ) :=
  poissonOnePointedUnitIidEdgeMarkLaw

end MinimalFactorizationTrajectories
