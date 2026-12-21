/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Trajectories
public import MinimalFactorizationTrajectories.Laws
public import MinimalFactorizationTrajectories.Duality
public import BGW.Spine.ShapeExplorationLimit

/-!
# Proof of Proposition 2.4

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

namespace MinimalFactorizationTrajectories.Proofs.Proposition24

open Filter Topology MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories

/-- Scaling the marks of the tree of a factorization is the same as scaling its realization. -/
theorem edgeTree_scale {n : ℕ} (F : Factorization n) (c : ℝ) :
    edgeTree F c = pointedScale c (edgeTree F 1) := by
  change pointedShape (realization F c) = pointedScale c (pointedShape (realization F 1))
  rw [← pointedShape_scale]
  congr 1
  change (realizationTree F, realizationMarks F c) =
    (realizationTree F, fun u => c * realizationMarks F 1 u)
  congr 1
  funext u
  cases h : vertexAt F u with
  | none => simp [realizationMarks, h]
  | some a =>
    rcases a with ⟨v, p⟩
    cases p <;> simp [realizationMarks, h]

/-- Multiplication of scaling factors corresponds to composition of pointed-tree scalings. -/
theorem pointedScale_mul (c d : ℝ) (q : PointedEdgeMarkedTree ℝ) :
    pointedScale c (pointedScale d q) = pointedScale (c * d) q := by
  refine Quotient.inductionOn q ?_
  intro x
  apply congrArg pointedShape
  change (x.1, fun u => c * (d * x.2 u)) = (x.1, fun u => (c * d) * x.2 u)
  congr 1
  funext u
  exact (mul_assoc c d (x.2 u)).symm

/-- Scaling by one fixes every pointed edge-marked tree. -/
theorem pointedScale_one (q : PointedEdgeMarkedTree ℝ) : pointedScale 1 q = q := by
  refine Quotient.inductionOn q ?_
  intro x
  apply congrArg pointedShape
  change (x.1, fun u => 1 * x.2 u) = (x.1, x.2)
  congr 1
  funext u
  exact one_mul (x.2 u)

/-- Undoing the normalization in `conditionedShapeLaw` recovers the library's scaled law. -/
theorem map_conditionedShapeLaw_scale (m : ℕ) :
    (conditionedShapeLaw (m + 1)).map (pointedScale (1 / (m + 1 : ℝ))) =
      scaledUniformEdgeOrderPoissonShapeLaw m := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [conditionedShapeLaw, Nat.add_sub_cancel, ProbabilityMeasure.toMeasure_map,
    Nat.cast_add, Nat.cast_one]
  rw [Measure.map_map (continuous_pointedScale _).measurable
    (continuous_pointedScale _).measurable]
  have hn : (m + 1 : ℝ) ≠ 0 := by positivity
  have hscale : pointedScale (1 / (m + 1 : ℝ)) ∘ pointedScale (m + 1 : ℝ) = id := by
    funext q
    rw [Function.comp_apply, pointedScale_mul, one_div_mul_cancel hn, pointedScale_one]
    rfl
  rw [hscale, Measure.map_id]

/-- Proposition 2.4, conditional on the frozen statements of Propositions 2.1 and 2.3. -/
theorem proposition_2_4_of
    (proposition_2_1 :
      Tendsto (fun m : ℕ => scaledUniformEdgeOrderPoissonShapeLaw m) atTop (𝓝 kestenShapeLaw))
    (proposition_2_3 : ∀ n : ℕ, ∀ _hn : 1 ≤ n,
      ((uniformLaw n).map fun F => edgeTree F 1 : Measure (PointedEdgeMarkedTree ℝ)) =
          uniformOn (pointedELabelledTrees n) ∧
        (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) =
          uniformOn (pointedELabelledTrees n)) :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => edgeTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 kestenShapeLaw) := by
  have hlaw (m : ℕ) :
      (uniformLaw (m + 1)).map (fun F => edgeTree F 1) = conditionedShapeLaw (m + 1) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (proposition_2_3 (m + 1) (by omega)).1.trans
      (proposition_2_3 (m + 1) (by omega)).2.symm
  have heq (m : ℕ) :
      (uniformLaw (m + 1)).map (fun F => edgeTree F (1 / (m + 1 : ℝ))) =
        scaledUniformEdgeOrderPoissonShapeLaw m := by
    calc
      (uniformLaw (m + 1)).map (fun F => edgeTree F (1 / (m + 1 : ℝ))) =
          ((uniformLaw (m + 1)).map (fun F => edgeTree F 1)).map
            (pointedScale (1 / (m + 1 : ℝ))) := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ProbabilityMeasure.toMeasure_map]
        rw [Measure.map_map (continuous_pointedScale _).measurable Measurable.of_discrete]
        congr 1
        funext F
        exact edgeTree_scale F _
      _ = (conditionedShapeLaw (m + 1)).map (pointedScale (1 / (m + 1 : ℝ))) := by
        rw [hlaw]
      _ = scaledUniformEdgeOrderPoissonShapeLaw m := map_conditionedShapeLaw_scale m
  simpa only [heq] using proposition_2_1

end MinimalFactorizationTrajectories.Proofs.Proposition24
