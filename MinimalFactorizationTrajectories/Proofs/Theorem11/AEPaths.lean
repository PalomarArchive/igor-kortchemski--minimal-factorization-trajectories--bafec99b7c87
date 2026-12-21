/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep
public import BGW.Spine.ExplorationAvoidance

/-!
# Almost-sure path properties of the limiting trajectories

Almost surely under `kestenMarkedLaw`, all edge labels lie in `(0, 1)` and the structural
hypotheses of Lemma 2.10 hold; hence every limiting trajectory is càdlàg, has finitely many
jumps, starts at `i` and ends at `i + 1`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

/-- Coordinatewise real coercion from unit-interval edge marks to real edge marks. -/
private def realOfUnitMark (x : EdgeMarkedTree unitInterval) : EdgeMarkedTree ℝ :=
  (x.1, fun u => (x.2 u : ℝ))

private theorem measurable_realOfUnitMark : Measurable realOfUnitMark := by
  apply Measurable.prodMk measurable_fst
  exact measurable_pi_iff.mpr fun u =>
    measurable_subtype_coe.comp ((measurable_pi_iff.mp measurable_snd) u)

/-- Almost surely, every coordinate of the iid unit field lies strictly inside `(0, 1)`. -/
theorem ae_coord_mem_Ioo_unitIidEdgeMarkLaw :
    ∀ᵐ ℓ ∂unitIidEdgeMarkLaw.toMeasure,
      ∀ u : Address, (ℓ u : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro u
  rw [ae_iff]
  have hset : {ℓ : EdgeMarks unitInterval | ¬ ((ℓ u : ℝ) ∈ Set.Ioo (0 : ℝ) 1)} =
      (fun ℓ : EdgeMarks unitInterval => ℓ u) ⁻¹'
        {x : unitInterval | (x : ℝ) ∉ Set.Ioo (0 : ℝ) 1} := rfl
  rw [hset, ← Measure.map_apply (measurable_pi_apply u) (by measurability)]
  have hmap : (unitIidEdgeMarkLaw : Measure (EdgeMarks unitInterval)) =
      Measure.infinitePi (fun _ : Address => (volume : Measure unitInterval)) := rfl
  rw [hmap, Measure.infinitePi_map_eval]
  have hvol : (volume : Measure unitInterval)
      {x : unitInterval | (x : ℝ) ∉ Set.Ioo (0 : ℝ) 1} = 0 := by
    have hsub : {x : unitInterval | (x : ℝ) ∉ Set.Ioo (0 : ℝ) 1} ⊆ ({0, 1} : Set unitInterval) := by
      intro x hx
      have h0 : (0 : ℝ) ≤ x := x.2.1
      have h1 : (x : ℝ) ≤ 1 := x.2.2
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with hx | hx
      · left
        apply Subtype.ext
        exact le_antisymm hx h0
      · right
        apply Subtype.ext
        exact le_antisymm h1 hx
    refine measure_mono_null hsub ?_
    rw [Set.insert_eq]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  exact hvol

/-- Almost surely under the real unit Kesten law, every edge label lies in `(0, 1)`. -/
theorem ae_marks_mem_Ioo_kestenMarkedLaw :
    ∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)),
      ∀ u : Address, x.2 u ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmap : (kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)) =
      Measure.map realOfUnitMark (unitIidEdgeMarkedLaw poissonOneTreeLaw).toMeasure := rfl
  rw [hmap, ae_map_iff measurable_realOfUnitMark.aemeasurable]
  · have hsnd : ∀ᵐ z ∂(unitIidEdgeMarkedLaw poissonOneTreeLaw).toMeasure,
        ∀ u : Address, (z.2 u : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [unitIidEdgeMarkedLaw_toMeasure]
      have hp : MeasurableSet
          {z : Tree × EdgeMarks unitInterval | ∀ u : Address, (z.2 u : ℝ) ∈ Set.Ioo (0 : ℝ) 1} := by
        measurability
      rw [Measure.ae_prod_iff_ae_ae hp]
      filter_upwards with T
      filter_upwards [ae_coord_mem_Ioo_unitIidEdgeMarkLaw] with ℓ hℓ
      exact hℓ
    filter_upwards [hsnd] with z hz
    exact hz
  · measurability

/-- Almost surely, all genuine edge labels of Kesten's tree lie in `(0, 1)`. -/
theorem ae_edgeLabel_mem_Ioo_kestenMarkedLaw :
    ∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)),
      ∀ u v : Address, TreeAdjacent x.1 u v → 0 < edgeLabel x u v ∧ edgeLabel x u v < 1 := by
  filter_upwards [ae_marks_mem_Ioo_kestenMarkedLaw] with x hx
  intro u v huv
  rcases huv.2.2 with huv' | hvu'
  · rw [edgeLabel_eq_mark_left huv huv'.1 huv'.2.symm]
    exact hx u
  · rw [edgeLabel_eq_mark_right huv hvu'.1 hvu'.2.symm]
    exact hx v

/-- Almost surely under `kestenMarkedLaw`, all limiting trajectories are càdlàg step functions
from `i` to `i + 1`. -/
theorem ae_limitTrajectory_properties :
    ∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), ∀ i : ℤ,
      IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (limitTrajectory x i t : ℝ)) ∧
      (∃ s : Finset ℝ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
        (∀ r ∈ s, ¬ (t₁ < r ∧ r ≤ t₂)) → limitTrajectory x i t₁ = limitTrajectory x i t₂) ∧
      limitTrajectory x i 0 = i ∧ limitTrajectory x i 1 = i + 1 := by
  filter_upwards [ae_findOfind_total_poissonOne, ae_edgeLabel_mem_Ioo_kestenMarkedLaw]
    with x hstruct hmarks
  obtain ⟨hone, hI, hD, hdistinct⟩ := hstruct
  intro i
  have hpos : ∀ u v, TreeAdjacent x.1 u v → 0 < edgeLabel x u v :=
    fun u v huv => (hmarks u v huv).1
  have hle1 : ∀ u v, TreeAdjacent x.1 u v → edgeLabel x u v ≤ 1 :=
    fun u v huv => le_of_lt (hmarks u v huv).2
  refine ⟨limitTrajectory_cadlag hone hI hD hdistinct i, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := limitTrajectory_stepFinset hone hI hD hdistinct i
    exact ⟨s, fun t₁ _ t₂ _ hts hno => hs t₁ t₂ hts hno⟩
  · exact limitTrajectory_zero hone hI hD hdistinct hpos i
  · exact limitTrajectory_one hone hI hD hdistinct hle1 i

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11
