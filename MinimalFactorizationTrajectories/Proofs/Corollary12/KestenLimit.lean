/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PoissonEndpoint

/-! # The raw Kesten limit and its Find endpoint events -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter BGW.LocallyFinite BGW.Spine
open scoped ENNReal

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

theorem aemeasurable_rawStatistics :
    AEMeasurable rawStatistics (unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure := by
  let μ := (unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure
  have he : kestenShapeLaw = (unitIidRealEdgeMarkedLaw poissonOneTreeLaw).map pointedShape := by
    simpa [kestenShapeLaw, poissonOnePointedUnitIidEdgeMarkLaw] using
      pointedUnitIidEdgeMarkLaw_eq_map_shape poissonOneTreeLaw
  have hm : AEMeasurable pointedFindOFindInfty (μ.map pointedShape) := by
    change AEMeasurable pointedFindOFindInfty
      ((unitIidRealEdgeMarkedLaw poissonOneTreeLaw).map pointedShape).toMeasure
    rw [← he]
    exact aemeasurable_pointedFindOFindInfty_poissonOne
  refine (measurable_readStatistics.comp_aemeasurable
    (hm.comp_aemeasurable measurable_pointedShape.aemeasurable)).congr ?_
  filter_upwards [ae_findOfind_total_poissonOne] with x hx
  exact readStatistics_eq_of_mem (infty_mem_uniqueStatistics x
    (findStep_root_ne_nil x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2))

theorem measurable_realMarked : Measurable realMarked :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun _ =>
    measurable_subtype_coe.comp ((measurable_pi_apply _).comp measurable_snd))

theorem decorate_poissonOneTreeLaw_map_real :
    Measure.map realMarked (decorate poissonOneTreeLaw.toMeasure) =
      (unitIidRealEdgeMarkedLaw poissonOneTreeLaw).toMeasure := rfl

theorem ae_positive_unitIidEdgeMarkLaw :
    ∀ᵐ ℓ ∂unitIidEdgeMarkLaw.toMeasure, ∀ i : Address, 0 < ℓ i := by
  rw [ae_all_iff]
  intro i
  apply ae_of_ae_map (f := fun ℓ : EdgeMarks unitInterval => ℓ i)
    (measurable_pi_apply i).aemeasurable
  change ∀ᵐ y ∂(Measure.infinitePi fun _ : Address => (volume : Measure unitInterval)).map (fun ℓ => ℓ i), 0 < y
  rw [Measure.infinitePi_map_eval]
  have h : ∀ᵐ y : unitInterval ∂volume, y ∉ ({0} : Set unitInterval) :=
    ae_iff.mpr (by simp)
  filter_upwards [h] with y hy
  exact lt_of_le_of_ne (show (0 : unitInterval) ≤ y from y.2.1) (Ne.symm hy)

theorem ae_inj_pos_decorate (μ : Measure Tree) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂decorate μ, Function.Injective x.2 ∧ ∀ u : Address, 0 < x.2 u := by
  apply ae_of_ae_map (μ := decorate μ)
    (p := fun ℓ : EdgeMarks unitInterval => Function.Injective ℓ ∧ ∀ u : Address, 0 < ℓ u)
    measurable_snd.aemeasurable
  rw [decorate, Measure.map_snd_prod, measure_univ, one_smul]
  filter_upwards [ae_pairwise_ne_unitIidEdgeMarkLaw, ae_positive_unitIidEdgeMarkLaw] with ℓ hl hp
  exact ⟨fun u v he => by_contra fun hne => hl u v hne he, hp⟩

/-- Under the marked Kesten law the root-initiated thresholded walk reaches the first Find
endpoint, which is almost surely a non-root vertex. -/
theorem ae_findPath_kesten :
    ∀ᵐ x ∂decorate poissonOneTreeLaw.toMeasure,
      findStep (realMarked x) [] ≠ [] ∧ findPath x 0 (findStep (realMarked x) []) := by
  have h := ae_of_ae_map (μ := decorate poissonOneTreeLaw.toMeasure) measurable_realMarked.aemeasurable
    (by rw [decorate_poissonOneTreeLaw_map_real]; exact ae_findOfind_total_poissonOne)
  filter_upwards [h, ae_inj_pos_decorate poissonOneTreeLaw.toMeasure] with x hx h'
  exact ⟨findStep_root_ne_nil _ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2,
    findPath_findStep x (fun i _ => h'.2 [i]) h'.1 hx.2.1⟩

/-- Reduce a limit statistic event to the thresholded Find recurrence, with the original
root degree prescribed and the endpoint offspring count in `U`. -/
theorem kestenStatisticsLaw_endpointMass (i h : ℕ) (U : Set ℕ) :
    kestenStatisticsLaw.toMeasure {s | s.1 = i ∧ s.2.1 = h ∧ s.2.2 - 1 ∈ U} =
      endpointMass (decorate (poissonOneTreeLaw.toMeasure.restrict (rootDegreeEvent i))) h U 0 := by
  let S : Set TwoVertexStatistics := {s | s.1 = i ∧ s.2.1 = h ∧ s.2.2 - 1 ∈ U}
  have hmS : MeasurableSet S := MeasurableSet.of_discrete
  have he : AEMeasurable (rawStatistics ∘ realMarked) (decorate poissonOneTreeLaw.toMeasure) :=
    (show AEMeasurable rawStatistics (Measure.map realMarked (decorate poissonOneTreeLaw.toMeasure))
      from decorate_poissonOneTreeLaw_map_real.symm ▸ aemeasurable_rawStatistics).comp_aemeasurable
      measurable_realMarked.aemeasurable
  change kestenStatisticsLaw.toMeasure S = _
  rw [kestenStatisticsLaw_toMeasure, ← decorate_poissonOneTreeLaw_map_real,
    AEMeasurable.map_map_of_aemeasurable
      (decorate_poissonOneTreeLaw_map_real.symm ▸ aemeasurable_rawStatistics)
      measurable_realMarked.aemeasurable,
    Measure.map_apply_of_aemeasurable he hmS, endpointMass]
  change ((poissonOneTreeLaw : Measure Tree).prod unitIidEdgeMarkLaw.toMeasure) _ =
    (((poissonOneTreeLaw : Measure Tree).restrict (rootDegreeEvent i)).prod
      unitIidEdgeMarkLaw.toMeasure) _
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply
      (measurable_prodMk_left (measurableSet_endpointEvent h U))]
  apply measure_congr
  filter_upwards [ae_findPath_kesten] with x hx
  apply propext
  let u := findStep (realMarked x) []
  have hdeg : unrootedDegree x.1 u - 1 = x.1.val u := by
    have hne : u ≠ [] := hx.1
    simp [unrootedDegree, hne, degree, subtree]
  change (degree x.1 = i ∧ u.length = h ∧ unrootedDegree x.1 u - 1 ∈ U) ↔
    ((0, x) ∈ endpointEvent h U ∧ degree x.1 = i ∧ x.2 ∈ univ)
  rw [hdeg]
  constructor
  · rintro ⟨hi, hh, hU⟩
    exact ⟨⟨u, hh, hx.2, hU⟩, hi, mem_univ _⟩
  · rintro ⟨⟨w, hw, hp, hU⟩, hi, _⟩
    have heq : w = u := findPath_unique hp hx.2
    exact heq ▸ ⟨hi, hw, hU⟩

/-- At the limit the second label is at positive depth and has positive degree. -/
theorem ae_kestenStatisticsLaw_pos :
    ∀ᵐ s ∂kestenStatisticsLaw.toMeasure, 0 < s.2.1 ∧ 0 < s.2.2 := by
  have he : AEMeasurable rawStatistics (Measure.map realMarked (decorate poissonOneTreeLaw.toMeasure)) :=
    decorate_poissonOneTreeLaw_map_real.symm ▸ aemeasurable_rawStatistics
  rw [kestenStatisticsLaw_toMeasure, ← decorate_poissonOneTreeLaw_map_real,
    AEMeasurable.map_map_of_aemeasurable he measurable_realMarked.aemeasurable]
  apply (ae_map_iff (p := fun s : TwoVertexStatistics => 0 < s.2.1 ∧ 0 < s.2.2)
    (he.comp_aemeasurable measurable_realMarked.aemeasurable) MeasurableSet.of_discrete).2
  filter_upwards [ae_findPath_kesten] with x hx
  exact ⟨List.length_pos_iff.mpr hx.1, by
    change 0 < unrootedDegree x.1 (findStep (realMarked x) [])
    simp [unrootedDegree, hx.1]⟩

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
