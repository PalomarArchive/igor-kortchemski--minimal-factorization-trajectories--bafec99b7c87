/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.Branching
public import MinimalFactorizationTrajectories.Proofs.Corollary12.MarkSelection

/-! # Marked branching at the selected child -/

@[expose] public section

open MeasureTheory Set BGW.LocallyFinite BGW.Spine
open scoped ENNReal

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

/-- Root marks accompany a marked child subtree under the product decoration. -/
def rootMarksAndChild {X : Type*} (k i : ℕ) (f : X → Tree) (z : X × EdgeMarks unitInterval) :
    (Fin k → unitInterval) × EdgeMarkedTree unitInterval :=
  (fun j => z.2 [j.1 + 1], (f z.1, fun u => z.2 (childMarkAddress i u)))

theorem measurable_rootMarksAndChild {X : Type*} [MeasurableSpace X] (k i : ℕ)
    {f : X → Tree} (hf : Measurable f) : Measurable (rootMarksAndChild k i f) :=
  (measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).comp measurable_snd).prodMk
    ((hf.comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).comp measurable_snd))

/-- The measured child and the entire vector of original root marks are independent
under any (possibly restricted) underlying tree law. -/
theorem map_rootMarksAndChild {X : Type*} [MeasurableSpace X] (k i : ℕ)
    (μ : Measure X) [SFinite μ] {f : X → Tree} (hf : Measurable f) :
    Measure.map (rootMarksAndChild k i f) (μ.prod unitIidEdgeMarkLaw.toMeasure) =
      (unitIidUnitMarginalLaw k).toMeasure.prod ((μ.map f).prod unitIidEdgeMarkLaw.toMeasure) := by
  let R := (unitIidUnitMarginalLaw k).toMeasure
  let M := unitIidEdgeMarkLaw.toMeasure
  let splitMarks : EdgeMarks unitInterval → (Fin k → unitInterval) × EdgeMarks unitInterval :=
    fun ℓ => ((fun j => ℓ [j.1 + 1]), fun u => ℓ (childMarkAddress i u))
  have hs : Measurable splitMarks :=
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  let swapFirst : Tree × ((Fin k → unitInterval) × EdgeMarks unitInterval) →
      (Fin k → unitInterval) × EdgeMarkedTree unitInterval := fun p => (p.2.1, (p.1, p.2.2))
  have hswap : MeasurePreserving swapFirst ((μ.map f).prod (R.prod M))
      (R.prod ((μ.map f).prod M)) := by
    have h₁ := (measurePreserving_prodAssoc (μ.map f) R M).symm
      (MeasurableEquiv.prodAssoc : (Tree × (Fin k → unitInterval)) × EdgeMarks unitInterval ≃ᵐ _)
    have h₂ : MeasurePreserving
        (MeasurableEquiv.prodComm : Tree × (Fin k → unitInterval) ≃ᵐ _)
        ((μ.map f).prod R) (R.prod (μ.map f)) := Measure.measurePreserving_swap
    exact (measurePreserving_prodAssoc R (μ.map f) M).comp
      ((h₂.prod (MeasurePreserving.id M)).comp h₁)
  change Measure.map (swapFirst ∘ Prod.map f splitMarks) (μ.prod M) = _
  rw [← Measure.map_map hswap.measurable (hf.prodMap hs), ← Measure.map_prod_map μ M hf hs,
    iid_rootMarks_childMarks k i]
  exact hswap.map_eq

/-- Density of the arriving mark when a specified child wins, including the requirement
that the winner exceed the incoming threshold. -/
def arrivingDensity (k : ℕ) (x : unitInterval) (y : unitInterval) : ℝ≥0∞ :=
  (Ioi x).indicator (fun z => ENNReal.ofReal ((x : ℝ) + (1 - (z : ℝ))) ^ k) y

theorem iid_chosenMark_map {k : ℕ} (i : Fin (k + 1)) (x : unitInterval) :
    Measure.map (fun z : Fin (k + 1) → unitInterval => z i)
      ((unitIidUnitMarginalLaw (k + 1)).toMeasure.restrict (chosenMarkEvent i x univ)) =
      (volume : Measure unitInterval).withDensity (arrivingDensity k x) := by
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS,
    Measure.restrict_apply ((measurable_pi_apply i) hS)]
  have he : (fun z : Fin (k + 1) → unitInterval => z i) ⁻¹' S ∩
      chosenMarkEvent i x univ = chosenMarkEvent i x S := by
    ext z
    simp [chosenMarkEvent, and_assoc]
  unfold arrivingDensity
  rw [he, iid_chosenMarkEvent i x hS, withDensity_apply _ hS,
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, inter_comm]

/-- Joint law of the arriving mark and the chosen marked subtree, given the unmarked
one-child law on a root event. -/
theorem map_markedChosenChild {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → Tree} (hf : Measurable f)
    {k : ℕ} (i : Fin (k + 1)) (x : unitInterval) :
    Measure.map (fun z : X × EdgeMarks unitInterval =>
      ((rootMarksAndChild (k + 1) (i.val + 1) f z).1 i,
        (rootMarksAndChild (k + 1) (i.val + 1) f z).2))
      ((μ.prod unitIidEdgeMarkLaw.toMeasure).restrict
        {z | (rootMarksAndChild (k + 1) (i.val + 1) f z).1 ∈ chosenMarkEvent i x univ}) =
      ((volume : Measure unitInterval).withDensity (arrivingDensity k x)).prod
        ((μ.map f).prod unitIidEdgeMarkLaw.toMeasure) := by
  let R := (unitIidUnitMarginalLaw (k + 1)).toMeasure
  let P := (μ.map f).prod unitIidEdgeMarkLaw.toMeasure
  let F := rootMarksAndChild (k + 1) (i.val + 1) f
  let V := chosenMarkEvent i x univ
  have hF : Measurable F := measurable_rootMarksAndChild (k + 1) (i.val + 1) hf
  have hV : MeasurableSet V := by
    have he : V = {z | x < z i} ∩ ⋂ j, ({z | z (i.succAbove j) ≤ x} ∪
        {z | z i < z (i.succAbove j)}) := by
      ext z
      simp [V, chosenMarkEvent, allowedSiblingMarks]
    rw [he]
    exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (.iInter fun j => (measurableSet_le (measurable_pi_apply _) measurable_const).union
        (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply _)))
  have he : {z | (F z).1 ∈ V} = F ⁻¹' (V ×ˢ (univ : Set (EdgeMarkedTree unitInterval))) := by
    ext z
    simp
  change Measure.map ((Prod.map (fun z => z i) id) ∘ F)
    ((μ.prod unitIidEdgeMarkLaw.toMeasure).restrict {z | (F z).1 ∈ V}) = _
  rw [he, ← Measure.map_map ((measurable_pi_apply i).prodMap measurable_id) hF,
    ← Measure.restrict_map hF (hV.prod MeasurableSet.univ)]
  have hmap : Measure.map F (μ.prod unitIidEdgeMarkLaw.toMeasure) = R.prod P :=
    map_rootMarksAndChild _ _ μ hf
  rw [hmap]
  rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.map_prod_map _ _
    (measurable_pi_apply i) measurable_id, Measure.map_id, iid_chosenMark_map i x]

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
