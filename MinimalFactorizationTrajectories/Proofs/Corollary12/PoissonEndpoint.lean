/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.EndpointLaw

/-! # Poisson and size-biased Poisson offspring in the Find recurrence -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set BGW.LocallyFinite BGW.Spine
open scoped ENNReal

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

/-- Root offspring event used to split a branching law. -/
def rootDegreeEvent (k : ℕ) : Set Tree := {x | degree x = k}

theorem measurableSet_rootDegreeEvent (k : ℕ) : MeasurableSet (rootDegreeEvent k) :=
  continuous_degree.measurable (measurableSet_singleton k)

/-- Split a tree measure according to its root offspring. -/
theorem sum_restrict_rootDegree (μ : Measure Tree) :
    (Measure.sum fun k => μ.restrict (rootDegreeEvent k)) = μ := by
  have he : (⋃ k, rootDegreeEvent k) = univ := by
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨degree x, rfl⟩⟩
  have hd : Pairwise (fun i j => Disjoint (rootDegreeEvent i) (rootDegreeEvent j)) := by
    intro i j hij
    exact disjoint_left.mpr fun x (hi : degree x = i) (hj : degree x = j) => hij (hi.symm.trans hj)
  rw [← Measure.restrict_iUnion hd measurableSet_rootDegreeEvent, he, Measure.restrict_univ]

/-- Root degree and location of the distinguished child in the joint Kesten tree. -/
def rootSpineEvent {k : ℕ} (j : Fin k) : Set (Tree × (ℕ → ℕ)) :=
  {z | degree z.1 = k ∧ z.2 0 = j.val + 1}

theorem measurableSet_rootSpineEvent {k : ℕ} (j : Fin k) :
    MeasurableSet (rootSpineEvent j) :=
  ((continuous_degree.measurable.comp measurable_fst) (measurableSet_singleton k)).inter
    (show MeasurableSet ((fun z : Tree × (ℕ → ℕ) => z.2 0) ⁻¹' {j.val + 1}) from
      (((measurable_pi_apply 0).comp measurable_snd) (measurableSet_singleton (j.val + 1))))

/-- Split the Kesten law at prescribed root degree over the possible distinguished children. -/
theorem treeLaw_restrict_rootDegree (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (k : ℕ) :
    (treeLaw μ hm0 hmfin).restrict (rootDegreeEvent k) =
      Measure.sum fun j : Fin k =>
        ((jointLaw μ hm0 hmfin).restrict (rootSpineEvent j)).map Prod.fst := by
  have he : Prod.fst ⁻¹' rootDegreeEvent k =ᵐ[jointLaw μ hm0 hmfin]
      ⋃ j : Fin k, rootSpineEvent j := by
    filter_upwards [ae_isInfiniteRay_jointLaw μ hm0 hmfin] with z hz
    apply propext
    constructor
    · intro hd
      change degree z.1 = k at hd
      have hp : Present z.1 [z.2 0] := hz 1
      obtain ⟨h₁, h₂, _⟩ := hp
      let j : Fin k := ⟨z.2 0 - 1, by omega⟩
      exact mem_iUnion.mpr ⟨j, hd, by change z.2 0 = z.2 0 - 1 + 1; omega⟩
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact hj.1
  have hd : Pairwise (fun i j : Fin k => Disjoint (rootSpineEvent i) (rootSpineEvent j)) := by
    intro i j hij
    refine disjoint_left.mpr fun z hi hj => hij (Fin.ext ?_)
    exact Nat.succ.inj (hi.2.symm.trans hj.2)
  rw [treeLaw, Measure.restrict_map measurable_fst (measurableSet_rootDegreeEvent k),
    Measure.restrict_congr_set he, Measure.restrict_iUnion hd measurableSet_rootSpineEvent,
    Measure.map_sum measurable_fst.aemeasurable]

/-- Child selection at an ordinary root given the degree. -/
theorem endpointMass_bienayme_root_succ (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k h : ℕ) (U : Set ℕ) (t : unitInterval) :
    endpointMass (decorate ((bienaymeLaw μ).restrict (rootDegreeEvent (k + 1)))) (h + 1) U t =
      (k + 1 : ℝ≥0∞) * μ {k + 1} *
        ∫⁻ y, arrivingDensity k t y * endpointMass (decorate (bienaymeLaw μ)) h U y := by
  let P := (bienaymeLaw μ).restrict (rootDegreeEvent (k + 1))
  have hk : ∀ᵐ z ∂P, degree (id z) = k + 1 :=
    ae_restrict_mem (measurableSet_rootDegreeEvent _)
  have he := endpointMass_succ_of_rootDegree (μ := P) measurable_id hk h U t
  rw [Measure.map_id] at he
  change endpointMass (decorate P) (h + 1) U t =
    ∑ i : Fin (k + 1), ∫⁻ y, arrivingDensity k t y * endpointMass
      (decorate (P.map (fun z => child z (i.val + 1)))) h U y at he
  change endpointMass (decorate P) (h + 1) U t = _
  rw [he]
  have hi (i : Fin (k + 1)) :
      (∫⁻ y, arrivingDensity k t y * endpointMass
        (decorate (P.map (fun z => child z (i.val + 1)))) h U y) =
      μ {k + 1} * ∫⁻ y, arrivingDensity k t y * endpointMass (decorate (bienaymeLaw μ)) h U y := by
    change (∫⁻ y, arrivingDensity k t y * endpointMass
      (decorate (((bienaymeLaw μ).restrict (rootDegreeEvent (k + 1))).map
        (fun z => child z (i.val + 1)))) h U y) = _
    have hm : Measure.map (fun z => child z (i.val + 1))
        ((bienaymeLaw μ).restrict (rootDegreeEvent (k + 1))) = μ {k + 1} • bienaymeLaw μ :=
      bienayme_child_restrict_map μ i
    rw [hm, decorate_smul]
    simp_rw [endpointMass_smul, mul_left_comm _ (μ {k + 1})]
    exact lintegral_const_mul _ ((measurable_arrivingDensity k t).mul
      (measurable_endpointMass (decorate (bienaymeLaw μ)) h U))
  simp_rw [hi]
  simp [nsmul_eq_mul, mul_assoc]

/-- Child selection at a Kesten root given the degree and distinguished child. -/
theorem endpointMass_kesten_spine_succ (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (k h : ℕ) (U : Set ℕ) (t : unitInterval) (j : Fin (k + 1)) :
    endpointMass (decorate (((jointLaw μ hm0 hmfin).restrict (rootSpineEvent j)).map Prod.fst))
        (h + 1) U t =
      (μ {k + 1} / offspringMean μ) *
        (∫⁻ y, arrivingDensity k t y * endpointMass (decorate (treeLaw μ hm0 hmfin)) h U y) +
      (k : ℝ≥0∞) * (μ {k + 1} / offspringMean μ) *
        (∫⁻ y, arrivingDensity k t y * endpointMass (decorate (bienaymeLaw μ)) h U y) := by
  classical
  let P := (jointLaw μ hm0 hmfin).restrict (rootSpineEvent j)
  have hk : ∀ᵐ z ∂P, degree z.1 = k + 1 :=
    (ae_restrict_mem (measurableSet_rootSpineEvent j)).mono fun _ hz => hz.1
  let c := μ {k + 1} / offspringMean μ
  let A (P' : Measure Tree) :=
    ∫⁻ y, arrivingDensity k t y * endpointMass (decorate P') h U y
  have he := endpointMass_succ_of_rootDegree (μ := P) measurable_fst hk h U t
  change endpointMass (decorate (P.map Prod.fst)) (h + 1) U t =
    ∑ i : Fin (k + 1), ∫⁻ y, arrivingDensity k t y * endpointMass
      (decorate (P.map (fun z => child z.1 (i.val + 1)))) h U y at he
  change endpointMass (decorate (P.map Prod.fst)) (h + 1) U t = _
  rw [he]
  have hi (i : Fin (k + 1)) :
      (∫⁻ y, arrivingDensity k t y * endpointMass
        (decorate (P.map (fun z => child z.1 (i.val + 1)))) h U y) =
      if i = j then c * A (treeLaw μ hm0 hmfin) else c * A (bienaymeLaw μ) := by
    change (∫⁻ y, arrivingDensity k t y * endpointMass
      (decorate (((jointLaw μ hm0 hmfin).restrict (rootSpineEvent j)).map
        (fun z => child z.1 (i.val + 1)))) h U y) = _
    have hm : Measure.map (fun z : Tree × (ℕ → ℕ) => child z.1 (i.val + 1))
        ((jointLaw μ hm0 hmfin).restrict (rootSpineEvent j)) =
        c • (if i = j then treeLaw μ hm0 hmfin else bienaymeLaw μ) :=
      kesten_child_restrict_map μ hm0 hmfin i j
    rw [hm, decorate_smul]
    have hc (Q : Measure Tree) [SFinite Q] :
        (∫⁻ y, arrivingDensity k t y * endpointMass (c • decorate Q) h U y) = c * A Q := by
      simp only [endpointMass, Measure.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm _ c]
      exact lintegral_const_mul c
        ((measurable_arrivingDensity k t).mul (measurable_endpointMass (decorate Q) h U))
    by_cases h : i = j
    · simp [h, hc]
    · simp [h, hc]
  simp_rw [hi]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hh : ∑ i ∈ Finset.univ.erase j,
      (if i = j then c * A (treeLaw μ hm0 hmfin) else c * A (bienaymeLaw μ)) =
      (k : ℝ≥0∞) * (c * A (bienaymeLaw μ)) := by
    rw [Finset.sum_congr rfl (g := fun _ => c * A (bienaymeLaw μ))
      (fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j), nsmul_eq_mul]
  rw [hh]
  simp [c, A, mul_assoc]

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
