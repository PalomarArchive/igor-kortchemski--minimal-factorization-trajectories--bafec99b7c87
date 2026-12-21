/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.FindPath

/-! # Recurrence for the Find endpoint under marked branching -/

@[expose] public section

open MeasureTheory Set BGW.LocallyFinite BGW.Spine
open scoped ENNReal

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

/-- Termination at depth `h`, with offspring count in `U`. -/
def endpointEvent (h : ℕ) (U : Set ℕ) : Set (unitInterval × EdgeMarkedTree unitInterval) :=
  {p | ∃ u, u.length = h ∧ findPath p.2 p.1 u ∧ p.2.1.val u ∈ U}

theorem measurableSet_endpointEvent (h : ℕ) (U : Set ℕ) : MeasurableSet (endpointEvent h U) := by
  have he : endpointEvent h U = ⋃ u : Address,
      ({p : unitInterval × EdgeMarkedTree unitInterval | u.length = h} ∩ {p | findPath p.2 p.1 u}) ∩
        {p | p.2.1.val u ∈ U} := by
    ext p
    simp [endpointEvent, and_assoc]
  rw [he]
  exact .iUnion fun u => ((MeasurableSet.const _).inter (measurableSet_findPath u)).inter
      ((continuous_offspring u).measurable.comp (measurable_fst.comp measurable_snd)
        (MeasurableSet.of_discrete))

/-- The section probability of an endpoint event as a function of its incoming mark. -/
def endpointMass (P : Measure (EdgeMarkedTree unitInterval)) (h : ℕ) (U : Set ℕ)
    (t : unitInterval) : ℝ≥0∞ :=
  P (Prod.mk t ⁻¹' endpointEvent h U)

theorem measurable_endpointMass (P : Measure (EdgeMarkedTree unitInterval)) [SFinite P]
    (h : ℕ) (U : Set ℕ) : Measurable (endpointMass P h U) :=
  measurable_measure_prodMk_left (measurableSet_endpointEvent h U)

theorem childIsChosen_iff_chosenMarkEvent {x : EdgeMarkedTree unitInterval} {k : ℕ}
    (hk : degree x.1 = k + 1) (t : unitInterval) (i : Fin (k + 1)) :
    childIsChosen x t (i.val + 1) ↔
      (fun j : Fin (k + 1) => x.2 [j.val + 1]) ∈ chosenMarkEvent i t univ := by
  constructor
  · intro hc
    exact ⟨⟨mem_univ _, hc.2.2.1⟩, fun j =>
      hc.2.2.2 _ (by omega) (by have := (i.succAbove j).isLt; omega) (by
        intro he
        exact Fin.succAbove_ne i j (Fin.ext (Nat.succ.inj he)))⟩
  · rintro ⟨⟨_, hi⟩, h⟩
    refine ⟨by omega, by omega, hi, fun j hj₁ hj₂ hji => ?_⟩
    let j' : Fin (k + 1) := ⟨j - 1, by omega⟩
    have hne : j' ≠ i := by
      intro he
      have hh := congrArg Fin.val he
      change j - 1 = i.val at hh
      omega
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
    have hh := h l
    change x.2 [(i.succAbove l).val + 1] ∈ allowedSiblingMarks t (x.2 [i.val + 1]) at hh
    have hj : j'.val + 1 = j := by change j - 1 + 1 = j; omega
    rw [hl, hj] at hh
    exact hh

theorem mem_endpointEvent_succ {x : EdgeMarkedTree unitInterval} {k h : ℕ} (U : Set ℕ)
    (hk : degree x.1 = k + 1) (t : unitInterval) :
    (t, x) ∈ endpointEvent (h + 1) U ↔
      ∃ i : Fin (k + 1), childIsChosen x t (i.val + 1) ∧
        (x.2 [i.val + 1], markedChild x (i.val + 1)) ∈ endpointEvent h U := by
  constructor
  · rintro ⟨(_ | ⟨i, u⟩), hlen, hp, hU⟩
    · simp at hlen
    · obtain ⟨hc, hp'⟩ := hp
      let i' : Fin (k + 1) := ⟨i - 1, by have hi := hc.1; have hdeg : i ≤ degree x.1 := hc.2.1; omega⟩
      have hi' : i'.val + 1 = i := by have := hc.1; change i - 1 + 1 = i; omega
      refine ⟨i', ?_⟩
      rw [hi']
      exact ⟨hc, u, by simpa using hlen, hp', hU⟩
  · rintro ⟨i, hc, u, hu, hp, hU⟩
    exact ⟨(i.val + 1) :: u, by simp [hu], ⟨hc, hp⟩, hU⟩

theorem measurableSet_chosenMarkEvent {k : ℕ} (i : Fin (k + 1)) (t : unitInterval) :
    MeasurableSet (chosenMarkEvent i t univ) := by
  have he : chosenMarkEvent i t univ = {z | t < z i} ∩
      ⋂ j, ({z | z (i.succAbove j) ≤ t} ∪ {z | z i < z (i.succAbove j)}) := by
    ext z
    simp [chosenMarkEvent, allowedSiblingMarks]
  rw [he]
  exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (.iInter fun j =>
    (measurableSet_le (measurable_pi_apply _) measurable_const).union
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply _)))

theorem measurable_arrivingDensity (k : ℕ) (t : unitInterval) :
    Measurable (arrivingDensity k t) := by
  unfold arrivingDensity
  exact ((ENNReal.measurable_ofReal.comp (measurable_const.add
    (measurable_const.sub measurable_subtype_coe))).pow_const _).indicator measurableSet_Ioi

/-- A one-step recursion under a root law supported on degree `k+1`. The arrival's
subtree law is obtained by mapping the unmarked source to the selected child. -/
theorem endpointMass_succ_of_rootDegree {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {f : X → Tree} (hf : Measurable f) {k : ℕ}
    (hk : ∀ᵐ z ∂μ, degree (f z) = k + 1)
    (h : ℕ) (U : Set ℕ) (t : unitInterval) :
    endpointMass ((μ.map f).prod unitIidEdgeMarkLaw.toMeasure) (h + 1) U t =
      ∑ i : Fin (k + 1), ∫⁻ y, arrivingDensity k t y *
        endpointMass ((μ.map (fun z => child (f z) (i.val + 1))).prod
          unitIidEdgeMarkLaw.toMeasure) h U y := by
  let M := unitIidEdgeMarkLaw.toMeasure
  let P := μ.prod M
  let F : X × EdgeMarks unitInterval → EdgeMarkedTree unitInterval := Prod.map f id
  let E := Prod.mk t ⁻¹' endpointEvent (h + 1) U
  let R (i : Fin (k + 1)) := rootMarksAndChild (k + 1) (i.val + 1)
    (fun z => child (f z) (i.val + 1))
  let C (i : Fin (k + 1)) : Set (X × EdgeMarks unitInterval) :=
    {z | (R i z).1 ∈ chosenMarkEvent i t univ}
  let G (i : Fin (k + 1)) (z : X × EdgeMarks unitInterval) := ((R i z).1 i, (R i z).2)
  let A (i : Fin (k + 1)) := {z | childIsChosen (F z) t (i.val + 1)} ∩
    G i ⁻¹' endpointEvent h U
  have hmE : MeasurableSet E := measurable_prodMk_left (measurableSet_endpointEvent _ _)
  have hmG (i) : Measurable (G i) := ((measurable_pi_apply i).comp
    ((measurable_rootMarksAndChild _ _ ((continuous_child (i.val + 1)).measurable.comp hf)).fst)).prodMk
      (measurable_rootMarksAndChild _ _ ((continuous_child (i.val + 1)).measurable.comp hf)).snd
  have hmA (i) : MeasurableSet (A i) :=
    ((measurableSet_childIsChosen _).preimage (measurable_const.prodMk
      (hf.prodMap measurable_id))).inter ((measurableSet_endpointEvent _ _).preimage (hmG i))
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    exact hij (Fin.ext (Nat.succ.inj (childIsChosen_unique hi.1 hj.1)))
  have hae : ∀ᵐ z ∂P, degree (f z.1) = k + 1 := by
    exact ae_of_ae_map (μ := P) measurable_fst.aemeasurable (by
      rwa [Measure.map_fst_prod, measure_univ, one_smul])
  have he : F ⁻¹' E =ᵐ[P] ⋃ i, A i := by
    filter_upwards [hae] with z hz
    change ((t, F z) ∈ endpointEvent (h + 1) U) = (z ∈ ⋃ i, A i)
    apply propext
    rw [mem_endpointEvent_succ U hz, mem_iUnion]
    rfl
  change ((μ.map f).prod M) E = _
  have hmap : (μ.map f).prod M = Measure.map F P := by
    have hh := Measure.map_prod_map μ M hf measurable_id
    rwa [Measure.map_id] at hh
  rw [hmap]
  rw [Measure.map_apply (hf.prodMap measurable_id) hmE, measure_congr he, measure_iUnion hd hmA,
    tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hei : A i =ᵐ[P] G i ⁻¹' endpointEvent h U ∩ C i := by
    filter_upwards [hae] with z hz
    apply propext
    exact (and_congr (childIsChosen_iff_chosenMarkEvent (x := F z) hz t i) Iff.rfl).trans
      and_comm
  rw [measure_congr hei, ← Measure.restrict_apply ((hmG i) (measurableSet_endpointEvent h U)),
    ← Measure.map_apply (hmG i) (measurableSet_endpointEvent h U)]
  change (Measure.map (G i) (P.restrict (C i))) (endpointEvent h U) = _
  have hstep : Measure.map (G i) (P.restrict (C i)) =
      ((volume : Measure unitInterval).withDensity (arrivingDensity k t)).prod
        ((μ.map (fun z => child (f z) (i.val + 1))).prod M) :=
    map_markedChosenChild μ
      (f := fun z => child (f z) (i.val + 1))
      ((continuous_child (i.val + 1)).measurable.comp hf) i t
  rw [hstep, Measure.prod_apply (measurableSet_endpointEvent h U)]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_arrivingDensity _ _)
    (measurable_endpointMass ((μ.map (fun z => child (f z) (i.val + 1))).prod M) h U)

/-- Decorating the tree with independent unit marks, also for laws of mass less than one. -/
def decorate (μ : Measure Tree) : Measure (EdgeMarkedTree unitInterval) :=
  μ.prod unitIidEdgeMarkLaw.toMeasure

instance corollary12DecorateSFinite (μ : Measure Tree) [SFinite μ] :
    SFinite (decorate μ) := inferInstanceAs (SFinite (μ.prod unitIidEdgeMarkLaw.toMeasure))

instance corollary12DecorateIsProbabilityMeasure (μ : Measure Tree) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (decorate μ) :=
  inferInstanceAs (IsProbabilityMeasure (μ.prod unitIidEdgeMarkLaw.toMeasure))

theorem endpointMass_smul (c : ℝ≥0∞) (μ : Measure (EdgeMarkedTree unitInterval))
    (h : ℕ) (U : Set ℕ) (t : unitInterval) :
    endpointMass (c • μ) h U t = c * endpointMass μ h U t := rfl

theorem decorate_sum {ι : Type*} (μ : ι → Measure Tree) :
    decorate (Measure.sum μ) = Measure.sum (fun i => decorate (μ i)) :=
  Measure.prod_sum_left μ _

theorem decorate_smul (c : ℝ≥0∞) (μ : Measure Tree) :
    decorate (c • μ) = c • decorate μ := Measure.prod_smul_left c

theorem endpointMass_sum {ι : Type*} (μ : ι → Measure (EdgeMarkedTree unitInterval))
    (h : ℕ) (U : Set ℕ) (t : unitInterval) :
    endpointMass (Measure.sum μ) h U t = ∑' i, endpointMass (μ i) h U t :=
  Measure.sum_apply _ (measurable_prodMk_left (measurableSet_endpointEvent h U))

open scoped Classical in
theorem endpointMass_zero_of_degree (μ : Measure Tree) [SFinite μ] {k : ℕ}
    (hk : ∀ᵐ x ∂μ, degree x = k) (U : Set ℕ) (t : unitInterval) :
    endpointMass (decorate μ) 0 U t =
      if k ∈ U then μ univ * (ENNReal.ofReal (t : ℝ)) ^ k else 0 := by
  classical
  let M := unitIidEdgeMarkLaw.toMeasure
  let a : Fin k → Address := fun i => [i.val + 1]
  have ha : Function.Injective a := fun i j h => Fin.ext (by simpa [a] using h)
  let A : Set (Fin k → unitInterval) := {z | ∀ i, z i ≤ t}
  have hmA : MeasurableSet A := by
    have he : A = ⋂ i, (fun z => z i) ⁻¹' Iic t := by ext z; simp [A]
    rw [he]
    exact .iInter fun i => (measurable_pi_apply i) measurableSet_Iic
  have hmap : M.map (fun ℓ i => ℓ (a i)) = (unitIidUnitMarginalLaw k).toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (iidEdgeMarkVectorLaw_eq ha)
  have he (x : Tree) (hx : degree x = k) :
      Prod.mk x ⁻¹' (Prod.mk t ⁻¹' endpointEvent 0 U) =
        if k ∈ U then (fun ℓ i => ℓ (a i)) ⁻¹' A else ∅ := by
    ext z
    have h₀ : (t, x, z) ∈ endpointEvent 0 U ↔
        (∀ j, 1 ≤ j → j ≤ k → z [j] ≤ t) ∧ k ∈ U := by
      simp only [endpointEvent, mem_ofPred_eq, List.length_eq_zero_iff, exists_eq_left, findPath]
      rw [← degree, hx]
    change (t, x, z) ∈ endpointEvent 0 U ↔ _
    rw [h₀]
    by_cases h : k ∈ U
    · simp only [h, and_true, ite_true]
      constructor
      · intro hh i
        exact hh _ (by omega) i.isLt
      · intro hh j hj₁ hj₂
        have hle : j - 1 < k := by omega
        have hh' := hh ⟨j - 1, hle⟩
        change z [j - 1 + 1] ≤ t at hh'
        rwa [Nat.sub_add_cancel hj₁] at hh'
    · simp [h]
  unfold endpointMass decorate
  rw [Measure.prod_apply (measurable_prodMk_left (measurableSet_endpointEvent _ _))]
  calc
    _ = ∫⁻ _ : Tree, (if k ∈ U then (ENNReal.ofReal (t : ℝ)) ^ k else 0) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hk] with x hx
      rw [he x hx]
      by_cases h : k ∈ U
      · simp only [h, ite_true]
        have hm : Measurable (fun ℓ : EdgeMarks unitInterval => fun i => ℓ (a i)) :=
          measurable_pi_iff.mpr fun _ => measurable_pi_apply _
        rw [← Measure.map_apply hm hmA, hmap]
        exact iid_stopMarkEvent k t
      · simp [h]
    _ = _ := by by_cases h : k ∈ U <;> simp [h, mul_comm]

/-- At a zero-degree root the first Find step is impossible. -/
theorem endpointMass_succ_of_degree_zero (μ : Measure Tree) [SFinite μ]
    (hk : ∀ᵐ x ∂μ, degree x = 0) (h : ℕ) (U : Set ℕ) (t : unitInterval) :
    endpointMass (decorate μ) (h + 1) U t = 0 := by
  unfold endpointMass decorate
  rw [Measure.prod_apply (measurable_prodMk_left (measurableSet_endpointEvent _ _))]
  have he : ∀ᵐ x ∂μ, Prod.mk x ⁻¹' (Prod.mk t ⁻¹' endpointEvent (h + 1) U) = ∅ := by
    filter_upwards [hk] with x hx
    apply eq_empty_iff_forall_notMem.mpr
    intro ℓ hℓ
    change (t, x, ℓ) ∈ endpointEvent (h + 1) U at hℓ
    obtain ⟨(_ | ⟨i, u⟩), hlen, hp, _⟩ := hℓ
    · simp at hlen
    · have h₁ := hp.1.1
      have h₂ : i ≤ degree x := hp.1.2.1
      omega
  rw [lintegral_congr_ae (he.mono fun x hx => by rw [hx, measure_empty]), lintegral_zero]

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
