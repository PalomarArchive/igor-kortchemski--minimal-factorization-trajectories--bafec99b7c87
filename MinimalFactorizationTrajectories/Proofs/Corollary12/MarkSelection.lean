/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.EdgeMarks

/-! # One-step selection of independent uniform edge marks -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set BGW.LocallyFinite BGW.Spine
open scoped ENNReal

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

/-- Sibling marks allowing a selected mark `y` to be the first reachable mark above `x`. -/
def allowedSiblingMarks (x y : unitInterval) : Set unitInterval := Iic x ∪ Ioi y

theorem volume_allowedSiblingMarks {x y : unitInterval} (h : x < y) :
    volume (allowedSiblingMarks x y) = ENNReal.ofReal ((x : ℝ) + (1 - (y : ℝ))) := by
  unfold allowedSiblingMarks
  have hd : Disjoint (Iic x) (Ioi y) := Set.disjoint_left.mpr fun _ hu hv =>
    (hv.trans (hu.trans_lt h)).false
  rw [measure_union hd measurableSet_Ioi, unitInterval.volume_Iic, unitInterval.volume_Ioi,
    ENNReal.ofReal_add x.2.1 (sub_nonneg.mpr y.2.2)]

/-- A specified child is chosen when its mark lies above the threshold and all competing
marks are either at most the threshold or strictly above the chosen mark. -/
def chosenMarkEvent {k : ℕ} (i : Fin (k + 1)) (x : unitInterval) (S : Set unitInterval) :
    Set (Fin (k + 1) → unitInterval) :=
  {z | z i ∈ S ∩ Ioi x ∧ ∀ j : Fin k, z (i.succAbove j) ∈ allowedSiblingMarks x (z i)}

/-- With `k` competitors, the probability of selecting a specified child and observing its
mark in `S` is the integral of the one-step selection density. -/
theorem iid_chosenMarkEvent {k : ℕ} (i : Fin (k + 1))
    (x : unitInterval) {S : Set unitInterval} (hS : MeasurableSet S) :
    (unitIidUnitMarginalLaw (k + 1)).toMeasure (chosenMarkEvent i x S) =
      ∫⁻ y in S ∩ Ioi x, (ENNReal.ofReal ((x : ℝ) + (1 - (y : ℝ)))) ^ k := by
  let A : Set (unitInterval × (Fin k → unitInterval)) :=
    {p | p.1 ∈ S ∩ Ioi x ∧ ∀ j, p.2 j ∈ allowedSiblingMarks x p.1}
  have hA : MeasurableSet A := by
    refine (hS.inter measurableSet_Ioi).preimage measurable_fst |>.inter ?_
    have he : {p : unitInterval × (Fin k → unitInterval) |
        ∀ j, p.2 j ∈ allowedSiblingMarks x p.1} =
        ⋂ j, {p | p.2 j ≤ x} ∪ {p | p.1 < p.2 j} := by
      ext p
      simp [allowedSiblingMarks]
    change MeasurableSet {p : unitInterval × (Fin k → unitInterval) |
      ∀ j, p.2 j ∈ allowedSiblingMarks x p.1}
    rw [he]
    exact .iInter fun j =>
      (measurableSet_le ((measurable_pi_apply j).comp measurable_snd) measurable_const).union
        (measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd))
  let μ : Measure (Fin k → unitInterval) := Measure.pi fun _ => volume
  have hprod := (measurePreserving_piFinSuccAbove
    (α := fun _ => unitInterval) (fun _ => volume) i).measure_preimage hA.nullMeasurableSet
  change (unitIidUnitMarginalLaw (k + 1)).toMeasure (chosenMarkEvent i x S) =
    ((volume : Measure unitInterval).prod μ) A at hprod
  rw [hprod, Measure.prod_apply hA, ← lintegral_indicator (hS.inter measurableSet_Ioi)]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ S ∩ Ioi x
  · rw [indicator_of_mem hy]
    have hsec : Prod.mk y ⁻¹' A = Set.pi univ (fun _ => allowedSiblingMarks x y) := by
      ext z
      change (y ∈ S ∩ Ioi x ∧ ∀ j, z j ∈ allowedSiblingMarks x y) ↔ _
      exact ⟨fun h => fun j _ => h.2 j, fun h => ⟨hy, fun j => h j (mem_univ _)⟩⟩
    rw [hsec]
    change (Measure.pi (fun _ : Fin k => (volume : Measure unitInterval)))
      (Set.pi univ fun _ => allowedSiblingMarks x y) = _
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      volume_allowedSiblingMarks hy.2]
  · rw [indicator_of_notMem hy]
    have hsec : Prod.mk y ⁻¹' A = ∅ := by
      ext z
      change (y ∈ S ∩ Ioi x ∧ ∀ j, z j ∈ allowedSiblingMarks x y) ↔ False
      exact ⟨fun h => hy h.1, False.elim⟩
    rw [hsec, measure_empty]

/-- When all child marks lie at or below the incoming mark, Find stops at the vertex. -/
theorem iid_stopMarkEvent (k : ℕ) (x : unitInterval) :
    (unitIidUnitMarginalLaw k).toMeasure {z | ∀ i, z i ≤ x} =
      (ENNReal.ofReal (x : ℝ)) ^ k := by
  have hset : {z : Fin k → unitInterval | ∀ i, z i ≤ x} =
      Set.pi univ (fun _ => Iic x) := by
    ext z
    exact ⟨fun h => fun i _ => h i, fun h i => h i (mem_univ _)⟩
  rw [hset]
  change Measure.pi (fun _ : Fin k => (volume : Measure unitInterval))
    (Set.pi univ (fun _ => Iic x)) = _
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, unitInterval.volume_Iic]

/-- Reindex the child's edge marks. The unused root mark is read at the absent address
`[0]`, so it is independent of every root-to-child edge. -/
def childMarkAddress (i : ℕ) (u : Address) : Address :=
  match u with
  | [] => [0]
  | _ :: _ => i :: u

theorem childMarkAddress_injective (i : ℕ) : Function.Injective (childMarkAddress i) := by
  intro u v hv
  cases u <;> cases v <;> simp_all [childMarkAddress]

/-- The selected child's full mark field is independent of the root-edge mark vector. -/
theorem iid_rootMarks_childMarks (k i : ℕ) :
    Measure.map (fun ℓ : EdgeMarks unitInterval =>
      ((fun j : Fin k => ℓ [j.1 + 1]), fun u => ℓ (childMarkAddress i u)))
      unitIidEdgeMarkLaw.toMeasure =
      (unitIidUnitMarginalLaw k).toMeasure.prod unitIidEdgeMarkLaw.toMeasure := by
  let a : Fin k → Address := fun j => [j.1 + 1]
  let b := childMarkAddress i
  have ha : Function.Injective a := by
    intro j l h
    apply Fin.ext
    simpa [a] using h
  have hd : Disjoint (range a) (range b) := Set.disjoint_left.mpr fun _ h h' => by
    obtain ⟨j, rfl⟩ := h
    obtain ⟨u, hu⟩ := h'
    cases u <;> simp [a, b, childMarkAddress] at hu
  let M := unitIidEdgeMarkLaw.toMeasure
  have hin : iIndepFun (fun (u : Address) (ℓ : EdgeMarks unitInterval) => ℓ u) M :=
    iIndepFun_infinitePi (X := fun _ z => z) fun _ => measurable_id
  have h := hin.indepFun_set (range a) (range b) hd (fun u => measurable_pi_apply u)
  let f : (range a → unitInterval) → Fin k → unitInterval :=
    fun m j => m ⟨a j, mem_range_self j⟩
  let g : (range b → unitInterval) → EdgeMarks unitInterval :=
    fun m u => m ⟨b u, mem_range_self u⟩
  have hf : Measurable f := measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hg : Measurable g := measurable_pi_iff.mpr fun u => measurable_pi_apply _
  have h' := h.comp hf hg
  have haMeas : Measurable (fun ℓ : EdgeMarks unitInterval => fun j => ℓ (a j)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hbMeas : Measurable (fun ℓ : EdgeMarks unitInterval => fun u => ℓ (b u)) :=
    measurable_pi_iff.mpr fun u => measurable_pi_apply _
  have hmap := h'.map_prod_eq_prod_map_map haMeas.aemeasurable hbMeas.aemeasurable
  change Measure.map (fun ℓ : EdgeMarks unitInterval =>
    ((fun j : Fin k => ℓ (a j)), fun u => ℓ (b u))) M =
    (unitIidUnitMarginalLaw k).toMeasure.prod M
  rw [hmap]
  have hma : Measure.map (fun ℓ : EdgeMarks unitInterval => fun j => ℓ (a j)) M =
      (unitIidUnitMarginalLaw k).toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (iidEdgeMarkVectorLaw_eq ha)
  have hmb : Measure.map (fun ℓ : EdgeMarks unitInterval => fun u => ℓ (b u)) M = M :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => volume) (childMarkAddress_injective i)
  rw [hma, hmb]

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
