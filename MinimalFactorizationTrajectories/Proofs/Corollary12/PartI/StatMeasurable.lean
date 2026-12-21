/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.LimitSupport

/-!
# Measurability of the searched local statistics

Although the radius-selected degree and distance functions are only continuous at good points,
their level sets are countable Boolean combinations of the continuous finite-ball functions, hence
Borel measurable.
-/

@[expose] public section

open MeasureTheory
open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

lemma degreeOfLabel_eq_iff (q : PointedEVTree) (i : ℤ) (v : ℕ) :
    degreeOfLabel q i = v ↔
      (v = 0 ∧ ¬ ∃ R, GoodDeg R q i) ∨
        ∃ R, GoodDeg R q i ∧ (∀ R' < R, ¬ GoodDeg R' q i) ∧ ballDegree R q i = v := by
  classical
  by_cases h : ∃ R, GoodDeg R q i
  · unfold degreeOfLabel
    rw [dite_eq_left h]
    constructor
    · intro hv
      right
      refine ⟨Nat.find h, Nat.find_spec h, ?_, hv⟩
      intro R' hR' hgood'
      exact Nat.find_min h hR' hgood'
    · rintro (⟨_, hno⟩ | ⟨R, hR, hmin, hball⟩)
      · exact (hno h).elim
      · have hfind : Nat.find h = R := by
          apply (Nat.find_eq_iff h).mpr
          exact ⟨hR, hmin⟩
        rw [hfind]
        exact hball
  · unfold degreeOfLabel
    rw [dite_eq_right h]
    constructor
    · intro hv
      left
      exact ⟨hv.symm, h⟩
    · rintro (⟨hv, _⟩ | ⟨R, hR, _, _⟩)
      · exact hv.symm
      · exact (h ⟨R, hR⟩).elim

lemma distOfLabels_eq_iff (q : PointedEVTree) (i : ℤ) (v : ℕ) :
    distOfLabels q i = v ↔
      (v = 0 ∧ ¬ ∃ R, GoodDist R q i) ∨
        ∃ R, GoodDist R q i ∧ (∀ R' < R, ¬ GoodDist R' q i) ∧ ballDist R q i = v := by
  classical
  by_cases h : ∃ R, GoodDist R q i
  · unfold distOfLabels
    rw [dite_eq_left h]
    constructor
    · intro hv
      right
      refine ⟨Nat.find h, Nat.find_spec h, ?_, hv⟩
      intro R' hR' hgood'
      exact Nat.find_min h hR' hgood'
    · rintro (⟨_, hno⟩ | ⟨R, hR, hmin, hball⟩)
      · exact (hno h).elim
      · have hfind : Nat.find h = R := by
          apply (Nat.find_eq_iff h).mpr
          exact ⟨hR, hmin⟩
        rw [hfind]
        exact hball
  · unfold distOfLabels
    rw [dite_eq_right h]
    constructor
    · intro hv
      left
      exact ⟨hv.symm, h⟩
    · rintro (⟨hv, _⟩ | ⟨R, hR, _, _⟩)
      · exact hv.symm
      · exact (h ⟨R, hR⟩).elim

lemma measurableSet_goodDeg (R : ℕ) (i : ℤ) :
    MeasurableSet {q : PointedEVTree | GoodDeg R q i} := by
  have hset : {q : PointedEVTree | GoodDeg R q i} =
      (fun q : PointedEVTree => GoodDegBool R q i) ⁻¹' {true} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact goodDeg_iff_bool R q i
  rw [hset]
  exact (continuous_goodDegBool R i).measurable (measurableSet_singleton true)

lemma measurableSet_goodDist (R : ℕ) (i : ℤ) :
    MeasurableSet {q : PointedEVTree | GoodDist R q i} := by
  have hset : {q : PointedEVTree | GoodDist R q i} =
      (fun q : PointedEVTree => GoodDistBool R q i) ⁻¹' {true} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact goodDist_iff_bool R q i
  rw [hset]
  exact (continuous_goodDistBool R i).measurable (measurableSet_singleton true)

lemma measurable_degreeOfLabel (i : ℤ) :
    Measurable (fun q : PointedEVTree => degreeOfLabel q i) := by
  classical
  apply measurable_to_countable'
  intro v
  change MeasurableSet {q : PointedEVTree | degreeOfLabel q i = v}
  have hset : {q : PointedEVTree | degreeOfLabel q i = v} =
      ({q : PointedEVTree | ¬ ∃ R, GoodDeg R q i} ∩
          (if v = 0 then Set.univ else ∅)) ∪
        ⋃ R : ℕ, ({q : PointedEVTree | GoodDeg R q i} ∩
          ({q : PointedEVTree | ∀ R' ∈ Finset.range R, ¬ GoodDeg R' q i} ∩
            {q : PointedEVTree | ballDegree R q i = v})) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
    rw [degreeOfLabel_eq_iff]
    by_cases hv : v = 0 <;> simp [hv, Finset.mem_range]
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.inter ?_ (by measurability)
    have heq : {q : PointedEVTree | ¬ ∃ R, GoodDeg R q i} =
        (⋃ R, {q : PointedEVTree | GoodDeg R q i})ᶜ := by
      ext q; simp
    rw [heq]
    exact (MeasurableSet.iUnion fun R => (measurableSet_goodDeg R i)).compl
  · refine MeasurableSet.iUnion fun R => ?_
    refine MeasurableSet.inter (measurableSet_goodDeg R i) ?_
    refine MeasurableSet.inter ?_ ?_
    · have heq : {q : PointedEVTree | ∀ R' ∈ Finset.range R, ¬ GoodDeg R' q i} =
          ⋂ R' ∈ Finset.range R, {q : PointedEVTree | ¬ GoodDeg R' q i} := by
        ext q; simp
      rw [heq]
      exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range R)) (fun R' _ => (measurableSet_goodDeg R' i).compl)
    · exact (continuous_ballDegree R i).measurable (measurableSet_singleton v)

lemma measurable_distOfLabels (i : ℤ) :
    Measurable (fun q : PointedEVTree => distOfLabels q i) := by
  classical
  apply measurable_to_countable'
  intro v
  change MeasurableSet {q : PointedEVTree | distOfLabels q i = v}
  have hset : {q : PointedEVTree | distOfLabels q i = v} =
      ({q : PointedEVTree | ¬ ∃ R, GoodDist R q i} ∩
          (if v = 0 then Set.univ else ∅)) ∪
        ⋃ R : ℕ, ({q : PointedEVTree | GoodDist R q i} ∩
          ({q : PointedEVTree | ∀ R' ∈ Finset.range R, ¬ GoodDist R' q i} ∩
            {q : PointedEVTree | ballDist R q i = v})) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
    rw [distOfLabels_eq_iff]
    by_cases hv : v = 0 <;> simp [hv, Finset.mem_range]
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.inter ?_ (by measurability)
    have heq : {q : PointedEVTree | ¬ ∃ R, GoodDist R q i} =
        (⋃ R, {q : PointedEVTree | GoodDist R q i})ᶜ := by
      ext q; simp
    rw [heq]
    exact (MeasurableSet.iUnion fun R => (measurableSet_goodDist R i)).compl
  · refine MeasurableSet.iUnion fun R => ?_
    refine MeasurableSet.inter (measurableSet_goodDist R i) ?_
    refine MeasurableSet.inter ?_ ?_
    · have heq : {q : PointedEVTree | ∀ R' ∈ Finset.range R, ¬ GoodDist R' q i} =
          ⋂ R' ∈ Finset.range R, {q : PointedEVTree | ¬ GoodDist R' q i} := by
        ext q; simp
      rw [heq]
      exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range R)) (fun R' _ => (measurableSet_goodDist R' i).compl)
    · exact (continuous_ballDist R i).measurable (measurableSet_singleton v)

lemma measurable_statAt (i : ℤ) :
    Measurable (fun q : PointedEVTree => (degreeOfLabel q i, distOfLabels q i)) :=
  (measurable_degreeOfLabel i).prodMk (measurable_distOfLabels i)

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

