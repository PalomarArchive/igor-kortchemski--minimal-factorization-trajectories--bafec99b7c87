/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.Construction

/-! # One-child marginals of the branching laws -/

@[expose] public section

open MeasureTheory Set BGW.LocallyFinite BGW.Spine
open scoped ENNReal

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

/-- On prescribed root offspring, a specified child has the ordinary BGW law. -/
theorem bienayme_child_event (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {k : ℕ} (i : Fin k) {E : Set Tree} (hE : MeasurableSet E) :
    bienaymeLaw μ {T | degree T = k ∧ child T (i.val + 1) ∈ E} =
      μ {k} * bienaymeLaw μ E := by
  classical
  let A : Fin k → Set Tree := fun j => if j = i then E else univ
  have hm (j : Fin k) : MeasurableSet (A j) := by
    by_cases h : j = i <;> simp [A, h, hE]
  have he : childrenEvent k A = {T | degree T = k ∧ child T (i.val + 1) ∈ E} := by
    ext T
    change (degree T = k ∧ ∀ j, child T (j.val + 1) ∈ A j) ↔ _
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right' ⟨fun h => by simpa [A] using h i, fun h j => ?_⟩
    by_cases hj : j = i
    · simpa [A, hj]
    · simp [A, hj]
  rw [← he, bienaymeLaw_childrenEvent μ k A hm]
  congr 1
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by simp [A, hj])]
  simp [A]

/-- On prescribed root offspring and distinguished child, the selected subtree has the
Kesten law if it is distinguished, and the ordinary BGW law otherwise. -/
theorem kesten_child_event (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    {k : ℕ} (i j : Fin k) {E : Set Tree} (hE : MeasurableSet E) :
    jointLaw μ hm0 hmfin
      {z | degree z.1 = k ∧ z.2 0 = j.val + 1 ∧ child z.1 (i.val + 1) ∈ E} =
      (μ {k} / offspringMean μ) *
        (if i = j then treeLaw μ hm0 hmfin E else bienaymeLaw μ E) := by
  classical
  let A : Fin k → Set Tree := fun l => if l = i then E else univ
  have hm (l : Fin k) : MeasurableSet (A l) := by
    by_cases h : l = i <;> simp [A, h, hE]
  have he : {z : Tree × (ℕ → ℕ) | degree z.1 = k ∧ z.2 0 = j.val + 1 ∧
        (∀ l, child z.1 (l.val + 1) ∈ A l) ∧ (fun n => z.2 (n + 1)) ∈ univ} =
      {z | degree z.1 = k ∧ z.2 0 = j.val + 1 ∧ child z.1 (i.val + 1) ∈ E} := by
    ext z
    simp only [mem_ofPred_eq, mem_univ, and_true]
    refine and_congr_right' (and_congr_right' ⟨fun h => by simpa [A] using h i,
      fun h l => ?_⟩)
    by_cases hl : l = i
    · simpa [A, hl]
    · simp [A, hl]
  rw [← he, jointLaw_root μ hm0 hmfin j A hm univ MeasurableSet.univ]
  by_cases hij : i = j
  · subst j
    have hprod : ∏ l ∈ Finset.univ.erase i, bienaymeLaw μ (A l) = 1 :=
      Finset.prod_eq_one fun l hl => by simp [A, (Finset.mem_erase.mp hl).1]
    simp only [A, ite_true, hprod, mul_one]
    rw [treeLaw, Measure.map_apply measurable_fst hE]
    rw [Set.prod_univ]
  · have hprod : ∏ l ∈ Finset.univ.erase j, bienaymeLaw μ (A l) = bienaymeLaw μ E := by
      rw [Finset.prod_eq_single_of_mem i (by simp [hij]) (fun l _ hl => by simp [A, hl])]
      simp [A]
    have hne : j ≠ i := Ne.symm hij
    simp [A, hne, hprod, hij]

theorem bienayme_child_restrict_map (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {k : ℕ} (i : Fin k) :
    Measure.map (fun T => child T (i.val + 1))
      ((bienaymeLaw μ).restrict {T | degree T = k}) = μ {k} • bienaymeLaw μ := by
  ext E hE
  have hm := (continuous_child (i.val + 1)).measurable
  rw [Measure.map_apply hm hE, Measure.restrict_apply (hm hE), Measure.smul_apply]
  have he : (fun T => child T (i.val + 1)) ⁻¹' E ∩ {T | degree T = k} =
      {T | degree T = k ∧ child T (i.val + 1) ∈ E} := by
    ext T
    exact and_comm
  rw [he, bienayme_child_event μ i hE, smul_eq_mul]

theorem kesten_child_restrict_map (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    {k : ℕ} (i j : Fin k) :
    Measure.map (fun z : Tree × (ℕ → ℕ) => child z.1 (i.val + 1))
      ((jointLaw μ hm0 hmfin).restrict {z | degree z.1 = k ∧ z.2 0 = j.val + 1}) =
      (μ {k} / offspringMean μ) •
        (if i = j then treeLaw μ hm0 hmfin else bienaymeLaw μ) := by
  classical
  ext E hE
  have hm : Measurable (fun z : Tree × (ℕ → ℕ) => child z.1 (i.val + 1)) :=
    (continuous_child (i.val + 1)).measurable.comp measurable_fst
  rw [Measure.map_apply hm hE, Measure.restrict_apply (hm hE), Measure.smul_apply]
  have he : (fun z : Tree × (ℕ → ℕ) => child z.1 (i.val + 1)) ⁻¹' E ∩
      {z | degree z.1 = k ∧ z.2 0 = j.val + 1} =
      {z | degree z.1 = k ∧ z.2 0 = j.val + 1 ∧ child z.1 (i.val + 1) ∈ E} := by
    ext z
    exact ⟨fun ⟨h, hd, hj⟩ => ⟨hd, hj, h⟩, fun ⟨hd, hj, h⟩ => ⟨h, hd, hj⟩⟩
  rw [he, kesten_child_event μ hm0 hmfin i j hE]
  split <;> simp_all

end MinimalFactorizationTrajectories.Proofs.Corollary12
