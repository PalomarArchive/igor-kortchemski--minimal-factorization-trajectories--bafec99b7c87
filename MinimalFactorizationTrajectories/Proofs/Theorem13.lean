/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Trajectories
public import MinimalFactorizationTrajectories.Laws
public import MinimalFactorizationTrajectories.Duality
public import MinimalFactorizationTrajectories.Proofs.Lemma41
public import MinimalFactorizationTrajectories.Proofs.Theorem42

/-!
# Proof of Theorem 1.3

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MinimalFactorizationTrajectories
open MinimalFactorizationTrajectories.Proofs.Lemma41
open MinimalFactorizationTrajectories.Proofs.Theorem42
open Fin.NatCast

namespace MinimalFactorizationTrajectories.Proofs.Theorem13

variable {n : ℕ}

/-- The uniform law on a finite type is invariant under any bijection. -/
theorem uniformLaw_map_bijective (f : Factorization n → Factorization n)
    (hf : Function.Bijective f) :
    (uniformLaw n).map f = uniformLaw n := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s _
  change ((ProbabilityTheory.uniformOn Set.univ : Measure (Factorization n)).map f) s =
    (ProbabilityTheory.uniformOn Set.univ : Measure (Factorization n)) s
  rw [Measure.map_apply measurable_from_top (by trivial)]
  rw [ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ]
  congr 1
  have himage : f '' (f ⁻¹' s) = s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hf.2 x
      exact ⟨y, hx, rfl⟩
  calc Measure.count (f ⁻¹' s) = Measure.count (f '' (f ⁻¹' s)) :=
        (Measure.count_injective_image hf.1 (f ⁻¹' s)).symm
    _ = Measure.count s := by rw [himage]

/-- Pushing the uniform law forward by a bijection does not change a statistic's law. -/
theorem map_uniformLaw_comp_bijective {α : Type*} [MeasurableSpace α]
    (e : Factorization n → Factorization n) (he : Function.Bijective e)
    (g : Factorization n → α) :
    (uniformLaw n).map (g ∘ e) = (uniformLaw n).map g := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((uniformLaw n : Measure (Factorization n)).map (g ∘ e)) =
    ((uniformLaw n : Measure (Factorization n)).map g)
  rw [← Measure.map_map (measurable_from_top (f := g)) (measurable_from_top (f := e))]
  have heq := uniformLaw_map_bijective e he
  have heq' : (uniformLaw n : Measure (Factorization n)).map e =
      (uniformLaw n : Measure (Factorization n)) := by
    simpa using congrArg (fun μ : ProbabilityMeasure (Factorization n) =>
      (μ : Measure (Factorization n))) heq
  rw [heq']

/-- An involution squared equals the identity. -/
lemma isSwap_mul_self {τ : Equiv.Perm (Fin n)} (h : τ.IsSwap) : τ * τ = 1 := by
  obtain ⟨a, b, _, rfl⟩ := h
  exact Equiv.swap_mul_self a b

/-- The reverse product of a list of involutions is the inverse of its product. -/
lemma prod_reverse_eq_inv_of_involutive {l : List (Equiv.Perm (Fin n))}
    (h : ∀ τ ∈ l, τ * τ = 1) : l.reverse.prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons τ l ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons]
    rw [ih (fun σ hσ => h σ (List.mem_cons_of_mem τ hσ))]
    rw [mul_inv_rev]
    have hτ : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right (h τ (by simp))
    rw [hτ]

/-- The stored word of a factorization multiplies to the inverse of `finRotate n`. -/
lemma prod_eq_inv_finRotate (F : Factorization n) :
    F.1.1.prod = (finRotate n)⁻¹ := by
  have h := prod_reverse_eq_inv_of_involutive (l := F.1.1)
    (fun τ hτ => isSwap_mul_self (F.2.1 τ hτ))
  rw [F.2.2] at h
  have h2 : (finRotate n)⁻¹ = F.1.1.prod := by
    simpa using congrArg Inv.inv h
  exact h2.symm

/-- Conjugating every entry of a list by an involution conjugates its product. -/
lemma prod_map_conj (ρ : Equiv.Perm (Fin n)) (hρ : ρ * ρ = 1)
    (l : List (Equiv.Perm (Fin n))) :
    (l.map (fun τ => ρ * τ * ρ)).prod = ρ * l.prod * ρ := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [hρ]
  | cons τ l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    calc (ρ * τ * ρ) * (ρ * l.prod * ρ)
        = ρ * τ * (ρ * ρ) * l.prod * ρ := by simp only [mul_assoc]
      _ = ρ * (τ * l.prod) * ρ := by rw [hρ]; simp only [mul_assoc, mul_one]


/-! ### The explicit dual is bijective -/

/-- Applying the explicit dual twice conjugates each transposition by the long cycle. -/
theorem transposition_dualFactorizationExplicit_dual (F : Factorization n) {u : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u ≤ n - 1) :
    transposition (dualFactorizationExplicit (dualFactorizationExplicit F)) u =
      (finRotate n)⁻¹ * transposition F u * finRotate n := by
  set G := dualFactorizationExplicit F
  have hnu1 : 1 ≤ n - u := by omega
  have hnu2 : n - u ≤ n - 1 := by omega
  have hprev : n - u - 1 ≤ n - 1 := by omega
  have hsub : n - (n - u) = u := by omega
  rw [transposition_dualFactorizationExplicit (F := G) hu1 hu2]
  change (partialProduct G (n - u - 1))⁻¹ * transposition G (n - u) *
      partialProduct G (n - u - 1) = _
  have hQ : partialProduct G (n - u - 1) =
      (partialProduct F u)⁻¹ * finRotate n := by
    rw [partialProduct_dualFactorizationExplicit F (n - u - 1) hprev]
    have h1 : n - 1 - (n - u - 1) = u := by omega
    rw [h1, partialProduct_full]
  have hT : transposition G (n - u) = dualTransposition F u := by
    have h := transposition_dualFactorizationExplicit (F := F) hnu1 hnu2
    rwa [hsub] at h
  rw [hQ, hT]
  unfold dualTransposition
  have hPu : partialProduct F u = transposition F u * partialProduct F (u - 1) := by
    have h := partialProduct_succ F (k := u - 1) (by omega)
    rwa [show u - 1 + 1 = u by omega] at h
  rw [hPu]
  have hsq : transposition F u * transposition F u = 1 :=
    isSwap_mul_self (transposition_mem F hu1 hu2)
  set P := partialProduct F (u - 1)
  set τ := transposition F u
  set c := finRotate n
  have hτinv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right hsq
  have hfirst : ((τ * P)⁻¹ * c)⁻¹ = c⁻¹ * (τ * P) := by
    rw [mul_inv_rev, inv_inv]
  have hlast : (τ * P)⁻¹ * c = P⁻¹ * τ * c := by
    rw [mul_inv_rev, hτinv]
  rw [hfirst, hlast]
  calc c⁻¹ * (τ * P) * (P⁻¹ * τ * P) * (P⁻¹ * τ * c)
      = c⁻¹ * τ * (P * P⁻¹) * τ * (P * P⁻¹) * τ * c := by group
    _ = c⁻¹ * τ * 1 * τ * 1 * τ * c := by simp only [mul_inv_cancel]
    _ = c⁻¹ * (τ * τ) * τ * c := by simp only [mul_one]; group
    _ = c⁻¹ * τ * c := by rw [hsq, mul_one]

/-- The explicit dual factorization map is injective. -/
theorem dualFactorizationExplicit_injective :
    Function.Injective (dualFactorizationExplicit (n := n)) := by
  intro F G hFG
  apply Subtype.ext
  apply Subtype.ext
  apply List.ext_getElem
  · rw [factorization_length F, factorization_length G]
  · intro i hiF hiG
    have hi : i < n - 1 := by
      have h := factorization_length F
      omega
    have hu1 : 1 ≤ i + 1 := by omega
    have hu2 : i + 1 ≤ n - 1 := by omega
    have hτF := transposition_succ_of_lt F (k := i) (by omega)
    have hτG := transposition_succ_of_lt G (k := i) (by omega)
    have hEq : transposition (dualFactorizationExplicit (dualFactorizationExplicit F)) (i + 1) =
        transposition (dualFactorizationExplicit (dualFactorizationExplicit G)) (i + 1) := by
      rw [hFG]
    rw [transposition_dualFactorizationExplicit_dual F hu1 hu2,
      transposition_dualFactorizationExplicit_dual G hu1 hu2] at hEq
    rw [← hτF, ← hτG]
    have hc := congrArg (fun p => finRotate n * p * (finRotate n)⁻¹) hEq
    simpa [mul_assoc] using hc

/-- Theorem 4.2(i) for the explicit dual: `#T^{𝓑(F)}_a = #M^F_a`. -/
theorem card_transpositionTimes_dualFactorizationExplicit (F : Factorization n) (a : Fin n) :
    (transpositionTimes (dualFactorizationExplicit F) a).card = (movingTimes F a).card :=
  (theorem_4_2_explicit F a).1.symm

/-- Theorem 4.2(ii) for the explicit dual: `#M^{𝓑(F)}_a = #T^F_{a+1}`. -/
theorem card_movingTimes_dualFactorizationExplicit (F : Factorization n) (a : Fin n) :
    (movingTimes (dualFactorizationExplicit F) a).card =
      (transpositionTimes F (finRotate n a)).card := by
  have h := (theorem_4_2_explicit F (finRotate n a)).2
  rw [Equiv.symm_apply_apply] at h
  exact h.symm


/-! ### Conjugation by the long cycle -/

lemma prod_map_conj_inv (r : Equiv.Perm (Fin n)) (l : List (Equiv.Perm (Fin n))) :
    (l.map (fun τ => r * τ * r⁻¹)).prod = r * l.prod * r⁻¹ := by
  induction l with
  | nil => simp
  | cons τ l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    calc r * τ * r⁻¹ * (r * l.prod * r⁻¹)
        = r * τ * (r⁻¹ * r) * l.prod * r⁻¹ := by group
      _ = r * (τ * l.prod) * r⁻¹ := by rw [inv_mul_cancel]; group

/-- Conjugation of a factorization by the long cycle. -/
noncomputable def rotFactorization (F : Factorization n) : Factorization n :=
  ⟨⟨F.1.1.map (fun τ => finRotate n * τ * (finRotate n)⁻¹), by
      rw [List.length_map, factorization_length, card_parts_cyclePartition_finRotate]
      split_ifs <;> omega⟩,
    ⟨fun τ hτ => by
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      obtain ⟨a, b, hab, rfl⟩ := F.2.1 σ hσ
      refine ⟨finRotate n a, finRotate n b, (finRotate n).injective.ne hab, ?_⟩
      have h := conj_swap (finRotate n)⁻¹ a b
      simpa using h,
     by
      change ((F.1.1.map (fun τ => finRotate n * τ * (finRotate n)⁻¹)).reverse).prod =
        finRotate n
      rw [← List.map_reverse, prod_map_conj_inv, F.2.2]
      group⟩⟩

/-- The word of the rotated factorization. -/
@[simp] theorem rotFactorization_word (F : Factorization n) :
    (rotFactorization F).1.1 = F.1.1.map (fun τ => finRotate n * τ * (finRotate n)⁻¹) := rfl

/-- The `j`-th transposition of the rotated factorization. -/
theorem transposition_rotFactorization (F : Factorization n) (j : ℕ) :
    transposition (rotFactorization F) j = finRotate n * transposition F j * (finRotate n)⁻¹ := by
  by_cases hj0 : j = 0
  · subst j
    simp [transposition]
  · simp only [transposition, hj0, ↓reduceIte]
    rw [rotFactorization_word]
    by_cases hlt : j - 1 < F.1.1.length
    · rw [List.getD_eq_getElem _ _ (by simpa [List.length_map] using hlt),
        List.getD_eq_getElem _ _ hlt, List.getElem_map]
    · have hge : ¬ j - 1 < (F.1.1.map (fun τ => finRotate n * τ * (finRotate n)⁻¹)).length := by
        simpa [List.length_map] using hlt
      rw [List.getD_eq_default _ _ (by simpa [List.length_map] using hge),
        List.getD_eq_default _ _ (by simpa using hlt)]
      group

/-- The partial product is the whole product once `k ≥ n - 1`. -/
lemma partialProduct_eq_full_of_le (F : Factorization n) {k : ℕ} (hk : n - 1 ≤ k) :
    partialProduct F k = finRotate n := by
  unfold partialProduct
  rw [List.take_of_length_le (by rw [factorization_length]; omega), F.2.2]

/-- The partial products of the rotated factorization. -/
theorem partialProduct_rotFactorization (F : Factorization n) (j : ℕ) :
    partialProduct (rotFactorization F) j =
      finRotate n * partialProduct F j * (finRotate n)⁻¹ := by
  induction j with
  | zero => simp [partialProduct]
  | succ j ih =>
    by_cases hj : j < n - 1
    · rw [partialProduct_succ (rotFactorization F) hj, partialProduct_succ F hj,
        transposition_rotFactorization, ih]
      group
    · rw [partialProduct_eq_full_of_le (rotFactorization F) (by omega),
        partialProduct_eq_full_of_le F (by omega)]
      group

/-- Conjugation preserves inequality of images. -/
lemma conj_mul_apply_ne_iff (c P Q : Equiv.Perm (Fin n)) (a : Fin n) :
    (c * P * c⁻¹) a ≠ (c * Q * c⁻¹) a ↔ P (c⁻¹ a) ≠ Q (c⁻¹ a) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact c.injective.ne_iff

/-- Conjugation preserves whether a point is moved. -/
lemma conj_mul_apply_ne_self_iff (c P : Equiv.Perm (Fin n)) (a : Fin n) :
    (c * P * c⁻¹) a ≠ a ↔ P (c⁻¹ a) ≠ c⁻¹ a := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  constructor
  · intro h heq
    apply h
    rw [heq]
    simp
  · intro h heq
    apply h
    have h' := congrArg c.symm heq
    simpa using h' 

/-- Rotation transports transposition times. -/
theorem card_transpositionTimes_rotFactorization (F : Factorization n) (a : Fin n) :
    (transpositionTimes (rotFactorization F) a).card =
      (transpositionTimes F ((finRotate n)⁻¹ a)).card := by
  refine Finset.card_bij (fun j _ => j) ?_ ?_ ?_
  · intro j hj
    rw [mem_transpositionTimes] at hj ⊢
    refine ⟨hj.1, hj.2.1, ?_⟩
    rw [transposition_rotFactorization] at hj
    exact (conj_mul_apply_ne_self_iff (finRotate n) (transposition F j) a).mp hj.2.2
  · intro j₁ _ j₂ _ h
    exact h
  · intro j hj
    rw [mem_transpositionTimes] at hj
    refine ⟨j, ?_, rfl⟩
    rw [mem_transpositionTimes]
    refine ⟨hj.1, hj.2.1, ?_⟩
    rw [transposition_rotFactorization]
    exact (conj_mul_apply_ne_self_iff (finRotate n) (transposition F j) a).mpr hj.2.2

/-- Rotation transports moving times. -/
theorem card_movingTimes_rotFactorization (F : Factorization n) (a : Fin n) :
    (movingTimes (rotFactorization F) a).card =
      (movingTimes F ((finRotate n)⁻¹ a)).card := by
  refine Finset.card_bij (fun j _ => j) ?_ ?_ ?_
  · intro j hj
    rw [mem_movingTimes] at hj ⊢
    refine ⟨hj.1, hj.2.1, ?_⟩
    rw [partialProduct_rotFactorization, partialProduct_rotFactorization, conj_mul_apply_ne_iff] at hj
    exact hj.2.2
  · intro j₁ _ j₂ _ h
    exact h
  · intro j hj
    rw [mem_movingTimes] at hj
    refine ⟨j, ?_, rfl⟩
    rw [mem_movingTimes]
    refine ⟨hj.1, hj.2.1, ?_⟩
    rw [partialProduct_rotFactorization, partialProduct_rotFactorization, conj_mul_apply_ne_iff]
    exact hj.2.2

/-- Conjugation by the long cycle is injective on factorizations. -/
theorem rotFactorization_injective : Function.Injective (rotFactorization (n := n)) := by
  intro F G hFG
  apply Subtype.ext
  apply Subtype.ext
  apply List.ext_getElem
  · rw [factorization_length F, factorization_length G]
  · intro i hiF hiG
    have hi : i < n - 1 := by
      have h := factorization_length F
      omega
    have hτF := transposition_succ_of_lt F (k := i) (by omega)
    have hτG := transposition_succ_of_lt G (k := i) (by omega)
    have hEq : transposition (rotFactorization F) (i + 1) =
        transposition (rotFactorization G) (i + 1) := by
      rw [hFG]
    rw [transposition_rotFactorization, transposition_rotFactorization] at hEq
    rw [← hτF, ← hτG]
    have hc := congrArg (fun p => (finRotate n)⁻¹ * p * finRotate n) hEq
    simpa [mul_assoc] using hc



/-! ### Reflection of the cycle -/

/-- The reflection `a ↦ k - 1 - a` of Fin n, written as `finRotate n ^ k * Fin.revPerm`. -/
noncomputable def reflPerm (n k : ℕ) : Equiv.Perm (Fin n) :=
  finRotate n ^ k * Fin.revPerm

/-- `Fin.revPerm` is an involution. -/
lemma revPerm_mul_self (n : ℕ) :
    (Fin.revPerm (n := n)) * Fin.revPerm = 1 := by
  ext a
  simp [Fin.revPerm_apply]

/-- `Fin.revPerm` conjugates `finRotate n` to its inverse. -/
lemma revPerm_finRotate_apply (n : ℕ) (a : Fin n) :
    Fin.revPerm (finRotate n a) = (finRotate n).symm (Fin.revPerm a) := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    cases n with
    | zero => ext; simp [Fin.revPerm_apply]
    | succ n =>
      ext
      have : NeZero (n + 2) := ⟨Nat.succ_ne_zero _⟩
      simp only [Fin.revPerm_apply, finRotate_symm_apply, finRotate_apply, Fin.val_rev,
        Fin.val_add, Fin.val_sub, Fin.val_one]
      have ha : a.val < n + 2 := a.isLt
      by_cases h : a.val = n + 1
      · rw [h]
        have h1 : (n + 1 + 1) % (n + 2) = 0 := Nat.mod_self _
        rw [h1]
        have h2 : n + 2 - 1 + (n + 2 - (n + 1 + 1)) = n + 1 := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hlt : a.val < n + 1 := by omega
        have h1 : (a.val + 1) % (n + 2) = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : n + 2 - (a.val + 1 + 1) = n - a.val := by omega
        rw [h2]
        have h3 : n + 2 - 1 + (n + 2 - (a.val + 1)) = (n - a.val) + (n + 2) := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `Fin.revPerm * finRotate n * Fin.revPerm = (finRotate n)⁻¹`. -/
lemma revPerm_conj_finRotate (n : ℕ) :
    Fin.revPerm * finRotate n * Fin.revPerm = (finRotate n)⁻¹ := by
  apply Equiv.ext
  intro a
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  have h := revPerm_finRotate_apply n (Fin.revPerm a)
  have hrev : Fin.revPerm (Fin.revPerm a) = a := by
    rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_rev]
  rwa [hrev] at h

/-- Conjugation by an involution is multiplicative. -/
lemma conj_mul_of_involutive {G : Type*} [Group G] (r x y : G) (hr : r * r = 1) :
    r * (x * y) * r = (r * x * r) * (r * y * r) := by
  calc r * (x * y) * r = (r * x) * (y * r) := by simp only [mul_assoc]
    _ = (r * x) * (1 * (y * r)) := by rw [one_mul]
    _ = (r * x) * ((r * r) * (y * r)) := by rw [hr]
    _ = (r * x * r) * (r * y * r) := by simp only [mul_assoc]

/-- `Fin.revPerm` conjugates powers of `finRotate n` to their inverses. -/
lemma revPerm_conj_finRotate_pow (n k : ℕ) :
    Fin.revPerm * finRotate n ^ k * Fin.revPerm = (finRotate n ^ k)⁻¹ := by
  induction k with
  | zero => simp [revPerm_mul_self]
  | succ k ih =>
    calc Fin.revPerm * finRotate n ^ (k + 1) * Fin.revPerm
        = Fin.revPerm * (finRotate n ^ k * finRotate n) * Fin.revPerm := by rw [pow_succ]
      _ = (Fin.revPerm * finRotate n ^ k * Fin.revPerm) *
            (Fin.revPerm * finRotate n * Fin.revPerm) :=
          conj_mul_of_involutive Fin.revPerm _ _ (revPerm_mul_self n)
      _ = (finRotate n ^ k)⁻¹ * (finRotate n)⁻¹ := by rw [ih, revPerm_conj_finRotate]
      _ = (finRotate n ^ (k + 1))⁻¹ := by rw [pow_succ', mul_inv_rev]

/-- `reflPerm n k` is an involution. -/
theorem reflPerm_mul_self (n k : ℕ) :
    reflPerm n k * reflPerm n k = 1 := by
  unfold reflPerm
  calc (finRotate n ^ k * Fin.revPerm) * (finRotate n ^ k * Fin.revPerm)
      = finRotate n ^ k * (Fin.revPerm * finRotate n ^ k * Fin.revPerm) := by group
    _ = finRotate n ^ k * (finRotate n ^ k)⁻¹ := by rw [revPerm_conj_finRotate_pow]
    _ = 1 := by simp

/-- The reflection conjugates `finRotate n` to its inverse. -/
theorem reflPerm_conj_finRotate (n k : ℕ) :
    reflPerm n k * finRotate n * reflPerm n k = (finRotate n)⁻¹ := by
  unfold reflPerm
  calc (finRotate n ^ k * Fin.revPerm) * finRotate n * (finRotate n ^ k * Fin.revPerm)
      = finRotate n ^ k * (Fin.revPerm * (finRotate n * finRotate n ^ k) * Fin.revPerm) := by
        simp only [mul_assoc]
    _ = finRotate n ^ k * ((Fin.revPerm * finRotate n * Fin.revPerm) *
          (Fin.revPerm * finRotate n ^ k * Fin.revPerm)) := by
        rw [conj_mul_of_involutive Fin.revPerm (finRotate n) (finRotate n ^ k) (revPerm_mul_self n)]
    _ = finRotate n ^ k * ((finRotate n)⁻¹ * (finRotate n ^ k)⁻¹) := by
        rw [revPerm_conj_finRotate, revPerm_conj_finRotate_pow]
    _ = (finRotate n)⁻¹ := by group

/-- The reflection conjugates `(finRotate n)⁻¹` to `finRotate n`. -/
theorem reflPerm_conj_finRotate_symm (n k : ℕ) :
    reflPerm n k * (finRotate n)⁻¹ * reflPerm n k = finRotate n := by
  have h := congrArg (fun g : Equiv.Perm (Fin n) => g⁻¹) (reflPerm_conj_finRotate n k)
  simp only [mul_inv_rev, inv_inv] at h
  have hr : (reflPerm n k)⁻¹ = reflPerm n k :=
    inv_eq_of_mul_eq_one_right (reflPerm_mul_self n k)
  simpa [hr, mul_assoc] using h

/-- The reflection intertwines `(finRotate n)⁻¹` and `finRotate n`. -/
theorem reflPerm_mul_finRotate_symm (n k : ℕ) :
    reflPerm n k * (finRotate n)⁻¹ = finRotate n * reflPerm n k := by
  calc reflPerm n k * (finRotate n)⁻¹
      = reflPerm n k * (finRotate n)⁻¹ * 1 := by simp
    _ = reflPerm n k * (finRotate n)⁻¹ * (reflPerm n k * reflPerm n k) := by
        rw [reflPerm_mul_self]
    _ = (reflPerm n k * (finRotate n)⁻¹ * reflPerm n k) * reflPerm n k := by group
    _ = finRotate n * reflPerm n k := by rw [reflPerm_conj_finRotate_symm]

/-- Pointwise form of `reflPerm * (finRotate n)⁻¹ = finRotate n * reflPerm`. -/
theorem reflPerm_finRotate_symm_apply (n k : ℕ) (a : Fin n) :
    reflPerm n k ((finRotate n)⁻¹ a) = finRotate n (reflPerm n k a) := by
  have := congrArg (fun p : Equiv.Perm (Fin n) => p a) (reflPerm_mul_finRotate_symm n k)
  simpa [Equiv.Perm.mul_apply] using this



/-- Conjugating by an involution is multiplicative. -/
lemma invol_conj_mul_conj (ρ : Equiv.Perm (Fin n)) (hρ : ρ * ρ = 1)
    (x y : Equiv.Perm (Fin n)) :
    (ρ * x * ρ) * (ρ * y * ρ) = ρ * x * y * ρ := by
  calc (ρ * x * ρ) * (ρ * y * ρ)
      = ρ * x * (ρ * ρ) * y * ρ := by simp only [mul_assoc]
    _ = ρ * x * 1 * y * ρ := by rw [hρ]
    _ = ρ * x * y * ρ := by simp only [mul_one, mul_assoc]

/-- The axial reflection of a factorization: conjugate every transposition by `reflPerm n k` and
reverse the word, so that the product is again `finRotate n`. -/
noncomputable def reflFactorization (k : ℕ) (F : Factorization n) : Factorization n :=
  ⟨⟨(F.1.1.map (fun τ => reflPerm n k * τ * reflPerm n k)).reverse, by
      rw [List.length_reverse, List.length_map, factorization_length,
        card_parts_cyclePartition_finRotate]
      split_ifs <;> omega⟩,
    ⟨fun τ hτ => by
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hτ)
      obtain ⟨a, b, hab, rfl⟩ := F.2.1 σ hσ
      refine ⟨reflPerm n k a, reflPerm n k b, (reflPerm n k).injective.ne hab, ?_⟩
      have h := conj_swap (reflPerm n k) a b
      have hρ : (reflPerm n k)⁻¹ = reflPerm n k :=
        inv_eq_of_mul_eq_one_right (reflPerm_mul_self n k)
      simpa [hρ] using h,
     by
      rw [List.reverse_reverse, prod_map_conj (reflPerm n k) (reflPerm_mul_self n k),
        prod_eq_inv_finRotate F]
      exact reflPerm_conj_finRotate_symm n k⟩⟩

/-- The word of the reflected factorization. -/
@[simp] theorem reflFactorization_word (k : ℕ) (F : Factorization n) :
    (reflFactorization k F).1.1 =
      (F.1.1.map (fun τ => reflPerm n k * τ * reflPerm n k)).reverse := rfl

/-- The `s`-th transposition of the reflected factorization is the conjugate of `τ_{n-s}`. -/
theorem transposition_reflFactorization (k : ℕ) (F : Factorization n) {s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ n - 1) :
    transposition (reflFactorization k F) s =
      reflPerm n k * transposition F (n - s) * reflPerm n k := by
  have hs0 : s ≠ 0 := by omega
  have hs_lt : s - 1 < (F.1.1.map (fun τ => reflPerm n k * τ * reflPerm n k)).length := by
    simp only [List.length_map, factorization_length]
    omega
  have hget : transposition (reflFactorization k F) s =
      (F.1.1.map (fun τ => reflPerm n k * τ * reflPerm n k)).reverse.getD (s - 1) 1 := by
    simp only [transposition, hs0, ↓reduceIte, reflFactorization_word]
  rw [hget, List.getD_reverse (s - 1) hs_lt]
  have hidx : (F.1.1.map (fun τ => reflPerm n k * τ * reflPerm n k)).length - 1 - (s - 1) =
      n - 1 - s := by
    simp only [List.length_map, factorization_length]
    omega
  rw [hidx]
  have hf1 : reflPerm n k * (1 : Equiv.Perm (Fin n)) * reflPerm n k = 1 := by
    simp [reflPerm_mul_self]
  rw [← hf1]
  rw [List.getD_map]
  congr 1
  have hsn : s < n := by omega
  have hns0 : n - s ≠ 0 := by omega
  simp only [transposition, hns0, ↓reduceIte]
  congr 1
  rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm]

/-- The partial products of the reflected factorization. -/
theorem partialProduct_reflFactorization (k : ℕ) (F : Factorization n) :
    ∀ s, s ≤ n - 1 →
      partialProduct (reflFactorization k F) s =
        reflPerm n k * partialProduct F (n - 1 - s) * (finRotate n)⁻¹ * reflPerm n k := by
  intro s
  induction s with
  | zero =>
    intro _
    rw [partialProduct_zero, Nat.sub_zero, partialProduct_full]
    simp [reflPerm_mul_self]
  | succ s ih =>
    intro hs
    have hs' : s ≤ n - 1 := by omega
    have hlt : s < n - 1 := by omega
    rw [partialProduct_succ (reflFactorization k F) hlt, ih hs',
      transposition_reflFactorization k F (by omega) (by omega)]
    have hstep : transposition F (n - (s + 1)) * partialProduct F (n - 1 - s) =
        partialProduct F (n - 1 - (s + 1)) := by
      have h1 : n - (s + 1) = n - 1 - s := by omega
      rw [h1]
      have hlt2 : n - 2 - s < n - 1 := by omega
      have hsucc := partialProduct_succ F (k := n - 2 - s) hlt2
      rw [show n - 2 - s + 1 = n - 1 - s by omega] at hsucc
      rw [hsucc]
      have hsq : transposition F (n - 1 - s) * transposition F (n - 1 - s) = 1 :=
        isSwap_mul_self (transposition_mem F (by omega) (by omega))
      rw [← mul_assoc, hsq, one_mul]
      congr 1
      omega
    have hρ := reflPerm_mul_self n k
    calc (reflPerm n k * transposition F (n - (s + 1)) * reflPerm n k) *
          (reflPerm n k * partialProduct F (n - 1 - s) * (finRotate n)⁻¹ * reflPerm n k)
        = (reflPerm n k * transposition F (n - (s + 1)) * reflPerm n k) *
            (reflPerm n k * (partialProduct F (n - 1 - s) * (finRotate n)⁻¹) * reflPerm n k) := by
          simp only [mul_assoc]
      _ = reflPerm n k * transposition F (n - (s + 1)) *
            (partialProduct F (n - 1 - s) * (finRotate n)⁻¹) * reflPerm n k := by
          rw [invol_conj_mul_conj (reflPerm n k) hρ]
      _ = reflPerm n k * (transposition F (n - (s + 1)) * partialProduct F (n - 1 - s)) *
            (finRotate n)⁻¹ * reflPerm n k := by
          simp only [mul_assoc]
      _ = reflPerm n k * partialProduct F (n - 1 - (s + 1)) * (finRotate n)⁻¹ * reflPerm n k := by
          rw [hstep]



/-- Conjugation by an involution preserves whether a point is moved. -/
lemma invol_conj_apply_ne_self_iff (ρ P : Equiv.Perm (Fin n)) (hρ : ρ * ρ = 1) (a : Fin n) :
    (ρ * P * ρ) a ≠ a ↔ P (ρ a) ≠ ρ a := by
  have hρ_apply : ∀ x : Fin n, ρ (ρ x) = x := fun x => by
    have h := congrArg (fun p : Equiv.Perm (Fin n) => p x) hρ
    simpa [Equiv.Perm.mul_apply] using h
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  constructor
  · intro h heq
    apply h
    rw [heq]
    exact hρ_apply a
  · intro h heq
    apply h
    have h2 : ρ (ρ (P (ρ a))) = ρ a := congrArg ρ heq
    rwa [hρ_apply] at h2

/-- Reflection maps transposition times at `a` to those at `reflPerm n k a`. -/
theorem card_transpositionTimes_reflFactorization (k : ℕ) (F : Factorization n) (a : Fin n) :
    (transpositionTimes (reflFactorization k F) a).card =
      (transpositionTimes F (reflPerm n k a)).card := by
  refine Finset.card_bij (fun s _ => n - s) ?_ ?_ ?_
  · intro s hs
    rw [mem_transpositionTimes] at hs ⊢
    refine ⟨by omega, by omega, ?_⟩
    rw [transposition_reflFactorization k F hs.1 hs.2.1] at hs
    exact (invol_conj_apply_ne_self_iff (reflPerm n k) (transposition F (n - s))
      (reflPerm_mul_self n k) a).mp hs.2.2
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [mem_transpositionTimes] at hs₁ hs₂
    omega
  · intro t ht
    rw [mem_transpositionTimes] at ht
    refine ⟨n - t, ?_, by omega⟩
    rw [mem_transpositionTimes]
    refine ⟨by omega, by omega, ?_⟩
    rw [transposition_reflFactorization k F (by omega) (by omega)]
    have hnt : n - (n - t) = t := by omega
    rw [hnt]
    exact (invol_conj_apply_ne_self_iff (reflPerm n k) (transposition F t)
      (reflPerm_mul_self n k) a).mpr ht.2.2

/-- Application of a partial product of the reflected factorization. -/
lemma reflPartialProduct_apply (k : ℕ) (F : Factorization n) {s : ℕ} (hs : s ≤ n - 1)
    (a : Fin n) :
    partialProduct (reflFactorization k F) s a =
      reflPerm n k (partialProduct F (n - 1 - s) ((finRotate n)⁻¹ (reflPerm n k a))) := by
  rw [partialProduct_reflFactorization k F s hs]
  simp only [Equiv.Perm.mul_apply]

/-- Reflection maps moving times at `a` to those at `(finRotate n)⁻¹ (reflPerm n k a)`. -/
theorem card_movingTimes_reflFactorization (k : ℕ) (F : Factorization n) (a : Fin n) :
    (movingTimes (reflFactorization k F) a).card =
      (movingTimes F ((finRotate n)⁻¹ (reflPerm n k a))).card := by
  refine Finset.card_bij (fun s _ => n - s) ?_ ?_ ?_
  · intro s hs
    rw [mem_movingTimes] at hs ⊢
    have hs1 : 1 ≤ s := hs.1
    have hs2 : s ≤ n - 1 := hs.2.1
    refine ⟨by omega, by omega, ?_⟩
    have hs' : s - 1 ≤ n - 1 := by omega
    rw [reflPartialProduct_apply k F hs' a, reflPartialProduct_apply k F hs2 a] at hs
    have hidx : n - 1 - (s - 1) = n - s := by omega
    rw [hidx] at hs
    intro h
    apply hs.2.2
    rw [show n - 1 - s = n - s - 1 by omega, h]
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [mem_movingTimes] at hs₁ hs₂
    omega
  · intro t ht
    rw [mem_movingTimes] at ht
    refine ⟨n - t, ?_, by omega⟩
    rw [mem_movingTimes]
    refine ⟨by omega, by omega, ?_⟩
    have hs' : n - t - 1 ≤ n - 1 := by omega
    have hs2 : n - t ≤ n - 1 := by omega
    rw [reflPartialProduct_apply k F hs' a, reflPartialProduct_apply k F hs2 a]
    have h1 : n - 1 - (n - t - 1) = t := by omega
    have h2 : n - 1 - (n - t) = t - 1 := by omega
    rw [h1, h2]
    intro h
    apply ht.2.2
    exact ((reflPerm n k).injective h).symm

/-- The reflection of factorizations is injective. -/
theorem reflFactorization_injective (k : ℕ) :
    Function.Injective (reflFactorization (n := n) k) := by
  intro F G hFG
  apply Subtype.ext
  apply Subtype.ext
  apply List.ext_getElem
  · rw [factorization_length F, factorization_length G]
  · intro i hiF hiG
    have hi : i < n - 1 := by
      have h := factorization_length F
      omega
    let j := i + 1
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ n - 1 := by omega
    have hs1 : 1 ≤ n - j := by omega
    have hs2 : n - j ≤ n - 1 := by omega
    have hEq : transposition (reflFactorization k F) (n - j) =
        transposition (reflFactorization k G) (n - j) := by
      rw [hFG]
    rw [transposition_reflFactorization k F hs1 hs2,
      transposition_reflFactorization k G hs1 hs2] at hEq
    have hnj : n - (n - j) = j := by omega
    rw [hnj] at hEq
    have hτeq : transposition F j = transposition G j := by
      have hc := congrArg (fun p => reflPerm n k * p * reflPerm n k) hEq
      simpa [mul_assoc, reflPerm_mul_self n k] using hc
    have hτF := transposition_succ_of_lt F (k := i) (by omega)
    have hτG := transposition_succ_of_lt G (k := i) (by omega)
    rw [← hτF, ← hτG, hτeq]

/-- Powers of `finRotate n` add in `Fin n`. -/
lemma finRotate_pow_apply (n k : ℕ) [NeZero n] (a : Fin n) :
    (finRotate n ^ k) a = a + (k : Fin n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, add_assoc]
    congr 1
    apply Fin.ext
    simp [Fin.val_add, Nat.add_mod]

/-- Modular arithmetic identity `(n - (b % n + 1) + a % n) % n = (a - 1 - b) % n`. -/
lemma nat_sub_mod_eq (a b n : ℕ) (hb1 : b + 1 ≤ a) (hn : 0 < n) :
    (n - (b % n + 1) + a % n) % n = (a - 1 - b) % n := by
  have hbmod : b % n < n := Nat.mod_lt _ hn
  have hsub : a - (b + 1) = a - 1 - b := by omega
  have h1 : a ≡ n + a [MOD n] := by
    rw [Nat.ModEq, Nat.add_comm, Nat.add_mod_right]
  have h2 : b + 1 ≡ b % n + 1 [MOD n] := by
    rw [Nat.ModEq]
    rcases n with _ | n
    · omega
    · cases n with
      | zero => simp
      | succ n =>
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
  have h3 : a - (b + 1) ≡ (n + a) - (b % n + 1) [MOD n] :=
    Nat.ModEq.sub (by omega) (by omega) h1 h2
  have h4 : (n + a) - (b % n + 1) = n - (b % n + 1) + a := by omega
  rw [hsub, h4] at h3
  have h6 : n - (b % n + 1) + a % n ≡ n - (b % n + 1) + a [MOD n] :=
    Nat.ModEq.add_left (n - (b % n + 1)) (Nat.mod_modEq a n)
  exact h6.trans h3.symm

/-- `reflPerm n k` sends `i mod n` to `(k - 1 - i) mod n`. -/
theorem reflPerm_pt_rev (n k : ℕ) (hn : 1 ≤ n) (_hk : 1 ≤ k) (i : Fin k) :
    reflPerm n k ⟨i.val % n, Nat.mod_lt _ hn⟩ = ⟨(k - 1 - i.val) % n, Nat.mod_lt _ hn⟩ := by
  apply Fin.ext
  have : NeZero n := ⟨by omega⟩
  unfold reflPerm
  rw [Equiv.Perm.mul_apply, finRotate_pow_apply]
  simp only [Fin.revPerm_apply, Fin.rev, Fin.val_add, Fin.val_natCast]
  have hn' : 0 < n := by omega
  exact nat_sub_mod_eq k i.val n (by omega) hn'



/-- **Theorem 1.3** (`thm:sym`): the two distributional identities. -/
theorem theorem_1_3_proof (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let pt : Fin k → Fin n := fun i => ⟨i.val % n, Nat.mod_lt _ hn⟩
    (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
        (movingTimes F (pt i)).card)) =
      (uniformLaw n).map (fun F i => ((movingTimes F ((finRotate n).symm (pt i))).card,
        (transpositionTimes F (pt i)).card)) ∧
    (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
        (movingTimes F (pt i)).card)) =
      (uniformLaw n).map (fun F i => ((movingTimes F (pt (Fin.rev i))).card,
        (transpositionTimes F (pt (Fin.rev i))).card)) := by
  intro pt
  let vec : Factorization n → Fin k → ℕ × ℕ :=
    fun F i => ((transpositionTimes F (pt i)).card, (movingTimes F (pt i)).card)
  constructor
  · let e1 : Factorization n → Factorization n :=
      fun F => rotFactorization (dualFactorizationExplicit F)
    have he1 : Function.Bijective e1 :=
      (rotFactorization_injective.comp dualFactorizationExplicit_injective).bijective_of_finite
    have h1 : vec ∘ e1 = fun F i =>
        ((movingTimes F ((finRotate n).symm (pt i))).card,
          (transpositionTimes F (pt i)).card) := by
      funext F i
      dsimp [vec, e1, Function.comp]
      rw [card_transpositionTimes_rotFactorization, card_movingTimes_rotFactorization,
        card_transpositionTimes_dualFactorizationExplicit,
        card_movingTimes_dualFactorizationExplicit]
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have hmap := map_uniformLaw_comp_bijective e1 he1 vec
    rw [← hmap, h1]
  · let e2 : Factorization n → Factorization n :=
      fun F => rotFactorization (dualFactorizationExplicit (reflFactorization k F))
    have he2 : Function.Bijective e2 := by
      have hinj : Function.Injective e2 :=
        rotFactorization_injective.comp
          (dualFactorizationExplicit_injective.comp (reflFactorization_injective k))
      exact hinj.bijective_of_finite
    have h2 : vec ∘ e2 = fun F i =>
        ((movingTimes F (pt (Fin.rev i))).card,
          (transpositionTimes F (pt (Fin.rev i))).card) := by
      funext F i
      dsimp [vec, e2, Function.comp]
      rw [card_transpositionTimes_rotFactorization, card_movingTimes_rotFactorization,
        card_transpositionTimes_dualFactorizationExplicit,
        card_movingTimes_dualFactorizationExplicit,
        card_movingTimes_reflFactorization,
        card_transpositionTimes_reflFactorization]
      have hrefl1 : reflPerm n k (pt i) = pt (Fin.rev i) := by
        apply Fin.ext
        rw [reflPerm_pt_rev n k hn hk i]
        dsimp [pt]
        congr 1
        omega
      rw [reflPerm_finRotate_symm_apply]
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.apply_symm_apply, hrefl1]
    have hmap := map_uniformLaw_comp_bijective e2 he2 vec
    rw [← hmap, h2]

end MinimalFactorizationTrajectories.Proofs.Theorem13
