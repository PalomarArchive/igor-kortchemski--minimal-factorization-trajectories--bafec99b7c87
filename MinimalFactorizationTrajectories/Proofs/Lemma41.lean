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
public import BGW.Combinatorics.NonCrossing.GeodesicKreweras
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Proof of Lemma 4.1

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

open BGW BGW.Combinatorics BGW.Combinatorics.NonCrossing

namespace MinimalFactorizationTrajectories.Proofs.Lemma41

variable {n : ℕ}

/-! ### Basic facts about factorization words -/

/-- The number of cycle blocks of `finRotate n`. -/
theorem card_parts_cyclePartition_finRotate (n : ℕ) :
    (cyclePartition (finRotate n)).parts.card = if n = 0 then 0 else 1 := by
  classical
  split_ifs with hn
  · subst n
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_iff_forall_notMem.mpr fun B hB => ?_
    obtain ⟨i, _⟩ := (cyclePartition (finRotate 0)).nonempty_of_mem_parts hB
    exact Fin.elim0 i
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hpart (i : Fin n) : (cyclePartition (finRotate n)).part i = Finset.univ := by
      ext j
      rw [mem_cyclePartition_part_iff]
      simp only [Finset.mem_univ, iff_true]
      rcases Nat.lt_or_ge n 2 with h | h
      · have hn1 : n = 1 := by omega
        subst hn1
        exact (Subsingleton.elim i j).sameCycle _
      · have hi : (finRotate n) i ≠ i := by
          have hmem : i ∈ (finRotate n).support := by
            rw [support_finRotate_of_le h]; exact Finset.mem_univ i
          exact Equiv.Perm.mem_support.mp hmem
        have hj : (finRotate n) j ≠ j := by
          have hmem : j ∈ (finRotate n).support := by
            rw [support_finRotate_of_le h]; exact Finset.mem_univ j
          exact Equiv.Perm.mem_support.mp hmem
        exact (isCycle_finRotate_of_le h).sameCycle hi hj
    have hmem : (Finset.univ : Finset (Fin n)) ∈ (cyclePartition (finRotate n)).parts := by
      have h := (cyclePartition (finRotate n)).part_mem.mpr (Finset.mem_univ i0)
      simpa only [hpart] using h
    rw [Finset.card_eq_one]
    refine ⟨Finset.univ, ?_⟩
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hmem, fun B hB => ?_⟩
    obtain ⟨j, hj⟩ := (cyclePartition (finRotate n)).nonempty_of_mem_parts hB
    exact ((cyclePartition (finRotate n)).part_eq_of_mem hB hj).symm.trans (hpart j)

/-- The stored word of a factorization has length `n - 1`. -/
theorem factorization_length (F : Factorization n) : F.1.1.length = n - 1 := by
  rw [F.1.2, card_parts_cyclePartition_finRotate]
  split_ifs with hn
  · subst hn; rfl
  · have : 1 ≤ n := Nat.pos_of_ne_zero hn
    omega

@[simp] theorem partialProduct_zero (F : Factorization n) : partialProduct F 0 = 1 := by
  simp [partialProduct]

@[simp] theorem transposition_zero (F : Factorization n) : transposition F 0 = 1 := by
  simp [transposition]

/-- The `k`-th factor `τ_{k+1}` for `k < n - 1` is the `k`-th entry of the stored word. -/
theorem transposition_succ_of_lt (F : Factorization n) {k : ℕ} (hk : k < n - 1) :
    transposition F (k + 1) = F.1.1[k]'(by rw [factorization_length]; exact hk) := by
  have hk0 : k + 1 ≠ 0 := by omega
  simp only [transposition, hk0, ↓reduceIte, Nat.add_sub_cancel]
  have hlen : k < F.1.1.length := by rw [factorization_length]; exact hk
  rw [List.getD_eq_getElem (l := F.1.1) (d := 1) hlen]

/-- A transposition at a valid time is a swap. -/
theorem transposition_mem (F : Factorization n) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    (transposition F j).IsSwap := by
  have hj0 : j ≠ 0 := by omega
  have hk : j - 1 < n - 1 := by omega
  rw [show j = (j - 1) + 1 by omega, transposition_succ_of_lt F hk]
  exact F.2.1 _ (List.getElem_mem _)

theorem partialProduct_succ (F : Factorization n) {k : ℕ} (hk : k < n - 1) :
    partialProduct F (k + 1) = transposition F (k + 1) * partialProduct F k := by
  rw [transposition_succ_of_lt F hk]
  have hlen : k < F.1.1.length := by rw [factorization_length]; exact hk
  unfold partialProduct
  rw [← List.take_concat_get' F.1.1 k hlen, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.prod_cons]

theorem partialProduct_full (F : Factorization n) : partialProduct F (n - 1) = finRotate n := by
  unfold partialProduct
  rw [List.take_of_length_le (le_of_eq (factorization_length F))]
  exact F.2.2

/-- The `k`-th transposition as a quotient of consecutive partial products. -/
theorem transposition_eq_partialProduct_mul_inv (F : Factorization n) {k : ℕ} (hk : k < n - 1) :
    transposition F (k + 1) = partialProduct F (k + 1) * (partialProduct F k)⁻¹ := by
  rw [partialProduct_succ F hk]
  group

/-! ### The explicit dual word -/

/-- The explicit dual transposition `d_j = P_{j-1}^{-1} τ_j P_{j-1}`. -/
def dualTransposition (F : Factorization n) (j : ℕ) : Equiv.Perm (Fin n) :=
  (partialProduct F (j - 1))⁻¹ * transposition F j * partialProduct F (j - 1)

/-- Conjugation formula for a swap. -/
theorem conj_swap (P : Equiv.Perm (Fin n)) (a b : Fin n) :
    P⁻¹ * Equiv.swap a b * P = Equiv.swap (P⁻¹ a) (P⁻¹ b) := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : P x = a
  · have hx : x = P⁻¹ a := by rw [← h1]; simp
    rw [h1, Equiv.swap_apply_left, hx, Equiv.swap_apply_left]
  · by_cases h2 : P x = b
    · have hx : x = P⁻¹ b := by rw [← h2]; simp
      rw [h2, Equiv.swap_apply_right, hx, Equiv.swap_apply_right]
    · have hx1 : x ≠ P⁻¹ a := fun h => h1 (by rw [h]; exact Equiv.apply_symm_apply P a)
      have hx2 : x ≠ P⁻¹ b := fun h => h2 (by rw [h]; exact Equiv.apply_symm_apply P b)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      simp

/-- The explicit dual transposition is a transposition when `τ_j` is. -/
theorem dualTransposition_isSwap (F : Factorization n) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    (dualTransposition F j).IsSwap := by
  rw [dualTransposition]
  obtain ⟨a, b, hab, hτ⟩ := transposition_mem F hj1 hj2
  rw [hτ, conj_swap, Equiv.Perm.swap_isSwap_iff]
  intro h
  exact hab (by simpa using congrArg (partialProduct F (j - 1)) h)

theorem dualTransposition_eq_partialProduct (F : Factorization n) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ n - 1) :
    dualTransposition F j = (partialProduct F (j - 1))⁻¹ * partialProduct F j := by
  have h := transposition_eq_partialProduct_mul_inv F (k := j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at h
  rw [dualTransposition, h]
  group

/-- The explicit dual factorization word: `(d_{n-1}, …, d_1)`. -/
noncomputable def dualWordList (F : Factorization n) : List (Equiv.Perm (Fin n)) :=
  (List.range (n - 1)).map fun i => dualTransposition F (n - 1 - i)

theorem dualWordList_length (F : Factorization n) : (dualWordList F).length = n - 1 := by
  simp [dualWordList]

/-- Reversing `List.range m` is mapping `i ↦ m - 1 - i`. -/
theorem reverse_range_map (m : ℕ) :
    (List.range m).reverse = (List.range m).map (fun i => m - 1 - i) := by
  calc (List.range m).reverse = (List.range' 0 m).reverse := by rw [List.range_eq_range']
    _ = List.map (fun x => 0 + m - 1 - x) (List.range m) := List.reverse_range'
    _ = List.map (fun i => m - 1 - i) (List.range m) := by simp

/-- The product of the first `m` dual transpositions `d_1 * … * d_m` equals `P_m`. -/
theorem dualProduct_eq_partialProduct (F : Factorization n) {m : ℕ} (hm : m ≤ n - 1) :
    ((List.range m).map fun i => dualTransposition F (i + 1)).prod = partialProduct F m := by
  induction m with
  | zero => simp [partialProduct_zero]
  | succ m ih =>
    have hm' : m ≤ n - 1 := by omega
    have hlt : m < n - 1 := by omega
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      ih hm', List.prod_singleton,
      dualTransposition_eq_partialProduct F (j := m + 1) (by omega) (by omega), Nat.add_sub_cancel]
    group

/-- The product of the dual word in ascending order telescopes to `finRotate n`
(using `d_j = P_{j-1}^{-1} P_j`). -/
theorem dualWordList_telescope (F : Factorization n) :
    (dualWordList F).reverse.prod = finRotate n := by
  have hrev : (dualWordList F).reverse =
      (List.range (n - 1)).map fun i => dualTransposition F (i + 1) := by
    unfold dualWordList
    rw [← List.map_reverse, reverse_range_map, List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply]
    have := List.mem_range.mp hi
    congr 1
    omega
  rw [hrev, dualProduct_eq_partialProduct F (le_refl _), partialProduct_full]

/-- The explicit dual factorization of `F`. -/
noncomputable def dualFactorizationExplicit (F : Factorization n) : Factorization n :=
  ⟨⟨dualWordList F, by
      rw [dualWordList_length, card_parts_cyclePartition_finRotate]
      split_ifs with hn <;> omega⟩,
    ⟨fun τ hτ => by
      simp only [dualWordList, List.mem_map, List.mem_range] at hτ
      obtain ⟨i, hi, rfl⟩ := hτ
      exact dualTransposition_isSwap F (by omega) (by omega),
      dualWordList_telescope F⟩⟩



/-! ### Cycle counts and the effect of multiplying by a transposition -/

/-- The number of cycles of a permutation of `Fin n`, including fixed points. -/
noncomputable def numCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (cyclePartition σ).parts.card

theorem cyclePartition_one_part (n : ℕ) (i : Fin n) :
    (cyclePartition (1 : Equiv.Perm (Fin n))).part i = {i} := by
  ext j
  rw [mem_cyclePartition_part_iff, Equiv.Perm.sameCycle_one, Finset.mem_singleton, eq_comm]

theorem numCycles_one (n : ℕ) : numCycles (1 : Equiv.Perm (Fin n)) = n := by
  classical
  unfold numCycles
  have hcard : ∀ B ∈ (cyclePartition (1 : Equiv.Perm (Fin n))).parts, B.card = 1 := by
    intro B hB
    obtain ⟨i, hi⟩ := (cyclePartition (1 : Equiv.Perm (Fin n))).nonempty_of_mem_parts hB
    rw [← (cyclePartition (1 : Equiv.Perm (Fin n))).part_eq_of_mem hB hi,
      cyclePartition_one_part, Finset.card_singleton]
  have hsum := (cyclePartition (1 : Equiv.Perm (Fin n))).sum_card_parts
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum

theorem numCycles_le (σ : Equiv.Perm (Fin n)) : numCycles σ ≤ n := by
  have h := (cyclePartition σ).card_parts_le_card
  simpa [numCycles] using h

theorem numCycles_finRotate {n : ℕ} (hn : 1 ≤ n) : numCycles (finRotate n) = 1 := by
  unfold numCycles
  rw [card_parts_cyclePartition_finRotate n]
  simp [Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)]

/-- Powers of `swap x y * σ` agree with powers of `σ` on points whose `σ`-cycle avoids `x, y`. -/
theorem pow_swap_mul_eq (σ : Equiv.Perm (Fin n)) (x y : Fin n) {z : Fin n}
    (hzx : ¬ σ.SameCycle z x) (hzy : ¬ σ.SameCycle z y) (k : ℕ) :
    ((Equiv.swap x y * σ) ^ k) z = (σ ^ k) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hzx'' : ¬ σ.SameCycle ((σ ^ k) z) x := fun h =>
      hzx ((show σ.SameCycle z ((σ ^ k) z) from ⟨(k : ℤ), by simp⟩).trans h)
    have hzy'' : ¬ σ.SameCycle ((σ ^ k) z) y := fun h =>
      hzy ((show σ.SameCycle z ((σ ^ k) z) from ⟨(k : ℤ), by simp⟩).trans h)
    have hstep : (Equiv.swap x y * σ) ((σ ^ k) z) = σ ((σ ^ k) z) := by
      have hne1 : σ ((σ ^ k) z) ≠ x := fun h => hzx'' ⟨1, by simp [h]⟩
      have hne2 : σ ((σ ^ k) z) ≠ y := fun h => hzy'' ⟨1, by simp [h]⟩
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    rw [pow_succ', Equiv.Perm.mul_apply, ih hzx hzy, hstep]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']

/-- On points outside the cycles of `x` and `y`, `swap x y * σ` preserves the same-cycle
relation. -/
theorem sameCycle_swap_mul_iff_of_notMem (σ : Equiv.Perm (Fin n)) {x y u v : Fin n}
    (hux : ¬ σ.SameCycle u x) (huy : ¬ σ.SameCycle u y)
    (_hvx : ¬ σ.SameCycle v x) (_hvy : ¬ σ.SameCycle v y) :
    (Equiv.swap x y * σ).SameCycle u v ↔ σ.SameCycle u v := by
  have key : ∀ k : ℕ, ((Equiv.swap x y * σ) ^ k) u = (σ ^ k) u := fun k =>
    pow_swap_mul_eq σ x y hux huy k
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, hn⟩ := (show (Equiv.swap x y * σ).SameCycle u v from ⟨k, hk⟩).exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, ← key n, hn]
  · rintro ⟨k, hk⟩
    obtain ⟨n, hn⟩ := (show σ.SameCycle u v from ⟨k, hk⟩).exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, key n, hn]

/-- Auxiliary: if `σ p = x` and `x, y` are in different cycles of `σ`, every point whose
`σ`-orbit reaches `p` is in the same `(swap x y * σ)`-cycle as `p`. -/
theorem sameCycle_swap_mul_aux (σ : Equiv.Perm (Fin n)) {x y p : Fin n}
    (h : ¬ σ.SameCycle x y) (hp : σ p = x) :
    ∀ (w : Fin n) (k : ℕ), (σ ^ k) w = p → (Equiv.swap x y * σ).SameCycle w p := by
  intro w k
  induction k generalizing w with
  | zero =>
    intro hk
    simp only [pow_zero, Equiv.Perm.one_apply] at hk
    subst hk
    exact Equiv.Perm.SameCycle.refl _ _
  | succ k ih =>
    intro hk
    have hk' : (σ ^ k) (σ w) = p := by
      rw [pow_succ, Equiv.Perm.mul_apply] at hk
      exact hk
    by_cases hwp : w = p
    · subst hwp
      exact Equiv.Perm.SameCycle.refl _ _
    · have hsigx : σ w ≠ x := fun hx => hwp (σ.injective (hx.trans hp.symm))
      have hsp : σ.SameCycle (σ w) p := ⟨(k : ℤ), by simpa using hk'⟩
      have hwsp : σ.SameCycle w p := (show σ.SameCycle w (σ w) from ⟨1, by simp⟩).trans hsp
      have hwx : σ.SameCycle w x := hwsp.trans (⟨1, by simp [hp]⟩ : σ.SameCycle p x)
      have hsigy : σ w ≠ y := by
        intro hy
        have hwy : σ.SameCycle w y := by rw [← hy]; exact ⟨1, by simp⟩
        exact h (hwx.symm.trans hwy)
      have hg : (Equiv.swap x y * σ) w = σ w := by
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hsigx hsigy]
      refine (show (Equiv.swap x y * σ).SameCycle w (σ w) from ⟨1, by simp [hg]⟩).trans ?_
      exact ih (σ w) hk'

/-- If `x` and `y` lie in different cycles of `σ`, then multiplying by `swap x y` merges the
cycle of `x` and the cycle of `y` into a single cycle. -/
theorem sameCycle_swap_mul_of_sameCycle_left (σ : Equiv.Perm (Fin n)) {x y z : Fin n}
    (_hxy : x ≠ y) (h : ¬ σ.SameCycle x y) (hz : σ.SameCycle z x) :
    (Equiv.swap x y * σ).SameCycle z x := by
  have hp : σ (σ.symm x) = x := by simp
  have hq : σ (σ.symm y) = y := by simp
  have hzp : σ.SameCycle z (σ.symm x) :=
    hz.trans (show σ.SameCycle (σ.symm x) x from ⟨1, by simp [hp]⟩).symm
  obtain ⟨k, hk⟩ := hzp.exists_nat_pow_eq
  have h1 : (Equiv.swap x y * σ).SameCycle z (σ.symm x) :=
    sameCycle_swap_mul_aux σ h hp z k hk
  have h2 : (Equiv.swap x y * σ).SameCycle (σ.symm x) y := by
    refine ⟨1, ?_⟩
    simp only [zpow_one, Equiv.Perm.mul_apply, hp, Equiv.swap_apply_left]
  have hyq : σ.SameCycle y (σ.symm y) := ⟨-1, by simp⟩
  obtain ⟨m, hm⟩ := hyq.exists_nat_pow_eq
  have h3' : (Equiv.swap y x * σ).SameCycle y (σ.symm y) :=
    sameCycle_swap_mul_aux σ (fun h' => h h'.symm) hq y m hm
  have h3 : (Equiv.swap x y * σ).SameCycle y (σ.symm y) := by
    rwa [Equiv.swap_comm] at h3'
  have h4 : (Equiv.swap x y * σ).SameCycle (σ.symm y) x := by
    refine ⟨1, ?_⟩
    simp only [zpow_one, Equiv.Perm.mul_apply, hq, Equiv.swap_apply_right]
  exact (h1.trans h2).trans (h3.trans h4)

/-- In the merge case, `x` and `y` are in the same cycle of `swap x y * σ`. -/
theorem sameCycle_swap_mul_x_y (σ : Equiv.Perm (Fin n)) {x y : Fin n}
    (_hxy : x ≠ y) (h : ¬ σ.SameCycle x y) :
    (Equiv.swap x y * σ).SameCycle x y := by
  have hp : σ (σ.symm x) = x := by simp
  have hzp : σ.SameCycle x (σ.symm x) :=
    (Equiv.Perm.SameCycle.refl σ x).trans
      (show σ.SameCycle (σ.symm x) x from ⟨1, by simp [hp]⟩).symm
  obtain ⟨k, hk⟩ := hzp.exists_nat_pow_eq
  have h1 : (Equiv.swap x y * σ).SameCycle x (σ.symm x) :=
    sameCycle_swap_mul_aux σ h hp x k hk
  have h2 : (Equiv.swap x y * σ).SameCycle (σ.symm x) y := by
    refine ⟨1, ?_⟩
    simp only [zpow_one, Equiv.Perm.mul_apply, hp, Equiv.swap_apply_left]
  exact h1.trans h2

theorem sameCycle_swap_mul_of_sameCycle_right (σ : Equiv.Perm (Fin n)) {x y z : Fin n}
    (hxy : x ≠ y) (h : ¬ σ.SameCycle x y) (hz : σ.SameCycle z y) :
    (Equiv.swap x y * σ).SameCycle z x := by
  have h1' : (Equiv.swap y x * σ).SameCycle z y :=
    sameCycle_swap_mul_of_sameCycle_left σ hxy.symm (fun h' => h h'.symm) hz
  have h1 : (Equiv.swap x y * σ).SameCycle z y := by
    rwa [Equiv.swap_comm] at h1'
  exact h1.trans (sameCycle_swap_mul_x_y σ hxy h).symm


theorem part_eq_of_sameCycle (σ : Equiv.Perm (Fin n)) {u v : Fin n} (h : σ.SameCycle u v) :
    (cyclePartition σ).part u = (cyclePartition σ).part v := by
  have hmem : v ∈ (cyclePartition σ).part u := (mem_cyclePartition_part_iff σ u v).mpr h
  exact ((cyclePartition σ).part_eq_of_mem
    ((cyclePartition σ).part_mem.mpr (Finset.mem_univ u)) hmem).symm

/-- Multiplying by a swap lowers the number of cycles by at most one. -/
theorem numCycles_le_swap_mul_add_one (σ : Equiv.Perm (Fin n)) {x y : Fin n} (hxy : x ≠ y) :
    numCycles σ ≤ numCycles (Equiv.swap x y * σ) + 1 := by
  classical
  set g := Equiv.swap x y * σ
  set P := cyclePartition σ
  set P' := cyclePartition g
  set Cx := P.part x
  set Cy := P.part y
  have hCx : Cx ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
  have hCy : Cy ∈ P.parts := P.part_mem.mpr (Finset.mem_univ y)
  have hblock_other : ∀ C ∈ P.parts, C ≠ Cx → C ≠ Cy → C ∈ P'.parts := by
    intro C hC hCx' hCy'
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hC
    have huC : P.part u = C := P.part_eq_of_mem hC hu
    have hux : ¬ σ.SameCycle u x := fun h =>
      hCx' (by rw [← huC]; exact part_eq_of_sameCycle σ h)
    have huy : ¬ σ.SameCycle u y := fun h =>
      hCy' (by rw [← huC]; exact part_eq_of_sameCycle σ h)
    have hgC : ∀ z ∈ C, g z ∈ C := by
      intro z hz
      have hzu : σ.SameCycle u z := by
        rw [← mem_cyclePartition_part_iff, huC]; exact hz
      have hsz : σ.SameCycle u (σ z) := hzu.trans ⟨1, by simp⟩
      have hmem : σ z ∈ C := by
        rw [← huC, mem_cyclePartition_part_iff]; exact hsz
      have hne1 : σ z ≠ x := fun h => hCx' (by rw [← huC]; rw [h] at hsz; exact part_eq_of_sameCycle σ hsz)
      have hne2 : σ z ≠ y := fun h => hCy' (by rw [← huC]; rw [h] at hsz; exact part_eq_of_sameCycle σ hsz)
      simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact hmem
    have hpart : P'.part u = C := by
      ext v
      rw [mem_cyclePartition_part_iff]
      constructor
      · intro hgv
        obtain ⟨k, hk⟩ := (show g.SameCycle u v from hgv).exists_nat_pow_eq
        have hmem : ∀ k : ℕ, (g ^ k) u ∈ C := by
          intro k
          induction k with
          | zero =>
            have : u ∈ C := by rw [← huC]; exact P.mem_part (Finset.mem_univ u)
            simpa using this
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact hgC _ ih
        rw [← hk]; exact hmem k
      · intro hvC
        have hvu : σ.SameCycle u v := by
          rw [← mem_cyclePartition_part_iff, huC]; exact hvC
        obtain ⟨k, hk⟩ := hvu.exists_nat_pow_eq
        have hvx : ¬ σ.SameCycle v x := fun h => hux (hvu.trans h)
        have hvy : ¬ σ.SameCycle v y := fun h => huy (hvu.trans h)
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast, pow_swap_mul_eq σ x y hux huy k, hk]
    exact hpart ▸ P'.part_mem.mpr (Finset.mem_univ u)
  have hmain : (P.parts.erase Cx).card ≤ P'.parts.card := by
    by_cases h : σ.SameCycle x y
    · have hCyCx : Cy = Cx := (part_eq_of_sameCycle σ h).symm
      refine Finset.card_le_card_of_injOn (fun C => C) ?_ ?_
      · intro C hC
        rw [Finset.mem_coe, Finset.mem_erase] at hC
        exact hblock_other C hC.2 hC.1 (by rw [hCyCx]; exact hC.1)
      · intro C _ C' _ heq
        exact heq
    · have hCyne : Cy ≠ Cx := by
        intro heq
        apply h
        have hyCx : y ∈ Cx := by rw [← heq]; exact P.mem_part (Finset.mem_univ y)
        exact (mem_cyclePartition_part_iff σ x y).mp (by simpa [Cx] using hyCx)
      have hCxCy : Cx ∪ Cy ∈ P'.parts := by
        have hpartx : P'.part x = Cx ∪ Cy := by
          ext v
          rw [mem_cyclePartition_part_iff]
          constructor
          · intro hv
            by_contra hvn
            have hgS : ∀ z ∈ Cx ∪ Cy, g z ∈ Cx ∪ Cy := by
              intro z hz
              rcases Finset.mem_union.mp hz with hzx | hzy
              · have hsz : σ.SameCycle x z := (mem_cyclePartition_part_iff σ x z).mp hzx
                have hsz' : σ.SameCycle x (σ z) := hsz.trans ⟨1, by simp⟩
                by_cases hx : σ z = x
                · simp only [g, Equiv.Perm.mul_apply, hx, Equiv.swap_apply_left]
                  exact Finset.mem_union_right _ (P.mem_part (Finset.mem_univ y))
                · by_cases hy : σ z = y
                  · exfalso; apply h; rw [hy] at hsz'; exact hsz'
                  · have hmemx : σ z ∈ Cx := by
                      rw [mem_cyclePartition_part_iff]; exact hsz'
                    simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
                    exact Finset.mem_union_left _ hmemx
              · have hsz : σ.SameCycle y z := (mem_cyclePartition_part_iff σ y z).mp hzy
                have hsz' : σ.SameCycle y (σ z) := hsz.trans ⟨1, by simp⟩
                by_cases hy : σ z = y
                · simp only [g, Equiv.Perm.mul_apply, hy, Equiv.swap_apply_right]
                  exact Finset.mem_union_left _ (P.mem_part (Finset.mem_univ x))
                · by_cases hx : σ z = x
                  · exfalso; apply h; rw [hx] at hsz'; exact hsz'.symm
                  · have hmemy : σ z ∈ Cy := by
                      rw [mem_cyclePartition_part_iff]; exact hsz'
                    simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
                    exact Finset.mem_union_right _ hmemy
            have hpowS : ∀ k : ℕ, (g ^ k) x ∈ Cx ∪ Cy := by
              intro k
              induction k with
              | zero =>
                simp only [pow_zero, Equiv.Perm.one_apply]
                exact Finset.mem_union_left _ (P.mem_part (Finset.mem_univ x))
              | succ k ih =>
                rw [pow_succ', Equiv.Perm.mul_apply]
                exact hgS _ ih
            obtain ⟨k, hk⟩ := (show g.SameCycle x v from hv).exists_nat_pow_eq
            exact hvn (by rw [← hk]; exact hpowS k)
          · intro hv
            rcases Finset.mem_union.mp hv with hvx | hvy
            · have hsv : σ.SameCycle v x := ((mem_cyclePartition_part_iff σ x v).mp hvx).symm
              exact (sameCycle_swap_mul_of_sameCycle_left σ hxy h hsv).symm
            · have hsv : σ.SameCycle v y := ((mem_cyclePartition_part_iff σ y v).mp hvy).symm
              exact (sameCycle_swap_mul_of_sameCycle_right σ hxy h hsv).symm
        rw [← hpartx]
        exact P'.part_mem.mpr (Finset.mem_univ x)
      refine Finset.card_le_card_of_injOn (fun C => if C = Cy then Cx ∪ Cy else C) ?_ ?_
      · intro C hC
        rw [Finset.mem_coe, Finset.mem_erase] at hC
        by_cases hCy' : C = Cy
        · simp only [hCy', ite_true]; exact hCxCy
        · simp only [hCy', ite_false]; exact hblock_other C hC.2 hC.1 hCy'
      · intro C hC C' hC' heq
        rw [Finset.mem_coe, Finset.mem_erase] at hC hC'
        by_cases h1 : C = Cy
        · by_cases h2 : C' = Cy
          · rw [h1, h2]
          · simp only [h1, h2, ite_true, ite_false] at heq
            exfalso
            apply hC'.1
            have hxC' : x ∈ C' := by
              rw [← heq]; exact Finset.mem_union_left _ (P.mem_part (Finset.mem_univ x))
            exact (P.part_eq_of_mem hC'.2 hxC').symm
        · by_cases h2 : C' = Cy
          · simp only [h1, h2, ite_true, ite_false] at heq
            exfalso
            apply hC.1
            have hxC : x ∈ C := by
              rw [heq]; exact Finset.mem_union_left _ (P.mem_part (Finset.mem_univ x))
            exact (P.part_eq_of_mem hC.2 hxC).symm
          · simp only [h1, h2, ite_false] at heq
            exact heq
  rw [Finset.card_erase_of_mem hCx] at hmain
  have hpos : 0 < P.parts.card := Finset.card_pos.mpr ⟨Cx, hCx⟩
  show P.parts.card ≤ P'.parts.card + 1
  omega



/-- In the merge case, the union of the cycles of `x` and `y` is a cycle of `swap x y * σ`. -/
theorem sameCycle_swap_mul_union_mem (σ : Equiv.Perm (Fin n)) {x y : Fin n} (hxy : x ≠ y)
    (h : ¬ σ.SameCycle x y) :
    (cyclePartition σ).part x ∪ (cyclePartition σ).part y ∈
      (cyclePartition (Equiv.swap x y * σ)).parts := by
  classical
  set g := Equiv.swap x y * σ
  set P := cyclePartition σ
  set P' := cyclePartition g
  set Cx := P.part x
  set Cy := P.part y
  have hpartx : P'.part x = Cx ∪ Cy := by
    ext v
    rw [mem_cyclePartition_part_iff]
    constructor
    · intro hv
      by_contra hvn
      have hgS : ∀ z ∈ Cx ∪ Cy, g z ∈ Cx ∪ Cy := by
        intro z hz
        rcases Finset.mem_union.mp hz with hzx | hzy
        · have hsz : σ.SameCycle x z := (mem_cyclePartition_part_iff σ x z).mp hzx
          have hsz' : σ.SameCycle x (σ z) := hsz.trans ⟨1, by simp⟩
          by_cases hx : σ z = x
          · simp only [g, Equiv.Perm.mul_apply, hx, Equiv.swap_apply_left]
            exact Finset.mem_union_right _ (P.mem_part (Finset.mem_univ y))
          · by_cases hy : σ z = y
            · exfalso; apply h; rw [hy] at hsz'; exact hsz'
            · have hmemx : σ z ∈ Cx := by
                rw [mem_cyclePartition_part_iff]; exact hsz'
              simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
              exact Finset.mem_union_left _ hmemx
        · have hsz : σ.SameCycle y z := (mem_cyclePartition_part_iff σ y z).mp hzy
          have hsz' : σ.SameCycle y (σ z) := hsz.trans ⟨1, by simp⟩
          by_cases hy : σ z = y
          · simp only [g, Equiv.Perm.mul_apply, hy, Equiv.swap_apply_right]
            exact Finset.mem_union_left _ (P.mem_part (Finset.mem_univ x))
          · by_cases hx : σ z = x
            · exfalso; apply h; rw [hx] at hsz'; exact hsz'.symm
            · have hmemy : σ z ∈ Cy := by
                rw [mem_cyclePartition_part_iff]; exact hsz'
              simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
              exact Finset.mem_union_right _ hmemy
      have hpowS : ∀ k : ℕ, (g ^ k) x ∈ Cx ∪ Cy := by
        intro k
        induction k with
        | zero =>
          simp only [pow_zero, Equiv.Perm.one_apply]
          exact Finset.mem_union_left _ (P.mem_part (Finset.mem_univ x))
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hgS _ ih
      obtain ⟨k, hk⟩ := (show g.SameCycle x v from hv).exists_nat_pow_eq
      exact hvn (by rw [← hk]; exact hpowS k)
    · intro hv
      rcases Finset.mem_union.mp hv with hvx | hvy
      · have hsv : σ.SameCycle v x := ((mem_cyclePartition_part_iff σ x v).mp hvx).symm
        exact (sameCycle_swap_mul_of_sameCycle_left σ hxy h hsv).symm
      · have hsv : σ.SameCycle v y := ((mem_cyclePartition_part_iff σ y v).mp hvy).symm
        exact (sameCycle_swap_mul_of_sameCycle_right σ hxy h hsv).symm
  rw [← hpartx]
  exact P'.part_mem.mpr (Finset.mem_univ x)

/-- In the split case, multiplying by a swap does not decrease the number of cycles. -/
theorem numCycles_le_swap_mul_of_sameCycle (σ : Equiv.Perm (Fin n)) {x y : Fin n}
    (_hxy : x ≠ y) (h : σ.SameCycle x y) :
    numCycles σ ≤ numCycles (Equiv.swap x y * σ) := by
  classical
  set g := Equiv.swap x y * σ
  set P := cyclePartition σ
  set P' := cyclePartition g
  set Cx := P.part x
  set Cy := P.part y
  have hCx : Cx ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
  have hCyCx : Cy = Cx := (part_eq_of_sameCycle σ h).symm
  have hblock : ∀ C ∈ P.parts, C ≠ Cx → C ∈ P'.parts := by
    intro C hC hCx'
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hC
    have huC : P.part u = C := P.part_eq_of_mem hC hu
    have hux : ¬ σ.SameCycle u x := fun hh => hCx' (by rw [← huC]; exact part_eq_of_sameCycle σ hh)
    have huy : ¬ σ.SameCycle u y := fun hh => hCx' (by rw [← huC]; rw [← hCyCx]; exact part_eq_of_sameCycle σ hh)
    have hgC : ∀ z ∈ C, g z ∈ C := by
      intro z hz
      have hzu : σ.SameCycle u z := by rw [← mem_cyclePartition_part_iff, huC]; exact hz
      have hsz : σ.SameCycle u (σ z) := hzu.trans ⟨1, by simp⟩
      have hmem : σ z ∈ C := by rw [← huC, mem_cyclePartition_part_iff]; exact hsz
      have hne1 : σ z ≠ x := fun hh => hCx' (by rw [← huC]; rw [hh] at hsz; exact part_eq_of_sameCycle σ hsz)
      have hne2 : σ z ≠ y := fun hh => hCx' (by rw [← huC]; rw [hh] at hsz; rw [← hCyCx]; exact part_eq_of_sameCycle σ hsz)
      simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact hmem
    have hpart : P'.part u = C := by
      ext v
      rw [mem_cyclePartition_part_iff]
      constructor
      · intro hgv
        obtain ⟨k, hk⟩ := (show g.SameCycle u v from hgv).exists_nat_pow_eq
        have hmemC : ∀ k : ℕ, (g ^ k) u ∈ C := by
          intro k
          induction k with
          | zero =>
            have : u ∈ C := by rw [← huC]; exact P.mem_part (Finset.mem_univ u)
            simpa using this
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact hgC _ ih
        rw [← hk]; exact hmemC k
      · intro hvC
        have hvu : σ.SameCycle u v := by rw [← mem_cyclePartition_part_iff, huC]; exact hvC
        obtain ⟨k, hk⟩ := hvu.exists_nat_pow_eq
        have hvx : ¬ σ.SameCycle v x := fun hh => hux (hvu.trans hh)
        have hvy : ¬ σ.SameCycle v y := fun hh => huy (hvu.trans hh)
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast, pow_swap_mul_eq σ x y hux huy k, hk]
    exact hpart ▸ P'.part_mem.mpr (Finset.mem_univ u)
  have hpartx_mem : P'.part x ∈ P'.parts := P'.part_mem.mpr (Finset.mem_univ x)
  have hdisj : ∀ C ∈ P.parts, C ≠ Cx → C ≠ P'.part x := by
    intro C hC hCne heq
    have hxP' : x ∈ P'.part x := P'.mem_part (Finset.mem_univ x)
    have hxC : x ∈ C := by rw [heq]; exact hxP'
    exact hCne (by simpa [Cx] using (P.part_eq_of_mem hC hxC).symm)
  have hcard := Finset.card_le_card_of_injOn (fun C : Finset (Fin n) => C)
    (s := P.parts.erase Cx) (t := P'.parts.erase (P'.part x))
    (fun C hC => by
      rw [Finset.mem_coe, Finset.mem_erase] at hC
      exact Finset.mem_erase.mpr ⟨hdisj C hC.2 hC.1, hblock C hC.2 hC.1⟩)
    (fun _ _ _ _ heq => heq)
  rw [Finset.card_erase_of_mem hCx, Finset.card_erase_of_mem hpartx_mem] at hcard
  have hpos : 0 < P.parts.card := Finset.card_pos.mpr ⟨Cx, hCx⟩
  have hpos' : 0 < P'.parts.card := Finset.card_pos.mpr ⟨P'.part x, hpartx_mem⟩
  show P.parts.card ≤ P'.parts.card
  omega

/-- A block of `cyclePartition σ` containing neither `x` nor `y` is a block of
`cyclePartition (swap x y * σ)`. -/
theorem cyclePartition_mem_of_ne_ne (σ : Equiv.Perm (Fin n)) {x y : Fin n} {C : Finset (Fin n)}
    (hC : C ∈ (cyclePartition σ).parts)
    (hCx : C ≠ (cyclePartition σ).part x) (hCy : C ≠ (cyclePartition σ).part y) :
    C ∈ (cyclePartition (Equiv.swap x y * σ)).parts := by
  classical
  set g := Equiv.swap x y * σ
  set P := cyclePartition σ
  set P' := cyclePartition g
  obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hC
  have huC : P.part u = C := P.part_eq_of_mem hC hu
  have hux : ¬ σ.SameCycle u x := fun h =>
    hCx (by rw [← huC]; exact part_eq_of_sameCycle σ h)
  have huy : ¬ σ.SameCycle u y := fun h =>
    hCy (by rw [← huC]; exact part_eq_of_sameCycle σ h)
  have hgC : ∀ z ∈ C, g z ∈ C := by
    intro z hz
    have hzu : σ.SameCycle u z := by
      rw [← mem_cyclePartition_part_iff, huC]; exact hz
    have hsz : σ.SameCycle u (σ z) := hzu.trans ⟨1, by simp⟩
    have hmem : σ z ∈ C := by
      rw [← huC, mem_cyclePartition_part_iff]; exact hsz
    have hne1 : σ z ≠ x := fun h => hCx (by rw [← huC]; rw [h] at hsz; exact part_eq_of_sameCycle σ hsz)
    have hne2 : σ z ≠ y := fun h => hCy (by rw [← huC]; rw [h] at hsz; exact part_eq_of_sameCycle σ hsz)
    simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact hmem
  have hpart : P'.part u = C := by
    ext v
    rw [mem_cyclePartition_part_iff]
    constructor
    · intro hgv
      obtain ⟨k, hk⟩ := (show g.SameCycle u v from hgv).exists_nat_pow_eq
      have hmem : ∀ k : ℕ, (g ^ k) u ∈ C := by
        intro k
        induction k with
        | zero =>
          have : u ∈ C := by rw [← huC]; exact P.mem_part (Finset.mem_univ u)
          simpa using this
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hgC _ ih
      rw [← hk]; exact hmem k
    · intro hvC
      have hvu : σ.SameCycle u v := by
        rw [← mem_cyclePartition_part_iff, huC]; exact hvC
      obtain ⟨k, hk⟩ := hvu.exists_nat_pow_eq
      have hvx : ¬ σ.SameCycle v x := fun h => hux (hvu.trans h)
      have hvy : ¬ σ.SameCycle v y := fun h => huy (hvu.trans h)
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast, pow_swap_mul_eq σ x y hux huy k, hk]
  exact hpart ▸ P'.part_mem.mpr (Finset.mem_univ u)

/-- In the merge case, the cycle partition after multiplying by `swap x y` is obtained by merging
the blocks of `x` and `y`. -/
theorem cyclePartition_swap_mul_merge (σ : Equiv.Perm (Fin n)) {x y : Fin n} (hxy : x ≠ y)
    (h : ¬ σ.SameCycle x y) :
    (cyclePartition (Equiv.swap x y * σ)).parts =
      insert ((cyclePartition σ).part x ∪ (cyclePartition σ).part y)
        (((cyclePartition σ).parts.erase ((cyclePartition σ).part x)).erase
          ((cyclePartition σ).part y)) := by
  classical
  set g := Equiv.swap x y * σ
  set P := cyclePartition σ
  set P' := cyclePartition g
  set Cx := P.part x
  set Cy := P.part y
  have hCx : Cx ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
  have hCy : Cy ∈ P.parts := P.part_mem.mpr (Finset.mem_univ y)
  have hCyne : Cy ≠ Cx := by
    intro heq
    apply h
    have hyCx : y ∈ Cx := by rw [← heq]; exact P.mem_part (Finset.mem_univ y)
    exact (mem_cyclePartition_part_iff σ x y).mp (by simpa [Cx] using hyCx)
  have hCxCy : Cx ∪ Cy ∈ P'.parts := sameCycle_swap_mul_union_mem σ hxy h
  have hpartx' : P'.part x = Cx ∪ Cy :=
    P'.part_eq_of_mem hCxCy (Finset.mem_union_left _ (P.mem_part (Finset.mem_univ x)))
  ext C
  constructor
  · intro hC
    obtain ⟨u, hu⟩ := P'.nonempty_of_mem_parts hC
    have hCu : P'.part u = C := P'.part_eq_of_mem hC hu
    by_cases huS : u ∈ Cx ∪ Cy
    · apply Finset.mem_insert.mpr
      left
      rw [← hCu]
      rcases Finset.mem_union.mp huS with hux | huy
      · have hsu : σ.SameCycle u x := ((mem_cyclePartition_part_iff σ x u).mp hux).symm
        have hgu : g.SameCycle u x := sameCycle_swap_mul_of_sameCycle_left σ hxy h hsu
        have hmem : x ∈ P'.part u := (mem_cyclePartition_part_iff g u x).mpr hgu
        exact (P'.part_eq_of_mem (P'.part_mem.mpr (Finset.mem_univ u)) hmem).symm.trans hpartx'
      · have hsu : σ.SameCycle u y := ((mem_cyclePartition_part_iff σ y u).mp huy).symm
        have hgu : g.SameCycle u x := sameCycle_swap_mul_of_sameCycle_right σ hxy h hsu
        have hmem : x ∈ P'.part u := (mem_cyclePartition_part_iff g u x).mpr hgu
        exact (P'.part_eq_of_mem (P'.part_mem.mpr (Finset.mem_univ u)) hmem).symm.trans hpartx'
    · simp only [Finset.mem_union, not_or] at huS
      have huCx : u ∉ Cx := huS.1
      have huCy : u ∉ Cy := huS.2
      have hPpart : P.part u ∈ P.parts := P.part_mem.mpr (Finset.mem_univ u)
      have hPpart_ne_x : P.part u ≠ Cx := by
        intro heq
        apply huCx
        rw [← heq]; exact P.mem_part (Finset.mem_univ u)
      have hPpart_ne_y : P.part u ≠ Cy := by
        intro heq
        apply huCy
        rw [← heq]; exact P.mem_part (Finset.mem_univ u)
      -- show `C = P.part u`
      have hCP : C = P.part u := by
        rw [← hCu]
        ext v
        rw [mem_cyclePartition_part_iff]
        constructor
        · intro hgv
          have hgC : ∀ z ∈ P.part u, g z ∈ P.part u := by
            intro z hz
            have hzu : σ.SameCycle u z := (mem_cyclePartition_part_iff σ u z).mp hz
            have hsz : σ.SameCycle u (σ z) := hzu.trans ⟨1, by simp⟩
            have hmem : σ z ∈ P.part u := (mem_cyclePartition_part_iff σ u (σ z)).mpr hsz
            have hne1 : σ z ≠ x := fun hh => hPpart_ne_x (by
              rw [← P.part_eq_of_mem hPpart (hh ▸ hmem)])
            have hne2 : σ z ≠ y := fun hh => hPpart_ne_y (by
              rw [← P.part_eq_of_mem hPpart (hh ▸ hmem)])
            simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            exact hmem
          obtain ⟨k, hk⟩ := hgv.exists_nat_pow_eq
          have hmem : ∀ k : ℕ, (g ^ k) u ∈ P.part u := by
            intro k
            induction k with
            | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using P.mem_part (Finset.mem_univ u)
            | succ k ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              exact hgC _ ih
          rw [← hk]; exact hmem k
        · intro hv
          have hvu : σ.SameCycle u v := (mem_cyclePartition_part_iff σ u v).mp hv
          obtain ⟨k, hk⟩ := hvu.exists_nat_pow_eq
          have hux : ¬ σ.SameCycle u x := fun hh => huCx (by
            have hxmem : x ∈ P.part u := (mem_cyclePartition_part_iff σ u x).mpr hh
            have heq : P.part x = P.part u := P.part_eq_of_mem hPpart hxmem
            show u ∈ P.part x
            rw [heq]; exact P.mem_part (Finset.mem_univ u))
          have huy : ¬ σ.SameCycle u y := fun hh => huCy (by
            have hymem : y ∈ P.part u := (mem_cyclePartition_part_iff σ u y).mpr hh
            have heq : P.part y = P.part u := P.part_eq_of_mem hPpart hymem
            show u ∈ P.part y
            rw [heq]; exact P.mem_part (Finset.mem_univ u))
          refine ⟨(k : ℤ), ?_⟩
          rw [zpow_natCast, pow_swap_mul_eq σ x y hux huy k, hk]
      rw [hCP]
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hPpart_ne_y, Finset.mem_erase.mpr ⟨hPpart_ne_x, hPpart⟩⟩)
  · intro hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hCxCy
    · rw [Finset.mem_erase, Finset.mem_erase] at hC
      exact cyclePartition_mem_of_ne_ne σ hC.2.2 hC.2.1 hC.1



/-- Multiplying a list of swaps on the left increases the cycle defect by at most its length. -/
theorem defect_mul_reverse_prod_le (l : List (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
    (hswaps : ∀ τ ∈ l, τ.IsSwap) :
    n - numCycles (l.reverse.prod * σ) ≤ (n - numCycles σ) + l.length := by
  induction l using List.reverseRecOn generalizing σ with
  | nil => simp
  | append_singleton l τ ih =>
    have hswaps' : ∀ ρ ∈ l, ρ.IsSwap := fun ρ hρ => hswaps ρ (by simp [hρ])
    have hτ : τ.IsSwap := hswaps τ (by simp)
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.prod_cons,
      List.length_append, List.length_singleton]
    obtain ⟨x, y, hxy, rfl⟩ := hτ
    rw [mul_assoc]
    have hstep := numCycles_le_swap_mul_add_one (l.reverse.prod * σ) hxy
    have hih := ih σ hswaps'
    set a := numCycles (Equiv.swap x y * (l.reverse.prod * σ))
    set b := numCycles (l.reverse.prod * σ)
    set c := numCycles σ
    change n - a ≤ n - c + (l.length + 1)
    have hstep' : b ≤ a + 1 := by simpa [a, b] using hstep
    have hih' : n - b ≤ n - c + l.length := by simpa [b, c] using hih
    have hb : b ≤ n := by simpa [b] using numCycles_le (l.reverse.prod * σ)
    have hc : c ≤ n := by simpa [c] using numCycles_le σ
    omega

/-- The cycle defect of a prefix product is at most the prefix length. -/
theorem defect_partialProduct_le (F : Factorization n) {k : ℕ} (hk : k ≤ n - 1) :
    n - numCycles (partialProduct F k) ≤ k := by
  have h := defect_mul_reverse_prod_le (F.1.1.take k) 1
    (fun τ hτ => F.2.1 τ (List.mem_of_mem_take hτ))
  rw [mul_one, numCycles_one n] at h
  rw [List.length_take] at h
  have hlen := factorization_length F
  rw [min_eq_left (by omega : k ≤ F.1.1.length)] at h
  simpa [partialProduct] using h

/-- The number of cycles of the `k`-th partial product is `n - k`. -/
theorem numCycles_partialProduct (F : Factorization n) {k : ℕ} (hk : k ≤ n - 1) :
    numCycles (partialProduct F k) = n - k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [partialProduct_zero, numCycles_one]
  · have h1 : n - numCycles (partialProduct F k) ≤ k := defect_partialProduct_le F hk
    have hd := defect_mul_reverse_prod_le (F.1.1.drop k) (partialProduct F k)
      (fun τ hτ => F.2.1 τ (List.mem_of_mem_drop hτ))
    have hprod : (F.1.1.drop k).reverse.prod * partialProduct F k = finRotate n := by
      unfold partialProduct
      rw [← List.prod_append, ← List.reverse_append, List.take_append_drop, F.2.2]
    rw [hprod] at hd
    have hlen : (F.1.1.drop k).length = n - 1 - k := by
      rw [List.length_drop, factorization_length F]
    rw [hlen, numCycles_finRotate hn] at hd
    set a := numCycles (partialProduct F k)
    have h1' : n - a ≤ k := by simpa [a] using h1
    change n - 1 ≤ (n - a) + (n - 1 - k) at hd
    change a = n - k
    have ha : a ≤ n := by simpa [a] using numCycles_le (partialProduct F k)
    omega

/-! ### The cyclic successor on a block of a partition -/

/-- The cyclic successor of `x` in the finite set `C`, following the increasing order. -/
noncomputable def nextIn (C : Finset (Fin n)) (x : Fin n) (hx : x ∈ C) : Fin n :=
  (C.sort (· ≤ ·)).next x (by simpa using hx)

theorem nextIn_mem (C : Finset (Fin n)) (x : Fin n) (hx : x ∈ C) : nextIn C x hx ∈ C := by
  unfold nextIn
  have hmem : (C.sort (· ≤ ·)).next x (by simpa using hx) ∈ C.sort (· ≤ ·) :=
    List.next_mem (C.sort (· ≤ ·)) x (by simpa using hx)
  simpa using hmem

/-- For `x < y` in `C`, the index of `x` in the sorted list precedes that of `y`. -/
theorem idxOf_sort_lt (C : Finset (Fin n)) {x y : Fin n} (hx : x ∈ C) (hy : y ∈ C) (hxy : x < y) :
    (C.sort (· ≤ ·)).idxOf x < (C.sort (· ≤ ·)).idxOf y := by
  classical
  set l := C.sort (· ≤ ·)
  have hxs : x ∈ l := by simpa [l] using hx
  have hys : y ∈ l := by simpa [l] using hy
  have hix : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hxs
  have hiy : l.idxOf y < l.length := List.idxOf_lt_length_of_mem hys
  have hlx : l[l.idxOf x] = x := List.getElem_idxOf hix
  have hly : l[l.idxOf y] = y := List.getElem_idxOf hiy
  have hsorted : l.SortedLE := (C.sortedLT_sort).sortedLE
  by_contra h
  have hle : l.idxOf y ≤ l.idxOf x := le_of_not_gt h
  have hbound := hsorted.getElem_le_getElem_of_le (i := l.idxOf y) (j := l.idxOf x) (hi := hiy) (hj := hix) hle
  rw [hlx, hly] at hbound
  exact not_lt_of_ge hbound hxy

/-- If `y ∈ C` and `x < y`, then `nextIn C x ≤ y`. -/
theorem nextIn_le_of_lt (C : Finset (Fin n)) {x y : Fin n} (hx : x ∈ C) (hy : y ∈ C) (hxy : x < y) :
    nextIn C x hx ≤ y := by
  classical
  set l := C.sort (· ≤ ·)
  have hl : l.Nodup := Finset.sort_nodup C (· ≤ ·)
  have hxs : x ∈ l := by simpa [l] using hx
  have hiy : l.idxOf y < l.length := List.idxOf_lt_length_of_mem (by simpa [l] using hy)
  have hly : l[l.idxOf y] = y := List.getElem_idxOf hiy
  have hixy := idxOf_sort_lt C hx hy hxy
  have hsorted : l.SortedLE := (C.sortedLT_sort).sortedLE
  unfold nextIn
  rw [List.next_eq_getElem hxs]
  have hpos : l.idxOf x + 1 < l.length := lt_of_le_of_lt (Nat.succ_le_of_lt hixy) hiy
  simp only [Nat.mod_eq_of_lt hpos]
  have hbound := hsorted.getElem_le_getElem_of_le (i := l.idxOf x + 1) (j := l.idxOf y)
    (hi := hpos) (hj := hiy) (Nat.succ_le_of_lt hixy)
  rw [hly] at hbound
  exact hbound

/-- If some element of `C` is larger than `x`, then `x < nextIn C x`. -/
theorem lt_nextIn_of_exists (C : Finset (Fin n)) {x : Fin n} (hx : x ∈ C)
    (h : ∃ y ∈ C, x < y) : x < nextIn C x hx := by
  classical
  set l := C.sort (· ≤ ·)
  have hl : l.Nodup := Finset.sort_nodup C (· ≤ ·)
  have hxs : x ∈ l := by simpa [l] using hx
  have hix : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hxs
  have hlx : l[l.idxOf x] = x := List.getElem_idxOf hix
  have hsorted : l.SortedLT := C.sortedLT_sort
  unfold nextIn
  rw [List.next_eq_getElem hxs]
  by_cases hlast : l.idxOf x + 1 < l.length
  · simp only [Nat.mod_eq_of_lt hlast]
    have := hsorted.getElem_lt_getElem_of_lt (i := l.idxOf x) (j := l.idxOf x + 1)
      (hi := hix) (hj := hlast) (Nat.lt_succ_self _)
    rwa [hlx] at this
  · exfalso
    obtain ⟨y, hy, hxy⟩ := h
    have hiy : l.idxOf y < l.length := List.idxOf_lt_length_of_mem (by simpa [l] using hy)
    have hixy : l.idxOf x < l.idxOf y := idxOf_sort_lt C hx hy hxy
    have : l.idxOf x + 1 = l.length := by omega
    omega

/-- The minimum of a nonempty finite set. -/
theorem min_le_of_mem (C : Finset (Fin n)) {x z : Fin n} (hx : x ∈ C) (hz : z ∈ C) :
    C.min' ⟨x, hx⟩ ≤ z :=
  C.min'_le z hz

/-- If `x` is the maximum of `C`, then `nextIn C x` is the minimum of `C`. -/
theorem nextIn_eq_min_of_max (C : Finset (Fin n)) {x : Fin n} (hx : x ∈ C)
    (hmax : ∀ y ∈ C, ¬ x < y) : nextIn C x hx = C.min' ⟨x, hx⟩ := by
  classical
  set l := C.sort (· ≤ ·)
  have hl : l.Nodup := Finset.sort_nodup C (· ≤ ·)
  have hxs : x ∈ l := by simpa [l] using hx
  have hix : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hxs
  have hlx : l[l.idxOf x] = x := List.getElem_idxOf hix
  have hsorted : l.SortedLE := (C.sortedLT_sort).sortedLE
  have hlast : l.idxOf x + 1 = l.length := by
    by_contra hne
    have hlt : l.idxOf x + 1 < l.length := by omega
    have hmemC : l[l.idxOf x + 1]'hlt ∈ C := by
      have := List.get_mem l ⟨l.idxOf x + 1, hlt⟩
      rw [List.get_eq_getElem] at this
      exact (Finset.mem_sort (s := C) (r := (· ≤ ·))).mp (by simp [l])
    have := (C.sortedLT_sort).getElem_lt_getElem_of_lt (i := l.idxOf x) (j := l.idxOf x + 1)
      (hi := hix) (hj := hlt) (Nat.lt_succ_self _)
    rw [hlx] at this
    exact hmax _ hmemC this
  have hne : l ≠ [] := List.ne_nil_of_mem hxs
  unfold nextIn
  rw [List.next_eq_getElem hxs]
  have hmod : (l.idxOf x + 1) % l.length = 0 := by rw [hlast, Nat.mod_self]
  have hlen : 0 < l.length := by omega
  have h0 : l[0]'hlen = C.min' ⟨x, hx⟩ := by
    apply le_antisymm
    · have hminC : C.min' ⟨x, hx⟩ ∈ C := C.min'_mem ⟨x, hx⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp
        ((Finset.mem_sort (s := C) (r := (· ≤ ·))).mpr hminC)
      rw [← hjeq]
      exact hsorted.getElem_le_getElem_of_le (i := 0) (j := j) (hi := hlen) (hj := hj) (Nat.zero_le j)
    · have h0C : l[0]'hlen ∈ C := by
        have := List.get_mem l ⟨0, hlen⟩
        rw [List.get_eq_getElem] at this
        exact (Finset.mem_sort (s := C) (r := (· ≤ ·))).mp (by simp [l])
      exact C.min'_le _ h0C
  rw [← h0]
  rw [hl.getElem_inj_iff]
  exact hmod

/-- No element of `C` lies strictly between `x` and `nextIn C x` in the cycle order. -/
theorem nextIn_no_between (C : Finset (Fin n)) {x z : Fin n} (hx : x ∈ C) (hz : z ∈ C)
    (_hne : z ≠ x) : ¬ (x < z ∧ z < nextIn C x hx) ∧
      ¬ (nextIn C x hx ≤ x ∧ (x < z ∨ z < nextIn C x hx)) := by
  constructor
  · rintro ⟨hxz, hzn⟩
    exact not_lt_of_ge (nextIn_le_of_lt C hx hz hxz) hzn
  · rintro ⟨hwrap, hzcase⟩
    have hmax : ∀ y ∈ C, ¬ x < y := by
      intro y hy hxy
      have := lt_nextIn_of_exists C hx ⟨y, hy, hxy⟩
      omega
    have hmin := nextIn_eq_min_of_max C hx hmax
    rcases hzcase with hxz | hzn
    · exact hmax z hz hxz
    · rw [hmin] at hzn
      exact not_lt_of_ge (min_le_of_mem C hx hz) hzn

/-- If `x ∈ C` and `x` is not the maximum of `C`, then `x < nextIn C x`. -/
theorem lt_nextIn_of_not_max (C : Finset (Fin n)) {x : Fin n} (hx : x ∈ C)
    (h : ∃ y ∈ C, x < y) : x < nextIn C x hx :=
  lt_nextIn_of_exists C hx h



/-! ### The increasing cycle permutation on blocks -/

/-- A product of form permutations of pairwise disjoint lists fixes points outside all of them. -/
theorem prod_formPerm_apply_of_notMem (L : List (List (Fin n))) (x : Fin n)
    (h : ∀ D ∈ L, x ∉ D) : (L.map List.formPerm).prod x = x := by
  induction L with
  | nil => simp
  | cons D L ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [ih (fun E hE => h E (by simp [hE])), List.formPerm_apply_of_notMem (h D (by simp))]

/-- A product of form permutations of pairwise disjoint lists acts as the factor containing `x`. -/
theorem prod_formPerm_apply_of_mem (L : List (List (Fin n)))
    (hdisj : L.Pairwise List.Disjoint) (hnd : ∀ l ∈ L, l.Nodup)
    {C : List (Fin n)} (hC : C ∈ L) {x : Fin n} (hx : x ∈ C) :
    (L.map List.formPerm).prod x = C.formPerm x := by
  induction L with
  | nil => simp at hC
  | cons D L ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hC with rfl | hC'
    · rw [prod_formPerm_apply_of_notMem L x (fun E hE =>
        List.disjoint_left.mp ((List.pairwise_cons.mp hdisj).1 E hE) hx)]
    · have hDL : List.Disjoint D C := (List.pairwise_cons.mp hdisj).1 C hC'
      have hxD : x ∉ D := fun h => List.disjoint_left.mp hDL h hx
      have hprod : (L.map List.formPerm).prod x = C.formPerm x :=
        ih (List.pairwise_cons.mp hdisj).2 (fun l hl => hnd l (by simp [hl])) hC' 
      rw [hprod, List.formPerm_apply_of_notMem]
      intro hmem
      exact List.disjoint_left.mp hDL hmem (List.formPerm_apply_mem_of_mem hx)

theorem pairwise_disjoint_sort_blocks (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (Q.parts.toList.map fun B => B.sort (· ≤ ·)).Pairwise List.Disjoint := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ Q.parts.nodup_toList
  intro B C hB hC hBC
  rw [List.disjoint_left]
  intro z hzB hzC
  rw [Finset.mem_sort] at hzB hzC
  exact Finset.disjoint_left.mp (Q.disjoint (Finset.mem_toList.mp hB) (Finset.mem_toList.mp hC) hBC)
    hzB hzC

/-- On a block of `Q`, `increasingCyclePerm Q` acts as the cyclic successor in sorted order. -/
theorem increasingCyclePerm_apply_of_mem (Q : Finpartition (Finset.univ : Finset (Fin n)))
    {C : Finset (Fin n)} (hC : C ∈ Q.parts) {x : Fin n} (hx : x ∈ C) :
    increasingCyclePerm Q x = nextIn C x hx := by
  classical
  unfold increasingCyclePerm
  change (Q.parts.toList.map (List.formPerm ∘ fun B : Finset (Fin n) => B.sort (· ≤ ·))).prod x =
    nextIn C x hx
  rw [← List.map_map]
  rw [prod_formPerm_apply_of_mem (Q.parts.toList.map fun B => B.sort (· ≤ ·))
    (pairwise_disjoint_sort_blocks Q) (fun l hl => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hl
      exact Finset.sort_nodup B (· ≤ ·))
    (C := C.sort (· ≤ ·)) (by exact List.mem_map.mpr ⟨C, Finset.mem_toList.mpr hC, rfl⟩)
    (by simpa using hx)]
  unfold nextIn
  exact List.formPerm_apply_mem_eq_next (Finset.sort_nodup C (· ≤ ·)) x (by simpa using hx)



/-! ### Cyclic gaps of a finite set -/

/-- The open cyclic interval from `a` to `b` (following the increasing order on `Fin n`). -/
def cyclicGap (a b : Fin n) : Set (Fin n) :=
  if a < b then {z | a < z ∧ z < b} else {z | a < z ∨ z < b}

theorem nextIn_not_mem_cyclicGap (C : Finset (Fin n)) {z w : Fin n} (hz : z ∈ C) (hw : w ∈ C) :
    w ∉ cyclicGap z (nextIn C z hz) := by
  unfold cyclicGap
  split_ifs with hlt
  · intro hmem
    rw [Set.mem_ofPred_eq] at hmem
    exact not_lt_of_ge (nextIn_le_of_lt C hz hw hmem.1) hmem.2
  · intro hmem
    rw [Set.mem_ofPred_eq] at hmem
    have hmax : ∀ y ∈ C, ¬ z < y := fun y hy hzy =>
      absurd (lt_nextIn_of_exists C hz ⟨y, hy, hzy⟩) hlt
    rcases hmem with hzw | hwnext
    · exact hmax w hw hzw
    · have hmin := nextIn_eq_min_of_max C hz hmax
      have hle := min_le_of_mem C hz hw
      omega

/-- Every point outside a nonempty finite set lies in one of its cyclic gaps. -/
theorem exists_mem_cyclicGap (C : Finset (Fin n)) (hne : C.Nonempty) {b : Fin n} (hb : b ∉ C) :
    ∃ z : Fin n, ∃ hz : z ∈ C, b ∈ cyclicGap z (nextIn C z hz) := by
  classical
  by_cases h : ∃ a ∈ C, a < b
  · let S := C.filter (fun a => a < b)
    have hS : S.Nonempty := by
      obtain ⟨a, ha, hab⟩ := h
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
    have hzS : S.max' hS ∈ S := S.max'_mem hS
    have hzC : S.max' hS ∈ C := (Finset.mem_filter.mp hzS).1
    have hzb : S.max' hS < b := (Finset.mem_filter.mp hzS).2
    refine ⟨S.max' hS, hzC, ?_⟩
    by_cases hzn : S.max' hS < nextIn C (S.max' hS) hzC
    · unfold cyclicGap
      simp only [hzn, ↓reduceIte]
      refine ⟨hzb, ?_⟩
      by_contra hnb
      push Not at hnb
      have hlt : nextIn C (S.max' hS) hzC < b :=
        lt_of_le_of_ne hnb (fun heq => hb (heq ▸ nextIn_mem C _ hzC))
      have hmemS : nextIn C (S.max' hS) hzC ∈ S :=
        Finset.mem_filter.mpr ⟨nextIn_mem C _ hzC, hlt⟩
      exact not_lt_of_ge (S.le_max' _ hmemS) hzn
    · unfold cyclicGap
      simp only [hzn, ↓reduceIte]
      exact Or.inl hzb
  · push Not at h
    have hbC : ∀ a ∈ C, b < a := fun a ha => lt_of_le_of_ne (h a ha) (fun heq => hb (heq ▸ ha))
    refine ⟨C.max' hne, C.max'_mem hne, ?_⟩
    have hmax : ∀ y ∈ C, ¬ C.max' hne < y := fun y hy hzy =>
      not_lt_of_ge (C.le_max' y hy) hzy
    have hmin := nextIn_eq_min_of_max C (C.max'_mem hne) hmax
    have hbmin : b < C.min' hne := by
      have := C.min'_mem hne
      exact hbC _ this
    have hnot : ¬ C.max' hne < nextIn C (C.max' hne) (C.max'_mem hne) := by
      rw [hmin]; exact not_lt_of_ge (C.le_max' _ (C.min'_mem hne))
    unfold cyclicGap
    simp only [hnot, ↓reduceIte]
    exact Or.inr (by rw [hmin]; exact hbmin)



/-- Compatibility of the cycle partition of a prefix product with the chord of the next swap. -/
theorem compatibility_of_swap (σ : Equiv.Perm (Fin n)) {x y : Fin n} (hxy : x < y)
    (hσ : increasingCyclePerm (cyclePartition σ) = σ)
    (hσ' : increasingCyclePerm (cyclePartition (Equiv.swap x y * σ)) = Equiv.swap x y * σ)
    (hnc' : IsNonCrossing (cyclePartition (Equiv.swap x y * σ)))
    (hAB : (cyclePartition σ).part x ≠ (cyclePartition σ).part y) :
    (∀ j ∈ (cyclePartition σ).part x, x ≤ j ∧ j < y) ∧
      (∀ j ∈ (cyclePartition σ).part y, j < x ∨ y ≤ j) ∧
      ∀ C ∈ (cyclePartition σ).parts,
        (∀ j ∈ C, x ≤ j ∧ j < y) ∨ (∀ j ∈ C, j < x ∨ y ≤ j) := by
  classical
  set P := cyclePartition σ
  set g := Equiv.swap x y * σ
  set P' := cyclePartition g
  set A := P.part x
  set B := P.part y
  set C := A ∪ B
  have hA : A ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
  have hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ y)
  have hnotSame : ¬ σ.SameCycle x y := fun h => hAB (part_eq_of_sameCycle σ h)
  have hCmem : C ∈ P'.parts := sameCycle_swap_mul_union_mem σ hxy.ne hnotSame
  have hσA : ∀ {z : Fin n} (hz : z ∈ A), σ z = nextIn A z hz := by
    intro z hz
    rw [← hσ]
    exact increasingCyclePerm_apply_of_mem P hA hz
  have hσB : ∀ {z : Fin n} (hz : z ∈ B), σ z = nextIn B z hz := by
    intro z hz
    rw [← hσ]
    exact increasingCyclePerm_apply_of_mem P hB hz
  have hgC : ∀ {z : Fin n} (hz : z ∈ C), g z = nextIn C z hz := by
    intro z hz
    rw [← hσ']
    exact increasingCyclePerm_apply_of_mem P' hCmem hz
  set u := σ.symm x
  set v := σ.symm y
  have hσu : σ u = x := by simp [u]
  have hσv : σ v = y := by simp [v]
  have huA : u ∈ A := by
    have hmem : x ∈ P.part u := (mem_cyclePartition_part_iff σ u x).mpr ⟨1, by simp [hσu]⟩
    have heq : P.part x = P.part u := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ u)) hmem
    show u ∈ P.part x
    rw [heq]; exact P.mem_part (Finset.mem_univ u)
  have hvB : v ∈ B := by
    have hmem : y ∈ P.part v := (mem_cyclePartition_part_iff σ v y).mpr ⟨1, by simp [hσv]⟩
    have heq : P.part y = P.part v := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ v)) hmem
    show v ∈ P.part y
    rw [heq]; exact P.mem_part (Finset.mem_univ v)
  have hnextAu : nextIn A u huA = x := by rw [← hσA huA, hσu]
  have hnextBv : nextIn B v hvB = y := by rw [← hσB hvB, hσv]
  have hnextCu : nextIn C u (Finset.mem_union_left B huA) = y := by
    rw [← hgC (Finset.mem_union_left B huA)]
    show Equiv.swap x y (σ u) = y
    rw [hσu]; exact Equiv.swap_apply_left x y
  have hnextCv : nextIn C v (Finset.mem_union_right A hvB) = x := by
    rw [← hgC (Finset.mem_union_right A hvB)]
    show Equiv.swap x y (σ v) = x
    rw [hσv]; exact Equiv.swap_apply_right x y
  have hnextCA : ∀ {z : Fin n} (hz : z ∈ A), z ≠ u →
      nextIn C z (Finset.mem_union_left B hz) = nextIn A z hz := by
    intro z hz hzu
    have hzA : σ z ∈ A := by
      rw [hσA hz]; exact nextIn_mem A z hz
    have hzx : σ z ≠ x := fun h => hzu (σ.injective (h.trans hσu.symm))
    have hzy : σ z ≠ y := fun h => by
      have hyB : y ∈ B := P.mem_part (Finset.mem_univ y)
      rw [h] at hzA
      exact Finset.disjoint_left.mp (P.disjoint hA hB hAB) hzA hyB
    have hgz : g z = σ z := by
      show Equiv.swap x y (σ z) = σ z
      exact Equiv.swap_apply_of_ne_of_ne hzx hzy
    have h1 : g z = nextIn C z (Finset.mem_union_left B hz) := hgC (Finset.mem_union_left B hz)
    rw [← h1, hgz, hσA hz]
  have hnextCB : ∀ {z : Fin n} (hz : z ∈ B), z ≠ v →
      nextIn C z (Finset.mem_union_right A hz) = nextIn B z hz := by
    intro z hz hzv
    have hzB : σ z ∈ B := by
      rw [hσB hz]; exact nextIn_mem B z hz
    have hzy : σ z ≠ y := fun h => hzv (σ.injective (h.trans hσv.symm))
    have hzx : σ z ≠ x := fun h => by
      have hxB : x ∈ A := P.mem_part (Finset.mem_univ x)
      rw [h] at hzB
      exact Finset.disjoint_left.mp (P.disjoint hA hB hAB) hxB hzB
    have hgz : g z = σ z := by
      show Equiv.swap x y (σ z) = σ z
      exact Equiv.swap_apply_of_ne_of_ne hzx hzy
    have h1 : g z = nextIn C z (Finset.mem_union_right A hz) := hgC (Finset.mem_union_right A hz)
    rw [← h1, hgz, hσB hz]
  -- `B` lies in the cyclic gap from `u` to `x`
  have hBgap : ∀ b ∈ B, b ∈ cyclicGap u x := by
    intro b hb
    have hbA : b ∉ A := by
      intro hba
      exact Finset.disjoint_left.mp (P.disjoint hA hB hAB) hba hb
    obtain ⟨z, hzA, hbgap⟩ := exists_mem_cyclicGap A ⟨u, huA⟩ hbA
    by_cases hzu : z = u
    · subst hzu
      rwa [hnextAu] at hbgap
    · have hnext := hnextCA hzA hzu
      have hbC : b ∈ C := Finset.mem_union_right A hb
      exact absurd (hnext ▸ hbgap)
        (nextIn_not_mem_cyclicGap C (Finset.mem_union_left B hzA) hbC)
  -- `A` lies in the cyclic gap from `v` to `y`
  have hAgap : ∀ a ∈ A, a ∈ cyclicGap v y := by
    intro a ha
    have haB : a ∉ B := by
      intro hab
      exact Finset.disjoint_left.mp (P.disjoint hA hB hAB) ha hab
    obtain ⟨z, hzB, hzgap⟩ := exists_mem_cyclicGap B ⟨v, hvB⟩ haB
    by_cases hzv : z = v
    · subst hzv
      rwa [hnextBv] at hzgap
    · have hnext := hnextCB hzB hzv
      have haC : a ∈ C := Finset.mem_union_left B ha
      exact absurd (hnext ▸ hzgap)
        (nextIn_not_mem_cyclicGap C (Finset.mem_union_right A hzB) haC)
  have hyB : y ∈ B := P.mem_part (Finset.mem_univ y)
  have hygap := hBgap y hyB
  have hxgu : x ≤ u := by
    by_contra hux
    have hux' : u < x := lt_of_not_ge hux
    unfold cyclicGap at hygap
    simp only [hux', ↓reduceIte] at hygap
    exact absurd hygap.2 (not_lt_of_ge (le_of_lt hxy))
  have huy : u < y := by
    unfold cyclicGap at hygap
    simp only [not_lt.mpr hxgu, ↓reduceIte] at hygap
    rcases hygap with h | h
    · exact h
    · exact absurd h (not_lt_of_ge (le_of_lt hxy))
  have hA_sub : ∀ a ∈ A, x ≤ a ∧ a < y := by
    intro a ha
    have hnotgap := nextIn_not_mem_cyclicGap A huA ha
    rw [hnextAu] at hnotgap
    unfold cyclicGap at hnotgap
    simp only [not_lt.mpr hxgu, ↓reduceIte] at hnotgap
    rw [Set.mem_ofPred_eq, not_or, not_lt] at hnotgap
    exact ⟨le_of_not_gt hnotgap.2, lt_of_le_of_lt hnotgap.1 huy⟩
  have hxB : x ∈ A := P.mem_part (Finset.mem_univ x)
  have vxy : v < x ∨ y ≤ v := by
    have hvgap := hAgap x hxB
    unfold cyclicGap at hvgap
    by_cases hvy : v < y
    · simp only [hvy, ↓reduceIte] at hvgap
      exact Or.inl hvgap.1
    · simp only [hvy, ↓reduceIte] at hvgap
      exact Or.inr (le_of_not_gt hvy)
  have hB_sub : ∀ b ∈ B, b < x ∨ y ≤ b := by
    intro b hb
    have hnotgap := nextIn_not_mem_cyclicGap B hvB hb
    rw [hnextBv] at hnotgap
    unfold cyclicGap at hnotgap
    rcases vxy with hvx | hyv
    · have hvy : v < y := lt_trans hvx hxy
      simp only [hvy, ↓reduceIte] at hnotgap
      rw [Set.mem_ofPred_eq, not_and, not_lt] at hnotgap
      by_cases hbx : b < x
      · exact Or.inl hbx
      · exact Or.inr (hnotgap (lt_of_lt_of_le hvx (le_of_not_gt hbx)))
    · have hvy : ¬ v < y := not_lt_of_ge hyv
      simp only [hvy, ↓reduceIte] at hnotgap
      rw [Set.mem_ofPred_eq, not_or, not_lt] at hnotgap
      exact Or.inr (le_of_not_gt hnotgap.2)
  refine ⟨hA_sub, hB_sub, ?_⟩
  intro D hD
  by_cases hDA : D = A
  · subst hDA; exact Or.inl hA_sub
  by_cases hDB : D = B
  · subst hDB; exact Or.inr hB_sub
  by_cases hDin : ∀ j ∈ D, x ≤ j ∧ j < y
  · exact Or.inl hDin
  right
  by_contra hDout
  obtain ⟨z, hzD, hzout⟩ : ∃ z ∈ D, ¬(x ≤ z ∧ z < y) := by
    by_contra h
    push Not at h
    exact hDin h
  obtain ⟨z', hz'D, hzin⟩ : ∃ z' ∈ D, ¬(z' < x ∨ y ≤ z') := by
    by_contra h
    push Not at h
    exact hDout h
  have hzout' : z < x ∨ y ≤ z := by
    by_cases h1 : x ≤ z
    · by_cases h2 : z < y
      · exact absurd ⟨h1, h2⟩ hzout
      · exact Or.inr (le_of_not_gt h2)
    · exact Or.inl (lt_of_not_ge h1)
  have hzin' : x ≤ z' ∧ z' < y := by
    rw [not_or, not_lt, not_le] at hzin
    exact ⟨hzin.1, hzin.2⟩
  have hDmem : D ∈ P'.parts := cyclePartition_mem_of_ne_ne σ hD hDA hDB
  have hxC : x ∈ C := Finset.mem_union_left B (P.mem_part (Finset.mem_univ x))
  have hyC : y ∈ C := Finset.mem_union_right A (P.mem_part (Finset.mem_univ y))
  have hDC : D ≠ C := by
    intro hDC
    have hxC' : x ∈ D := by rw [hDC]; exact Finset.mem_union_left _ (P.mem_part (Finset.mem_univ x))
    exact hDA (P.part_eq_of_mem hD hxC').symm
  have hxz' : x < z' := lt_of_le_of_ne hzin'.1 (fun h => hDA (by
    have hxD : x ∈ D := h.symm ▸ hz'D
    exact (P.part_eq_of_mem hD hxD).symm))
  rcases hzout' with hzx | hyz
  · -- `z < x < z' < y`
    have := hnc' D hDmem C hCmem z x z' y hzx hxz' hzin'.2 hzD hz'D hxC hyC
    exact hDC this
  · -- `x < z' < y < z`
    have hyz' : y < z := lt_of_le_of_ne (by exact hyz) (fun h => hDB (by
      have hyD : y ∈ D := h.symm ▸ hzD
      exact (P.part_eq_of_mem hD hyD).symm))
    have := hnc' C hCmem D hDmem x z' y z hxz' hzin'.2 hyz' hxC hyC hz'D hzD
    exact hDC this.symm



/-- A swap can be written as `swap a b` with `a < b`. -/
theorem isSwap_iff_exists_lt {σ : Equiv.Perm (Fin n)} :
    σ.IsSwap ↔ ∃ a b : Fin n, a < b ∧ σ = Equiv.swap a b := by
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, rfl⟩
    · exact ⟨y, x, h, Equiv.swap_comm x y⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a, b, hab.ne, rfl⟩

/-- The left and right endpoints of a swap, in increasing order, from a proof that it is a swap. -/
noncomputable def swapPair (σ : Equiv.Perm (Fin n)) (hσ : σ.IsSwap) : Fin n × Fin n :=
  (Classical.choose ((isSwap_iff_exists_lt (n := n) (σ := σ)).mp hσ),
    Classical.choose (Classical.choose_spec ((isSwap_iff_exists_lt (n := n) (σ := σ)).mp hσ)))

theorem swapPair_spec {σ : Equiv.Perm (Fin n)} (hσ : σ.IsSwap) :
    (swapPair σ hσ).1 < (swapPair σ hσ).2 ∧
      σ = Equiv.swap (swapPair σ hσ).1 (swapPair σ hσ).2 :=
  Classical.choose_spec (Classical.choose_spec
    ((isSwap_iff_exists_lt (n := n) (σ := σ)).mp hσ))

/-- The interval `[a, b)` of arcs. -/
def intervalF (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => a ≤ j ∧ j < b

/-- The complement of the interval `[a, b)`. -/
def intervalFC (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j < a ∨ b ≤ j

@[simp] theorem mem_intervalF {a b j : Fin n} : j ∈ intervalF a b ↔ a ≤ j ∧ j < b := by
  simp [intervalF]

@[simp] theorem mem_intervalFC {a b j : Fin n} : j ∈ intervalFC a b ↔ j < a ∨ b ≤ j := by
  simp [intervalFC]

theorem intervalF_disjoint_intervalFC (a b : Fin n) :
    Disjoint (intervalF a b) (intervalFC a b) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  simp only [mem_intervalF] at hj1
  simp only [mem_intervalFC] at hj2
  omega

theorem union_intervalF_intervalFC (a b : Fin n) :
    intervalF a b ∪ intervalFC a b = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_intervalF, mem_intervalFC, Finset.mem_univ, iff_true]
  by_cases h1 : a ≤ j <;> by_cases h2 : j < b
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr (le_of_not_gt h2))
  · exact Or.inr (Or.inl (lt_of_not_ge h1))
  · exact Or.inr (Or.inr (le_of_not_gt h2))

theorem increasingCyclePerm_partialProduct {n : ℕ} (F : Factorization n) (k : ℕ) :
    increasingCyclePerm (cyclePartition (partialProduct F k)) = partialProduct F k :=
  increasingCyclePerm_cyclePartition (isGeodesic_prefixProduct n k F)

theorem isNonCrossing_cyclePartition_partialProduct {n : ℕ} (F : Factorization n) (k : ℕ) :
    IsNonCrossing (cyclePartition (partialProduct F k)) :=
  isNonCrossing_cyclePartition_of_isGeodesic (isGeodesic_prefixProduct n k F)

theorem parts_ne_of_swap {n : ℕ} (F : Factorization n) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) {x y : Fin n}
    (hτ : transposition F k = Equiv.swap x y) :
    (cyclePartition (partialProduct F (k - 1))).part x ≠
      (cyclePartition (partialProduct F (k - 1))).part y := by
  classical
  have hxy : x ≠ y := by
    intro h; subst h
    have hsw := transposition_mem F hk1 hk2
    rw [hτ, Equiv.swap_self] at hsw
    obtain ⟨a, b, hab, h⟩ := hsw
    have := congrArg (fun σ : Equiv.Perm (Fin n) => σ a) h
    simp at this
    exact hab this
  intro heq
  have hsame : (partialProduct F (k - 1)).SameCycle x y := by
    have hmem : y ∈ (cyclePartition (partialProduct F (k - 1))).part x := by
      rw [heq]; exact (cyclePartition (partialProduct F (k - 1))).mem_part (Finset.mem_univ y)
    exact (mem_cyclePartition_part_iff _ x y).mp hmem
  have hPk : partialProduct F k =
      Equiv.swap x y * partialProduct F (k - 1) := by
    have hsucc := partialProduct_succ F (k := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, hτ] at hsucc
    exact hsucc
  have hle := numCycles_le_swap_mul_of_sameCycle (partialProduct F (k - 1)) hxy hsame
  rw [← hPk, numCycles_partialProduct F hk2, numCycles_partialProduct F (by omega)] at hle
  omega


section FactorizationSetup

variable [Fact (1 ≤ n)] (F : Factorization n)

/-- The left endpoint of the `k`-th transposition (a default value when `k` is not valid). -/
noncomputable def endL (k : ℕ) : Fin n :=
  if h : 1 ≤ k ∧ k ≤ n - 1 then
    (swapPair (transposition F k) (transposition_mem F h.1 h.2)).1
  else ⟨0, by have := Fact.out (p := 1 ≤ n); omega⟩

/-- The right endpoint of the `k`-th transposition (a default value when `k` is not valid). -/
noncomputable def endR (k : ℕ) : Fin n :=
  if h : 1 ≤ k ∧ k ≤ n - 1 then
    (swapPair (transposition F k) (transposition_mem F h.1 h.2)).2
  else ⟨0, by have := Fact.out (p := 1 ≤ n); omega⟩

theorem endL_spec {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    endL F k = (swapPair (transposition F k) (transposition_mem F hk1 hk2)).1 := by
  unfold endL
  simp only [hk1, hk2, and_self, ↓reduceDIte]

theorem endR_spec {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    endR F k = (swapPair (transposition F k) (transposition_mem F hk1 hk2)).2 := by
  unfold endR
  simp only [hk1, hk2, and_self, ↓reduceDIte]

theorem endL_lt_endR {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) : endL F k < endR F k := by
  rw [endL_spec F hk1 hk2, endR_spec F hk1 hk2]
  exact (swapPair_spec (transposition_mem F hk1 hk2)).1

theorem transposition_eq_swap_ends {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    transposition F k = Equiv.swap (endL F k) (endR F k) := by
  rw [endL_spec F hk1 hk2, endR_spec F hk1 hk2]
  exact (swapPair_spec (transposition_mem F hk1 hk2)).2

/-- The interval of the `k`-th transposition. -/
noncomputable def interval (k : ℕ) : Finset (Fin n) := intervalF (endL F k) (endR F k)

/-- The complementary interval of the `k`-th transposition. -/
noncomputable def intervalC (k : ℕ) : Finset (Fin n) := intervalFC (endL F k) (endR F k)

/-- Compatibility of the prefix partition at step `k`. -/
theorem compatibility_partialProduct {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    (∀ j ∈ (cyclePartition (partialProduct F (k - 1))).part (endL F k),
        endL F k ≤ j ∧ j < endR F k) ∧
      (∀ j ∈ (cyclePartition (partialProduct F (k - 1))).part (endR F k),
        j < endL F k ∨ endR F k ≤ j) ∧
      ∀ C ∈ (cyclePartition (partialProduct F (k - 1))).parts,
        (∀ j ∈ C, endL F k ≤ j ∧ j < endR F k) ∨
          (∀ j ∈ C, j < endL F k ∨ endR F k ≤ j) := by
  have hlt := endL_lt_endR F hk1 hk2
  have hτ := transposition_eq_swap_ends F hk1 hk2
  have hPk : partialProduct F k =
      Equiv.swap (endL F k) (endR F k) * partialProduct F (k - 1) := by
    have hsucc := partialProduct_succ F (k := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, hτ] at hsucc
    exact hsucc
  have hσ' : increasingCyclePerm (cyclePartition (Equiv.swap (endL F k) (endR F k) *
      partialProduct F (k - 1))) = Equiv.swap (endL F k) (endR F k) * partialProduct F (k - 1) := by
    rw [← hPk]; exact increasingCyclePerm_partialProduct F k
  have hnc' : IsNonCrossing (cyclePartition (Equiv.swap (endL F k) (endR F k) *
      partialProduct F (k - 1))) := by
    rw [← hPk]; exact isNonCrossing_cyclePartition_partialProduct F k
  exact compatibility_of_swap (partialProduct F (k - 1)) hlt
    (increasingCyclePerm_partialProduct F (k - 1)) hσ' hnc'
    (parts_ne_of_swap F hk1 hk2 hτ)

end FactorizationSetup



/-- The shifted interval `{j | a < j ≤ b}`, the image of `[a, b)` under `finRotate`. -/
def shiftF (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => a < j ∧ j ≤ b

@[simp] theorem mem_shiftF {a b j : Fin n} : j ∈ shiftF a b ↔ a < j ∧ j ≤ b := by
  simp [shiftF]

theorem swap_mem_shiftF_iff {a b j : Fin n} (hab : a < b) :
    Equiv.swap a b j ∈ shiftF a b ↔ j ∈ intervalF a b := by
  simp only [mem_shiftF, mem_intervalF]
  by_cases hja : j = a
  · subst hja
    simp [hab]
  · by_cases hjb : j = b
    · subst hjb
      simp
    · simp only [Equiv.swap_apply_of_ne_of_ne hja hjb]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨le_of_lt h1, lt_of_le_of_ne h2 hjb⟩
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_le_of_ne h1 (fun h => hja h.symm), le_of_lt h2⟩

theorem partialProduct_succ_eq {n : ℕ} (F : Factorization n) (k : ℕ) (hk : k + 1 ≤ n - 1) :
    partialProduct F (k + 1) = transposition F (k + 1) * partialProduct F k :=
  partialProduct_succ F (by omega)

theorem partialProduct_apply_mem_part {n : ℕ} (F : Factorization n) (k : ℕ) (x : Fin n) :
    partialProduct F k x ∈ (cyclePartition (partialProduct F k)).part x := by
  have hmem : (partialProduct F k).SameCycle x (partialProduct F k x) := ⟨1, by simp⟩
  exact (mem_cyclePartition_part_iff _ x _).mpr hmem

theorem partialProduct_symm_mem_part {n : ℕ} (F : Factorization n) (k : ℕ) (x : Fin n) :
    (partialProduct F k).symm x ∈ (cyclePartition (partialProduct F k)).part x := by
  have hmem : (partialProduct F k).SameCycle x ((partialProduct F k).symm x) := ⟨-1, by simp⟩
  exact (mem_cyclePartition_part_iff _ x _).mpr hmem

/-- A block of the prefix partition is invariant under the prefix product. -/
theorem partialProduct_maps_block {n : ℕ} (F : Factorization n) {k : ℕ} {C : Finset (Fin n)}
    (hC : C ∈ (cyclePartition (partialProduct F k)).parts) {z : Fin n} (hz : z ∈ C) :
    partialProduct F k z ∈ C := by
  have hnext := increasingCyclePerm_apply_of_mem (cyclePartition (partialProduct F k)) hC hz
  rw [increasingCyclePerm_partialProduct F k] at hnext
  rw [hnext]
  exact nextIn_mem C z hz

/-- A block of the prefix partition containing `z` is `(cyclePartition _).part z`. -/
theorem block_eq_part {n : ℕ} (F : Factorization n) {k : ℕ} {C : Finset (Fin n)}
    (hC : C ∈ (cyclePartition (partialProduct F k)).parts) {z : Fin n} (hz : z ∈ C) :
    (cyclePartition (partialProduct F k)).part z = C :=
  (cyclePartition (partialProduct F k)).part_eq_of_mem hC hz

section Invariant

variable [Fact (1 ≤ n)] (F : Factorization n)

omit [Fact (1 ≤ n)] in
/-- If `P(I) = J` and `C` is a block, then `a ∈ C ↔ b ∈ C` where `J = (I \ {a}) ∪ {b}`. -/
theorem mem_end_iff_of_shift (k : ℕ) {a b : Fin n} (hab : a < b)
    (hI : ∀ j : Fin n, partialProduct F k j ∈ shiftF a b ↔ j ∈ intervalF a b)
    {C : Finset (Fin n)} (hC : C ∈ (cyclePartition (partialProduct F k)).parts) :
    a ∈ C ↔ b ∈ C := by
  classical
  set P := partialProduct F k
  set I := intervalF a b
  set J := shiftF a b
  have hPC : ∀ z ∈ C, P z ∈ C := fun z hz => partialProduct_maps_block F hC hz
  have hPCimg : C.image P = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hPC x hx
    · rw [Finset.card_image_of_injective C P.injective]
  have hPCinv : ∀ z ∈ C, P.symm z ∈ C := by
    intro z hz
    have hz' : z ∈ C.image P := by rw [hPCimg]; exact hz
    obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hz'
    have : w = P.symm z := by rw [← hweq]; simp
    rwa [this] at hw
  have hJeq : J = (I \ {a}) ∪ {b} := by
    ext j
    simp only [J, I, mem_shiftF, mem_intervalF, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hjb : j = b
      · exact Or.inr hjb
      · exact Or.inl ⟨⟨le_of_lt h1, lt_of_le_of_ne h2 hjb⟩,
          fun h => by rw [h] at h1; exact lt_irrefl a h1⟩
    · rintro (⟨⟨h1, h2⟩, hne⟩ | hjb)
      · exact ⟨lt_of_le_of_ne h1 (fun h => hne h.symm), le_of_lt h2⟩
      · rw [hjb]; exact ⟨hab, le_refl b⟩
  have hPJI : (C ∩ I).image P = C ∩ J := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_inter] at hx ⊢
      exact ⟨hPC x hx.1, (hI x).mpr hx.2⟩
    · intro y hy
      rw [Finset.mem_inter] at hy
      have hysym : P.symm y ∈ C := hPCinv y hy.1
      have hyJ : P (P.symm y) ∈ J := by simpa using hy.2
      have hysymI : P.symm y ∈ I := (hI (P.symm y)).mp hyJ
      exact Finset.mem_image.mpr ⟨P.symm y, Finset.mem_inter.mpr ⟨hysym, hysymI⟩, by simp⟩
  have hcard_inter : (C ∩ I).card = (C ∩ J).card := by
    rw [← hPJI, Finset.card_image_of_injective _ P.injective]
  have hCIJ : C ∩ J = ((C ∩ I) \ {a}) ∪ (C ∩ {b}) := by
    rw [hJeq]
    ext j
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint ((C ∩ I) \ {a}) (C ∩ {b}) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton] at hj1 hj2
    have hjb : j = b := hj2.2
    have hjI : j ∈ I := hj1.1.2
    rw [hjb] at hjI
    simp only [I, mem_intervalF] at hjI
    omega
  have hcardJ : (C ∩ J).card = ((C ∩ I) \ {a}).card + (C ∩ {b}).card := by
    rw [hCIJ, Finset.card_union_of_disjoint hdisj]
  have hcard_sdiff : ((C ∩ I) \ {a}).card = (C ∩ I).card - ({a} ∩ (C ∩ I)).card :=
    Finset.card_sdiff
  have hcarda : ({a} ∩ (C ∩ I)).card = if a ∈ C then 1 else 0 := by
    by_cases haC : a ∈ C
    · have haI : a ∈ I := by simp [I, hab]
      simp only [haC, ↓reduceIte]
      have : {a} ∩ (C ∩ I) = {a} := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · intro h; subst h; exact ⟨rfl, haC, haI⟩
      rw [this, Finset.card_singleton]
    · simp only [haC, ↓reduceIte]
      have : {a} ∩ (C ∩ I) = ∅ := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hC'⟩; exact haC hC'.1
      rw [this, Finset.card_empty]
  have hcardb : (C ∩ {b}).card = if b ∈ C then 1 else 0 := by
    by_cases hbC : b ∈ C
    · simp only [hbC, ↓reduceIte]
      have : C ∩ {b} = {b} := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro h; subst h; exact ⟨hbC, rfl⟩
      rw [this, Finset.card_singleton]
    · simp only [hbC, ↓reduceIte]
      have : C ∩ {b} = ∅ := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨hC', rfl⟩; exact hbC hC'
      rw [this, Finset.card_empty]
  have hfinal : (C ∩ I).card =
      (C ∩ I).card - (if a ∈ C then 1 else 0) + (if b ∈ C then 1 else 0) := by
    conv_lhs => rw [hcard_inter, hcardJ, hcard_sdiff, hcarda, hcardb]
  by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C
  · exact iff_of_true haC hbC
  · exfalso
    simp only [haC, hbC, ↓reduceIte] at hfinal
    have hpos : 0 < (C ∩ I).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haC, by simp [I, hab]⟩⟩
    omega
  · exfalso
    simp only [haC, hbC, ↓reduceIte] at hfinal
    omega
  · exact iff_of_false haC hbC

/-- The key exclusion argument: for `s < k`, the predecessors of the endpoints of `τ_k` lie on the
same side of the interval of `τ_s`. -/
theorem exclusion (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) {s : ℕ} (hs1 : 1 ≤ s) (hsk : s < k)
    (hImagine : ∀ j : Fin n, partialProduct F (k - 1) j ∈ shiftF (endL F s) (endR F s) ↔
      j ∈ intervalF (endL F s) (endR F s)) :
    (partialProduct F (k - 1)).symm (endL F k) ∈ intervalF (endL F s) (endR F s) ↔
      (partialProduct F (k - 1)).symm (endR F k) ∈ intervalF (endL F s) (endR F s) := by
  classical
  set P := partialProduct F (k - 1)
  set Q := cyclePartition P
  set x := endL F k
  set y := endR F k
  set a := endL F s
  set b := endR F s
  have hxy : x < y := endL_lt_endR F hk1 hk2
  have hab : a < b := endL_lt_endR F hs1 (by omega)
  set u := P.symm x
  set v := P.symm y
  have hPu : P u = x := by simp [u]
  have hPv : P v = y := by simp [v]
  have huA : u ∈ Q.part x := by
    have h := partialProduct_symm_mem_part F (k - 1) x
    simpa [Q, P] using h
  have hvB : v ∈ Q.part y := by
    have h := partialProduct_symm_mem_part F (k - 1) y
    simpa [Q, P] using h
  have hux : u ∈ intervalF a b ↔ x ∈ shiftF a b := by
    have := hImagine u
    rw [← hPu]; exact this.symm
  have hvy : v ∈ intervalF a b ↔ y ∈ shiftF a b := by
    have := hImagine v
    rw [← hPv]; exact this.symm
  have hcompat := compatibility_partialProduct F hk1 hk2
  -- (★): every block of `Q` contains `a` iff it contains `b`
  have hstar : ∀ C ∈ Q.parts, a ∈ C ↔ b ∈ C :=
    fun C hC => mem_end_iff_of_shift F (k - 1) hab hImagine hC
  have hJ : ∀ z : Fin n, z ∈ shiftF a b ↔ (z ∈ intervalF a b ∧ z ≠ a) ∨ z = b := by
    intro z
    simp only [mem_shiftF, mem_intervalF]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hzb : z = b
      · exact Or.inr hzb
      · exact Or.inl ⟨⟨le_of_lt h1, lt_of_le_of_ne h2 hzb⟩, fun h => by rw [h] at h1; exact lt_irrefl a h1⟩
    · rintro (⟨⟨h1, h2⟩, hne⟩ | rfl)
      · exact ⟨lt_of_le_of_ne h1 (fun h => hne h.symm), le_of_lt h2⟩
      · exact ⟨hab, le_refl b⟩
  have hAnotB : Q.part x ≠ Q.part y := parts_ne_of_swap F hk1 hk2
    (by rw [← transposition_eq_swap_ends F hk1 hk2])
  -- Case 1: u ∈ I_s and v ∉ I_s
  have hcase1 : ¬ (u ∈ intervalF a b ∧ v ∉ intervalF a b) := by
    rintro ⟨huI, hvI⟩
    have hxJ : x ∈ shiftF a b := hux.mp huI
    have hyJ : y ∉ shiftF a b := fun h => hvI (hvy.mpr h)
    have hx_sh : a < x ∧ x ≤ b := mem_shiftF.mp hxJ
    have hy_sh : ¬ (a < y ∧ y ≤ b) := by simpa [mem_shiftF] using hyJ
    have hby : b < y := by
      by_contra h
      push Not at h
      exact hy_sh ⟨by omega, by omega⟩
    by_cases hxb : x = b
    · -- x = b: block of x contains b, hence a, but a < x
      have hAb : b ∈ Q.part x := by
        have h : b = x := hxb.symm
        rw [h]; exact Q.mem_part (Finset.mem_univ x)
      have haA : a ∈ Q.part x := (hstar (Q.part x) (Q.part_mem.mpr (Finset.mem_univ x))).mpr hAb
      have hA := hcompat.1
      have := (hA a haA).1
      omega
    · -- x < b: block of b contains a, but a < x and b ∈ I_k
      have hxb' : x < b := lt_of_le_of_ne hx_sh.2 hxb
      have hC : Q.part b ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ b)
      have hbC : b ∈ Q.part b := Q.mem_part (Finset.mem_univ b)
      have hCsub := hcompat.2.2 (Q.part b) hC
      have hsubI : ∀ j ∈ Q.part b, x ≤ j ∧ j < y := by
        rcases hCsub with h | h
        · exact h
        · exfalso
          rcases h b hbC with h' | h'
          · omega
          · omega
      have haC : a ∈ Q.part b := (hstar (Q.part b) hC).mpr hbC
      have := (hsubI a haC).1
      omega
  -- Case 2: v ∈ I_s and u ∉ I_s
  have hcase2 : ¬ (v ∈ intervalF a b ∧ u ∉ intervalF a b) := by
    rintro ⟨hvI, huI⟩
    have hyJ : y ∈ shiftF a b := hvy.mp hvI
    have hxJ : x ∉ shiftF a b := fun h => huI (hux.mpr h)
    have hy_sh : a < y ∧ y ≤ b := mem_shiftF.mp hyJ
    have hx_sh : ¬ (a < x ∧ x ≤ b) := by simpa [mem_shiftF] using hxJ
    have hxa : x ≤ a := by
      by_contra h
      push Not at h
      exact hx_sh ⟨h, by omega⟩
    by_cases hyb : y = b
    · -- y = b: block of a contains b = y, but a ∈ I_k
      have hC : Q.part a ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ a)
      have haC : a ∈ Q.part a := Q.mem_part (Finset.mem_univ a)
      have hCsub := hcompat.2.2 (Q.part a) hC
      have hsubI : ∀ j ∈ Q.part a, x ≤ j ∧ j < y := by
        rcases hCsub with h | h
        · exact h
        · exfalso
          rcases h a haC with h' | h'
          · omega
          · omega
      have hbC : b ∈ Q.part a := (hstar (Q.part a) hC).mp haC
      have := (hsubI b hbC).2
      omega
    · -- y < b: block of a contains b > y
      have hyb' : y < b := lt_of_le_of_ne hy_sh.2 hyb
      have hay : a < y := by
        by_contra h
        push Not at h
        -- y ∈ I_s means a ≤ y; if y = a then x ≤ a = y contradicts x < y
        have := mem_intervalF.mp hvI
        omega
      have hC : Q.part a ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ a)
      have haC : a ∈ Q.part a := Q.mem_part (Finset.mem_univ a)
      have hCsub := hcompat.2.2 (Q.part a) hC
      have hsubI : ∀ j ∈ Q.part a, x ≤ j ∧ j < y := by
        rcases hCsub with h | h
        · exact h
        · exfalso
          rcases h a haC with h' | h'
          · omega
          · omega
      have hbC : b ∈ Q.part a := (hstar (Q.part a) hC).mp haC
      have := (hsubI b hbC).2
      omega
  constructor
  · intro hu
    by_contra hv
    exact hcase1 ⟨hu, hv⟩
  · intro hv
    by_contra hu
    exact hcase2 ⟨hv, hu⟩

/-- For `s ≤ k`, the `k`-th prefix product sends `I_s` onto the shifted interval `J_s`. -/
theorem invariant_shift (k : ℕ) (hk : k ≤ n - 1) :
    ∀ s, 1 ≤ s → s ≤ k → ∀ j : Fin n,
      partialProduct F k j ∈ shiftF (endL F s) (endR F s) ↔
        j ∈ intervalF (endL F s) (endR F s) := by
  induction k with
  | zero => intro s hs hsk; omega
  | succ k ih =>
    intro s hs hsk
    by_cases hsk' : s ≤ k
    · have hk_le : k ≤ n - 1 := by omega
      have hprev := ih hk_le s hs hsk'
      have hsucc : partialProduct F (k + 1) =
          transposition F (k + 1) * partialProduct F k :=
        partialProduct_succ F (by omega)
      have hk1 : 1 ≤ k + 1 := by omega
      have hk2 : k + 1 ≤ n - 1 := by omega
      have hlt := endL_lt_endR F hk1 hk2
      have hτ := transposition_eq_swap_ends F hk1 hk2
      have hexcl := exclusion F (k + 1) hk1 hk2 hs (by omega) hprev
      have hxy_iff : endL F (k + 1) ∈ shiftF (endL F s) (endR F s) ↔
          endR F (k + 1) ∈ shiftF (endL F s) (endR F s) := by
        have h1 : endL F (k + 1) ∈ shiftF (endL F s) (endR F s) ↔
            (partialProduct F k).symm (endL F (k + 1)) ∈ intervalF (endL F s) (endR F s) := by
          rw [← hprev _]; simp
        have h2 : endR F (k + 1) ∈ shiftF (endL F s) (endR F s) ↔
            (partialProduct F k).symm (endR F (k + 1)) ∈ intervalF (endL F s) (endR F s) := by
          rw [← hprev _]; simp
        simp only [Nat.add_sub_cancel] at hexcl
        rw [h1, h2, hexcl]
      intro j
      rw [hsucc, Equiv.Perm.mul_apply, hτ]
      have hswap : ∀ z : Fin n,
          Equiv.swap (endL F (k + 1)) (endR F (k + 1)) z ∈ shiftF (endL F s) (endR F s) ↔
            z ∈ shiftF (endL F s) (endR F s) := by
        intro z
        by_cases hzx : z = endL F (k + 1)
        · subst hzx
          simp only [Equiv.swap_apply_left, hxy_iff]
        · by_cases hzy : z = endR F (k + 1)
          · subst hzy
            rw [Equiv.swap_apply_right, hxy_iff]
          · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      rw [hswap, hprev j]
    · have hsk'' : s = k + 1 := by omega
      subst hsk''
      intro j
      have hsucc : partialProduct F (k + 1) =
          transposition F (k + 1) * partialProduct F k :=
        partialProduct_succ F (by omega)
      have hk1 : 1 ≤ k + 1 := by omega
      have hk2 : k + 1 ≤ n - 1 := by omega
      have hlt := endL_lt_endR F hk1 hk2
      have hτ := transposition_eq_swap_ends F hk1 hk2
      have hPkI : partialProduct F k j ∈ intervalF (endL F (k + 1)) (endR F (k + 1)) ↔
          j ∈ intervalF (endL F (k + 1)) (endR F (k + 1)) := by
        set C := (cyclePartition (partialProduct F k)).part j
        have hC : C ∈ (cyclePartition (partialProduct F k)).parts :=
          (cyclePartition (partialProduct F k)).part_mem.mpr (Finset.mem_univ j)
        have hjC : j ∈ C := (cyclePartition (partialProduct F k)).mem_part (Finset.mem_univ j)
        have hmap : partialProduct F k j ∈ C := partialProduct_maps_block F hC hjC
        have hcompat := compatibility_partialProduct F hk1 hk2
        rcases hcompat.2.2 C hC with hsub | hsub
        · simp only [mem_intervalF]
          exact ⟨fun _ => hsub j hjC, fun _ => hsub _ hmap⟩
        · have hjn : j ∉ intervalF (endL F (k + 1)) (endR F (k + 1)) := by
            simp only [mem_intervalF]; rcases hsub j hjC with h | h <;> omega
          have hmn : partialProduct F k j ∉ intervalF (endL F (k + 1)) (endR F (k + 1)) := by
            simp only [mem_intervalF]; rcases hsub _ hmap with h | h <;> omega
          exact iff_of_false hmn hjn
      rw [hsucc, Equiv.Perm.mul_apply, hτ]
      rw [swap_mem_shiftF_iff hlt]
      exact hPkI

/-- `ArcInside` for `transposition F t` is membership in the interval `[endL t, endR t)`. -/
theorem arcInside_iff (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 1) (j : Fin n) :
    ArcInside (transposition F t) j ↔ j ∈ intervalF (endL F t) (endR F t) := by
  unfold ArcInside
  constructor
  · rintro ⟨a, b, hab, hσ, haj, hjb⟩
    rw [transposition_eq_swap_ends F ht1 ht2] at hσ
    have hlt := endL_lt_endR F ht1 ht2
    have hsupp : ({a, b} : Finset (Fin n)) = {endL F t, endR F t} := by
      rw [← Equiv.Perm.support_swap hab.ne, ← hσ, ← Equiv.Perm.support_swap hlt.ne]
    have ha : a ∈ ({endL F t, endR F t} : Finset (Fin n)) := by
      rw [← hsupp]; simp
    have hb : b ∈ ({endL F t, endR F t} : Finset (Fin n)) := by
      rw [← hsupp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hab.ne
    · simp only [mem_intervalF]; rw [← h1, ← h2]; exact ⟨haj, hjb⟩
    · exfalso; rw [h1] at haj; rw [h2] at hjb; omega
    · exact absurd (h1.trans h2.symm) hab.ne
  · intro hj
    rw [mem_intervalF] at hj
    exact ⟨endL F t, endR F t, endL_lt_endR F ht1 ht2,
      transposition_eq_swap_ends F ht1 ht2, hj.1, hj.2⟩

theorem separatedBy_iff (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ n - 1) (j k : Fin n) :
    SeparatedBy F t j k ↔
      (j ∈ intervalF (endL F t) (endR F t) ↔ k ∉ intervalF (endL F t) (endR F t)) := by
  unfold SeparatedBy Xor
  rw [arcInside_iff F t ht1 ht2 j, arcInside_iff F t ht1 ht2 k]
  tauto

/-- The merge formula for the prefix partitions at step `k`. -/
theorem cyclePartition_partialProduct_succ_eq (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    (cyclePartition (partialProduct F k)).parts =
      insert ((cyclePartition (partialProduct F (k - 1))).part (endL F k) ∪
              (cyclePartition (partialProduct F (k - 1))).part (endR F k))
        (((cyclePartition (partialProduct F (k - 1))).parts.erase
            ((cyclePartition (partialProduct F (k - 1))).part (endL F k))).erase
          ((cyclePartition (partialProduct F (k - 1))).part (endR F k))) := by
  have hsucc := partialProduct_succ F (k := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, transposition_eq_swap_ends F hk1 hk2] at hsucc
  rw [hsucc]
  have hne := (endL_lt_endR F hk1 hk2).ne
  have hnotSame : ¬ (partialProduct F (k - 1)).SameCycle (endL F k) (endR F k) := by
    intro h
    exact parts_ne_of_swap F hk1 hk2 (transposition_eq_swap_ends F hk1 hk2)
      (part_eq_of_sameCycle _ h)
  exact cyclePartition_swap_mul_merge (partialProduct F (k - 1)) hne hnotSame

/-- One step of refinement of the prefix partitions. -/
theorem part_refine_succ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) {x y : Fin n}
    (h : (cyclePartition (partialProduct F (k - 1))).part x =
      (cyclePartition (partialProduct F (k - 1))).part y) :
    (cyclePartition (partialProduct F k)).part x =
      (cyclePartition (partialProduct F k)).part y := by
  classical
  set Q := cyclePartition (partialProduct F (k - 1))
  set Q' := cyclePartition (partialProduct F k)
  set x' := endL F k
  set y' := endR F k
  set C := Q.part x
  have hC : C ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ x)
  have hmerge : Q'.parts = insert (Q.part x' ∪ Q.part y') ((Q.parts.erase (Q.part x')).erase (Q.part y')) :=
    cyclePartition_partialProduct_succ_eq F k hk1 hk2
  have hxmem : x ∈ C := Q.mem_part (Finset.mem_univ x)
  have hymem : y ∈ C := by
    rw [h]
    exact Q.mem_part (Finset.mem_univ y)
  by_cases hA : C = Q.part x'
  · have hB : Q.part x' ∪ Q.part y' ∈ Q'.parts := by rw [hmerge]; simp
    have hx' : x ∈ Q.part x' ∪ Q.part y' := Finset.mem_union_left _ (hA ▸ hxmem)
    have hy' : y ∈ Q.part x' ∪ Q.part y' := Finset.mem_union_left _ (hA ▸ hymem)
    rw [Q'.part_eq_of_mem hB hx', Q'.part_eq_of_mem hB hy']
  · by_cases hB' : C = Q.part y'
    · have hB : Q.part x' ∪ Q.part y' ∈ Q'.parts := by rw [hmerge]; simp
      have hx'' : x ∈ Q.part x' ∪ Q.part y' := Finset.mem_union_right _ (hB' ▸ hxmem)
      have hy'' : y ∈ Q.part x' ∪ Q.part y' := Finset.mem_union_right _ (hB' ▸ hymem)
      rw [Q'.part_eq_of_mem hB hx'', Q'.part_eq_of_mem hB hy'']
    · have hCmem : C ∈ Q'.parts := by
        rw [hmerge]
        simp only [Finset.mem_insert, Finset.mem_erase]
        exact Or.inr ⟨hB', hA, hC⟩
      rw [Q'.part_eq_of_mem hCmem hxmem, Q'.part_eq_of_mem hCmem hymem]

/-- The prefix partitions refine one another. -/
theorem part_refine {t r : ℕ} (htr : t ≤ r) (hr : r ≤ n - 1) {x y : Fin n}
    (h : (cyclePartition (partialProduct F t)).part x =
      (cyclePartition (partialProduct F t)).part y) :
    (cyclePartition (partialProduct F r)).part x =
      (cyclePartition (partialProduct F r)).part y := by
  obtain ⟨d, rfl⟩ : ∃ d, r = t + d := ⟨r - t, by omega⟩
  induction d with
  | zero => exact h
  | succ d ih =>
    have hd : t + d ≤ n - 1 := by omega
    have ih' : (cyclePartition (partialProduct F (t + d))).part x =
        (cyclePartition (partialProduct F (t + d))).part y :=
      ih (by omega) hd
    have hstep := part_refine_succ F (k := t + d + 1) (by omega) (by omega) ih'
    simpa [show t + (d + 1) = t + d + 1 by omega] using hstep

/-- At time `n - 1` all points lie in the same block. -/
theorem part_full_eq (i j : Fin n) :
    (cyclePartition (partialProduct F (n - 1))).part i =
      (cyclePartition (partialProduct F (n - 1))).part j := by
  classical
  rw [partialProduct_full F]
  have hn : 1 ≤ n := Fact.out
  have hpart : ∀ i : Fin n, (cyclePartition (finRotate n)).part i = Finset.univ := by
    intro i
    ext j
    simp only [mem_cyclePartition_part_iff, Finset.mem_univ, iff_true]
    rcases Nat.lt_or_ge n 2 with h | h
    · have hn1 : n = 1 := by omega
      subst hn1
      exact (Subsingleton.elim i j).sameCycle _
    · have hi : (finRotate n) i ≠ i := by
        have hmem : i ∈ (finRotate n).support := by rw [support_finRotate_of_le h]; exact Finset.mem_univ i
        exact Equiv.Perm.mem_support.mp hmem
      have hj : (finRotate n) j ≠ j := by
        have hmem : j ∈ (finRotate n).support := by rw [support_finRotate_of_le h]; exact Finset.mem_univ j
        exact Equiv.Perm.mem_support.mp hmem
      exact (isCycle_finRotate_of_le h).sameCycle hi hj
  rw [hpart i, hpart j]

/-- The two predecessors of the endpoints of `τ_t` are separated exactly by `τ_t`. -/
theorem sep_endpoints {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ n - 1) :
    SeparatedBy F t ((partialProduct F (t - 1)).symm (endL F t))
        ((partialProduct F (t - 1)).symm (endR F t)) ∧
      ∀ s, 1 ≤ s → s ≤ n - 1 →
        SeparatedBy F s ((partialProduct F (t - 1)).symm (endL F t))
          ((partialProduct F (t - 1)).symm (endR F t)) → s = t := by
  classical
  set u := (partialProduct F (t - 1)).symm (endL F t)
  set v := (partialProduct F (t - 1)).symm (endR F t)
  set Q := cyclePartition (partialProduct F (t - 1))
  have hcompat := compatibility_partialProduct F ht1 ht2
  have huA : u ∈ Q.part (endL F t) := partialProduct_symm_mem_part F (t - 1) (endL F t)
  have hvB : v ∈ Q.part (endR F t) := partialProduct_symm_mem_part F (t - 1) (endR F t)
  have huI : u ∈ intervalF (endL F t) (endR F t) := by
    simpa [mem_intervalF] using hcompat.1 u huA
  have hvI : v ∉ intervalF (endL F t) (endR F t) := by
    intro h
    simp only [mem_intervalF] at h
    rcases hcompat.2.1 v hvB with h1 | h2
    · omega
    · omega
  refine ⟨(separatedBy_iff F t ht1 ht2 u v).mpr ?_, ?_⟩
  · exact ⟨fun _ => hvI, fun _ => huI⟩
  · intro s hs1 hs2 hsep
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- s < t
      have hprev := invariant_shift F (t - 1) (by omega) s hs1 (by omega)
      have hexcl := exclusion F t ht1 ht2 hs1 hlt hprev
      have hu_s : u ∈ intervalF (endL F s) (endR F s) ↔
          endL F t ∈ shiftF (endL F s) (endR F s) := by
        have h := hprev u
        simpa [u] using h.symm
      have hv_s : v ∈ intervalF (endL F s) (endR F s) ↔
          endR F t ∈ shiftF (endL F s) (endR F s) := by
        have h := hprev v
        simpa [v] using h.symm
      have hexcl' : u ∈ intervalF (endL F s) (endR F s) ↔
          v ∈ intervalF (endL F s) (endR F s) := by simpa [u, v] using hexcl
      have hiff : u ∈ intervalF (endL F s) (endR F s) ↔ v ∈ intervalF (endL F s) (endR F s) :=
        hexcl'
      rw [separatedBy_iff F s hs1 hs2] at hsep
      tauto
    · -- s > t: same block at time `s - 1`
      have hmerge := cyclePartition_partialProduct_succ_eq F t ht1 ht2
      have hCmem : Q.part (endL F t) ∪ Q.part (endR F t) ∈
          (cyclePartition (partialProduct F t)).parts := by
        rw [hmerge]
        exact Finset.mem_insert_self _ _
      have hpartu : (cyclePartition (partialProduct F t)).part u =
          Q.part (endL F t) ∪ Q.part (endR F t) :=
        (cyclePartition (partialProduct F t)).part_eq_of_mem hCmem (Finset.mem_union_left _ huA)
      have hpartv : (cyclePartition (partialProduct F t)).part v =
          Q.part (endL F t) ∪ Q.part (endR F t) :=
        (cyclePartition (partialProduct F t)).part_eq_of_mem hCmem (Finset.mem_union_right _ hvB)
      have hsame : (cyclePartition (partialProduct F (s - 1))).part u =
          (cyclePartition (partialProduct F (s - 1))).part v :=
        part_refine F (by omega) (by omega) (hpartu.trans hpartv.symm)
      have hcomps := compatibility_partialProduct F hs1 hs2
      have huQ : u ∈ (cyclePartition (partialProduct F (s - 1))).part u :=
        (cyclePartition (partialProduct F (s - 1))).mem_part (Finset.mem_univ u)
      have hvQ : v ∈ (cyclePartition (partialProduct F (s - 1))).part v :=
        (cyclePartition (partialProduct F (s - 1))).mem_part (Finset.mem_univ v)
      rcases hcomps.2.2 ((cyclePartition (partialProduct F (s - 1))).part u)
          ((cyclePartition (partialProduct F (s - 1))).part_mem.mpr (Finset.mem_univ u)) with hsub | hsub
      · have hu_s : u ∈ intervalF (endL F s) (endR F s) := by
          simpa [mem_intervalF] using hsub u huQ
        have hv_s : v ∈ intervalF (endL F s) (endR F s) := by
          have hmem : v ∈ (cyclePartition (partialProduct F (s - 1))).part u := by rw [hsame]; exact hvQ
          simpa [mem_intervalF] using hsub v hmem
        rw [separatedBy_iff F s hs1 hs2] at hsep
        tauto
      · have hu_s : u ∉ intervalF (endL F s) (endR F s) := by
          intro h
          simp only [mem_intervalF] at h
          rcases hsub u huQ with h1 | h2
          · omega
          · omega
        have hv_s : v ∉ intervalF (endL F s) (endR F s) := by
          intro h
          simp only [mem_intervalF] at h
          have hmem : v ∈ (cyclePartition (partialProduct F (s - 1))).part u := by rw [hsame]; exact hvQ
          rcases hsub v hmem with h1 | h2
          · omega
          · omega
        rw [separatedBy_iff F s hs1 hs2] at hsep
        tauto

/-- One step of the future-separator characterization. -/
theorem sameBlock_succ_iff (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) (x y : Fin n) :
    (cyclePartition (partialProduct F (k - 1))).part x =
        (cyclePartition (partialProduct F (k - 1))).part y ↔
      ((cyclePartition (partialProduct F k)).part x =
          (cyclePartition (partialProduct F k)).part y ∧ ¬ SeparatedBy F k x y) := by
  classical
  set Q := cyclePartition (partialProduct F (k - 1))
  set Q' := cyclePartition (partialProduct F k)
  set A := Q.part (endL F k)
  set B := Q.part (endR F k)
  have hcompat := compatibility_partialProduct F hk1 hk2
  have hmerge := cyclePartition_partialProduct_succ_eq F k hk1 hk2
  have hA : A ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hB : B ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hAneB : A ≠ B := parts_ne_of_swap F hk1 hk2 (transposition_eq_swap_ends F hk1 hk2)
  constructor
  · intro h
    refine ⟨part_refine_succ F k hk1 hk2 h, ?_⟩
    have hxQ : x ∈ Q.part x := Q.mem_part (Finset.mem_univ x)
    have hyQ : y ∈ Q.part x := by rw [h]; exact Q.mem_part (Finset.mem_univ y)
    have hpartmem : Q.part x ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ x)
    rw [separatedBy_iff F k hk1 hk2]
    rcases hcompat.2.2 (Q.part x) hpartmem with hsub | hsub
    · have h1 : x ∈ intervalF (endL F k) (endR F k) := by simpa [mem_intervalF] using hsub x hxQ
      have h2 : y ∈ intervalF (endL F k) (endR F k) := by simpa [mem_intervalF] using hsub y hyQ
      tauto
    · have h1 : x ∉ intervalF (endL F k) (endR F k) := by
        intro hmem; simp only [mem_intervalF] at hmem
        rcases hsub x hxQ with h' | h' <;> omega
      have h2 : y ∉ intervalF (endL F k) (endR F k) := by
        intro hmem; simp only [mem_intervalF] at hmem
        rcases hsub y hyQ with h' | h' <;> omega
      tauto
  · rintro ⟨hxy', hsep⟩
    by_contra hnot
    set Q := cyclePartition (partialProduct F (k - 1))
    set Q' := cyclePartition (partialProduct F k)
    set A := Q.part (endL F k)
    set B := Q.part (endR F k)
    have hA : A ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
    have hB : B ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
    have hAB_of : ∀ z : Fin n, Q'.part z = A ∪ B → Q.part z = A ∨ Q.part z = B := by
      intro z hz
      have hzAB : z ∈ A ∪ B := by rw [← hz]; exact Q'.mem_part (Finset.mem_univ z)
      rcases Finset.mem_union.mp hzAB with hzA | hzB
      · exact Or.inl (Q.part_eq_of_mem hA hzA)
      · exact Or.inr (Q.part_eq_of_mem hB hzB)
    have hCx' : Q'.part x = A ∪ B := by
      by_contra hne'
      have hCmem : Q'.part x ∈ Q'.parts := Q'.part_mem.mpr (Finset.mem_univ x)
      rw [hmerge] at hCmem
      simp only [Finset.mem_insert, Finset.mem_erase] at hCmem
      rcases hCmem with hEq | ⟨_, _, hC'Q⟩
      · exact hne' hEq
      · have hxQ : x ∈ Q'.part x := Q'.mem_part (Finset.mem_univ x)
        have hpx : Q.part x = Q'.part x := Q.part_eq_of_mem hC'Q hxQ
        have hyQ : y ∈ Q'.part x := by rw [hxy']; exact Q'.mem_part (Finset.mem_univ y)
        have hpy : Q.part y = Q'.part x := Q.part_eq_of_mem hC'Q hyQ
        exact hnot (hpx.trans hpy.symm)
    have hCy' : Q'.part y = A ∪ B := hxy'.symm.trans hCx'
    have hABx := hAB_of x hCx'
    have hABy := hAB_of y hCy'
    have hcases : (Q.part x = A ∧ Q.part y = B) ∨ (Q.part x = B ∧ Q.part y = A) := by
      rcases hABx with hx | hx <;> rcases hABy with hy | hy
      · exact absurd (hx.trans hy.symm) hnot
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact absurd (hx.trans hy.symm) hnot
    have hsep' := (separatedBy_iff F k hk1 hk2 x y).mp
    rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hxA : x ∈ A := hx ▸ Q.mem_part (Finset.mem_univ x)
      have hyB : y ∈ B := hy ▸ Q.mem_part (Finset.mem_univ y)
      have hxI : x ∈ intervalF (endL F k) (endR F k) := by simpa [mem_intervalF] using hcompat.1 x hxA
      have hyI : y ∉ intervalF (endL F k) (endR F k) := by
        intro h; simp only [mem_intervalF] at h
        rcases hcompat.2.1 y hyB with h' | h' <;> omega
      exact hsep ((separatedBy_iff F k hk1 hk2 x y).mpr ⟨fun _ => hyI, fun _ => hxI⟩)
    · have hxB : x ∈ B := hx ▸ Q.mem_part (Finset.mem_univ x)
      have hyA : y ∈ A := hy ▸ Q.mem_part (Finset.mem_univ y)
      have hxI : x ∉ intervalF (endL F k) (endR F k) := by
        intro h; simp only [mem_intervalF] at h
        rcases hcompat.2.1 x hxB with h' | h' <;> omega
      have hyI : y ∈ intervalF (endL F k) (endR F k) := by simpa [mem_intervalF] using hcompat.1 y hyA
      exact hsep ((separatedBy_iff F k hk1 hk2 x y).mpr ⟨fun hx => absurd hx hxI, fun hy => absurd hyI hy⟩)

/-- A block relation at time `t` is equivalent to the absence of any later separator. -/
theorem sameBlock_iff_no_later_separator (t : ℕ) (ht : t ≤ n - 1) :
    ∀ x y : Fin n, (cyclePartition (partialProduct F t)).part x =
      (cyclePartition (partialProduct F t)).part y ↔
      ∀ s, t < s → s ≤ n - 1 → ¬ SeparatedBy F s x y := by
  refine Nat.decreasingInduction' (m := t) (n := n - 1)
    (P := fun t => ∀ x y : Fin n, (cyclePartition (partialProduct F t)).part x =
      (cyclePartition (partialProduct F t)).part y ↔
      ∀ s, t < s → s ≤ n - 1 → ¬ SeparatedBy F s x y) ?_ ht ?_
  · intro k hk _ ih x y
    have hnext := ih x y
    have hstep := sameBlock_succ_iff F (k := k + 1) (by omega) (by omega) x y
    simp only [Nat.add_sub_cancel] at hstep
    rw [hstep]
    constructor
    · rintro ⟨h1, h2⟩ s hks hs
      by_cases heq : s = k + 1
      · subst heq; exact h2
      · exact (hnext.mp h1) s (by omega) hs
    · intro hall
      exact ⟨hnext.mpr (fun s hks hs => hall s (by omega) hs),
        hall (k + 1) (by omega) (by omega)⟩
  · intro x y
    constructor
    · intro _ s hs hle; omega
    · intro _; exact part_full_eq F x y

/-- Distinct points are separated by at least one transposition. -/
theorem sep_nonempty (x y : Fin n) (hxy : x ≠ y) :
    ∃ s, 1 ≤ s ∧ s ≤ n - 1 ∧ SeparatedBy F s x y := by
  by_contra h
  push Not at h
  have hno := (sameBlock_iff_no_later_separator F 0 (by omega) x y).mpr (fun s hs hle => h s hs hle)
  simp only [partialProduct_zero] at hno
  rw [cyclePartition_one_part, cyclePartition_one_part] at hno
  exact hxy (Finset.singleton_inj.mp hno)

/-- Two points in the same block of `Q_k` but different blocks of `Q_{k-1}` occupy the two blocks
merged at step `k`. -/
theorem merge_blocks_pair {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) {z w : Fin n}
    (hzw : (cyclePartition (partialProduct F k)).part z =
      (cyclePartition (partialProduct F k)).part w)
    (hne : (cyclePartition (partialProduct F (k - 1))).part z ≠
      (cyclePartition (partialProduct F (k - 1))).part w) :
    ((cyclePartition (partialProduct F (k - 1))).part z =
        (cyclePartition (partialProduct F (k - 1))).part (endL F k) ∧
      (cyclePartition (partialProduct F (k - 1))).part w =
        (cyclePartition (partialProduct F (k - 1))).part (endR F k)) ∨
    ((cyclePartition (partialProduct F (k - 1))).part z =
        (cyclePartition (partialProduct F (k - 1))).part (endR F k) ∧
      (cyclePartition (partialProduct F (k - 1))).part w =
        (cyclePartition (partialProduct F (k - 1))).part (endL F k)) := by
  classical
  set Q := cyclePartition (partialProduct F (k - 1))
  set Q' := cyclePartition (partialProduct F k)
  set A := Q.part (endL F k)
  set B := Q.part (endR F k)
  have hA : A ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hB : B ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hmerge := cyclePartition_partialProduct_succ_eq F k hk1 hk2
  have hAB_of : ∀ y : Fin n, Q'.part y = A ∪ B → Q.part y = A ∨ Q.part y = B := by
    intro y hy
    have hyAB : y ∈ A ∪ B := by rw [← hy]; exact Q'.mem_part (Finset.mem_univ y)
    rcases Finset.mem_union.mp hyAB with hyA | hyB
    · exact Or.inl (Q.part_eq_of_mem hA hyA)
    · exact Or.inr (Q.part_eq_of_mem hB hyB)
  have hCz : Q'.part z = A ∪ B := by
    by_contra hne'
    have hCmem : Q'.part z ∈ Q'.parts := Q'.part_mem.mpr (Finset.mem_univ z)
    rw [hmerge] at hCmem
    simp only [Finset.mem_insert, Finset.mem_erase] at hCmem
    rcases hCmem with hEq | ⟨_, _, hC'Q⟩
    · exact hne' hEq
    · have hzQ : z ∈ Q'.part z := Q'.mem_part (Finset.mem_univ z)
      have hwQ : w ∈ Q'.part z := by rw [hzw]; exact Q'.mem_part (Finset.mem_univ w)
      exact hne ((Q.part_eq_of_mem hC'Q hzQ).trans (Q.part_eq_of_mem hC'Q hwQ).symm)
  have hCw : Q'.part w = A ∪ B := hzw.symm.trans hCz
  rcases hAB_of z hCz with hz | hz <;> rcases hAB_of w hCw with hw | hw
  · exact absurd (hz.trans hw.symm) hne
  · exact Or.inl ⟨hz, hw⟩
  · exact Or.inr ⟨hz, hw⟩
  · exact absurd (hz.trans hw.symm) hne

omit [Fact (1 ≤ n)] in
/-- Separatedness is symmetric. -/
theorem separatedBy_comm {s : ℕ} {j k : Fin n} :
    SeparatedBy F s j k ↔ SeparatedBy F s k j := by
  unfold SeparatedBy Xor; tauto

omit [Fact (1 ≤ n)] in
/-- Cancelling two non-separations in the xor definition of separatedness. -/
theorem separatedBy_xor_cancel {s : ℕ} {j k u v : Fin n}
    (h1 : ¬ SeparatedBy F s j k) (h2 : ¬ SeparatedBy F s u v) :
    (SeparatedBy F s j u ↔ SeparatedBy F s v k) := by
  unfold SeparatedBy Xor at *
  tauto

/-- Auxiliary: two elements of two different blocks cannot be matched by the same separator
unless they coincide. -/
theorem eq_of_sep_eq {t : ℕ} (ht2 : t ≤ n - 1) {a b x u v w : Fin n}
    (hAB : (cyclePartition (partialProduct F (t - 1))).part a ≠
      (cyclePartition (partialProduct F (t - 1))).part b)
    (hxA : x ∈ (cyclePartition (partialProduct F (t - 1))).part a)
    (huA : u ∈ (cyclePartition (partialProduct F (t - 1))).part a)
    (hvB : v ∈ (cyclePartition (partialProduct F (t - 1))).part b)
    (hwB : w ∈ (cyclePartition (partialProduct F (t - 1))).part b)
    (hsep_eq : ∀ s, 1 ≤ s → s ≤ n - 1 → (SeparatedBy F s x u ↔ SeparatedBy F s v w))
    (hlate : ∀ s, t ≤ s → s ≤ n - 1 → ¬ SeparatedBy F s x u) :
    x = u := by
  classical
  by_contra hne
  set Q := cyclePartition (partialProduct F (t - 1))
  set A := Q.part a
  set B := Q.part b
  have hA : A ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ a)
  have hB : B ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ b)
  have hdisj : Disjoint A B := Q.disjoint hA hB hAB
  let S := (Finset.Icc 1 (n - 1)).filter (fun s => SeparatedBy F s x u)
  have hSne : S.Nonempty := by
    obtain ⟨s, hs1, hs2, hs⟩ := sep_nonempty F x u hne
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hs2⟩, hs⟩⟩
  set m := S.max' hSne
  have hmS : m ∈ S := S.max'_mem hSne
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).1
  have hm2 : m ≤ n - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).2
  have hmsep : SeparatedBy F m x u := (Finset.mem_filter.mp hmS).2
  have hmax : ∀ s, 1 ≤ s → s ≤ n - 1 → SeparatedBy F s x u → s ≤ m := fun s hs1 hs2 hs =>
    S.le_max' s (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hs2⟩, hs⟩)
  have hmt : m < t := by
    by_contra hge
    exact hlate m (by omega) hm2 hmsep
  have hsame_m : (cyclePartition (partialProduct F m)).part x =
      (cyclePartition (partialProduct F m)).part u := by
    rw [sameBlock_iff_no_later_separator F m hm2 x u]
    intro s hms hs hsep
    exact absurd (hmax s (by omega) hs hsep) (by omega)
  have hdiff_m : (cyclePartition (partialProduct F (m - 1))).part x ≠
      (cyclePartition (partialProduct F (m - 1))).part u := by
    intro heq
    have hstep := (sameBlock_succ_iff F (k := m) hm1 hm2 x u).mp (by simpa using heq)
    exact hstep.2 hmsep
  have hmvw : SeparatedBy F m v w := (hsep_eq m hm1 hm2).mp hmsep
  have hsame_vw : (cyclePartition (partialProduct F m)).part v =
      (cyclePartition (partialProduct F m)).part w := by
    rw [sameBlock_iff_no_later_separator F m hm2 v w]
    intro s hms hs hsep
    have hxu_s : SeparatedBy F s x u := (hsep_eq s (by omega) hs).mpr hsep
    exact absurd (hmax s (by omega) hs hxu_s) (by omega)
  have hdiff_vw : (cyclePartition (partialProduct F (m - 1))).part v ≠
      (cyclePartition (partialProduct F (m - 1))).part w := by
    intro heq
    have hstep := (sameBlock_succ_iff F (k := m) hm1 hm2 v w).mp (by simpa using heq)
    exact hstep.2 hmvw
  have hsubA : ∀ z ∈ A, (cyclePartition (partialProduct F (m - 1))).part z ⊆ A := by
    intro z hz y hy
    have h1 : (cyclePartition (partialProduct F (m - 1))).part y =
        (cyclePartition (partialProduct F (m - 1))).part z :=
      (cyclePartition (partialProduct F (m - 1))).part_eq_of_mem
        ((cyclePartition (partialProduct F (m - 1))).part_mem.mpr (Finset.mem_univ z)) hy
    have h2 := part_refine F (t := m - 1) (r := t - 1) (by omega) (by omega) h1
    have hzA : Q.part z = A := Q.part_eq_of_mem hA hz
    have : y ∈ Q.part z := h2 ▸ (cyclePartition (partialProduct F (t - 1))).mem_part (Finset.mem_univ y)
    rwa [hzA] at this
  have hsubB : ∀ z ∈ B, (cyclePartition (partialProduct F (m - 1))).part z ⊆ B := by
    intro z hz y hy
    have h1 : (cyclePartition (partialProduct F (m - 1))).part y =
        (cyclePartition (partialProduct F (m - 1))).part z :=
      (cyclePartition (partialProduct F (m - 1))).part_eq_of_mem
        ((cyclePartition (partialProduct F (m - 1))).part_mem.mpr (Finset.mem_univ z)) hy
    have h2 := part_refine F (t := m - 1) (r := t - 1) (by omega) (by omega) h1
    have hzB : Q.part z = B := Q.part_eq_of_mem hB hz
    have : y ∈ Q.part z := h2 ▸ (cyclePartition (partialProduct F (t - 1))).mem_part (Finset.mem_univ y)
    rwa [hzB] at this
  set M0 := (cyclePartition (partialProduct F (m - 1))).part (endL F m)
  have hzM0 : endL F m ∈ M0 := (cyclePartition (partialProduct F (m - 1))).mem_part (Finset.mem_univ _)
  have hM0A : M0 ⊆ A := by
    change (cyclePartition (partialProduct F (m - 1))).part (endL F m) ⊆ A
    rcases merge_blocks_pair F hm1 hm2 hsame_m hdiff_m with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1]; exact hsubA x hxA
    · rw [← h2]; exact hsubA u huA
  have hM0B : M0 ⊆ B := by
    change (cyclePartition (partialProduct F (m - 1))).part (endL F m) ⊆ B
    rcases merge_blocks_pair F hm1 hm2 hsame_vw hdiff_vw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1]; exact hsubB v hvB
    · rw [← h2]; exact hsubB w hwB
  exact Finset.disjoint_left.mp hdisj (hM0A hzM0) (hM0B hzM0)

/-- If `{j,k}` is separated by exactly `τ_t`, then `{j,k}` is the pair of predecessors of the
endpoints of `τ_t`. -/
theorem key_sep {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ n - 1) {j k : Fin n} (_hjk : j ≠ k)
    (hsep_t : SeparatedBy F t j k)
    (huniq : ∀ s, 1 ≤ s → s ≤ n - 1 → SeparatedBy F s j k → s = t) :
    (j = (partialProduct F (t - 1)).symm (endL F t) ∧
      k = (partialProduct F (t - 1)).symm (endR F t)) ∨
    (j = (partialProduct F (t - 1)).symm (endR F t) ∧
      k = (partialProduct F (t - 1)).symm (endL F t)) := by
  classical
  set P := partialProduct F (t - 1)
  set Q := cyclePartition P
  set Q' := cyclePartition (partialProduct F t)
  set u := P.symm (endL F t)
  set v := P.symm (endR F t)
  set A := Q.part (endL F t)
  set B := Q.part (endR F t)
  have hsep_uv := sep_endpoints F ht1 ht2
  have hcompat := compatibility_partialProduct F ht1 ht2
  have huA : u ∈ A := partialProduct_symm_mem_part F (t - 1) (endL F t)
  have hvB : v ∈ B := partialProduct_symm_mem_part F (t - 1) (endR F t)
  have hA : A ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hB : B ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hAB : A ≠ B := parts_ne_of_swap F ht1 ht2 (transposition_eq_swap_ends F ht1 ht2)
  have hABmem : A ∪ B ∈ Q'.parts := by
    rw [cyclePartition_partialProduct_succ_eq F t ht1 ht2]
    exact Finset.mem_insert_self _ _
  have hsame_jk : Q'.part j = Q'.part k := by
    rw [sameBlock_iff_no_later_separator F t ht2 j k]
    intro s hts hs hsep
    exact absurd (huniq s (by omega) hs hsep) (by omega)
  have hsame_uv : Q'.part u = Q'.part v := by
    rw [sameBlock_iff_no_later_separator F t ht2 u v]
    intro s hts hs hsep
    exact absurd (hsep_uv.2 s (by omega) hs hsep) (by omega)
  have hdiff_jk : Q.part j ≠ Q.part k := by
    intro heq
    have hstep := (sameBlock_succ_iff F (k := t) (by omega) ht2 j k).mp (by simpa using heq)
    exact hstep.2 hsep_t
  have hlateA : ∀ x ∈ A, ∀ y' ∈ A, ∀ s, t ≤ s → s ≤ n - 1 → ¬ SeparatedBy F s x y' := by
    intro x hx y' hy' s hts hs hsep
    rcases eq_or_lt_of_le hts with rfl | hgt
    · have hxI : x ∈ intervalF (endL F t) (endR F t) := by simpa [mem_intervalF] using hcompat.1 x hx
      have hyI : y' ∈ intervalF (endL F t) (endR F t) := by simpa [mem_intervalF] using hcompat.1 y' hy'
      rw [separatedBy_iff F t ht1 ht2] at hsep; tauto
    · have hxAB : x ∈ A ∪ B := Finset.mem_union_left B hx
      have hyAB : y' ∈ A ∪ B := Finset.mem_union_left B hy'
      have heq : Q'.part x = Q'.part y' := by
        rw [Q'.part_eq_of_mem hABmem hxAB, Q'.part_eq_of_mem hABmem hyAB]
      exact (sameBlock_iff_no_later_separator F t ht2 x y').mp heq s hgt hs hsep
  have hlateB : ∀ x ∈ B, ∀ y' ∈ B, ∀ s, t ≤ s → s ≤ n - 1 → ¬ SeparatedBy F s x y' := by
    intro x hx y' hy' s hts hs hsep
    rcases eq_or_lt_of_le hts with rfl | hgt
    · have hxI : x ∉ intervalF (endL F t) (endR F t) := by
        intro h; simp only [mem_intervalF] at h
        rcases hcompat.2.1 x hx with h' | h' <;> omega
      have hyI : y' ∉ intervalF (endL F t) (endR F t) := by
        intro h; simp only [mem_intervalF] at h
        rcases hcompat.2.1 y' hy' with h' | h' <;> omega
      rw [separatedBy_iff F t ht1 ht2] at hsep; tauto
    · have hxAB : x ∈ A ∪ B := Finset.mem_union_right A hx
      have hyAB : y' ∈ A ∪ B := Finset.mem_union_right A hy'
      have heq : Q'.part x = Q'.part y' := by
        rw [Q'.part_eq_of_mem hABmem hxAB, Q'.part_eq_of_mem hABmem hyAB]
      exact (sameBlock_iff_no_later_separator F t ht2 x y').mp heq s hgt hs hsep
  -- case analysis on which merged block contains `j`
  have hcase : ∀ x y : Fin n, x ∈ A ∪ B → y ∈ A ∪ B →
      x ≠ y → SeparatedBy F t x y →
      (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) → True := fun _ _ _ _ _ _ _ => trivial
  rcases merge_blocks_pair F ht1 ht2 hsame_jk hdiff_jk with ⟨hjA, hkB⟩ | ⟨hjB, hkA⟩
  · -- j ∈ A, k ∈ B
    have hjA' : j ∈ A := by
      have h := Q.mem_part (Finset.mem_univ j)
      rwa [hjA] at h
    have hkB' : k ∈ B := by
      have h := Q.mem_part (Finset.mem_univ k)
      rwa [hkB] at h
    have hjAB : j ∈ A ∪ B := Finset.mem_union_left B hjA'
    have hkAB : k ∈ A ∪ B := Finset.mem_union_right A hkB'
    have huAB : u ∈ A ∪ B := Finset.mem_union_left B huA
    have hvAB : v ∈ A ∪ B := Finset.mem_union_right A hvB
    have hlate_ju := hlateA j hjA' u huA
    have hlate_vk := hlateB v hvB k hkB'
    have hsep_eq : ∀ s, 1 ≤ s → s ≤ n - 1 → (SeparatedBy F s j u ↔ SeparatedBy F s v k) := by
      intro s hs1 hs2
      by_cases hst : s < t
      · have hnk : ¬ SeparatedBy F s j k := fun h => by
          have := huniq s hs1 hs2 h; omega
        have huv : ¬ SeparatedBy F s u v := fun h => by
          have := hsep_uv.2 s hs1 hs2 h; omega
        exact separatedBy_xor_cancel F hnk huv
      · exact ⟨fun h => absurd h (hlate_ju s (by omega) hs2),
          fun h => absurd h (hlate_vk s (by omega) hs2)⟩
    have hju : j = u := eq_of_sep_eq F ht2 hAB hjA' huA hvB hkB' hsep_eq hlate_ju
    have hkv : k = v := by
      have hsep_eq' : ∀ s, 1 ≤ s → s ≤ n - 1 → (SeparatedBy F s k v ↔ SeparatedBy F s u j) := by
        intro s hs1 hs2
        have h1 := hsep_eq s hs1 hs2
        constructor
        · intro h; exact (separatedBy_comm F).mp (h1.mpr ((separatedBy_comm F).mpr h))
        · intro h; exact (separatedBy_comm F).mpr (h1.mp ((separatedBy_comm F).mp h))
      exact eq_of_sep_eq F ht2 (a := endR F t) (b := endL F t) (by simpa using hAB.symm)
        hkB' hvB huA hjA' hsep_eq' (fun s hts hs h => hlate_vk s hts hs ((separatedBy_comm F).mpr h))
    exact Or.inl ⟨hju, hkv⟩
  · -- j ∈ B, k ∈ A
    have hjB' : j ∈ B := by
      have h := Q.mem_part (Finset.mem_univ j)
      rwa [hjB] at h
    have hkA' : k ∈ A := by
      have h := Q.mem_part (Finset.mem_univ k)
      rwa [hkA] at h
    have hjAB : j ∈ A ∪ B := Finset.mem_union_right A hjB'
    have hkAB : k ∈ A ∪ B := Finset.mem_union_left B hkA'
    have huAB : u ∈ A ∪ B := Finset.mem_union_left B huA
    have hvAB : v ∈ A ∪ B := Finset.mem_union_right A hvB
    have hlate_ku := hlateA k hkA' u huA
    have hlate_vj := hlateB v hvB j hjB'
    have hsep_eq : ∀ s, 1 ≤ s → s ≤ n - 1 → (SeparatedBy F s k u ↔ SeparatedBy F s v j) := by
      intro s hs1 hs2
      by_cases hst : s < t
      · have hnk : ¬ SeparatedBy F s k j := fun h => by
          have := huniq s hs1 hs2 ((separatedBy_comm F).mpr h); omega
        have huv : ¬ SeparatedBy F s u v := fun h => by
          have := hsep_uv.2 s hs1 hs2 h; omega
        exact separatedBy_xor_cancel F hnk huv
      · exact ⟨fun h => absurd h (hlate_ku s (by omega) hs2),
          fun h => absurd h (hlate_vj s (by omega) hs2)⟩
    have hku : k = u := eq_of_sep_eq F ht2 hAB hkA' huA hvB hjB' hsep_eq hlate_ku
    have hjv : j = v := by
      have hsep_eq' : ∀ s, 1 ≤ s → s ≤ n - 1 → (SeparatedBy F s j v ↔ SeparatedBy F s u k) := by
        intro s hs1 hs2
        have h1 := hsep_eq s hs1 hs2
        constructor
        · intro h; exact (separatedBy_comm F).mp (h1.mpr ((separatedBy_comm F).mpr h))
        · intro h; exact (separatedBy_comm F).mpr (h1.mp ((separatedBy_comm F).mp h))
      exact eq_of_sep_eq F ht2 (a := endR F t) (b := endL F t) (by simpa using hAB.symm)
        hjB' hvB huA hkA' hsep_eq' (fun s hts hs h => hlate_vj s hts hs ((separatedBy_comm F).mpr h))
    exact Or.inr ⟨hjv, hku⟩

/-- The explicit dual transposition is the swap of the two predecessors of the endpoints. -/
theorem dualTransposition_eq_swap_ends {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ n - 1) :
    dualTransposition F t =
      Equiv.swap ((partialProduct F (t - 1)).symm (endL F t))
        ((partialProduct F (t - 1)).symm (endR F t)) := by
  rw [dualTransposition, transposition_eq_swap_ends F ht1 ht2, conj_swap]
  rfl

omit [Fact (1 ≤ n)] in
/-- The `s`-th transposition of the explicit dual factorization is `d_{n-s}`. -/
theorem transposition_dualFactorizationExplicit {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ n - 1) :
    transposition (dualFactorizationExplicit F) s = dualTransposition F (n - s) := by
  have hs0 : s ≠ 0 := by omega
  simp only [transposition, hs0, ↓reduceIte]
  have hv : (dualFactorizationExplicit F).1.1.getD (s - 1) 1 =
      (dualWordList F).getD (s - 1) 1 := rfl
  rw [hv, List.getD_eq_getElem?_getD]
  have h : (dualWordList F)[s - 1]? = some (dualTransposition F (n - s)) := by
    unfold dualWordList
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some]
    congr 1
    have h1 : 1 + (s - 1) = s := by omega
    have h2 : n - 1 - (s - 1) = n - (1 + (s - 1)) := Nat.sub_sub n 1 (s - 1)
    rw [h1] at h2
    exact congrArg (dualTransposition F) h2
  rw [h]
  simp

omit [Fact (1 ≤ n)] in
/-- Two swaps are equal iff their pairs of endpoints agree. -/
theorem swap_eq_iff {a b j k : Fin n} (hab : a ≠ b) (hjk : j ≠ k) :
    Equiv.swap a b = Equiv.swap j k ↔ (j = a ∧ k = b) ∨ (j = b ∧ k = a) := by
  constructor
  · intro h
    have hsupp : ({a, b} : Finset (Fin n)) = {j, k} := by
      rw [← Equiv.Perm.support_swap hab, h, Equiv.Perm.support_swap hjk]
    have ha' : a ∈ ({j, k} : Finset (Fin n)) := by rw [← hsupp]; simp
    have hb' : b ∈ ({j, k} : Finset (Fin n)) := by rw [← hsupp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Equiv.swap_comm _ _

/-- The explicit dual factorization is dual to `F`. -/
theorem isDualFactorization_explicit : IsDualFactorization F (dualFactorizationExplicit F) := by
  intro s hs1 hs2 j k hjk
  have ht1 : 1 ≤ n - s := by omega
  have ht2 : n - s ≤ n - 1 := by omega
  set t := n - s
  set u := (partialProduct F (t - 1)).symm (endL F t)
  set v := (partialProduct F (t - 1)).symm (endR F t)
  have hsep := sep_endpoints F ht1 ht2
  have huv : u ≠ v := by
    intro h
    have h1 := (endL_lt_endR F ht1 ht2).ne
    have h2 : (partialProduct F (t - 1)).symm (endL F t) =
        (partialProduct F (t - 1)).symm (endR F t) := h
    exact h1 ((partialProduct F (t - 1)).symm.injective h2)
  have hDE : DualEdge F u v s := by
    refine ⟨hs1, hs2, ?_, ?_⟩
    · have : n - s = t := rfl
      rw [this]; exact hsep.1
    · intro s' hs1' hs2' hsep'
      have := hsep.2 s' hs1' hs2' hsep'
      omega
  rw [transposition_dualFactorizationExplicit F hs1 hs2, dualTransposition_eq_swap_ends F ht1 ht2]
  rw [swap_eq_iff huv hjk]
  constructor
  · intro hD
    rcases hD with ⟨-, -, hsep_jk, huniq_jk⟩
    have h := key_sep F ht1 ht2 hjk (by simpa [t] using hsep_jk) (by
      intro s' hs1' hs2' hsep'
      have := huniq_jk s' hs1' hs2' hsep'
      omega)
    rcases h with ⟨hj, hk⟩ | ⟨hj, hk⟩
    · exact Or.inl ⟨hj, hk⟩
    · exact Or.inr ⟨hj, hk⟩
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hDE
    · rw [h1, h2]
      refine ⟨hs1, hs2, ?_, ?_⟩
      · exact (separatedBy_comm F).mp hsep.1
      · intro s' hs1' hs2' hsep'
        exact hsep.2 s' hs1' hs2' ((separatedBy_comm F).mp hsep')

/-- Lemma 4.1: existence and uniqueness of the dual factorization. -/
theorem lemma_4_1_proof (n : ℕ) (F : Factorization n) : ∃! G : Factorization n,
    IsDualFactorization F G := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniq : ∀ G G' : Factorization 0, G = G' := by
      intro G G'
      apply Subtype.ext; apply Subtype.ext
      have h1 : G.1.1.length = 0 := factorization_length G
      have h2 : G'.1.1.length = 0 := factorization_length G'
      exact (List.eq_nil_of_length_eq_zero h1).trans (List.eq_nil_of_length_eq_zero h2).symm
    refine ⟨F, ?_, fun G _ => huniq G F⟩
    intro s hs1 hs2
    omega
  · refine ⟨dualFactorizationExplicit F, @isDualFactorization_explicit n ⟨hn⟩ F, fun G hG => ?_⟩
    apply Subtype.ext; apply Subtype.ext
    apply List.ext_getElem
    · rw [factorization_length G, factorization_length (dualFactorizationExplicit F)]
    · intro i hi1 hi2
      have hk1 : 1 ≤ i + 1 := by omega
      have hk2 : i + 1 ≤ n - 1 := by
        have h := factorization_length G
        omega
      have h1 := transposition_succ_of_lt G (k := i) (by
        have h := factorization_length G
        omega)
      have h2 := transposition_succ_of_lt (dualFactorizationExplicit F) (k := i) (by
        have h := factorization_length (dualFactorizationExplicit F)
        omega)
      have hs1 : 1 ≤ i + 1 := hk1
      have hs2 : i + 1 ≤ n - 1 := hk2
      set t := n - (i + 1)
      have ht1 : 1 ≤ t := by omega
      have ht2 : t ≤ n - 1 := by omega
      set u := (partialProduct F (t - 1)).symm (@endL n ⟨hn⟩ F t)
      set v := (partialProduct F (t - 1)).symm (@endR n ⟨hn⟩ F t)
      have hsep := @sep_endpoints n ⟨hn⟩ F t ht1 ht2
      have huv : u ≠ v := by
        intro h
        exact (@endL_lt_endR n ⟨hn⟩ F t ht1 ht2).ne
          ((partialProduct F (t - 1)).symm.injective (by simpa [u, v] using h))
      have hDE : DualEdge F u v (i + 1) := by
        refine ⟨by omega, by omega, ?_, ?_⟩
        · have : n - (i + 1) = t := rfl
          rw [this]; exact hsep.1
        · intro s' hs1' hs2' hsep'
          have := hsep.2 s' hs1' hs2' hsep'
          omega
      have hG' := (hG (i + 1) hs1 hs2 u v huv).mp hDE
      have hD' := (@isDualFactorization_explicit n ⟨hn⟩ F (i + 1) hs1 hs2 u v huv).mp hDE
      have htrans : transposition G (i + 1) = transposition (dualFactorizationExplicit F) (i + 1) :=
        hG'.trans hD'.symm
      rw [← h1, ← h2]
      exact htrans

end Invariant

end MinimalFactorizationTrajectories.Proofs.Lemma41
