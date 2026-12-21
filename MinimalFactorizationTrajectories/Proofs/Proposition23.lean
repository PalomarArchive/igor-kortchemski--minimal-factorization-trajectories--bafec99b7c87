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
public import BGW.Spine.ShapeLocalLimitAux
public import BGW.Combinatorics.PoissonCayleyAuxBorel
public import Mathlib.Probability.Distributions.Uniform

/-!
# Proof of Proposition 2.3

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
It proves the conditional theorem `proposition_2_3_of`, taking Proposition 2.2 as a hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MinimalFactorizationTrajectories
open BGW BGW.LocallyFinite BGW.Spine
open BGW.Combinatorics BGW.Combinatorics.PoissonCayleyAux
open scoped BigOperators ENNReal NNReal

namespace MinimalFactorizationTrajectories.Proofs.Proposition23

lemma uniformOn_eq_uniformOfFinset {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {S : Set β} (hS : S.Finite) :
    uniformOn S = Measure.uniformOfFinset hS.toFinset := by
  classical
  ext A hA
  rw [uniformOn, ProbabilityTheory.cond_apply hS.measurableSet,
    Measure.uniformOfFinset_apply, Measure.count_apply_finite S hS]
  have hfin : (S ∩ A).Finite := hS.inter_of_left A
  have hset : hfin.toFinset = hS.toFinset.filter (fun x => x ∈ A) := by
    ext x
    simp
  rw [Measure.count_apply_finite (S ∩ A) hfin, hset]
  simp only [div_eq_mul_inv, mul_comm]

noncomputable def rootVertex (t : PlaneTree) : t.Vertex := ⟨[], t.isVertex_nil⟩

noncomputable def permLabel (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) (w : t.Vertex) : Fin n := by
  classical
  by_cases hw : w.1 = []
  · exact ⟨0, hn⟩
  · let i := pointedPlaneIndexOfVertex w hw
    refine ⟨(π i).val + 1, ?_⟩
    have hi : (π i).val < t.size - 1 := (π i).isLt
    omega

lemma permLabel_root (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) :
    permLabel n hn t ht π (rootVertex t) = ⟨0, hn⟩ := by
  classical
  simp [permLabel, rootVertex]

lemma permLabel_nonroot_val (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) (w : t.Vertex) (hw : w.1 ≠ []) :
    (permLabel n hn t ht π w).val =
      (π (pointedPlaneIndexOfVertex w hw)).val + 1 := by
  classical
  simp [permLabel, hw]

lemma permLabel_injective (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) :
    Function.Injective (permLabel n hn t ht π) := by
  classical
  intro w₁ w₂ h
  by_cases h1 : w₁.1 = []
  · by_cases h2 : w₂.1 = []
    · exact Subtype.ext (h1.trans h2.symm)
    · have hv1 : (permLabel n hn t ht π w₁).val = 0 := by
        have hw1 : w₁ = rootVertex t := Subtype.ext h1
        rw [hw1, permLabel_root]
      have hv2 : (permLabel n hn t ht π w₂).val =
          (π (pointedPlaneIndexOfVertex w₂ h2)).val + 1 :=
        permLabel_nonroot_val n hn t ht π w₂ h2
      have := congrArg Fin.val h
      omega
  · by_cases h2 : w₂.1 = []
    · have hv2 : (permLabel n hn t ht π w₂).val = 0 := by
        have hw2 : w₂ = rootVertex t := Subtype.ext h2
        rw [hw2, permLabel_root]
      have hv1 : (permLabel n hn t ht π w₁).val =
          (π (pointedPlaneIndexOfVertex w₁ h1)).val + 1 :=
        permLabel_nonroot_val n hn t ht π w₁ h1
      have := congrArg Fin.val h
      omega
    · have hv1 := permLabel_nonroot_val n hn t ht π w₁ h1
      have hv2 := permLabel_nonroot_val n hn t ht π w₂ h2
      have hvals := congrArg Fin.val h
      rw [hv1, hv2] at hvals
      have hi : pointedPlaneIndexOfVertex w₁ h1 = pointedPlaneIndexOfVertex w₂ h2 :=
        π.injective (Fin.ext (by omega))
      have haddr : w₁.1 = w₂.1 := by
        rw [← nonRootDfsAddress_pointedPlaneIndexOfVertex w₁ h1,
          ← nonRootDfsAddress_pointedPlaneIndexOfVertex w₂ h2, hi]
      exact Subtype.ext haddr

lemma permLabel_surjective (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) :
    Function.Surjective (permLabel n hn t ht π) := by
  classical
  intro a
  by_cases h0 : a.val = 0
  · refine ⟨rootVertex t, ?_⟩
    rw [permLabel_root]
    ext
    exact h0.symm
  · have hpos : 0 < a.val := by omega
    have hk : a.val - 1 < t.size - 1 := by
      have := a.isLt
      omega
    let i : Fin (t.size - 1) := π.symm ⟨a.val - 1, hk⟩
    let w : t.Vertex := ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩
    have hw : w.1 ≠ [] := nonRootDfsAddress_ne_nil t i
    refine ⟨w, ?_⟩
    apply Fin.ext
    rw [permLabel_nonroot_val n hn t ht π w hw]
    have hidx : pointedPlaneIndexOfVertex w hw = i := by
      apply nonRootDfsAddress_injective t
      exact nonRootDfsAddress_pointedPlaneIndexOfVertex w hw
    rw [hidx]
    change (π (π.symm ⟨a.val - 1, hk⟩)).val + 1 = a.val
    rw [Equiv.apply_symm_apply]
    dsimp
    omega

noncomputable def labelOfPerm (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) : t.Vertex ≃ Fin n :=
  Equiv.ofBijective (permLabel n hn t ht π)
    ⟨permLabel_injective n hn t ht π, permLabel_surjective n hn t ht π⟩

@[simp] lemma labelOfPerm_apply (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) (w : t.Vertex) :
    labelOfPerm n hn t ht π w = permLabel n hn t ht π w := by
  rfl

lemma labelOfPerm_root (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) :
    labelOfPerm n hn t ht π (rootVertex t) = ⟨0, hn⟩ :=
  permLabel_root n hn t ht π

noncomputable def permOfLabel (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (L : t.Vertex ≃ Fin n) (hroot : L (rootVertex t) = ⟨0, hn⟩) :
    Equiv.Perm (Fin (t.size - 1)) := by
  classical
  have hL : ∀ i : Fin (t.size - 1), 0 < (L ⟨nonRootDfsAddress t i,
      nonRootDfsAddress_isVertex t i⟩).val := by
    intro i
    by_contra h0
    have hval : (L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩).val = 0 := by
      omega
    have heq : L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ = ⟨0, hn⟩ := by
      ext
      exact hval
    have hroot' : L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ = L (rootVertex t) :=
      heq.trans hroot.symm
    have hv : (⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ : t.Vertex) = rootVertex t :=
      L.injective hroot'
    exact nonRootDfsAddress_ne_nil t i (congrArg Subtype.val hv)
  let f : Fin (t.size - 1) → Fin (t.size - 1) := fun i =>
    ⟨(L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩).val - 1, by
      have hpos := hL i
      have hlt : (L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩).val < t.size := by
        rw [ht]
        exact (L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩).isLt
      omega⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hvals := congrArg Fin.val hij
    have hLij : (L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩).val =
        (L ⟨nonRootDfsAddress t j, nonRootDfsAddress_isVertex t j⟩).val := by
      have hpi := hL i
      have hpj := hL j
      dsimp [f] at hvals
      omega
    have hv : (⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ : t.Vertex) =
        ⟨nonRootDfsAddress t j, nonRootDfsAddress_isVertex t j⟩ :=
      L.injective (Fin.ext hLij)
    exact nonRootDfsAddress_injective t (congrArg Subtype.val hv)
  have hfsurj : Function.Surjective f := by
    intro k
    let a : Fin n := ⟨k.val + 1, by
      have hk : k.val < t.size - 1 := k.isLt
      omega⟩
    let v : t.Vertex := L.symm a
    have hv_nonroot : v.1 ≠ [] := by
      intro hnil
      have hvroot : v = rootVertex t := Subtype.ext hnil
      have hLa : L v = L (rootVertex t) := congrArg L hvroot
      have : a = ⟨0, hn⟩ := by
        simpa [v, hroot] using hLa
      have := congrArg Fin.val this
      simp [a] at this
    let i : Fin (t.size - 1) := pointedPlaneIndexOfVertex v hv_nonroot
    refine ⟨i, ?_⟩
    have hvi : (⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ : t.Vertex) = v := by
      apply Subtype.ext
      exact nonRootDfsAddress_pointedPlaneIndexOfVertex v hv_nonroot
    have hLval : (L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩).val = k.val + 1 := by
      rw [hvi]
      change (L (L.symm a)).val = k.val + 1
      rw [L.apply_symm_apply]
    apply Fin.ext
    dsimp [f]
    rw [hLval]
    omega
  exact Equiv.ofBijective f ⟨hfinj, hfsurj⟩

lemma permOfLabel_apply (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (L : t.Vertex ≃ Fin n) (hroot : L (rootVertex t) = ⟨0, hn⟩)
    (i : Fin (t.size - 1)) :
    (permOfLabel n hn t ht L hroot i).val =
      (L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩).val - 1 := by
  classical
  -- permOfLabel is Equiv.ofBijective f, so applying it equals f
  have hL : ∀ i : Fin (t.size - 1), 0 < (L ⟨nonRootDfsAddress t i,
      nonRootDfsAddress_isVertex t i⟩).val := by
    intro i
    by_contra h0
    have hval : (L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩).val = 0 := by omega
    have heq : L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ = ⟨0, hn⟩ := by
      ext; exact hval
    have hroot' : L ⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ = L (rootVertex t) :=
      heq.trans hroot.symm
    have hv : (⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ : t.Vertex) = rootVertex t :=
      L.injective hroot'
    exact nonRootDfsAddress_ne_nil t i (congrArg Subtype.val hv)
  rfl



lemma permOfLabel_permLabel (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) :
    permOfLabel n hn t ht (labelOfPerm n hn t ht π) (labelOfPerm_root n hn t ht π) = π := by
  classical
  ext i
  rw [permOfLabel_apply]
  change (permLabel n hn t ht π
    (⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ : t.Vertex)).val - 1 = (π i).val
  have hne : nonRootDfsAddress t i ≠ [] := nonRootDfsAddress_ne_nil t i
  have hidx : pointedPlaneIndexOfVertex
      (⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ : t.Vertex) hne = i := by
    apply nonRootDfsAddress_injective t
    exact nonRootDfsAddress_pointedPlaneIndexOfVertex _ hne
  have hval := permLabel_nonroot_val n hn t ht π
    (⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ : t.Vertex) hne
  have hval' : (permLabel n hn t ht π
      (⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ : t.Vertex)).val =
      (π i).val + 1 := by simpa [hidx] using hval
  omega

lemma permLabel_permOfLabel (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (L : t.Vertex ≃ Fin n) (hroot : L (rootVertex t) = ⟨0, hn⟩) (w : t.Vertex) :
    labelOfPerm n hn t ht (permOfLabel n hn t ht L hroot) w = L w := by
  classical
  by_cases hw : w.1 = []
  · have hwroot : w = rootVertex t := Subtype.ext hw
    rw [hwroot, labelOfPerm_root, hroot]
  · have hLpos : 0 < (L w).val := by
      by_contra h0
      have hval : (L w).val = 0 := by omega
      have heq : L w = ⟨0, hn⟩ := by ext; exact hval
      have hroot' : L w = L (rootVertex t) := heq.trans hroot.symm
      have hwroot : w = rootVertex t := L.injective hroot'
      exact hw (congrArg Subtype.val hwroot)
    apply Fin.ext
    change (permLabel n hn t ht (permOfLabel n hn t ht L hroot) w).val = (L w).val
    rw [permLabel_nonroot_val n hn t ht _ w hw, permOfLabel_apply]
    let i := pointedPlaneIndexOfVertex w hw
    have hv : (⟨nonRootDfsAddress t i, nonRootDfsAddress_isVertex t i⟩ : t.Vertex) = w := by
      apply Subtype.ext
      exact nonRootDfsAddress_pointedPlaneIndexOfVertex w hw
    rw [hv]
    omega



lemma positiveAddress_ne_nil {u : List ℕ} (hu : u ≠ []) :
    PlaneTree.positiveAddress u ≠ [] := by
  intro h
  apply hu
  simpa [PlaneTree.positiveAddress] using h

noncomputable def labelOfMarks (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (marks : EdgeMarks ℝ)
    (hbij : Set.BijOn marks {u | u ≠ [] ∧ Present t.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) : t.Vertex → Fin n := by
  classical
  intro w
  by_cases hw : w.1 = []
  · exact ⟨0, hn⟩
  · let u : Address := PlaneTree.positiveAddress w.1
    have hu_mem : u ∈ {u | u ≠ [] ∧ Present t.toLocallyFinite u} :=
      ⟨positiveAddress_ne_nil hw, (PlaneTree.present_toLocallyFinite t w.1).mpr w.2⟩
    have hmem := hbij.mapsTo hu_mem
    let j := Classical.choose hmem
    have hj := Classical.choose_spec hmem
    exact ⟨j, by omega⟩

lemma labelOfMarks_mark (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (marks : EdgeMarks ℝ)
    (hbij : Set.BijOn marks {u | u ≠ [] ∧ Present t.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (w : t.Vertex) (hw : w.1 ≠ []) :
    ((labelOfMarks n hn t marks hbij w).val : ℝ) = marks (PlaneTree.positiveAddress w.1) := by
  classical
  have hu_mem : PlaneTree.positiveAddress w.1 ∈
      {u | u ≠ [] ∧ Present t.toLocallyFinite u} :=
    ⟨positiveAddress_ne_nil hw, (PlaneTree.present_toLocallyFinite t w.1).mpr w.2⟩
  have hmem := hbij.mapsTo hu_mem
  have hval : (labelOfMarks n hn t marks hbij w).val = Classical.choose hmem := by
    simp only [labelOfMarks]
    rw [dite_eq_right hw]
  rw [hval]
  exact (Classical.choose_spec hmem).2.2.symm

lemma labelOfMarks_root (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (marks : EdgeMarks ℝ)
    (hbij : Set.BijOn marks {u | u ≠ [] ∧ Present t.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    labelOfMarks n hn t marks hbij (rootVertex t) = ⟨0, hn⟩ := by
  classical
  simp [labelOfMarks, rootVertex]

lemma labelOfMarks_nonroot_ge_one (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (marks : EdgeMarks ℝ)
    (hbij : Set.BijOn marks {u | u ≠ [] ∧ Present t.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (w : t.Vertex) (hw : w.1 ≠ []) :
    1 ≤ (labelOfMarks n hn t marks hbij w).val := by
  classical
  have hu_mem : PlaneTree.positiveAddress w.1 ∈
      {u | u ≠ [] ∧ Present t.toLocallyFinite u} :=
    ⟨positiveAddress_ne_nil hw, (PlaneTree.present_toLocallyFinite t w.1).mpr w.2⟩
  have hmem := hbij.mapsTo hu_mem
  have hj := Classical.choose_spec hmem
  have hval : (labelOfMarks n hn t marks hbij w).val = Classical.choose hmem := by
    simp only [labelOfMarks]
    rw [dite_eq_right hw]
  omega

lemma labelOfMarks_injective (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (marks : EdgeMarks ℝ)
    (hbij : Set.BijOn marks {u | u ≠ [] ∧ Present t.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    Function.Injective (labelOfMarks n hn t marks hbij) := by
  classical
  intro w₁ w₂ h
  by_cases h1 : w₁.1 = []
  · by_cases h2 : w₂.1 = []
    · exact Subtype.ext (h1.trans h2.symm)
    · have hv1 : (labelOfMarks n hn t marks hbij w₁).val = 0 := by
        have hw1 : w₁ = rootVertex t := Subtype.ext h1
        rw [hw1, labelOfMarks_root]
      have hge := labelOfMarks_nonroot_ge_one n hn t marks hbij w₂ h2
      have hvals := congrArg Fin.val h
      rw [hv1] at hvals
      omega
  · by_cases h2 : w₂.1 = []
    · have hv2 : (labelOfMarks n hn t marks hbij w₂).val = 0 := by
        have hw2 : w₂ = rootVertex t := Subtype.ext h2
        rw [hw2, labelOfMarks_root]
      have hge := labelOfMarks_nonroot_ge_one n hn t marks hbij w₁ h1
      have hvals := congrArg Fin.val h
      rw [hv2] at hvals
      omega
    · have hmark1 := labelOfMarks_mark n hn t marks hbij w₁ h1
      have hmark2 := labelOfMarks_mark n hn t marks hbij w₂ h2
      have hvals := congrArg Fin.val h
      have hmarksEq : marks (PlaneTree.positiveAddress w₁.1) =
          marks (PlaneTree.positiveAddress w₂.1) := by
        rw [← hmark1, ← hmark2, hvals]
      have hu_mem1 : PlaneTree.positiveAddress w₁.1 ∈
          {u | u ≠ [] ∧ Present t.toLocallyFinite u} :=
        ⟨positiveAddress_ne_nil h1, (PlaneTree.present_toLocallyFinite t w₁.1).mpr w₁.2⟩
      have hu_mem2 : PlaneTree.positiveAddress w₂.1 ∈
          {u | u ≠ [] ∧ Present t.toLocallyFinite u} :=
        ⟨positiveAddress_ne_nil h2, (PlaneTree.present_toLocallyFinite t w₂.1).mpr w₂.2⟩
      have haddr := hbij.injOn hu_mem1 hu_mem2 hmarksEq
      have hinj := List.map_injective_iff.mpr Nat.succ_injective
      exact Subtype.ext (hinj haddr)

lemma labelOfMarks_surjective (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (marks : EdgeMarks ℝ)
    (hbij : Set.BijOn marks {u | u ≠ [] ∧ Present t.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    Function.Surjective (labelOfMarks n hn t marks hbij) := by
  classical
  intro a
  by_cases h0 : a.val = 0
  · refine ⟨rootVertex t, ?_⟩
    rw [labelOfMarks_root]
    ext
    exact h0.symm
  · have ha1 : 1 ≤ a.val := by omega
    have ha2 : a.val ≤ n - 1 := by have := a.isLt; omega
    have hr_mem : (a.val : ℝ) ∈
        {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j} :=
      ⟨a.val, ha1, ha2, rfl⟩
    obtain ⟨u, hu_dom, hu_mark⟩ := hbij.surjOn hr_mem
    obtain ⟨hu_ne, hu_present⟩ := hu_dom
    obtain ⟨v, hv⟩ := PlaneTree.exists_positiveAddress_of_present hu_present
    have hv_vertex : t.IsVertex v := by
      apply (PlaneTree.present_toLocallyFinite t v).mp
      rwa [hv]
    let w : t.Vertex := ⟨v, hv_vertex⟩
    have hw_ne : w.1 ≠ [] := by
      intro hvnil
      change v = [] at hvnil
      apply hu_ne
      rw [← hv, hvnil]
      rfl
    refine ⟨w, ?_⟩
    apply Fin.ext
    have hmark := labelOfMarks_mark n hn t marks hbij w hw_ne
    have hu_eq : marks (PlaneTree.positiveAddress w.1) = (a.val : ℝ) := by
      simp only [w, hv, hu_mark]
    have hval_real : ((labelOfMarks n hn t marks hbij w).val : ℝ) = (a.val : ℝ) := by
      rw [hmark, hu_eq]
    exact_mod_cast hval_real

noncomputable def labelEquivOfMarks (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (marks : EdgeMarks ℝ)
    (hbij : Set.BijOn marks {u | u ≠ [] ∧ Present t.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) : t.Vertex ≃ Fin n :=
  Equiv.ofBijective (labelOfMarks n hn t marks hbij)
    ⟨labelOfMarks_injective n hn t marks hbij, labelOfMarks_surjective n hn t marks hbij⟩

@[simp] lemma labelEquivOfMarks_apply (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (marks : EdgeMarks ℝ)
    (hbij : Set.BijOn marks {u | u ≠ [] ∧ Present t.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) (w : t.Vertex) :
    labelEquivOfMarks n hn t marks hbij w = labelOfMarks n hn t marks hbij w := rfl

lemma labelEquivOfMarks_root (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (marks : EdgeMarks ℝ)
    (hbij : Set.BijOn marks {u | u ≠ [] ∧ Present t.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    labelEquivOfMarks n hn t marks hbij (rootVertex t) = ⟨0, hn⟩ :=
  labelOfMarks_root n hn t marks hbij

lemma labelEquivOfMarks_mark (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (marks : EdgeMarks ℝ)
    (hbij : Set.BijOn marks {u | u ≠ [] ∧ Present t.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (w : t.Vertex) (hw : w.1 ≠ []) :
    ((labelEquivOfMarks n hn t marks hbij w).val : ℝ) =
      marks (PlaneTree.positiveAddress w.1) :=
  labelOfMarks_mark n hn t marks hbij w hw



lemma treeAdjacent_positiveAddress_iff (t : PlaneTree) (u v : t.Vertex) :
    TreeAdjacent t.toLocallyFinite (PlaneTree.positiveAddress u.1)
      (PlaneTree.positiveAddress v.1) ↔ t.vertexGraph.Adj u v := by
  have hpres_u : Present t.toLocallyFinite (PlaneTree.positiveAddress u.1) :=
    (PlaneTree.present_toLocallyFinite t u.1).mpr u.2
  have hpres_v : Present t.toLocallyFinite (PlaneTree.positiveAddress v.1) :=
    (PlaneTree.present_toLocallyFinite t v.1).mpr v.2
  have hn_u : PlaneTree.positiveAddress u.1 ≠ [] ↔ u.1 ≠ [] := by
    simp [PlaneTree.positiveAddress]
  have hn_v : PlaneTree.positiveAddress v.1 ≠ [] ↔ v.1 ≠ [] := by
    simp [PlaneTree.positiveAddress]
  have hdrop_u : (PlaneTree.positiveAddress u.1).dropLast =
      PlaneTree.positiveAddress u.1.dropLast := List.map_dropLast.symm
  have hdrop_v : (PlaneTree.positiveAddress v.1).dropLast =
      PlaneTree.positiveAddress v.1.dropLast := List.map_dropLast.symm
  have hinj : Function.Injective (PlaneTree.positiveAddress : List ℕ → List ℕ) :=
    List.map_injective_iff.mpr Nat.succ_injective
  have hA : (PlaneTree.positiveAddress u.1 ≠ [] ∧
      (PlaneTree.positiveAddress u.1).dropLast = PlaneTree.positiveAddress v.1) ↔
      (u.1 ≠ [] ∧ u.1.dropLast = v.1) := by
    rw [hn_u, hdrop_u, hinj.eq_iff]
  have hB : (PlaneTree.positiveAddress v.1 ≠ [] ∧
      (PlaneTree.positiveAddress v.1).dropLast = PlaneTree.positiveAddress u.1) ↔
      (v.1 ≠ [] ∧ v.1.dropLast = u.1) := by
    rw [hn_v, hdrop_v, hinj.eq_iff]
  have hAB : ((PlaneTree.positiveAddress u.1 ≠ [] ∧
      (PlaneTree.positiveAddress u.1).dropLast = PlaneTree.positiveAddress v.1) ∨
      (PlaneTree.positiveAddress v.1 ≠ [] ∧
      (PlaneTree.positiveAddress v.1).dropLast = PlaneTree.positiveAddress u.1)) ↔
      ((u.1 ≠ [] ∧ u.1.dropLast = v.1) ∨ (v.1 ≠ [] ∧ v.1.dropLast = u.1)) := by
    rw [hA, hB]
  unfold TreeAdjacent
  have hpresiff : (Present t.toLocallyFinite (PlaneTree.positiveAddress u.1) ∧
      Present t.toLocallyFinite (PlaneTree.positiveAddress v.1) ∧
      ((PlaneTree.positiveAddress u.1 ≠ [] ∧
          (PlaneTree.positiveAddress u.1).dropLast = PlaneTree.positiveAddress v.1) ∨
        (PlaneTree.positiveAddress v.1 ≠ [] ∧
          (PlaneTree.positiveAddress v.1).dropLast = PlaneTree.positiveAddress u.1))) ↔
      ((PlaneTree.positiveAddress u.1 ≠ [] ∧
          (PlaneTree.positiveAddress u.1).dropLast = PlaneTree.positiveAddress v.1) ∨
        (PlaneTree.positiveAddress v.1 ≠ [] ∧
          (PlaneTree.positiveAddress v.1).dropLast = PlaneTree.positiveAddress u.1)) := by
    constructor
    · intro h
      exact h.2.2
    · intro h
      exact ⟨hpres_u, hpres_v, h⟩
  rw [hpresiff, hAB, pointed_vertexGraph_adj_iff (t := t) u v]

lemma uniformEdgeOrderMarks_nonRootVertex (t : PlaneTree)
    (π : Equiv.Perm (Fin (t.size - 1))) (w : t.Vertex) (hw : w.1 ≠ []) :
    uniformEdgeOrderMarks t π w.1 =
      ((((π (pointedPlaneIndexOfVertex w hw)).val + 1 : ℕ) : ℝ) / (t.size : ℝ)) := by
  have hwaddr : nonRootDfsAddress t (pointedPlaneIndexOfVertex w hw) = w.1 :=
    nonRootDfsAddress_pointedPlaneIndexOfVertex w hw
  rw [← hwaddr, uniformEdgeOrderMarks_nonRootDfsAddress]

lemma scaledKernelMark (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) (w : t.Vertex) (hw : w.1 ≠ []) :
    (n : ℝ) * uniformEdgeOrderMarks t π
        ((PlaneTree.positiveAddress w.1).map Nat.pred) =
      (permLabel n hn t ht π w : ℝ) := by
  have hpred : uniformEdgeOrderMarks t π
      ((PlaneTree.positiveAddress w.1).map Nat.pred) = uniformEdgeOrderMarks t π w.1 :=
    map_pred_positiveAddress (uniformEdgeOrderMarks t π) w.1
  rw [hpred, uniformEdgeOrderMarks_nonRootVertex t π w hw]
  rw [permLabel_nonroot_val n hn t ht π w hw]
  have ht0 : (t.size : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt t.size_pos
  rw [← ht]
  field_simp




noncomputable def planeVertexEquivPresent (t : PlaneTree) :
    t.Vertex ≃ {u // Present t.toLocallyFinite u} where
  toFun w := ⟨PlaneTree.positiveAddress w.1,
    (PlaneTree.present_toLocallyFinite t w.1).mpr w.2⟩
  invFun u := by
    classical
    let v := Classical.choose (PlaneTree.exists_positiveAddress_of_present u.2)
    have hv : t.IsVertex v := by
      apply (PlaneTree.present_toLocallyFinite t v).mp
      rw [Classical.choose_spec (PlaneTree.exists_positiveAddress_of_present u.2)]
      exact u.2
    exact ⟨v, hv⟩
  left_inv w := by
    classical
    apply Subtype.ext
    have h := Classical.choose_spec (PlaneTree.exists_positiveAddress_of_present
      ((PlaneTree.present_toLocallyFinite t w.1).mpr w.2))
    exact (List.map_injective_iff.mpr Nat.succ_injective) h
  right_inv u := by
    classical
    apply Subtype.ext
    exact Classical.choose_spec (PlaneTree.exists_positiveAddress_of_present u.2)

@[simp] lemma planeVertexEquivPresent_apply (t : PlaneTree) (w : t.Vertex) :
    (planeVertexEquivPresent t w).1 = PlaneTree.positiveAddress w.1 := rfl



noncomputable def kernelShape (n : ℕ) (t : PlaneTree) (_ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) : PointedEdgeMarkedTree ℝ :=
  pointedShape (t.toLocallyFinite, fun u =>
    (n : ℝ) * uniformEdgeOrderMarks t π (u.map Nat.pred))

noncomputable def xOfPerm (n : ℕ) (hn : 1 ≤ n) (t : {t : PlaneTree // t.size = n})
    (π : Equiv.Perm (Fin (t.1.size - 1))) : RLPT n :=
  ⟨t, labelOfPerm n hn t.1 t.2 π⟩

noncomputable def planeRepOfPointed (x : EdgeMarkedTree ℝ) (hfin : FiniteVertices x.1) : PlaneTree :=
  PlaneTree.equivFiniteVertices.symm ⟨x.1, hfin⟩

lemma planeRepOfPointed_toLocallyFinite (x : EdgeMarkedTree ℝ) (hfin : FiniteVertices x.1) :
    (planeRepOfPointed x hfin).toLocallyFinite = x.1 := by
  exact congrArg Subtype.val (PlaneTree.equivFiniteVertices.apply_symm_apply ⟨x.1, hfin⟩)

lemma planeRepOfPointed_size (x : EdgeMarkedTree ℝ) (hfin : FiniteVertices x.1) {n : ℕ}
    (hcount : vertexCount x.1 = n) : (planeRepOfPointed x hfin).size = n := by
  rw [← hcount]
  change (planeRepOfPointed x hfin).size = {u | Present x.1 u}.ncard
  rw [← ncard_present_toLocallyFinite (planeRepOfPointed x hfin),
    planeRepOfPointed_toLocallyFinite x hfin]

lemma xOfPerm_fibreMap_eq (n : ℕ) (hn : 1 ≤ n) (t : {t : PlaneTree // t.size = n})
    (π : Equiv.Perm (Fin (t.1.size - 1))) :
    fibreMap (xOfPerm n hn t π) =
      (⟨graphOf (xOfPerm n hn t π), (SimpleGraph.Iso.comap
        (labelOfPerm n hn t.1 t.2 π).symm _).isTree_iff.mpr (PlaneTree.vertexGraph_isTree _)⟩,
        ⟨0, hn⟩) := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · exact labelOfPerm_root n hn t.1 t.2 π



noncomputable def xOfPointed (n : ℕ) (hn : 1 ≤ n) (x0 : EdgeMarkedTree ℝ)
    (hfin0 : FiniteVertices x0.1) (hcount0 : vertexCount x0.1 = n)
    (hbij0 : Set.BijOn x0.2 {u | u ≠ [] ∧ Present x0.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) : RLPT n :=
  let t0 := planeRepOfPointed x0 hfin0
  have ht0 : t0.size = n := planeRepOfPointed_size x0 hfin0 hcount0
  have hto : t0.toLocallyFinite = x0.1 := planeRepOfPointed_toLocallyFinite x0 hfin0
  have hbij : Set.BijOn x0.2 {u | u ≠ [] ∧ Present t0.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j} := by
    simpa [hto] using hbij0
  ⟨⟨t0, ht0⟩, labelEquivOfMarks n hn t0 x0.2 hbij⟩

-- lemmas about xOfPointed projections
lemma xOfPointed_fst (n : ℕ) (hn : 1 ≤ n) (x0 : EdgeMarkedTree ℝ)
    (hfin0 : FiniteVertices x0.1) (hcount0 : vertexCount x0.1 = n)
    (hbij0 : Set.BijOn x0.2 {u | u ≠ [] ∧ Present x0.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j}) :
    (xOfPointed n hn x0 hfin0 hcount0 hbij0).1.1 =
      planeRepOfPointed x0 hfin0 := rfl



lemma planeVertexEquivPresent_root (t : PlaneTree) :
    planeVertexEquivPresent t (rootVertex t) = pointedRootVertex t.toLocallyFinite := by
  apply Subtype.ext
  rfl

lemma pointedRootVertex_toLocallyFinite_eq (t : PlaneTree) :
    pointedRootVertex t.toLocallyFinite = ⟨[], present_nil _⟩ := rfl

/-- Equality of edge-labelled shapes forces equality of the associated order-forgetting fibres. -/
lemma fibreMap_xOfPerm_eq_of_kernelShape_eq
    (n : ℕ) (hn : 1 ≤ n) (x0 : EdgeMarkedTree ℝ) (t0 : PlaneTree)
    (ht0 : t0.size = n) (hto : t0.toLocallyFinite = x0.1)
    (L0 : t0.Vertex ≃ Fin n) (hL0root : L0 (rootVertex t0) = ⟨0, hn⟩)
    (hL0mark : ∀ w : t0.Vertex, w.1 ≠ [] →
      ((L0 w).val : ℝ) = x0.2 (PlaneTree.positiveAddress w.1))
    (t : {t : PlaneTree // t.size = n}) (π : Equiv.Perm (Fin (t.1.size - 1)))
    (hshape : kernelShape n t.1 t.2 π = pointedShape x0) :
    fibreMap (xOfPerm n hn t π) = fibreMap ⟨⟨t0, ht0⟩, L0⟩ := by
  classical
  let marks : EdgeMarks ℝ := fun u =>
    (n : ℝ) * uniformEdgeOrderMarks t.1 π (u.map Nat.pred)
  have hshape' : pointedShape (t.1.toLocallyFinite, marks) = pointedShape x0 := by
    simpa [kernelShape, marks] using hshape
  obtain ⟨f, hf, hmarks⟩ := (pointedShape_eq_iff _ _).mp hshape'
  let eT : {u // Present t0.toLocallyFinite u} ≃ {u // Present x0.1 u} :=
    Equiv.subtypeEquivRight (fun u => by rw [hto])
  let g : t.1.Vertex ≃ t0.Vertex :=
    (planeVertexEquivPresent t.1).trans
      (f.trans (eT.symm.trans (planeVertexEquivPresent t0).symm))
  have hgroot : g (rootVertex t.1) = rootVertex t0 := by
    apply (planeVertexEquivPresent t0).injective
    have hgvalroot : planeVertexEquivPresent t0 (g (rootVertex t.1)) =
        eT.symm (f (pointedRootVertex t.1.toLocallyFinite)) := by
      change (planeVertexEquivPresent t0) ((planeVertexEquivPresent t0).symm
        (eT.symm (f (planeVertexEquivPresent t.1 (rootVertex t.1))))) = _
      rw [Equiv.apply_symm_apply, planeVertexEquivPresent_root]
    have hfroot : f (pointedRootVertex t.1.toLocallyFinite) =
        pointedRootVertex x0.1 := hf.1
    rw [hgvalroot, hfroot]
    change (⟨[], present_nil t0.toLocallyFinite⟩ :
        {u // Present t0.toLocallyFinite u}) =
      planeVertexEquivPresent t0 (rootVertex t0)
    rw [planeVertexEquivPresent_root]
    rfl
  have hgval : ∀ w : t.1.Vertex,
      (f (planeVertexEquivPresent t.1 w)).1 = PlaneTree.positiveAddress (g w).1 := by
    intro w
    change (f (planeVertexEquivPresent t.1 w)).1 =
      (planeVertexEquivPresent t0 (planeVertexEquivPresent t0 |>.symm
        (eT.symm (f (planeVertexEquivPresent t.1 w))))).1
    rw [Equiv.apply_symm_apply]
    rfl
  have hgadj : ∀ w₁ w₂ : t.1.Vertex,
      t.1.vertexGraph.Adj w₁ w₂ ↔ t0.vertexGraph.Adj (g w₁) (g w₂) := by
    intro w₁ w₂
    rw [← treeAdjacent_positiveAddress_iff t.1 w₁ w₂,
      ← treeAdjacent_positiveAddress_iff t0 (g w₁) (g w₂)]
    have hadj := hf.2 (planeVertexEquivPresent t.1 w₁) (planeVertexEquivPresent t.1 w₂)
    have hfg1 := hgval w₁
    have hfg2 := hgval w₂
    have htadj : TreeAdjacent t0.toLocallyFinite
        (PlaneTree.positiveAddress (g w₁).1) (PlaneTree.positiveAddress (g w₂).1) ↔
        TreeAdjacent x0.1
          (PlaneTree.positiveAddress (g w₁).1) (PlaneTree.positiveAddress (g w₂).1) := by
      rw [hto]
    rw [hfg1, hfg2] at hadj
    exact hadj.trans htadj.symm
  have hLg : ∀ w : t.1.Vertex,
      labelOfPerm n hn t.1 t.2 π w = L0 (g w) := by
    intro w
    by_cases hw : w.1 = []
    · have hwroot : w = rootVertex t.1 := Subtype.ext hw
      rw [hwroot, labelOfPerm_root, hgroot, hL0root]
    · apply Fin.ext
      have hLw : ((labelOfPerm n hn t.1 t.2 π w).val : ℝ) =
          (n : ℝ) * uniformEdgeOrderMarks t.1 π
            ((PlaneTree.positiveAddress w.1).map Nat.pred) := by
        exact (scaledKernelMark n hn t.1 t.2 π w hw).symm
      have hmark := hmarks (PlaneTree.positiveAddress w.1)
        (by exact (PlaneTree.present_toLocallyFinite t.1 w.1).mpr w.2)
        (by
          intro hnil
          exact (positiveAddress_ne_nil hw) hnil)
      have hfgw : PlaneTree.positiveAddress (g w).1 =
          (f (planeVertexEquivPresent t.1 w)).1 := (hgval w).symm
      have hgw_ne : (g w).1 ≠ [] := by
        intro hnil
        have hpos : PlaneTree.positiveAddress (g w).1 = [] := by
          simp [PlaneTree.positiveAddress, hnil]
        have hfroot : (f (planeVertexEquivPresent t.1 w)).1 = [] := by
          rw [hgval w, hpos]
        have hfp_root : f (planeVertexEquivPresent t.1 w) =
            pointedRootVertex x0.1 := Subtype.ext hfroot
        have hfp_eq : f (planeVertexEquivPresent t.1 w) =
            f (pointedRootVertex t.1.toLocallyFinite) := by
          exact hfp_root.trans hf.1.symm
        have hp_root : planeVertexEquivPresent t.1 w =
            pointedRootVertex t.1.toLocallyFinite := f.injective hfp_eq
        have haddr_nil : PlaneTree.positiveAddress w.1 = [] := by
          have := congrArg Subtype.val hp_root
          exact this
        exact (positiveAddress_ne_nil hw) haddr_nil
      have hL0gw : ((L0 (g w)).val : ℝ) = x0.2 (PlaneTree.positiveAddress (g w).1) :=
        hL0mark (g w) hgw_ne
      have hreal : ((labelOfPerm n hn t.1 t.2 π w).val : ℝ) =
          ((L0 (g w)).val : ℝ) := by
        have hfgw' : PlaneTree.positiveAddress (g w).1 =
            (f ⟨PlaneTree.positiveAddress w.1,
              (PlaneTree.present_toLocallyFinite t.1 w.1).mpr w.2⟩).1 := (hgval w).symm
        have hm : marks (PlaneTree.positiveAddress w.1) =
            x0.2 (PlaneTree.positiveAddress (g w).1) := by
          have h : ((t.1.toLocallyFinite, marks).2 (PlaneTree.positiveAddress w.1)) =
              x0.2 (f ⟨PlaneTree.positiveAddress w.1,
                (PlaneTree.present_toLocallyFinite t.1 w.1).mpr w.2⟩).1 := hmark
          rw [← hfgw'] at h
          exact h
        have hmark' : (n : ℝ) * uniformEdgeOrderMarks t.1 π
            ((PlaneTree.positiveAddress w.1).map Nat.pred) =
            x0.2 (PlaneTree.positiveAddress (g w).1) := hm
        rw [hLw, hmark', hL0gw]
      exact_mod_cast hreal

  apply Prod.ext
  · apply Subtype.ext
    ext a b
    -- graph equality
    change t.1.vertexGraph.Adj ((labelOfPerm n hn t.1 t.2 π).symm a)
        ((labelOfPerm n hn t.1 t.2 π).symm b) ↔
      t0.vertexGraph.Adj (L0.symm a) (L0.symm b)
    have hsymm1 : g ((labelOfPerm n hn t.1 t.2 π).symm a) = L0.symm a := by
      apply L0.injective
      rw [← hLg, Equiv.apply_symm_apply]
      exact (Equiv.apply_symm_apply L0 a).symm
    have hsymm2 : g ((labelOfPerm n hn t.1 t.2 π).symm b) = L0.symm b := by
      apply L0.injective
      rw [← hLg, Equiv.apply_symm_apply]
      exact (Equiv.apply_symm_apply L0 b).symm
    rw [← hsymm1, ← hsymm2]
    exact hgadj _ _
  · change labelOfPerm n hn t.1 t.2 π (rootVertex t.1) = L0 (rootVertex t0)
    rw [hLg (rootVertex t.1), hgroot, hL0root]



/-- Conversely, membership in the order-forgetting fibre determines the edge-labelled shape. -/
lemma kernelShape_eq_of_fibreMap_xOfPerm_eq
    (n : ℕ) (hn : 1 ≤ n) (x0 : EdgeMarkedTree ℝ) (t0 : PlaneTree)
    (ht0 : t0.size = n) (hto : t0.toLocallyFinite = x0.1)
    (L0 : t0.Vertex ≃ Fin n) (hL0root : L0 (rootVertex t0) = ⟨0, hn⟩)
    (hL0mark : ∀ w : t0.Vertex, w.1 ≠ [] →
      ((L0 w).val : ℝ) = x0.2 (PlaneTree.positiveAddress w.1))
    (t : {t : PlaneTree // t.size = n}) (π : Equiv.Perm (Fin (t.1.size - 1)))
    (hfib : fibreMap (xOfPerm n hn t π) = fibreMap ⟨⟨t0, ht0⟩, L0⟩) :
    kernelShape n t.1 t.2 π = pointedShape x0 := by
  classical
  let L : t.1.Vertex ≃ Fin n := labelOfPerm n hn t.1 t.2 π
  let marks : EdgeMarks ℝ := fun u =>
    (n : ℝ) * uniformEdgeOrderMarks t.1 π (u.map Nat.pred)
  have hgraph : graphOf (xOfPerm n hn t π) = graphOf ⟨⟨t0, ht0⟩, L0⟩ := by
    have h1 := congrArg (fun z => z.1.1) hfib
    exact h1
  have hroot : L (rootVertex t.1) = L0 (rootVertex t0) := by
    have h1 := congrArg Prod.snd hfib
    exact h1
  let g : t.1.Vertex ≃ t0.Vertex := L.trans L0.symm
  have hgL : ∀ w : t.1.Vertex, L0 (g w) = L w := by
    intro w
    simp [g]
  have hgroot : g (rootVertex t.1) = rootVertex t0 := by
    apply L0.injective
    rw [hgL, hroot]
  have hgadj : ∀ w₁ w₂ : t.1.Vertex,
      t.1.vertexGraph.Adj w₁ w₂ ↔ t0.vertexGraph.Adj (g w₁) (g w₂) := by
    intro w₁ w₂
    have h := congrArg (fun G : SimpleGraph (Fin n) => G.Adj (L w₁) (L w₂)) hgraph
    have hLHS : (graphOf (xOfPerm n hn t π)).Adj (L w₁) (L w₂) ↔
        t.1.vertexGraph.Adj w₁ w₂ := by
      change t.1.vertexGraph.Adj (L.symm (L w₁)) (L.symm (L w₂)) ↔ _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hRHS : (graphOf ⟨⟨t0, ht0⟩, L0⟩).Adj (L w₁) (L w₂) ↔
        t0.vertexGraph.Adj (g w₁) (g w₂) := by
      change t0.vertexGraph.Adj (L0.symm (L w₁)) (L0.symm (L w₂)) ↔ _
      rfl
    exact hLHS.symm.trans ((Iff.of_eq h).trans hRHS)
  let eT : {u // Present t0.toLocallyFinite u} ≃ {u // Present x0.1 u} :=
    Equiv.subtypeEquivRight (fun u => by rw [hto])
  let f : {u // Present t.1.toLocallyFinite u} ≃ {u // Present x0.1 u} :=
    ((planeVertexEquivPresent t.1).symm.trans (g.trans (planeVertexEquivPresent t0))).trans eT
  have hfroot : f (pointedRootVertex t.1.toLocallyFinite) =
      pointedRootVertex x0.1 := by
    apply Subtype.ext
    change (eT (planeVertexEquivPresent t0 (g ((planeVertexEquivPresent t.1).symm
      (pointedRootVertex t.1.toLocallyFinite))))).1 = []
    have h1 : (planeVertexEquivPresent t.1).symm (pointedRootVertex t.1.toLocallyFinite) =
        rootVertex t.1 := by
      apply (planeVertexEquivPresent t.1).injective
      rw [Equiv.apply_symm_apply, planeVertexEquivPresent_root]
    rw [h1, hgroot]
    rfl
  have hfadj : ∀ u v, TreeAdjacent t.1.toLocallyFinite u.1 v.1 ↔
      TreeAdjacent x0.1 (f u).1 (f v).1 := by
    intro u v
    let w₁ : t.1.Vertex := (planeVertexEquivPresent t.1).symm u
    let w₂ : t.1.Vertex := (planeVertexEquivPresent t.1).symm v
    have hu : (planeVertexEquivPresent t.1 w₁).1 = u.1 := by
      change (planeVertexEquivPresent t.1 ((planeVertexEquivPresent t.1).symm u)).1 = u.1
      rw [Equiv.apply_symm_apply]
    have hv : (planeVertexEquivPresent t.1 w₂).1 = v.1 := by
      change (planeVertexEquivPresent t.1 ((planeVertexEquivPresent t.1).symm v)).1 = v.1
      rw [Equiv.apply_symm_apply]
    have hfval1 : (f u).1 = PlaneTree.positiveAddress (g w₁).1 := by
      change (eT (planeVertexEquivPresent t0 (g w₁))).1 = _
      rfl
    have hfval2 : (f v).1 = PlaneTree.positiveAddress (g w₂).1 := by
      change (eT (planeVertexEquivPresent t0 (g w₂))).1 = _
      rfl
    have h1 : TreeAdjacent t.1.toLocallyFinite u.1 v.1 ↔
        t.1.vertexGraph.Adj w₁ w₂ := by
      rw [← hu, ← hv]
      exact treeAdjacent_positiveAddress_iff t.1 w₁ w₂
    have h2 : t0.vertexGraph.Adj (g w₁) (g w₂) ↔
        TreeAdjacent t0.toLocallyFinite
          (PlaneTree.positiveAddress (g w₁).1) (PlaneTree.positiveAddress (g w₂).1) :=
      (treeAdjacent_positiveAddress_iff t0 (g w₁) (g w₂)).symm
    have h3 : TreeAdjacent t0.toLocallyFinite
          (PlaneTree.positiveAddress (g w₁).1) (PlaneTree.positiveAddress (g w₂).1) ↔
        TreeAdjacent x0.1 (PlaneTree.positiveAddress (g w₁).1)
          (PlaneTree.positiveAddress (g w₂).1) := by
      simp [← hto]
    rw [hfval1, hfval2]
    exact h1.trans ((hgadj w₁ w₂).trans (h2.trans h3))
  have hfmarks : ∀ (u : Address) (hu : Present t.1.toLocallyFinite u), u ≠ [] →
      marks u = x0.2 (f ⟨u, hu⟩).1 := by
    intro u hu hune
    let w : t.1.Vertex := (planeVertexEquivPresent t.1).symm ⟨u, hu⟩
    have huw : PlaneTree.positiveAddress w.1 = u := by
      change PlaneTree.positiveAddress ((planeVertexEquivPresent t.1).symm ⟨u, hu⟩).1 = u
      exact congrArg Subtype.val (Equiv.apply_symm_apply (planeVertexEquivPresent t.1) ⟨u, hu⟩)
    have hw_ne : w.1 ≠ [] := by
      intro hnil
      apply hune
      rw [← huw]
      simp [PlaneTree.positiveAddress, hnil]
    have hgw_ne : (g w).1 ≠ [] := by
      intro hnil
      have hgw_root : g w = rootVertex t0 := Subtype.ext hnil
      have hLw0 : L w = ⟨0, hn⟩ := by
        rw [← hgL w, hgw_root, hL0root]
      have hwroot : w = rootVertex t.1 := by
        apply L.injective
        exact hLw0.trans (labelOfPerm_root n hn t.1 t.2 π).symm
      apply hw_ne
      exact congrArg Subtype.val hwroot
    have hfval : (f ⟨u, hu⟩).1 = PlaneTree.positiveAddress (g w).1 := by
      change (eT (planeVertexEquivPresent t0 (g w))).1 = _
      rfl
    have hLw : marks u = (L w : ℝ) := by
      rw [← huw]
      exact scaledKernelMark n hn t.1 t.2 π w hw_ne
    have hL0 : x0.2 (PlaneTree.positiveAddress (g w).1) = (L0 (g w) : ℝ) :=
      (hL0mark (g w) hgw_ne).symm
    rw [hfval, hLw, hL0, hgL]
  refine (pointedShape_eq_iff _ _).mpr ?_
  exact ⟨f, ⟨hfroot, hfadj⟩, hfmarks⟩



lemma xOfPerm_rootLabel (n : ℕ) (hn : 1 ≤ n) (t : {t : PlaneTree // t.size = n})
    (π : Equiv.Perm (Fin (t.1.size - 1))) :
    rootLabel (xOfPerm n hn t π) = ⟨0, hn⟩ :=
  labelOfPerm_root n hn t.1 t.2 π

lemma xOfPerm_permOfLabel {n : ℕ} (hn : 1 ≤ n) (x : RLPT n)
    (hroot : rootLabel x = ⟨0, hn⟩) :
    xOfPerm n hn x.1 (permOfLabel n hn x.1.1 x.1.2 x.2 hroot) = x := by
  rcases x with ⟨t, L⟩
  have hperm : labelOfPerm n hn t.1 t.2 (permOfLabel n hn t.1 t.2 L hroot) = L :=
    Equiv.ext fun w => permLabel_permOfLabel n hn t.1 t.2 L hroot w
  exact Sigma.ext rfl (heq_of_eq hperm)

noncomputable def permEquivRootLabel (n : ℕ) (hn : 1 ≤ n) :
    (Σ t : {t : PlaneTree // t.size = n}, Equiv.Perm (Fin (t.1.size - 1))) ≃
      {x : RLPT n // rootLabel x = ⟨0, hn⟩} where
  toFun p := ⟨xOfPerm n hn p.1 p.2, xOfPerm_rootLabel n hn p.1 p.2⟩
  invFun x := by
    rcases x with ⟨⟨t, L⟩, hroot⟩
    exact ⟨t, permOfLabel n hn t.1 t.2 L hroot⟩
  left_inv p := by
    rcases p with ⟨t, π⟩
    have hperm : permOfLabel n hn t.1 t.2 (labelOfPerm n hn t.1 t.2 π) (xOfPerm_rootLabel n hn t π) = π :=
      permOfLabel_permLabel n hn t.1 t.2 π
    exact Sigma.ext rfl (heq_of_eq hperm)
  right_inv x := by
    rcases x with ⟨⟨t, L⟩, hroot⟩
    apply Subtype.ext
    exact xOfPerm_permOfLabel hn ⟨t, L⟩ hroot



/-- Weighted count of uniform edge-orderings producing a fixed pointed edge-labelled tree. -/
lemma sum_wt_kernelShape_eq_one
    (n : ℕ) (hn : 1 ≤ n) (x0 : EdgeMarkedTree ℝ)
    (hfin0 : FiniteVertices x0.1) (hcount0 : vertexCount x0.1 = n)
    (hbij0 : Set.BijOn x0.2 {u | u ≠ [] ∧ Present x0.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (q : PointedEdgeMarkedTree ℝ) (hq0 : pointedShape x0 = q) :
    (by
      classical
      exact Finset.sum (Finset.univ.filter
        (fun p : (Σ t : {t : PlaneTree // t.size = n}, Equiv.Perm (Fin (t.1.size - 1))) =>
          kernelShape n p.1.1 p.1.2 p.2 = q))
        (fun p => wt p.1.1) = 1) := by
  classical
  let t0 := planeRepOfPointed x0 hfin0
  have ht0 : t0.size = n := planeRepOfPointed_size x0 hfin0 hcount0
  have hto : t0.toLocallyFinite = x0.1 := planeRepOfPointed_toLocallyFinite x0 hfin0
  have hbij : Set.BijOn x0.2 {u | u ≠ [] ∧ Present t0.toLocallyFinite u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j} := by
    simpa [hto] using hbij0
  let L0 : t0.Vertex ≃ Fin n := labelEquivOfMarks n hn t0 x0.2 hbij
  have hL0root : L0 (rootVertex t0) = ⟨0, hn⟩ :=
    labelEquivOfMarks_root n hn t0 x0.2 hbij
  have hL0mark : ∀ w : t0.Vertex, w.1 ≠ [] →
      ((L0 w).val : ℝ) = x0.2 (PlaneTree.positiveAddress w.1) :=
    fun w hw => labelEquivOfMarks_mark n hn t0 x0.2 hbij w hw
  let y0 : LabelledTree n × Fin n := fibreMap ⟨⟨t0, ht0⟩, L0⟩
  have hfib := fibre_sum_eq_one hn y0
  let P := Σ t : {t : PlaneTree // t.size = n}, Equiv.Perm (Fin (t.1.size - 1))
  let i : (p : P) → p ∈ Finset.univ.filter (fun p : P =>
      kernelShape n p.1.1 p.1.2 p.2 = q) → RLPT n :=
    fun p _ => xOfPerm n hn p.1 p.2
  have hinj : ∀ p₁ (hp₁ : p₁ ∈ Finset.univ.filter (fun p : P =>
      kernelShape n p.1.1 p.1.2 p.2 = q))
      p₂ (hp₂ : p₂ ∈ Finset.univ.filter (fun p : P =>
      kernelShape n p.1.1 p.1.2 p.2 = q)), i p₁ hp₁ = i p₂ hp₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h
    apply (permEquivRootLabel n hn).injective
    apply Subtype.ext
    exact h
  have hmem : ∀ p (hp : p ∈ Finset.univ.filter (fun p : P =>
      kernelShape n p.1.1 p.1.2 p.2 = q)),
      i p hp ∈ Finset.univ.filter (fun x : RLPT n => fibreMap x = y0) := by
    intro p hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hpk : kernelShape n p.1.1 p.1.2 p.2 = q := (Finset.mem_filter.mp hp).2
    have hshape : kernelShape n p.1.1 p.1.2 p.2 = pointedShape x0 := hpk.trans hq0.symm
    change fibreMap (xOfPerm n hn p.1 p.2) = fibreMap ⟨⟨t0, ht0⟩, L0⟩
    exact fibreMap_xOfPerm_eq_of_kernelShape_eq n hn x0 t0 ht0 hto L0 hL0root hL0mark
      p.1 p.2 hshape
  have hsurj : ∀ x ∈ Finset.univ.filter (fun x : RLPT n => fibreMap x = y0),
      ∃ p, ∃ hp : p ∈ Finset.univ.filter (fun p : P =>
        kernelShape n p.1.1 p.1.2 p.2 = q), i p hp = x := by
    intro x hx
    have hx' : fibreMap x = y0 := (Finset.mem_filter.mp hx).2
    have hrootx : rootLabel x = ⟨0, hn⟩ := by
      have hrootRL : rootLabel (⟨⟨t0, ht0⟩, L0⟩ : RLPT n) = L0 (rootVertex t0) := rfl
      have h : rootLabel x = rootLabel (⟨⟨t0, ht0⟩, L0⟩ : RLPT n) := by
        simpa [y0, fibreMap] using congrArg Prod.snd hx'
      exact (h.trans hrootRL).trans hL0root
    let p : P := ⟨x.1, permOfLabel n hn x.1.1 x.1.2 x.2 hrootx⟩
    have hxeq : xOfPerm n hn p.1 p.2 = x := xOfPerm_permOfLabel hn x hrootx
    have hfibp : fibreMap (xOfPerm n hn p.1 p.2) = fibreMap ⟨⟨t0, ht0⟩, L0⟩ := by
      rw [hxeq]
      simpa [y0] using hx'
    have hshape := kernelShape_eq_of_fibreMap_xOfPerm_eq n hn x0 t0 ht0 hto L0 hL0root
      hL0mark p.1 p.2 hfibp
    have hpk : kernelShape n p.1.1 p.1.2 p.2 = q := hshape.trans hq0
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hpk⟩
    · exact hxeq
  have hb : Finset.sum (Finset.univ.filter (fun p : P =>
        kernelShape n p.1.1 p.1.2 p.2 = q)) (fun p : P => wt p.1.1) =
      Finset.sum (Finset.univ.filter (fun x : RLPT n => fibreMap x = y0))
        (fun x : RLPT n => wt x.1.1) := by
    refine Finset.sum_bij (s := Finset.univ.filter (fun p : P =>
        kernelShape n p.1.1 p.1.2 p.2 = q))
      (t := Finset.univ.filter (fun x : RLPT n => fibreMap x = y0))
      (f := fun p : P => wt p.1.1) (g := fun x : RLPT n => wt x.1.1)
      i hmem hinj hsurj ?_
    intro p hp
    rfl
  rw [← hfib]
  exact hb




noncomputable def poissonTreeWeight (t : PlaneTree) : ℝ≥0∞ :=
  PlaneTree.weight (fun d => poissonMeasure 1 {d}) t

lemma restrict_sizeEvent_eq_sum (n : ℕ) :
    (bienaymeLaw (poissonMeasure 1)).restrict (sizeEvent n) =
      Measure.sum fun t : {t : PlaneTree // t.size = n} =>
        poissonTreeWeight t.1 • Measure.dirac t.1.toLocallyFinite := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.sum_apply _ hA]
  have hset : A ∩ sizeEvent n =
      ⋃ t : {t : PlaneTree // t.size = n}, A ∩ {t.1.toLocallyFinite} := by
    ext T
    constructor
    · rintro ⟨hTA, hTsize⟩
      rw [sizeEvent_eq_image] at hTsize
      obtain ⟨t, ht, rfl⟩ := hTsize
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hTA, rfl⟩
    · intro hT
      obtain ⟨t, hTA, hTt⟩ := Set.mem_iUnion.mp hT
      have hT' : T = t.1.toLocallyFinite := hTt
      subst T
      exact ⟨hTA, (toLocallyFinite_mem_sizeEvent_iff t.1 n).mpr t.2⟩
  rw [hset, measure_iUnion]
  · refine tsum_congr fun t => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    by_cases ht : t.1.toLocallyFinite ∈ A
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ht), bienaymeLaw_toLocallyFinite]
      simp [poissonTreeWeight, ht]
    · rw [Set.inter_singleton_eq_empty.mpr ht]
      simp [ht]
  · intro s t hst
    apply Set.disjoint_left.mpr
    intro T hTs hTt
    have hTs' : T = s.1.toLocallyFinite := hTs.2
    have hTt' : T = t.1.toLocallyFinite := hTt.2
    apply hst
    apply Subtype.ext
    apply PlaneTree.toLocallyFinite_injective
    exact hTs'.symm.trans hTt'
  · exact fun t => hA.inter (measurableSet_singleton _)

lemma cond_bind_apply_eq_tsum {α : Type*} [MeasurableSpace α] {n : ℕ} (_hn : 1 ≤ n)
    (κ : Tree → Measure α) (hκ : Measurable κ) (A : Set α) (hA : MeasurableSet A) :
    (((bienaymeLaw (poissonMeasure 1))[|sizeEvent n]).bind κ) A =
      (bienaymeLaw (poissonMeasure 1) (sizeEvent n))⁻¹ *
        ∑' t : {t : PlaneTree // t.size = n},
          poissonTreeWeight t.1 * κ t.1.toLocallyFinite A := by
  classical
  rw [ProbabilityTheory.cond, Measure.bind_smul _ _ hκ.aemeasurable, Measure.smul_apply,
    smul_eq_mul]
  congr 1
  rw [Measure.bind_apply hA hκ.aemeasurable]
  have hsub : sizeEvent n ⊆ {T : Tree | FiniteVertices T} := fun _ h => h.1
  have hrest : (bienaymeLaw (poissonMeasure 1)).restrict (sizeEvent n) =
      ((bienaymeLaw (poissonMeasure 1)).restrict {T : Tree | FiniteVertices T}).restrict
        (sizeEvent n) := by
    rw [Measure.restrict_restrict (measurableSet_sizeEvent n), Set.inter_eq_left.mpr hsub]
  rw [hrest, bienaymeLaw_restrict_finiteVertices]
  change (∫⁻ a, κ a A ∂ (Measure.sum fun t : PlaneTree =>
    PlaneTree.weight (fun d => poissonMeasure 1 {d}) t • Measure.dirac t.toLocallyFinite).restrict
      (sizeEvent n)) = _
  rw [Measure.restrict_sum (fun t : PlaneTree =>
      PlaneTree.weight (fun d => poissonMeasure 1 {d}) t • Measure.dirac t.toLocallyFinite)
      (measurableSet_sizeEvent n)]
  rw [lintegral_sum_measure]
  simp_rw [Measure.restrict_smul]
  have hdirac : ∀ t : PlaneTree,
      (Measure.dirac t.toLocallyFinite).restrict (sizeEvent n) =
        if t.size = n then Measure.dirac t.toLocallyFinite else 0 := by
    intro t
    by_cases ht : t.size = n
    · rw [ite_eq_left ht]
      apply Measure.restrict_eq_self_of_ae_mem
      exact (ae_dirac_iff (p := fun x => x ∈ sizeEvent n)
        (measurableSet_sizeEvent n)).mpr ((toLocallyFinite_mem_sizeEvent_iff t n).mpr ht)
    · rw [ite_eq_right ht, Measure.restrict_eq_zero, Measure.dirac_apply' _ (measurableSet_sizeEvent n)]
      have hnot : t.toLocallyFinite ∉ sizeEvent n :=
        fun h => ht ((toLocallyFinite_mem_sizeEvent_iff t n).mp h)
      simp [hnot]
  simp_rw [hdirac]
  have hfun : ∀ t : PlaneTree,
      (∫⁻ a, κ a A ∂ (poissonTreeWeight t •
        if t.size = n then Measure.dirac t.toLocallyFinite else 0)) =
        if t.size = n then poissonTreeWeight t * κ t.toLocallyFinite A else 0 := by
    intro t
    by_cases ht : t.size = n
    · simp [ht, smul_eq_mul]
    · simp [ht]
  simp only [poissonTreeWeight] at hfun ⊢
  rw [tsum_congr hfun]
  calc
    (∑' b : PlaneTree, if b.size = n then
        PlaneTree.weight (fun d => poissonMeasure 1 {d}) b * κ b.toLocallyFinite A else 0)
        = ∑' b : PlaneTree, {t : PlaneTree | t.size = n}.indicator
            (fun t => PlaneTree.weight (fun d => poissonMeasure 1 {d}) t *
              κ t.toLocallyFinite A) b := by
          refine tsum_congr fun b => ?_
          by_cases hb : b.size = n <;> simp [Set.indicator, hb]
    _ = ∑' t : {t : PlaneTree // t.size = n},
          PlaneTree.weight (fun d => poissonMeasure 1 {d}) t.1 * κ t.1.toLocallyFinite A :=
        (tsum_subtype {t : PlaneTree | t.size = n}
          (fun t => PlaneTree.weight (fun d => poissonMeasure 1 {d}) t *
            κ t.toLocallyFinite A)).symm




lemma measurable_pointedShape_planeEdgeMarks (T : Tree) :
    Measurable (fun ℓ : PlaneEdgeMarks ℝ =>
      pointedShape (T, fun u => ℓ (u.map Nat.pred))) := by
  apply measurable_pointedShape.comp
  apply Measurable.prodMk measurable_const
  exact measurable_pi_iff.mpr fun u => measurable_pi_iff.mp measurable_id (u.map Nat.pred)

lemma measurable_scaledUniformEdgeOrderPoissonShapeKernel_aux :
    Measurable scaledUniformEdgeOrderPoissonShapeKernel := by
  apply measurable_of_measurable_on_compl_countable _ countable_finiteVertices
  have hz : ({T : Tree | FiniteVertices T}ᶜ.domRestrict
      scaledUniformEdgeOrderPoissonShapeKernel) = fun _ => 0 := by
    funext T
    have hT : ¬FiniteVertices T.1 := T.property
    simp [scaledUniformEdgeOrderPoissonShapeKernel, hT]
  rw [hz]
  exact measurable_const

/-- Point mass of the scaled BGW kernel at a fixed pointed edge-labelled tree. -/
lemma scaledKernel_apply_singleton (n : ℕ) (t : PlaneTree) (ht : t.size = n)
    (q : PointedEdgeMarkedTree ℝ) :
    scaledUniformEdgeOrderPoissonShapeKernel t.toLocallyFinite ((pointedScale n) ⁻¹' {q}) =
      (by
        classical
        exact ((Finset.univ.filter (fun π : Equiv.Perm (Fin (t.size - 1)) =>
          kernelShape n t ht π = q)).card : ℝ≥0∞) /
            (Nat.factorial (t.size - 1) : ℝ≥0∞)) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin (t.size - 1))) := ⊤
  have hfin : FiniteVertices t.toLocallyFinite := t.finiteVertices_toLocallyFinite
  have hrep : PlaneTree.equivFiniteVertices.symm ⟨t.toLocallyFinite, hfin⟩ = t := by
    apply PlaneTree.toLocallyFinite_injective
    exact congrArg Subtype.val (PlaneTree.equivFiniteVertices.apply_symm_apply
      ⟨t.toLocallyFinite, hfin⟩)
  have hfmeas : Measurable (fun ℓ : PlaneEdgeMarks ℝ =>
      pointedShape (t.toLocallyFinite, fun u => ℓ (u.map Nat.pred))) :=
    measurable_pointedShape_planeEdgeMarks t.toLocallyFinite
  have hAmeas : MeasurableSet ((pointedScale n) ⁻¹' ({q} : Set (PointedEdgeMarkedTree ℝ))) :=
    (measurableSet_singleton q).preimage (continuous_pointedScale n).measurable
  rw [scaledUniformEdgeOrderPoissonShapeKernel, dite_eq_left hfin, hrep,
    Measure.map_apply hfmeas hAmeas]
  have hlaw : (uniformEdgeOrderLaw t).toMeasure =
      Measure.map (uniformEdgeOrderMarks t) (uniformOn Set.univ) := rfl
  rw [hlaw, Measure.map_apply measurable_from_top]
  · have hpre : uniformEdgeOrderMarks t ⁻¹'
        ((fun ℓ : PlaneEdgeMarks ℝ =>
            pointedShape (t.toLocallyFinite, fun u => ℓ (u.map Nat.pred))) ⁻¹'
          ((pointedScale n) ⁻¹' {q})) =
        {π : Equiv.Perm (Fin (t.size - 1)) | kernelShape n t ht π = q} := by
      ext π
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      simp only [kernelShape]
      change (pointedScale n (pointedShape (t.toLocallyFinite,
        fun u => uniformEdgeOrderMarks t π (u.map Nat.pred))) = q) ↔
        (pointedShape (t.toLocallyFinite,
          fun u => (n : ℝ) * uniformEdgeOrderMarks t π (u.map Nat.pred)) = q)
      rw [← pointedShape_scale]
      rfl
    rw [hpre, uniformOn_univ]
    have hfinS : ({π : Equiv.Perm (Fin (t.size - 1)) |
        kernelShape n t ht π = q}).Finite := Set.toFinite _
    rw [Measure.count_apply_finite _ hfinS]
    have hset : hfinS.toFinset = Finset.univ.filter (fun π : Equiv.Perm (Fin (t.size - 1)) =>
        kernelShape n t ht π = q) := by
      ext π
      simp
    rw [hset, Fintype.card_perm, Fintype.card_fin]
  · exact (measurableSet_singleton q).preimage (continuous_pointedScale n).measurable |>.preimage hfmeas



lemma sum_wt_mul_card_kernelShape_eq_one
    (n : ℕ) (hn : 1 ≤ n) (x0 : EdgeMarkedTree ℝ)
    (hfin0 : FiniteVertices x0.1) (hcount0 : vertexCount x0.1 = n)
    (hbij0 : Set.BijOn x0.2 {u | u ≠ [] ∧ Present x0.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (q : PointedEdgeMarkedTree ℝ) (hq0 : pointedShape x0 = q) :
    (by
      classical
      exact (∑ t : {t : PlaneTree // t.size = n}, wt t.1 *
        (Finset.card (Finset.univ.filter
          (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
            kernelShape n t.1 t.2 π = q)) : ℝ)) = 1) := by
  classical
  let P := Σ t : {t : PlaneTree // t.size = n}, Equiv.Perm (Fin (t.1.size - 1))
  have hsum := sum_wt_kernelShape_eq_one n hn x0 hfin0 hcount0 hbij0 q hq0
  calc
    (∑ t : {t : PlaneTree // t.size = n}, wt t.1 *
      (Finset.card (Finset.univ.filter
        (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
          kernelShape n t.1 t.2 π = q)) : ℝ))
        = ∑ t : {t : PlaneTree // t.size = n},
            ∑ π : Equiv.Perm (Fin (t.1.size - 1)),
              (if kernelShape n t.1 t.2 π = q then wt t.1 else 0) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
    _ = ∑ p : P, (if kernelShape n p.1.1 p.1.2 p.2 = q then wt p.1.1 else 0) := by
          rw [Fintype.sum_sigma]
    _ = Finset.sum (Finset.univ.filter (fun p : P =>
          kernelShape n p.1.1 p.1.2 p.2 = q)) (fun p => wt p.1.1) := by
          rw [Finset.sum_filter]
    _ = 1 := hsum

lemma sum_wt_mul_factorial_pred (n : ℕ) (hn : 1 ≤ n) :
    (∑ t : {t : PlaneTree // t.size = n}, wt t.1) *
      (Nat.factorial (n - 1) : ℝ) = (n : ℝ) ^ (n - 2) := by
  classical
  have h := sum_wt_size_mul n hn
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n
    simpa using h
  · have hfac : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
      rw [← Nat.mul_factorial_pred (by omega : n ≠ 0), Nat.cast_mul]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, hfac] at h
    apply mul_right_cancel₀ hn0
    calc
      ((∑ t : {t : PlaneTree // t.size = n}, wt t.1) *
          (Nat.factorial (n - 1) : ℝ)) * (n : ℝ)
          = (∑ t : {t : PlaneTree // t.size = n}, wt t.1) *
              ((n : ℝ) * (Nat.factorial (n - 1) : ℝ)) := by ring
      _ = (n : ℝ) ^ (n - 2) * (n : ℝ) := h

lemma sum_wt_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < ∑ t : {t : PlaneTree // t.size = n}, wt t.1 := by
  classical
  have h := sum_wt_mul_factorial_pred n hn
  have hfac : (0 : ℝ) < (Nat.factorial (n - 1) : ℝ) := by positivity
  have hrhs : (0 : ℝ) < (n : ℝ) ^ (n - 2) := by positivity
  by_contra hle
  have hle' : (∑ t : {t : PlaneTree // t.size = n}, wt t.1) ≤ 0 := le_of_not_gt hle
  have : (∑ t : {t : PlaneTree // t.size = n}, wt t.1) *
      (Nat.factorial (n - 1) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hfac.le
  rw [h] at this
  exact not_lt_of_ge this hrhs



lemma poissonTreeWeight_eq_ofReal (n : ℕ) (t : PlaneTree) (ht : t.size = n) :
    poissonTreeWeight t = ENNReal.ofReal (Real.exp (-(n : ℝ)) * wt t) := by
  unfold poissonTreeWeight
  rw [weight_poisson]
  congr 1
  have hexp : Real.exp (-1) ^ t.size = Real.exp (-(n : ℝ)) := by
    rw [← ht, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]

lemma weighted_sum_enn
    (n : ℕ) (hn : 1 ≤ n) (x0 : EdgeMarkedTree ℝ)
    (hfin0 : FiniteVertices x0.1) (hcount0 : vertexCount x0.1 = n)
    (hbij0 : Set.BijOn x0.2 {u | u ≠ [] ∧ Present x0.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (q : PointedEdgeMarkedTree ℝ) (hq0 : pointedShape x0 = q) :
    (by
      classical
      exact (∑ t : {t : PlaneTree // t.size = n}, poissonTreeWeight t.1 *
        (((Finset.card (Finset.univ.filter
          (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
            kernelShape n t.1 t.2 π = q)) : ℕ) : ℝ≥0∞) /
          (Nat.factorial (n - 1) : ℝ≥0∞))) =
        ENNReal.ofReal (Real.exp (-(n : ℝ)) / (Nat.factorial (n - 1) : ℝ))) := by
  classical
  have hfacR : (0 : ℝ) < (Nat.factorial (n - 1) : ℝ) := by positivity
  have hA : 0 ≤ Real.exp (-(n : ℝ)) := (Real.exp_pos _).le
  let Ssum : ℝ := ∑ t : {t : PlaneTree // t.size = n}, wt t.1
  have hcard_sum := sum_wt_mul_card_kernelShape_eq_one n hn x0 hfin0 hcount0 hbij0 q hq0
  have hterm : ∀ t : {t : PlaneTree // t.size = n},
      poissonTreeWeight t.1 *
        (((Finset.card (Finset.univ.filter
          (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
            kernelShape n t.1 t.2 π = q)) : ℕ) : ℝ≥0∞) /
          (Nat.factorial (n - 1) : ℝ≥0∞)) =
        ENNReal.ofReal (Real.exp (-(n : ℝ)) *
          (wt t.1 * ((Finset.card (Finset.univ.filter
            (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
              kernelShape n t.1 t.2 π = q)) : ℕ) : ℝ) /
            (Nat.factorial (n - 1) : ℝ))) := by
    intro t
    rw [poissonTreeWeight_eq_ofReal n t.1 t.2]
    let k : ℕ := Finset.card (Finset.univ.filter
      (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
        kernelShape n t.1 t.2 π = q))
    have hdiv : ((k : ℝ≥0∞) / (Nat.factorial (n - 1) : ℝ≥0∞)) =
        ENNReal.ofReal ((k : ℝ) / (Nat.factorial (n - 1) : ℝ)) := by
      rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast (Nat.factorial (n - 1)),
        ← ENNReal.ofReal_div_of_pos hfacR]
    rw [hdiv, ← ENNReal.ofReal_mul (mul_nonneg hA (wt_nonneg t.1))]
    congr 1
    dsimp [k]
    ring
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  have hsumof : (∑ t : {t : PlaneTree // t.size = n},
        ENNReal.ofReal (Real.exp (-(n : ℝ)) *
          (wt t.1 * ((Finset.card (Finset.univ.filter
            (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
              kernelShape n t.1 t.2 π = q)) : ℕ) : ℝ) /
            (Nat.factorial (n - 1) : ℝ)))) =
      ENNReal.ofReal (∑ t : {t : PlaneTree // t.size = n}, Real.exp (-(n : ℝ)) *
          (wt t.1 * ((Finset.card (Finset.univ.filter
            (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
              kernelShape n t.1 t.2 π = q)) : ℕ) : ℝ) /
            (Nat.factorial (n - 1) : ℝ))) := by
    exact (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (f := fun t : {t : PlaneTree // t.size = n} => Real.exp (-(n : ℝ)) *
        (wt t.1 * ((Finset.card (Finset.univ.filter
          (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
            kernelShape n t.1 t.2 π = q)) : ℕ) : ℝ) /
          (Nat.factorial (n - 1) : ℝ)))
      (fun t _ => mul_nonneg (Real.exp_pos _).le
        (div_nonneg (mul_nonneg (wt_nonneg t.1) (Nat.cast_nonneg _)) hfacR.le))).symm
  rw [hsumof]
  congr 1
  calc
    (∑ t : {t : PlaneTree // t.size = n}, Real.exp (-(n : ℝ)) *
      (wt t.1 * ((Finset.card (Finset.univ.filter
        (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
          kernelShape n t.1 t.2 π = q)) : ℕ) : ℝ) /
        (Nat.factorial (n - 1) : ℝ)))
        = (Real.exp (-(n : ℝ)) / (Nat.factorial (n - 1) : ℝ)) *
          (∑ t : {t : PlaneTree // t.size = n}, wt t.1 *
            (Finset.card (Finset.univ.filter
              (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
                kernelShape n t.1 t.2 π = q)) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
    _ = (Real.exp (-(n : ℝ)) / (Nat.factorial (n - 1) : ℝ)) * 1 := by
          rw [show (∑ t : {t : PlaneTree // t.size = n}, wt t.1 *
              (Finset.card (Finset.univ.filter
                (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
                  kernelShape n t.1 t.2 π = q)) : ℝ)) = 1 from
            sum_wt_mul_card_kernelShape_eq_one n hn x0 hfin0 hcount0 hbij0 q hq0]
    _ = Real.exp (-(n : ℝ)) / (Nat.factorial (n - 1) : ℝ) := by ring



/-- Every pointed edge-labelled tree with `n` vertices has mass `n ^ (n - 2)` inverse under the conditioned shape law. -/
lemma conditionedShapeLaw_singleton
    (n : ℕ) (hn : 1 ≤ n) (x0 : EdgeMarkedTree ℝ)
    (hfin0 : FiniteVertices x0.1) (hcount0 : vertexCount x0.1 = n)
    (hbij0 : Set.BijOn x0.2 {u | u ≠ [] ∧ Present x0.1 u}
      {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ r = j})
    (q : PointedEdgeMarkedTree ℝ) (hq0 : pointedShape x0 = q) :
    (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) {q} =
      (((n ^ (n - 2) : ℕ) : ℝ≥0∞))⁻¹ := by
  classical
  have hAmeas : MeasurableSet ((pointedScale n) ⁻¹' ({q} : Set (PointedEdgeMarkedTree ℝ))) :=
    (measurableSet_singleton q).preimage (continuous_pointedScale n).measurable
  have hlaw : (scaledUniformEdgeOrderPoissonShapeLaw (n - 1)).toMeasure =
      (((bienaymeLaw (poissonMeasure 1))[|sizeEvent n]).bind
        scaledUniformEdgeOrderPoissonShapeKernel) := by
    unfold scaledUniformEdgeOrderPoissonShapeLaw scaledUniformEdgeOrderPoissonShapeMeasure
    change (Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent ((n - 1) + 1)])
      scaledUniformEdgeOrderPoissonShapeKernel) = _
    rw [Nat.sub_add_cancel hn]
  have hsum_kernel :
      (∑ t : {t : PlaneTree // t.size = n},
        poissonTreeWeight t.1 *
          scaledUniformEdgeOrderPoissonShapeKernel t.1.toLocallyFinite
            ((pointedScale n) ⁻¹' ({q} : Set (PointedEdgeMarkedTree ℝ)))) =
        ENNReal.ofReal (Real.exp (-(n : ℝ)) / (Nat.factorial (n - 1) : ℝ)) := by
    calc
      (∑ t : {t : PlaneTree // t.size = n},
        poissonTreeWeight t.1 *
          scaledUniformEdgeOrderPoissonShapeKernel t.1.toLocallyFinite
            ((pointedScale n) ⁻¹' ({q} : Set (PointedEdgeMarkedTree ℝ))))
          = ∑ t : {t : PlaneTree // t.size = n}, poissonTreeWeight t.1 *
              (((Finset.card (Finset.univ.filter
                (fun π : Equiv.Perm (Fin (t.1.size - 1)) =>
                  kernelShape n t.1 t.2 π = q)) : ℕ) : ℝ≥0∞) /
                (Nat.factorial (n - 1) : ℝ≥0∞)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [scaledKernel_apply_singleton n t.1 t.2 q]
            simp only [t.2]
      _ = ENNReal.ofReal (Real.exp (-(n : ℝ)) / (Nat.factorial (n - 1) : ℝ)) :=
            weighted_sum_enn n hn x0 hfin0 hcount0 hbij0 q hq0
  unfold conditionedShapeLaw
  change (Measure.map (pointedScale n)
    (scaledUniformEdgeOrderPoissonShapeLaw (n - 1)).toMeasure) {q} = _
  rw [Measure.map_apply (continuous_pointedScale n).measurable (measurableSet_singleton q)]
  rw [hlaw, cond_bind_apply_eq_tsum (α := PointedEdgeMarkedTree ℝ) (n := n) hn
    scaledUniformEdgeOrderPoissonShapeKernel
    measurable_scaledUniformEdgeOrderPoissonShapeKernel_aux
    ((pointedScale n) ⁻¹' ({q} : Set (PointedEdgeMarkedTree ℝ))) hAmeas]
  rw [tsum_fintype, hsum_kernel]
  let Ssum : ℝ := ∑ t : {t : PlaneTree // t.size = n}, wt t.1
  have hSpos : 0 < Ssum := sum_wt_pos n hn
  have hApos : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have hfacpos : 0 < (Nat.factorial (n - 1) : ℝ) := by positivity
  have hexp : Real.exp (-1) ^ n = Real.exp (-(n : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hZeq : bienaymeLaw (poissonMeasure 1) (sizeEvent n) =
      ENNReal.ofReal (Real.exp (-(n : ℝ)) * Ssum) := by
    rw [poisson_sizeEvent n, hexp]
  rw [hZeq]
  have hZrealpos : 0 < Real.exp (-(n : ℝ)) * Ssum := mul_pos hApos hSpos
  rw [← ENNReal.ofReal_inv_of_pos hZrealpos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZrealpos.le)]
  have hpowpos : (0 : ℝ) < ((n ^ (n - 2) : ℕ) : ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast (n ^ (n - 2)),
    ← ENNReal.ofReal_inv_of_pos hpowpos]
  congr 1
  have hSF : Ssum * (Nat.factorial (n - 1) : ℝ) = (n : ℝ) ^ (n - 2) :=
    sum_wt_mul_factorial_pred n hn
  have hpowcast : ((n ^ (n - 2) : ℕ) : ℝ) = (n : ℝ) ^ (n - 2) := by
    push_cast
    rfl
  have hAne : Real.exp (-(n : ℝ)) ≠ 0 := hApos.ne'
  have hSne : Ssum ≠ 0 := hSpos.ne'
  have hFne : (Nat.factorial (n - 1) : ℝ) ≠ 0 := hfacpos.ne'
  rw [hpowcast, ← hSF]
  field_simp



/-- A uniformly edge-ordered, rescaled Poisson tree belongs to `pointedELabelledTrees n`. -/
lemma kernelShape_mem_pointedELabelledTrees
    (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (π : Equiv.Perm (Fin (t.size - 1))) :
    kernelShape n t ht π ∈ pointedELabelledTrees n := by
  classical
  let marks : EdgeMarks ℝ := fun u =>
    (n : ℝ) * uniformEdgeOrderMarks t π (u.map Nat.pred)
  refine ⟨(t.toLocallyFinite, marks), ?_, t.finiteVertices_toLocallyFinite, ?_, ?_⟩
  · rfl
  · change {u : Address | Present t.toLocallyFinite u}.ncard = n
    rw [ncard_present_toLocallyFinite, ht]
  · refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨v, hv⟩ := PlaneTree.exists_positiveAddress_of_present hu.2
      have hv_vertex : t.IsVertex v := by
        apply (PlaneTree.present_toLocallyFinite t v).mp
        rw [hv]
        exact hu.2
      let w : t.Vertex := ⟨v, hv_vertex⟩
      have hw_ne : w.1 ≠ [] := by
        intro hnil
        change v = [] at hnil
        apply hu.1
        rw [← hv, hnil]
        rfl
      have hmark : marks u = (permLabel n hn t ht π w : ℝ) := by
        have hu_eq : u = PlaneTree.positiveAddress w.1 := hv.symm
        rw [hu_eq]
        exact scaledKernelMark n hn t ht π w hw_ne
      let j : ℕ := (permLabel n hn t ht π w).val
      refine ⟨j, ?_, ?_, ?_⟩
      · have hval := permLabel_nonroot_val n hn t ht π w hw_ne
        have hi : (π (pointedPlaneIndexOfVertex w hw_ne)).val < t.size - 1 :=
          (π _).isLt
        omega
      · have hval := permLabel_nonroot_val n hn t ht π w hw_ne
        have hi : (π (pointedPlaneIndexOfVertex w hw_ne)).val < t.size - 1 :=
          (π _).isLt
        omega
      · simp [j, hmark]
    · intro u₁ hu₁ u₂ hu₂ hmarkeq
      obtain ⟨v₁, hv₁⟩ := PlaneTree.exists_positiveAddress_of_present hu₁.2
      obtain ⟨v₂, hv₂⟩ := PlaneTree.exists_positiveAddress_of_present hu₂.2
      have hv₁_vertex : t.IsVertex v₁ := by
        apply (PlaneTree.present_toLocallyFinite t v₁).mp
        rw [hv₁]
        exact hu₁.2
      have hv₂_vertex : t.IsVertex v₂ := by
        apply (PlaneTree.present_toLocallyFinite t v₂).mp
        rw [hv₂]
        exact hu₂.2
      let w₁ : t.Vertex := ⟨v₁, hv₁_vertex⟩
      let w₂ : t.Vertex := ⟨v₂, hv₂_vertex⟩
      have hw₁ : w₁.1 ≠ [] := by
        intro hnil
        change v₁ = [] at hnil
        apply hu₁.1
        rw [← hv₁, hnil]
        rfl
      have hw₂ : w₂.1 ≠ [] := by
        intro hnil
        change v₂ = [] at hnil
        apply hu₂.1
        rw [← hv₂, hnil]
        rfl
      have hm₁ : marks u₁ = (permLabel n hn t ht π w₁ : ℝ) := by
        have hu_eq : u₁ = PlaneTree.positiveAddress w₁.1 := hv₁.symm
        rw [hu_eq]
        exact scaledKernelMark n hn t ht π w₁ hw₁
      have hm₂ : marks u₂ = (permLabel n hn t ht π w₂ : ℝ) := by
        have hu_eq : u₂ = PlaneTree.positiveAddress w₂.1 := hv₂.symm
        rw [hu_eq]
        exact scaledKernelMark n hn t ht π w₂ hw₂
      have hFin : permLabel n hn t ht π w₁ = permLabel n hn t ht π w₂ := by
        apply Fin.ext
        have hreal : ((permLabel n hn t ht π w₁).val : ℝ) =
            ((permLabel n hn t ht π w₂).val : ℝ) := by
          rw [← hm₁, ← hm₂]
          exact hmarkeq
        exact_mod_cast hreal
      have hw_eq : w₁ = w₂ :=
        (labelOfPerm n hn t ht π).injective hFin
      have hv_eq : v₁ = v₂ := congrArg Subtype.val hw_eq
      rw [← hv₁, ← hv₂, hv_eq]
    · intro r hr
      obtain ⟨j, hj1, hj2, hjr⟩ := hr
      let a : Fin n := ⟨j, by omega⟩
      let L := labelOfPerm n hn t ht π
      let w : t.Vertex := L.symm a
      have hw_ne : w.1 ≠ [] := by
        intro hnil
        have hwroot : w = rootVertex t := Subtype.ext hnil
        have hLa : L w = ⟨0, hn⟩ := by
          rw [hwroot]
          exact labelOfPerm_root n hn t ht π
        have hLa' : L w = a := by simp [w]
        have hval : (0 : ℕ) = j := by
          have := congrArg Fin.val (hLa.symm.trans hLa')
          simpa [a] using this
        omega
      refine ⟨PlaneTree.positiveAddress w.1, ?_, ?_⟩
      · refine ⟨positiveAddress_ne_nil hw_ne, ?_⟩
        exact (PlaneTree.present_toLocallyFinite t w.1).mpr w.2
      · have hmark : marks (PlaneTree.positiveAddress w.1) = (L w : ℝ) := by
          change (n : ℝ) * uniformEdgeOrderMarks t π
            ((PlaneTree.positiveAddress w.1).map Nat.pred) =
              (permLabel n hn t ht π w : ℝ)
          exact scaledKernelMark n hn t ht π w hw_ne
        have hLw : L w = a := by simp [w]
        change marks (PlaneTree.positiveAddress w.1) = r
        rw [hmark, hLw]
        simpa [a] using hjr.symm



lemma scaledKernel_apply_compl_eq_zero
    (n : ℕ) (hn : 1 ≤ n) (t : PlaneTree) (ht : t.size = n)
    (hSmeas : MeasurableSet (pointedELabelledTrees n)) :
    scaledUniformEdgeOrderPoissonShapeKernel t.toLocallyFinite
      ((pointedScale n) ⁻¹' (pointedELabelledTrees n)ᶜ) = 0 := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin (t.size - 1))) := ⊤
  have hfin : FiniteVertices t.toLocallyFinite := t.finiteVertices_toLocallyFinite
  have hrep : PlaneTree.equivFiniteVertices.symm ⟨t.toLocallyFinite, hfin⟩ = t := by
    apply PlaneTree.toLocallyFinite_injective
    exact congrArg Subtype.val (PlaneTree.equivFiniteVertices.apply_symm_apply
      ⟨t.toLocallyFinite, hfin⟩)
  have hfmeas : Measurable (fun ℓ : PlaneEdgeMarks ℝ =>
      pointedShape (t.toLocallyFinite, fun u => ℓ (u.map Nat.pred))) :=
    measurable_pointedShape_planeEdgeMarks t.toLocallyFinite
  have hAmeas : MeasurableSet
      ((pointedScale n) ⁻¹' (pointedELabelledTrees n)ᶜ) :=
    hSmeas.compl.preimage (continuous_pointedScale n).measurable
  rw [scaledUniformEdgeOrderPoissonShapeKernel, dite_eq_left hfin, hrep,
    Measure.map_apply hfmeas hAmeas]
  have hlaw : (uniformEdgeOrderLaw t).toMeasure =
      Measure.map (uniformEdgeOrderMarks t) (uniformOn Set.univ) := rfl
  rw [hlaw, Measure.map_apply measurable_from_top]
  have hempty : uniformEdgeOrderMarks t ⁻¹'
        ((fun ℓ : PlaneEdgeMarks ℝ =>
            pointedShape (t.toLocallyFinite, fun u => ℓ (u.map Nat.pred))) ⁻¹'
          ((pointedScale n) ⁻¹' (pointedELabelledTrees n)ᶜ)) = ∅ := by
    ext π
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
    intro hmem
    have hscaled : pointedScale n (pointedShape (t.toLocallyFinite,
        fun u => uniformEdgeOrderMarks t π (u.map Nat.pred))) = kernelShape n t ht π := by
      rw [← pointedShape_scale]
      rfl
    rw [hscaled] at hmem
    exact hmem (kernelShape_mem_pointedELabelledTrees n hn t ht π)
  rw [hempty, measure_empty]
  exact hfmeas hAmeas


/-- The conditioned shape law is supported on `pointedELabelledTrees n`. -/
lemma conditionedShapeLaw_compl_eq_zero
    (n : ℕ) (hn : 1 ≤ n)
    (hSmeas : MeasurableSet (pointedELabelledTrees n)) :
    (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ))
      (pointedELabelledTrees n)ᶜ = 0 := by
  classical
  have hAmeas : MeasurableSet
      ((pointedScale n) ⁻¹' (pointedELabelledTrees n)ᶜ) :=
    hSmeas.compl.preimage (continuous_pointedScale n).measurable
  have hlaw : (scaledUniformEdgeOrderPoissonShapeLaw (n - 1)).toMeasure =
      (((bienaymeLaw (poissonMeasure 1))[|sizeEvent n]).bind
        scaledUniformEdgeOrderPoissonShapeKernel) := by
    unfold scaledUniformEdgeOrderPoissonShapeLaw scaledUniformEdgeOrderPoissonShapeMeasure
    change (Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent ((n - 1) + 1)])
      scaledUniformEdgeOrderPoissonShapeKernel) = _
    rw [Nat.sub_add_cancel hn]
  unfold conditionedShapeLaw
  change (Measure.map (pointedScale n)
    (scaledUniformEdgeOrderPoissonShapeLaw (n - 1)).toMeasure)
      (pointedELabelledTrees n)ᶜ = 0
  rw [Measure.map_apply (continuous_pointedScale n).measurable hSmeas.compl, hlaw,
    cond_bind_apply_eq_tsum (α := PointedEdgeMarkedTree ℝ) (n := n) hn
      scaledUniformEdgeOrderPoissonShapeKernel
      measurable_scaledUniformEdgeOrderPoissonShapeKernel_aux
      ((pointedScale n) ⁻¹' (pointedELabelledTrees n)ᶜ) hAmeas]
  rw [tsum_fintype]
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro t _
  rw [scaledKernel_apply_compl_eq_zero n hn t.1 t.2 hSmeas, mul_zero]



lemma measure_eq_sum_finset_of_compl_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} {S : Set α}
    (hS : S.Finite) (hzero : μ Sᶜ = 0) (A : Set α) (hA : MeasurableSet A) :
    (by
      classical
      exact μ A = ∑ q ∈ hS.toFinset.filter (fun q => q ∈ A), μ {q}) := by
  classical
  have hmeasure : μ A = μ (A ∩ S) := by
    have hAeq : A = (A ∩ S) ∪ (A ∩ Sᶜ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      tauto
    have hdisj : Disjoint (A ∩ S) (A ∩ Sᶜ) := by
      apply Set.disjoint_left.mpr
      intro x hx1 hx2
      exact hx2.2 hx1.2
    have hmeas : MeasurableSet (A ∩ Sᶜ) := hA.inter hS.measurableSet.compl
    conv_lhs => rw [hAeq]
    rw [measure_union hdisj hmeas,
      measure_mono_null (Set.inter_subset_right : A ∩ Sᶜ ⊆ Sᶜ) hzero, add_zero]
  rw [hmeasure]
  have hset : A ∩ S = ⋃ q ∈ hS.toFinset.filter (fun q => q ∈ A), ({q} : Set α) := by
    ext x
    simp [hS.mem_toFinset, and_comm]
  rw [hset, measure_biUnion_finset]
  · intro x hx y hy hxy
    exact Set.disjoint_singleton.mpr hxy
  · intro q _
    exact measurableSet_singleton q

/-- The conditioned Poisson(1) edge-ordered shape law is uniform on `pointedELabelledTrees n`. -/
lemma conditionedShapeLaw_eq_uniformOn
    (n : ℕ) (hn : 1 ≤ n)
    (h22 : Set.BijOn (fun F : Factorization n => edgeTree F 1) Set.univ
      (pointedELabelledTrees n)) :
    (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) =
      uniformOn (pointedELabelledTrees n) := by
  classical
  let S := pointedELabelledTrees n
  let f : Factorization n → PointedEdgeMarkedTree ℝ := fun F => edgeTree F 1
  have hSfin : S.Finite := by
    have himg : f '' (Set.univ : Set (Factorization n)) = S := h22.image_eq
    rw [← himg]
    exact Set.finite_univ.image f
  have hSmeas : MeasurableSet S := hSfin.measurableSet
  have hzero : (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) Sᶜ = 0 :=
    conditionedShapeLaw_compl_eq_zero n hn hSmeas
  have hsing : ∀ q ∈ S,
      (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) {q} =
        (((n ^ (n - 2) : ℕ) : ℝ≥0∞))⁻¹ := by
    intro q hq
    rcases hq with ⟨x0, hshape, hfin, hcount, hbij⟩
    exact conditionedShapeLaw_singleton n hn x0 hfin hcount hbij q hshape
  have hcardF : Fintype.card (Factorization n) = n ^ (n - 2) := by
    have h := BGW.Combinatorics.NonCrossing.card_longCycleFactorization (n := n)
    have h' : ((Fintype.card (Factorization n) : ℕ) : ℝ≥0) =
        ((n ^ (n - 2) : ℕ) : ℝ≥0) := by
      simpa [Factorization] using h
    exact_mod_cast h'
  have hcardS : hSfin.toFinset.card = n ^ (n - 2) := by
    rw [← hcardF]
    have hinj : Function.Injective f := by
      intro a b hab
      exact h22.injOn (Set.mem_univ a) (Set.mem_univ b) hab
    have himg : S = f '' (Set.univ : Set (Factorization n)) := by
      simpa [S, f] using h22.image_eq.symm
    rw [← Set.ncard_eq_toFinset_card S hSfin, himg,
      Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card]
  ext A hA
  rw [measure_eq_sum_finset_of_compl_zero hSfin hzero A hA]
  have hsum :
      (∑ q ∈ hSfin.toFinset.filter (fun q => q ∈ A),
        (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) {q}) =
        (((hSfin.toFinset.filter (fun q => q ∈ A)).card : ℝ≥0∞) *
          (((n ^ (n - 2) : ℕ) : ℝ≥0∞))⁻¹) := by
    calc
      (∑ q ∈ hSfin.toFinset.filter (fun q => q ∈ A),
        (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) {q})
          = ∑ q ∈ hSfin.toFinset.filter (fun q => q ∈ A),
              (((n ^ (n - 2) : ℕ) : ℝ≥0∞))⁻¹ := by
            refine Finset.sum_congr rfl fun q hq => ?_
            exact hsing q (hSfin.mem_toFinset.mp (Finset.mem_filter.mp hq).1)
      _ = (hSfin.toFinset.filter (fun q => q ∈ A)).card •
            (((n ^ (n - 2) : ℕ) : ℝ≥0∞))⁻¹ := by
            rw [Finset.sum_const]
      _ = ((hSfin.toFinset.filter (fun q => q ∈ A)).card : ℝ≥0∞) *
            (((n ^ (n - 2) : ℕ) : ℝ≥0∞))⁻¹ := by
            rw [nsmul_eq_mul]
  rw [hsum, uniformOn_eq_uniformOfFinset hSfin, Measure.uniformOfFinset_apply, hcardS,
    div_eq_mul_inv]



/-- A uniform law pushed forward by a bijection onto a finite set is uniform on that set. -/
lemma map_uniformOn_of_bijOn {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {f : α → β} {S : Set β}
    (h : Set.BijOn f Set.univ S) :
    (uniformOn Set.univ : Measure α).map f = uniformOn S := by
  classical
  have hf : Measurable f := measurable_of_countable f
  have hSfin : S.Finite := by
    have himg : f '' (Set.univ : Set α) = S := h.image_eq
    rw [← himg]
    exact Set.finite_univ.image f
  have hcard : (Finset.univ : Finset α).card = hSfin.toFinset.card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ α,
      ← Set.ncard_eq_toFinset_card S hSfin]
    apply Set.ncard_congr (fun x _ => f x)
    · intro x _
      exact h.mapsTo (Set.mem_univ x)
    · intro x y _ _ hxy
      exact h.injOn (Set.mem_univ x) (Set.mem_univ y) hxy
    · intro y hy
      obtain ⟨x, _, rfl⟩ := h.surjOn hy
      exact ⟨x, Set.mem_univ x, rfl⟩
  have hU : (uniformOn (Set.univ : Set α) : Measure α) =
      Measure.uniformOfFinset (Finset.univ : Finset α) := by
    rw [uniformOn_eq_uniformOfFinset Set.finite_univ]
    congr 2
    simp
  rw [hU, uniformOn_eq_uniformOfFinset hSfin]
  ext A hA
  rw [Measure.map_apply hf hA, Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply, hcard]
  congr 2
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hSfin.mem_toFinset.mpr (h.mapsTo (Set.mem_univ x)), hx⟩
  · intro x₁ _ x₂ _ hxy
    exact h.injOn (Set.mem_univ x₁) (Set.mem_univ x₂) hxy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hyS : y ∈ S := hSfin.mem_toFinset.mp hy.1
    obtain ⟨x, _, rfl⟩ := h.surjOn hyS
    exact ⟨x, hy.2, rfl⟩

/-- Proposition 2.3 (`prop:MosRandom`), conditional on Proposition 2.2 (`prop:Mos`):
the pushforward of the uniform law on minimal factorizations and the Poisson(1) BGW shape law
with a uniform edge order are both uniform on the pointed non-plane edge-labelled trees with
`n` vertices. -/
theorem proposition_2_3_of
    (h22 : ∀ (n : ℕ) (_hn : 1 ≤ n),
      Set.BijOn (fun F : Factorization n => edgeTree F 1) Set.univ
        (pointedELabelledTrees n)) :
    ∀ (n : ℕ) (_hn : 1 ≤ n),
      ((uniformLaw n).map fun F => edgeTree F 1 : Measure (PointedEdgeMarkedTree ℝ)) =
          uniformOn (pointedELabelledTrees n) ∧
        (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) =
          uniformOn (pointedELabelledTrees n) := by
  intro n hn
  exact ⟨map_uniformOn_of_bijOn (h22 n hn), conditionedShapeLaw_eq_uniformOn n hn (h22 n hn)⟩


end MinimalFactorizationTrajectories.Proofs.Proposition23
