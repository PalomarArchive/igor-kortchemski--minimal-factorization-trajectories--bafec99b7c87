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

/-!
# Proof of Lemma 2.6

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine BGW.Combinatorics BGW.Combinatorics.NonCrossing
open MinimalFactorizationTrajectories

namespace MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section


lemma finRotate_ne_self {n : ℕ} (h2 : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro h
  have hi := congrArg Fin.val h
  rw [finRotate_apply, Fin.val_add_one] at hi
  split_ifs at hi with hlast
  · subst hlast
    simp at hi
    omega
  · omega

lemma sameCycle_finRotate {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (finRotate n).SameCycle i j := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · exact ⟨0, by simp [Subsingleton.elim i j]⟩
  · exact (Equiv.Perm.IsCycle.sameCycle (isCycle_finRotate_of_le h2)
      (finRotate_ne_self h2 i) (finRotate_ne_self h2 j))

lemma cyclePartition_finRotate_card {n : ℕ} (hn : 1 ≤ n) :
    (cyclePartition (finRotate n)).parts.card = 1 := by
  classical
  have hpart (i : Fin n) : (cyclePartition (finRotate n)).part i = Finset.univ := by
    ext j
    simp only [mem_cyclePartition_part_iff, Finset.mem_univ, iff_true]
    exact sameCycle_finRotate hn i j
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hmem : (Finset.univ : Finset (Fin n)) ∈ (cyclePartition (finRotate n)).parts := by
    let i : Fin n := Classical.choice hne
    have hm := (cyclePartition (finRotate n)).part_mem.mpr (Finset.mem_univ i)
    simpa only [hpart] using hm
  rw [show (cyclePartition (finRotate n)).parts = {Finset.univ} by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hmem, fun B hB => ?_⟩
    obtain ⟨i, hi⟩ := (cyclePartition (finRotate n)).nonempty_of_mem_parts hB
    exact ((cyclePartition (finRotate n)).part_eq_of_mem hB hi).symm.trans (hpart i),
    Finset.card_singleton]

lemma factorization_length {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    F.1.1.length = n - 1 := by
  calc F.1.1.length = n - (cyclePartition (finRotate n)).parts.card := F.1.2
    _ = n - 1 := by rw [cyclePartition_finRotate_card hn]

lemma factorizationGraph_isTree {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    (factorizationGraph F).IsTree := by
  classical
  rcases eq_or_lt_of_le hn with rfl | h2
  · exact SimpleGraph.IsTree.of_subsingleton
  · have hσ : (finRotate n).cycleType = {n} := cycleType_finRotate_of_le h2
    obtain ⟨e, he⟩ := nonempty_sigmaMinimalFactorizationEquiv_orderedTranspositionTree (k := n) h2
    let x : (Σ σ : {σ : Equiv.Perm (Fin n) // σ.cycleType = {n}}, MinimalFactorization σ.1) :=
      ⟨⟨finRotate n, hσ⟩, F⟩
    let t := e x
    have hlist : (t.1.1 : List (Equiv.Perm (Fin n))) = F.1.1 := he x
    have htree : (transpositionGraph (t.1.1 : List (Equiv.Perm (Fin n)))).IsTree := t.2.2
    change (transpositionGraph (F.1.1 : List (Equiv.Perm (Fin n)))).IsTree
    rwa [← hlist]

noncomputable def edgeSwap {k : ℕ} (e : Sym2 (Fin k)) : Equiv.Perm (Fin k) :=
  Sym2.lift ⟨fun i j => Equiv.swap i j, fun i j => Equiv.swap_comm i j⟩ e

@[simp] lemma edgeSwap_mk {k : ℕ} (i j : Fin k) :
    edgeSwap s(i, j) = Equiv.swap i j := rfl

noncomputable def edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k))
    [Fintype G.edgeSet] [DecidableRel G.Adj] :
    List (Equiv.Perm (Fin k)) :=
  G.edgeFinset.toList.map edgeSwap

lemma edgeSwap_injective_on {k : ℕ} (G : SimpleGraph (Fin k)) :
    Set.InjOn edgeSwap G.edgeSet := by
  classical
  intro e he d hd hed
  induction e using Sym2.ind with
  | _ a b =>
    induction d using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := G.not_isDiag_of_mem_edgeSet he
      have hcd : c ≠ d := G.not_isDiag_of_mem_edgeSet hd
      simp only [edgeSwap_mk] at hed
      have ha : a = c ∨ a = d := by
        have h := congrArg (fun τ : Equiv.Perm (Fin k) => τ a) hed
        simp only [Equiv.swap_apply_left] at h
        simp [Equiv.swap_apply_def] at h
        split_ifs at h <;> simp_all
      have hb : b = c ∨ b = d := by
        have h := congrArg (fun τ : Equiv.Perm (Fin k) => τ b) hed
        simp only [Equiv.swap_apply_right] at h
        simp [Equiv.swap_apply_def] at h
        split_ifs at h <;> simp_all
      apply Sym2.eq_iff.mpr
      aesop

lemma nodup_edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k))
    [Fintype G.edgeSet] [DecidableRel G.Adj] :
    (edgeSwapList G).Nodup := by
  exact List.Nodup.map_on (fun _ he _ hd h => edgeSwap_injective_on G
    (SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he))
    (SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp hd)) h) (Finset.nodup_toList _)

lemma mem_edgeSwapList_iff {k : ℕ} (G : SimpleGraph (Fin k))
    [Fintype G.edgeSet] [DecidableRel G.Adj]
    (τ : Equiv.Perm (Fin k)) :
    τ ∈ edgeSwapList G ↔ ∃ i j, G.Adj i j ∧ τ = Equiv.swap i j := by
  constructor
  · intro hτ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hτ
    induction e using Sym2.ind with
    | _ i j =>
      exact ⟨i, j, SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he), rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    apply List.mem_map.mpr
    refine ⟨s(i, j), ?_, rfl⟩
    exact Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr hij)

lemma length_edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k))
    [Fintype G.edgeSet] [DecidableRel G.Adj] :
    (edgeSwapList G).length = G.edgeFinset.card := by
  simp [edgeSwapList]

lemma factorization_nodup {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    (F.1.1 : List (Equiv.Perm (Fin n))).Nodup := by
  classical
  let G := factorizationGraph F
  have htree : G.IsTree := factorizationGraph_isTree hn F
  have hsub : edgeSwapList G ⊆ F.1.1 := by
    intro τ hτ
    obtain ⟨i, j, hij, rfl⟩ := (mem_edgeSwapList_iff G τ).mp hτ
    exact ((adj_transpositionGraph_iff (F.1.1 : List (Equiv.Perm (Fin n))) i j).mp hij).2
  have hlen : (edgeSwapList G).length = (F.1.1 : List (Equiv.Perm (Fin n))).length := by
    rw [length_edgeSwapList]
    have hcard := htree.card_edgeFinset
    have hflen := factorization_length hn F
    simp only [Fintype.card_fin] at hcard
    omega
  have hperm : List.Perm (edgeSwapList G) (F.1.1 : List (Equiv.Perm (Fin n))) :=
    ((nodup_edgeSwapList G).subperm hsub).perm_of_length_le (by omega)
  exact hperm.nodup_iff.mp (nodup_edgeSwapList G)


/-! ### Edge times and transpositions -/

lemma transposition_eq_one_of_zero {n : ℕ} (F : Factorization n) :
    transposition F 0 = 1 := by
  simp [transposition]

lemma transposition_eq_one_of_ge {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j : ℕ}
    (hj : n ≤ j) : transposition F j = 1 := by
  have hne : j ≠ 0 := by omega
  have hlen := factorization_length hn F
  have hle : F.1.1.length ≤ j - 1 := by omega
  unfold transposition
  rw [ite_eq_right (fun h => hne h), List.getD_eq_default _ _ hle]

lemma transposition_eq_getElem {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ n - 1) :
    transposition F j =
      F.1.1[j - 1]' (by rw [factorization_length hn F]; omega) := by
  have hne : j ≠ 0 := by omega
  have hlt : j - 1 < F.1.1.length := by rw [factorization_length hn F]; omega
  unfold transposition
  rw [ite_eq_right (fun h => hne h), List.getD_eq_getElem _ _ hlt]

lemma transposition_eq_one_of_lt_or_ge {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j : ℕ}
    (h : j = 0 ∨ n ≤ j) : transposition F j = 1 := by
  rcases h with rfl | hj
  · exact transposition_eq_one_of_zero F
  · exact transposition_eq_one_of_ge hn F hj

lemma edgeTime_mem {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {a b : Fin n}
    (h : (factorizationGraph F).Adj a b) :
    1 ≤ edgeTime F a b ∧ edgeTime F a b ≤ n - 1 ∧
      transposition F (edgeTime F a b) = Equiv.swap a b := by
  classical
  have hswap : Equiv.swap a b ∈ (F.1.1 : List (Equiv.Perm (Fin n))) :=
    ((adj_transpositionGraph_iff (F.1.1 : List (Equiv.Perm (Fin n))) a b).mp h).2
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hswap
  let j := i + 1
  have hjmem : j ∈ {j : ℕ | 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b} := by
    refine ⟨by omega, ?_, ?_⟩
    · have hlen := factorization_length hn F
      omega
    · rw [transposition_eq_getElem hn F (by omega) (by
        have hlen := factorization_length hn F
        omega)]
      simpa [j] using hget
  have hne : ({j : ℕ | 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b}).Nonempty :=
    ⟨j, hjmem⟩
  have hmem := Nat.sInf_mem hne
  exact hmem

lemma edgeTime_eq_of_mem {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {a b : Fin n} {j : ℕ}
    (hj : 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b) :
    edgeTime F a b = j := by
  classical
  have hne : ({j : ℕ | 1 ≤ j ∧ j ≤ n - 1 ∧ transposition F j = Equiv.swap a b}).Nonempty :=
    ⟨j, hj⟩
  obtain ⟨hs1, hs2, hs3⟩ := Nat.sInf_mem hne
  change 1 ≤ edgeTime F a b at hs1
  change edgeTime F a b ≤ n - 1 at hs2
  change transposition F (edgeTime F a b) = Equiv.swap a b at hs3
  have hnodup := factorization_nodup hn F
  have hlen := factorization_length hn F
  obtain ⟨hj1, hj2, hj3⟩ := hj
  have h1 : edgeTime F a b - 1 < (F.1.1 : List (Equiv.Perm (Fin n))).length := by omega
  have h2 : j - 1 < (F.1.1 : List (Equiv.Perm (Fin n))).length := by omega
  have heq : (F.1.1 : List (Equiv.Perm (Fin n)))[edgeTime F a b - 1]'h1 =
      (F.1.1 : List (Equiv.Perm (Fin n)))[j - 1]'h2 := by
    rw [← transposition_eq_getElem hn F (by omega) (by omega),
      ← transposition_eq_getElem hn F hj1 hj2]
    exact hs3.trans hj3.symm
  have hidx := (hnodup.getElem_inj_iff).mp heq
  omega

lemma edgeTime_eq_zero_of_not_adj {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {a b : Fin n}
    (h : ¬ (factorizationGraph F).Adj a b) : edgeTime F a b = 0 := by
  classical
  apply Nat.sInf_eq_zero.mpr
  right
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hj1, hj2, hj3⟩ := hj
  apply h
  change (transpositionGraph (F.1.1 : List (Equiv.Perm (Fin n)))).Adj a b
  rw [adj_transpositionGraph_iff]
  refine ⟨?_, ?_⟩
  · intro heq
    subst heq
    have hlen := factorization_length hn F
    have hmem : (F.1.1 : List (Equiv.Perm (Fin n)))[j - 1]' (by
        rw [hlen]; omega) ∈ (F.1.1 : List (Equiv.Perm (Fin n))) := List.getElem_mem _
    have hswapmem : Equiv.swap a a ∈ (F.1.1 : List (Equiv.Perm (Fin n))) := by
      rwa [← transposition_eq_getElem hn F hj1 hj2, hj3] at hmem
    obtain ⟨x, y, hxy, hxy'⟩ := F.2.1 (Equiv.swap a a) hswapmem
    rw [Equiv.swap_self] at hxy'
    have hx := congrArg (fun τ : Equiv.Perm (Fin n) => τ x) hxy'
    simp at hx
    exact hxy hx
  · have hmem : (F.1.1 : List (Equiv.Perm (Fin n)))[j - 1]' (by
        rw [factorization_length hn F]; omega) ∈ (F.1.1 : List (Equiv.Perm (Fin n))) :=
      List.getElem_mem _
    rwa [← transposition_eq_getElem hn F hj1 hj2, hj3] at hmem

lemma edgeTime_symm {n : ℕ} (F : Factorization n) (a b : Fin n) :
    edgeTime F a b = edgeTime F b a := by
  unfold edgeTime
  congr 1
  ext j
  simp [Equiv.swap_comm]

lemma edgeTime_apply_left {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {a b : Fin n}
    (h : (factorizationGraph F).Adj a b) :
    transposition F (edgeTime F a b) a = b := by
  rw [(edgeTime_mem hn F h).2.2, Equiv.swap_apply_left]

lemma edgeTime_apply_right {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {a b : Fin n}
    (h : (factorizationGraph F).Adj a b) :
    transposition F (edgeTime F a b) b = a := by
  rw [(edgeTime_mem hn F h).2.2, Equiv.swap_apply_right]

lemma isSwap_eq_swap_of_apply_ne {n : ℕ} {τ : Equiv.Perm (Fin n)} (hs : τ.IsSwap)
    {p q : Fin n} (hq : τ p = q) (hne : q ≠ p) : τ = Equiv.swap p q := by
  obtain ⟨a, b, hab, rfl⟩ := hs
  by_cases hpa : p = a
  · subst hpa
    simp [Equiv.swap_apply_left] at hq
    subst hq
    rfl
  · by_cases hpb : p = b
    · subst hpb
      simp [Equiv.swap_apply_right] at hq
      subst hq
      exact Equiv.swap_comm a p
    · simp [Equiv.swap_apply_of_ne_of_ne hpa hpb] at hq
      exact (hne hq.symm).elim

lemma transposition_ne_self_of_ge {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j : ℕ}
    {p q : Fin n} (hq : transposition F j p = q) (hne : q ≠ p) :
    1 ≤ j ∧ j ≤ n - 1 := by
  by_contra h
  have hj : j = 0 ∨ n ≤ j := by omega
  rw [transposition_eq_one_of_lt_or_ge hn F hj] at hq
  simp at hq
  exact hne hq.symm

lemma adj_of_transposition_apply_ne {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {j : ℕ}
    {p q : Fin n} (hq : transposition F j p = q) (hne : q ≠ p) :
    (factorizationGraph F).Adj p q := by
  have hj := transposition_ne_self_of_ge hn F hq hne
  change (transpositionGraph (F.1.1 : List (Equiv.Perm (Fin n)))).Adj p q
  rw [adj_transpositionGraph_iff]
  refine ⟨hne.symm, ?_⟩
  have hmem : (F.1.1 : List (Equiv.Perm (Fin n)))[j - 1]' (by
      rw [factorization_length hn F]; omega) ∈ (F.1.1 : List (Equiv.Perm (Fin n))) :=
    List.getElem_mem _
  rw [← transposition_eq_getElem hn F hj.1 hj.2] at hmem
  have hswap : transposition F j = Equiv.swap p q := by
    apply isSwap_eq_swap_of_apply_ne (F.2.1 (transposition F j) hmem) hq hne
  rw [← hswap]
  exact hmem

/-! ### Partial products -/

@[simp] lemma partialProduct_zero {n : ℕ} (F : Factorization n) :
    partialProduct F 0 = 1 := rfl

lemma partialProduct_succ {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (k : ℕ) :
    partialProduct F (k + 1) = transposition F (k + 1) * partialProduct F k := by
  have hlen := factorization_length hn F
  by_cases hk : k < F.1.1.length
  · have htake : F.1.1.take (k + 1) = F.1.1.take k ++ [F.1.1[k]'hk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]
      simp
    have hget : F.1.1[k]'hk = transposition F (k + 1) := by
      rw [transposition_eq_getElem hn F (by omega) (by omega)]
      congr 1
    unfold partialProduct
    rw [htake, List.reverse_append, List.reverse_singleton, List.prod_append]
    simp [hget]
  · have hle : F.1.1.length ≤ k := by omega
    have htake : F.1.1.take k = F.1.1 := List.take_of_length_le hle
    have htake' : F.1.1.take (k + 1) = F.1.1 := List.take_of_length_le (by omega)
    have htrans : transposition F (k + 1) = 1 := by
      apply transposition_eq_one_of_ge hn F
      omega
    unfold partialProduct
    rw [htake, htake', htrans, one_mul]

lemma partialProduct_eq_of_fixed {n : ℕ} (F : Factorization n) {t b : ℕ} (htb : t ≤ b)
    (a : Fin n)
    (hfix : ∀ j, t < j → j ≤ b →
      transposition F j (partialProduct F t a) = partialProduct F t a) :
    partialProduct F b a = partialProduct F t a := by
  induction b, htb using Nat.le_induction with
  | base => simp
  | succ b htb ih =>
      -- need hn for succ lemma; derive from b ≤ n-1? t could be 0, n≥1
      by_cases hn : 1 ≤ n
      · rw [partialProduct_succ hn, Equiv.Perm.mul_apply]
        rw [ih (fun j hj hjb => hfix j hj (by omega))]
        exact hfix (b + 1) (by omega) le_rfl
      · omega

lemma partialProduct_ge {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {k : ℕ}
    (hk : n - 1 ≤ k) : partialProduct F k = finRotate n := by
  unfold partialProduct
  rw [List.take_of_length_le (by rw [factorization_length hn F]; exact hk)]
  exact F.2.2

lemma finRotate_iterate_zero {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i < n) :
    (finRotate n)^[i] (⟨0, by omega⟩ : Fin n) = ⟨i, hi⟩ := by
  induction i with
  | zero => ext; rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hi' : i < n := by omega
      rw [ih hi']
      ext
      rw [finRotate_apply]
      simp [Fin.val_add, Nat.mod_eq_of_lt hi]


/-! ### The plane realization -/

lemma addressStep_none {n : ℕ} (F : Factorization n) (j : ℕ) :
    addressStep F none j = none := rfl

lemma foldl_addressStep_none {n : ℕ} (F : Factorization n) (u : Address) :
    u.foldl (addressStep F) none = none := by
  induction u with
  | nil => rfl
  | cons j rest ih => simp [List.foldl_cons, addressStep_none, ih]

lemma addressStep_some_eq_none_iff {n : ℕ} (F : Factorization n) {v : Fin n}
    {p : Option (Fin n)} {j : ℕ} :
    addressStep F (some (v, p)) j = none ↔ j = 0 ∨ (childList F v p).length < j := by
  unfold addressStep
  by_cases hj0 : j = 0
  · simp [hj0]
  · have hjpos : 0 < j := by omega
    simp only [hj0, ↓reduceIte, Option.map_eq_none_iff, List.getElem?_eq_none_iff]
    rw [Nat.le_sub_one_iff_lt hjpos]
    simp

lemma addressStep_some_eq_some_iff {n : ℕ} (F : Factorization n) {v : Fin n}
    {p : Option (Fin n)} {j : ℕ} {w : Fin n} {p' : Option (Fin n)} :
    addressStep F (some (v, p)) j = some (w, p') ↔
      1 ≤ j ∧ j ≤ (childList F v p).length ∧ p' = some v ∧
        ∃ h : j - 1 < (childList F v p).length,
          (childList F v p)[j - 1]'h = w := by
  unfold addressStep
  by_cases hj0 : j = 0
  · simp [hj0]
  · simp only [hj0, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨a, ha, hfa⟩ := (Option.map_eq_some_iff).mp h
      have hp' : p' = some v := (congrArg Prod.snd hfa).symm
      have hw : a = w := congrArg Prod.fst hfa
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp ha
      refine ⟨by omega, by omega, hp', hlt, ?_⟩
      rw [hget, hw]
    · rintro ⟨hj1, hj2, rfl, hlt, hget⟩
      apply Option.map_eq_some_iff.mpr
      refine ⟨w, ?_, rfl⟩
      rw [List.getElem?_eq_getElem hlt, hget]

lemma mem_childList_of_addressStep_eq_some {n : ℕ} (F : Factorization n) {v : Fin n}
    {p p' : Option (Fin n)} {j : ℕ} {w : Fin n}
    (h : addressStep F (some (v, p)) j = some (w, p')) :
    w ∈ childList F v p := by
  obtain ⟨-, -, -, hlt, hget⟩ := (addressStep_some_eq_some_iff F).mp h
  rw [← hget]
  exact List.getElem_mem _

lemma parent_eq_of_addressStep_eq_some {n : ℕ} (F : Factorization n) {v : Fin n}
    {p p' : Option (Fin n)} {j : ℕ} {w : Fin n}
    (h : addressStep F (some (v, p)) j = some (w, p')) :
    p' = some v :=
  ((addressStep_some_eq_some_iff F).mp h).2.2.1

noncomputable def stateTree {n : ℕ} (F : Factorization n)
    (s : Option (Fin n × Option (Fin n))) : Tree :=
  ⟨fun u => match u.foldl (addressStep F) s with
    | none => 0
    | some (v, p) => (childList F v p).length,
   by
    intro u j hj
    have hstep : (u ++ [j]).foldl (addressStep F) s =
        addressStep F (u.foldl (addressStep F) s) j := by
      rw [List.foldl_append]
      rfl
    change (match (u ++ [j]).foldl (addressStep F) s with
      | none => 0
      | some (v, p) => (childList F v p).length) = 0
    rw [hstep]
    rcases hfold : u.foldl (addressStep F) s with _ | ⟨v, p⟩
    · rfl
    · simp only [hfold] at hj ⊢
      cases hsub : addressStep F (some (v, p)) j with
      | none => rfl
      | some z =>
          exfalso
          have hspec := (addressStep_some_eq_some_iff F).mp hsub
          exact hj ⟨hspec.1, hspec.2.1⟩⟩

lemma stateTree_child {n : ℕ} (F : Factorization n)
    (s : Option (Fin n × Option (Fin n))) (j : ℕ) :
    child (stateTree F s) j = stateTree F (addressStep F s j) := by
  apply Subtype.ext
  funext u
  rfl

def rootState (n : ℕ) : Option (Fin n × Option (Fin n)) :=
  if h : 0 < n then some (⟨0, h⟩, none) else none

lemma realizationTree_eq_stateTree {n : ℕ} (F : Factorization n) :
    realizationTree F = stateTree F (rootState n) := by
  rfl

lemma present_stateTree_iff {n : ℕ} (F : Factorization n)
    {s : Option (Fin n × Option (Fin n))} (hs : s ≠ none) (u : Address) :
    Present (stateTree F s) u ↔ u.foldl (addressStep F) s ≠ none := by
  induction u generalizing s with
  | nil => simp [hs]
  | cons j rest ih =>
      rcases s with _ | ⟨v, p⟩
      · exact (hs rfl).elim
      · cases hsopt : addressStep F (some (v, p)) j with
        | none =>
            have hfalse : (j :: rest).foldl (addressStep F) (some (v, p)) ≠ none ↔ False := by
              rw [List.foldl_cons, hsopt, foldl_addressStep_none]
              simp
            rw [hfalse]
            constructor
            · intro hp
              rw [present_cons, stateTree_child] at hp
              rw [addressStep_some_eq_none_iff] at hsopt
              have hdeg : degree (stateTree F (some (v, p))) = (childList F v p).length := rfl
              rw [hdeg] at hp
              omega
            · intro h
              exact h.elim
        | some s' =>
            have hL : Present (stateTree F (some (v, p))) (j :: rest) ↔
                Present (stateTree F (some s')) rest := by
              rw [present_cons, stateTree_child, hsopt]
              have hspec := (addressStep_some_eq_some_iff F).mp hsopt
              rw [degree, stateTree]
              simp only
              exact ⟨fun h => h.2.2, fun h => ⟨hspec.1, hspec.2.1, h⟩⟩
            rw [hL, List.foldl_cons, hsopt]
            exact ih (s := some s') (by simp)

lemma rootState_ne_none {n : ℕ} (hn : 1 ≤ n) : rootState n ≠ none := by
  unfold rootState
  have h : 0 < n := by omega
  simp [h]

lemma present_iff_vertexAt_ne_none {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (u : Address) :
    Present (realizationTree F) u ↔ vertexAt F u ≠ none := by
  rw [realizationTree_eq_stateTree, present_stateTree_iff F (rootState_ne_none hn)]
  rfl

lemma pointAt_eq_some_iff {n : ℕ} (F : Factorization n) (u : Address) (a : Fin n) :
    pointAt F u = some a ↔ ∃ p, vertexAt F u = some (a, p) := by
  unfold pointAt
  cases hv : vertexAt F u with
  | none => simp
  | some z =>
      rcases z with ⟨v, p⟩
      simp

/-! ### Child lists and local adjacency -/

lemma mem_childList_iff {n : ℕ} (F : Factorization n) {v w : Fin n}
    {p : Option (Fin n)} :
    w ∈ childList F v p ↔ (factorizationGraph F).Adj v w ∧ some w ≠ p := by
  classical
  unfold childList
  simp [Finset.mem_sort]

lemma childList_nodup {n : ℕ} (F : Factorization n) (v : Fin n) (p : Option (Fin n)) :
    (childList F v p).Nodup := by
  classical
  unfold childList
  exact Finset.sort_nodup _ _

lemma tree_adj_dist_pred_unique {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r x w1 w2 : V) (h1 : G.Adj x w1) (h2 : G.Adj x w2)
    (hd1 : G.dist r w1 + 1 = G.dist r x) (hd2 : G.dist r w2 + 1 = G.dist r x) :
    w1 = w2 := by
  obtain ⟨p1, hp1, hl1⟩ := hG.connected.exists_path_of_dist r w1
  obtain ⟨p2, hp2, hl2⟩ := hG.connected.exists_path_of_dist r w2
  have hq1 : (p1.concat h1.symm).IsPath := by
    apply SimpleGraph.Walk.isPath_of_length_eq_dist
    rw [SimpleGraph.Walk.length_concat, hl1, hd1]
  have hq2 : (p2.concat h2.symm).IsPath := by
    apply SimpleGraph.Walk.isPath_of_length_eq_dist
    rw [SimpleGraph.Walk.length_concat, hl2, hd2]
  have heq := (hG.existsUnique_path r x).unique hq1 hq2
  have hp := congrArg SimpleGraph.Walk.penultimate heq
  rw [SimpleGraph.Walk.penultimate_concat, SimpleGraph.Walk.penultimate_concat] at hp
  exact hp


lemma vertexAt_nil {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    vertexAt F [] = some ((⟨0, by omega⟩ : Fin n), (none : Option (Fin n))) := by
  unfold vertexAt
  have h : 0 < n := by omega
  simp [h]

lemma vertexAt_append {n : ℕ} (F : Factorization n) (u v : Address) :
    vertexAt F (u ++ v) = v.foldl (addressStep F) (vertexAt F u) := by
  unfold vertexAt
  rw [List.foldl_append]

lemma vertexAt_append_singleton {n : ℕ} (F : Factorization n) (u : Address) (j : ℕ) :
    vertexAt F (u ++ [j]) = addressStep F (vertexAt F u) j := by
  rw [vertexAt_append]
  rfl

lemma present_of_append {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {u v : Address}
    (h : Present (realizationTree F) (u ++ v)) : Present (realizationTree F) u := by
  rw [present_iff_vertexAt_ne_none hn] at h ⊢
  intro hu
  apply h
  rw [vertexAt_append, hu, foldl_addressStep_none]

lemma present_prefix_of_append_singleton {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {u : Address} {j : ℕ} (h : Present (realizationTree F) (u ++ [j])) :
    Present (realizationTree F) u :=
  present_of_append hn F (v := [j]) h

lemma vertexAt_append_singleton_eq_some {n : ℕ} (F : Factorization n) {u : Address} {j : ℕ}
    {w : Fin n} {p' : Option (Fin n)}
    (h : vertexAt F (u ++ [j]) = some (w, p')) :
    ∃ v p, vertexAt F u = some (v, p) ∧ p' = some v ∧ w ∈ childList F v p ∧
      1 ≤ j ∧ j ≤ (childList F v p).length := by
  rw [vertexAt_append_singleton] at h
  cases hu : vertexAt F u with
  | none =>
      rw [hu, addressStep_none] at h
      cases h
  | some z =>
      rw [hu] at h
      rcases z with ⟨v, p⟩
      have hspec := (addressStep_some_eq_some_iff F).mp h
      refine ⟨v, p, rfl, hspec.2.2.1, ?_, hspec.1, hspec.2.1⟩
      obtain ⟨hlt, hget⟩ := hspec.2.2.2
      rw [← hget]
      exact List.getElem_mem _

lemma pointAt_dropLast_of_parent {n : ℕ} (F : Factorization n) {u : Address} {v w : Fin n}
    (hune : u ≠ []) (h : vertexAt F u = some (v, some w)) :
    pointAt F u.dropLast = some w := by
  have hu : u.dropLast ++ [u.getLast hune] = u := List.dropLast_append_getLast hune
  rw [← hu] at h
  obtain ⟨v', p, hv', hp', -, -, -⟩ := vertexAt_append_singleton_eq_some F h
  have hvw : v' = w := (Option.some.inj hp').symm
  rw [hvw] at hv'
  exact (pointAt_eq_some_iff F u.dropLast w).mpr ⟨p, hv'⟩

lemma vertexAt_append_childList {n : ℕ} (F : Factorization n) {u : Address} {v : Fin n}
    {p : Option (Fin n)} {w : Fin n} (hv : vertexAt F u = some (v, p))
    (hw : w ∈ childList F v p) :
    let j := (childList F v p).idxOf w + 1
    vertexAt F (u ++ [j]) = some (w, some v) := by
  intro j
  have hlt : (childList F v p).idxOf w < (childList F v p).length :=
    List.idxOf_lt_length_iff.mpr hw
  have hget : (childList F v p)[(childList F v p).idxOf w]'hlt = w :=
    List.getElem_idxOf hlt
  rw [vertexAt_append_singleton, hv]
  apply (addressStep_some_eq_some_iff F).mpr
  refine ⟨by dsimp [j]; omega, by dsimp [j]; omega, rfl, ?_⟩
  refine ⟨by dsimp [j]; omega, ?_⟩
  simp [j]

lemma present_append_childList {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {u : Address}
    {v : Fin n} {p : Option (Fin n)} {w : Fin n} (hv : vertexAt F u = some (v, p))
    (hw : w ∈ childList F v p) :
    let j := (childList F v p).idxOf w + 1
    Present (realizationTree F) (u ++ [j]) ∧ pointAt F (u ++ [j]) = some w := by
  intro j
  have hv' := vertexAt_append_childList F hv hw
  refine ⟨?_, ?_⟩
  · rw [present_iff_vertexAt_ne_none hn, hv']
    simp
  · exact (pointAt_eq_some_iff F (u ++ [j]) w).mpr ⟨some v, hv'⟩

lemma treeAdjacent_iff_parent_or_child {n : ℕ} (F : Factorization n) {u w : Address}
    (hu : Present (realizationTree F) u) :
    TreeAdjacent (realizationTree F) u w ↔
      Present (realizationTree F) w ∧
        ((u ≠ [] ∧ w = u.dropLast) ∨ (∃ j, w = u ++ [j])) := by
  constructor
  · rintro ⟨_, hw, h⟩
    refine ⟨hw, ?_⟩
    rcases h with ⟨hne, rfl⟩ | ⟨hwne, hdrop⟩
    · exact Or.inl ⟨hne, rfl⟩
    · right
      refine ⟨w.getLast hwne, ?_⟩
      rw [← hdrop, List.dropLast_append_getLast hwne]
  · rintro ⟨hw, h | ⟨j, rfl⟩⟩
    · exact ⟨hu, hw, Or.inl ⟨h.1, h.2.symm⟩⟩
    · exact ⟨hu, hw, Or.inr ⟨by simp, List.dropLast_concat⟩⟩

lemma not_dropLast_swap {u w : Address}
    (h : u ≠ [] ∧ w = u.dropLast ∧ w ≠ [] ∧ u = w.dropLast) : False := by
  rcases h with ⟨hu, hw, hwne, hu'⟩
  have h1 := congrArg List.length hw
  have h2 := congrArg List.length hu'
  simp only [List.length_dropLast] at h1 h2
  have hu_len : 0 < u.length := List.length_pos_iff.mpr hu
  have hw_len : 0 < w.length := List.length_pos_iff.mpr hwne
  omega

lemma realizationMarks_eq {n : ℕ} (F : Factorization n) (c : ℝ) {u : Address} {v : Fin n}
    {p : Option (Fin n)} (h : vertexAt F u = some (v, p)) :
    (realization F c).2 u =
      match p with
      | some q => c * (edgeTime F q v : ℝ)
      | none => 0 := by
  unfold realization realizationMarks
  cases p with
  | none => simp [h]
  | some q => simp [h]

lemma edgeLabel_eq_mark_left {n : ℕ} (F : Factorization n) {u w : Address}
    (hadj : TreeAdjacent (realizationTree F) u w) (hu : u ≠ []) (hw : w = u.dropLast) :
    edgeLabel (realization F 1) u w = (realization F 1).2 u := by
  classical
  unfold edgeLabel
  change (if TreeAdjacent (realizationTree F) u w then
      if u ≠ [] ∧ w = u.dropLast then (realization F 1).2 u else (realization F 1).2 w
    else 0) = (realization F 1).2 u
  rw [ite_eq_left hadj, ite_eq_left ⟨hu, hw⟩]

lemma edgeLabel_eq_mark_right {n : ℕ} (F : Factorization n) {u w : Address}
    (hadj : TreeAdjacent (realizationTree F) u w) (hw : w ≠ []) (hu : u = w.dropLast) :
    edgeLabel (realization F 1) u w = (realization F 1).2 w := by
  classical
  unfold edgeLabel
  change (if TreeAdjacent (realizationTree F) u w then
      if u ≠ [] ∧ w = u.dropLast then (realization F 1).2 u else (realization F 1).2 w
    else 0) = (realization F 1).2 w
  have hnot : ¬(u ≠ [] ∧ w = u.dropLast) := by
    rintro ⟨hune, hw'⟩
    exact not_dropLast_swap ⟨hune, hw', hw, hu⟩
  rw [ite_eq_left hadj, ite_eq_right hnot]

lemma parent_eq_pointAt_dropLast {n : ℕ} (F : Factorization n) {u : Address} {v : Fin n}
    {p : Option (Fin n)} (hune : u ≠ []) (hv : vertexAt F u = some (v, p))
    {w : Fin n} (hw : pointAt F u.dropLast = some w) : p = some w := by
  have hu : u.dropLast ++ [u.getLast hune] = u := List.dropLast_append_getLast hune
  rw [← hu] at hv
  obtain ⟨v', p', hv', hp', -, -, -⟩ := vertexAt_append_singleton_eq_some F hv
  have hv'_pt : pointAt F u.dropLast = some v' :=
    (pointAt_eq_some_iff F u.dropLast v').mpr ⟨p', hv'⟩
  have hvw : v' = w := Option.some.inj (hv'_pt.symm.trans hw)
  rw [hp', hvw]

lemma edgeLabel_eq_edgeTime {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {u w : Address}
    {a b : Fin n} (ha : pointAt F u = some a) (hb : pointAt F w = some b)
    (hadj : TreeAdjacent (realizationTree F) u w) :
    edgeLabel (realization F 1) u w = (edgeTime F a b : ℝ) := by
  obtain ⟨p, hv⟩ := (pointAt_eq_some_iff F u a).mp ha
  obtain ⟨q, hwv⟩ := (pointAt_eq_some_iff F w b).mp hb
  have hu_pres : Present (realizationTree F) u := by
    rw [present_iff_vertexAt_ne_none hn, hv]
    simp
  rcases (treeAdjacent_iff_parent_or_child F hu_pres).mp hadj with ⟨-, hcases⟩
  rcases hcases with ⟨hune, hweq⟩ | ⟨j, hweq⟩
  · -- parent case: w = u.dropLast
    have hpar : pointAt F u.dropLast = some b := by
      rw [← hweq]
      exact hb
    have hp_eq : p = some b := parent_eq_pointAt_dropLast F hune hv hpar
    have hv_b : vertexAt F u = some (a, some b) := by
      rw [hv, hp_eq]
    rw [edgeLabel_eq_mark_left F hadj hune hweq, realizationMarks_eq F 1 hv_b]
    simp [edgeTime_symm F b a]
  · -- child case: w = u ++ [j]
    have hwne : w ≠ [] := by simp [hweq]
    have hdrop : u = w.dropLast := by rw [hweq, List.dropLast_concat]
    have hstep : addressStep F (some (a, p)) j = some (b, q) := by
      rw [hweq, vertexAt_append_singleton, hv] at hwv
      exact hwv
    have hq : q = some a := parent_eq_of_addressStep_eq_some F hstep
    have hw_b : vertexAt F w = some (b, some a) := by
      rw [hwv, hq]
    rw [edgeLabel_eq_mark_right F hadj hwne hdrop, realizationMarks_eq F 1 hw_b]
    simp


lemma existsUnique_treeAdjacent_pointAt {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {u : Address} {a : Fin n} (ha : pointAt F u = some a)
    {b : Fin n} (hab : (factorizationGraph F).Adj a b) :
    ∃! w : Address, TreeAdjacent (realizationTree F) u w ∧ pointAt F w = some b := by
  obtain ⟨p, hv⟩ := (pointAt_eq_some_iff F u a).mp ha
  have hu_pres : Present (realizationTree F) u := by
    rw [present_iff_vertexAt_ne_none hn, hv]
    simp
  by_cases hpb : p = some b
  · have hune : u ≠ [] := by
      intro hnil
      subst hnil
      rw [vertexAt_nil hn F] at hv
      have hpair := Option.some.inj hv
      have hp_none : p = none := (congrArg Prod.snd hpair).symm
      rw [hp_none] at hpb
      cases hpb
    have hw_vert : pointAt F u.dropLast = some b := by
      have hweq : u.dropLast ++ [u.getLast hune] = u := List.dropLast_append_getLast hune
      rw [← hweq] at hv
      obtain ⟨v', p', hv', hp', -, -, -⟩ := vertexAt_append_singleton_eq_some F hv
      have hv'_pt : pointAt F u.dropLast = some v' :=
        (pointAt_eq_some_iff F u.dropLast v').mpr ⟨p', hv'⟩
      have hvb : v' = b := Option.some.inj (hp'.symm.trans hpb)
      rwa [hvb] at hv'_pt
    have hw_pres : Present (realizationTree F) u.dropLast := by
      rw [present_iff_vertexAt_ne_none hn]
      intro hnone
      rw [pointAt_eq_some_iff] at hw_vert
      obtain ⟨q, hq⟩ := hw_vert
      rw [hnone] at hq
      cases hq
    have hadj_w : TreeAdjacent (realizationTree F) u u.dropLast := by
      rw [treeAdjacent_iff_parent_or_child F hu_pres]
      exact ⟨hw_pres, Or.inl ⟨hune, rfl⟩⟩
    refine ⟨u.dropLast, ⟨hadj_w, hw_vert⟩, ?_⟩
    intro z hz
    obtain ⟨hzadj, hzpt⟩ := hz
    rcases (treeAdjacent_iff_parent_or_child F hu_pres).mp hzadj with ⟨-, hcases⟩
    rcases hcases with ⟨-, hzeq⟩ | ⟨j, hzeq⟩
    · exact hzeq
    · obtain ⟨q, hzq⟩ := (pointAt_eq_some_iff F z b).mp hzpt
      have hstep : addressStep F (some (a, p)) j = some (b, q) := by
        rw [hzeq, vertexAt_append_singleton, hv] at hzq
        exact hzq
      have hmem : b ∈ childList F a p := mem_childList_of_addressStep_eq_some F hstep
      have hne : some b ≠ p := ((mem_childList_iff F).mp hmem).2
      exact (hne hpb.symm).elim
  · have hmem : b ∈ childList F a p :=
      (mem_childList_iff F).mpr ⟨hab, fun h => hpb h.symm⟩
    let j := (childList F a p).idxOf b + 1
    have hvw : vertexAt F (u ++ [j]) = some (b, some a) := by
      have hvj := vertexAt_append_childList F hv hmem
      simpa [j] using hvj
    have hw_vert : pointAt F (u ++ [j]) = some b :=
      (pointAt_eq_some_iff F (u ++ [j]) b).mpr ⟨some a, hvw⟩
    have hw_pres : Present (realizationTree F) (u ++ [j]) := by
      rw [present_iff_vertexAt_ne_none hn, hvw]
      simp
    have hadj_w : TreeAdjacent (realizationTree F) u (u ++ [j]) := by
      rw [treeAdjacent_iff_parent_or_child F hu_pres]
      exact ⟨hw_pres, Or.inr ⟨j, rfl⟩⟩
    refine ⟨u ++ [j], ⟨hadj_w, hw_vert⟩, ?_⟩
    intro z hz
    obtain ⟨hzadj, hzpt⟩ := hz
    rcases (treeAdjacent_iff_parent_or_child F hu_pres).mp hzadj with ⟨-, hcases⟩
    rcases hcases with ⟨hune, hzeq⟩ | ⟨k, hzeq⟩
    · have hz_vert : pointAt F u.dropLast = some b := by
        rw [← hzeq]
        exact hzpt
      have hp_eq : p = some b := parent_eq_pointAt_dropLast F hune hv hz_vert
      exact (hpb hp_eq).elim
    · obtain ⟨q, hzq⟩ := (pointAt_eq_some_iff F z b).mp hzpt
      have hstep : addressStep F (some (a, p)) k = some (b, q) := by
        rw [hzeq, vertexAt_append_singleton, hv] at hzq
        exact hzq
      have hspec := (addressStep_some_eq_some_iff F).mp hstep
      obtain ⟨hklt, hkget⟩ := hspec.2.2.2
      have hjlt : (childList F a p).idxOf b < (childList F a p).length :=
        List.idxOf_lt_length_iff.mpr hmem
      have hjget : (childList F a p)[(childList F a p).idxOf b]'hjlt = b :=
        List.getElem_idxOf hjlt
      have hnodup := childList_nodup F a p
      have hidx := (hnodup.getElem_inj_iff).mp (hkget.trans hjget.symm)
      have hk : k = j := by
        dsimp [j]
        omega
      rw [hzeq, hk]


lemma pointAt_exists_of_present {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {u : Address}
    (hu : Present (realizationTree F) u) : ∃ a : Fin n, pointAt F u = some a := by
  rw [present_iff_vertexAt_ne_none hn] at hu
  cases hv : vertexAt F u with
  | none => exact (hu hv).elim
  | some z =>
      rcases z with ⟨v, p⟩
      exact ⟨v, (pointAt_eq_some_iff F u v).mpr ⟨p, hv⟩⟩

lemma step_spec_of_append {n : ℕ} (F : Factorization n) {u : Address} {j : ℕ}
    {p a : Fin n} {p' q : Option (Fin n)}
    (hprefix : vertexAt F u = some (p, p'))
    (h : vertexAt F (u ++ [j]) = some (a, q)) :
    q = some p ∧ a ∈ childList F p p' := by
  rw [vertexAt_append_singleton, hprefix] at h
  have hspec := (addressStep_some_eq_some_iff F).mp h
  refine ⟨hspec.2.2.1, ?_⟩
  obtain ⟨hlt, hget⟩ := hspec.2.2.2
  rw [← hget]
  exact List.getElem_mem _


lemma dist_pointAt_eq_length {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    ∀ (u : Address) (a : Fin n), Present (realizationTree F) u →
      pointAt F u = some a →
      (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) a = u.length := by
  classical
  have hmain : ∀ m, ∀ (u : Address), u.length = m → ∀ (a : Fin n),
      Present (realizationTree F) u → pointAt F u = some a →
      (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) a = u.length := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro u hu_len a hu ha
      cases u using List.reverseRecOn with
      | nil =>
          have h0 : pointAt F [] = some (⟨0, by omega⟩ : Fin n) := by
            unfold pointAt
            rw [vertexAt_nil hn F]
            simp
          have ha0 : a = (⟨0, by omega⟩ : Fin n) := Option.some.inj (ha.symm.trans h0)
          rw [ha0]
          simp
      | append_singleton u' j =>
          have hu'_lt : u'.length < m := by
            rw [← hu_len]
            simp
          have hu' : Present (realizationTree F) u' :=
            present_prefix_of_append_singleton hn F hu
          obtain ⟨p, hp⟩ := pointAt_exists_of_present hn F hu'
          obtain ⟨p', hpv⟩ := (pointAt_eq_some_iff F u' p).mp hp
          obtain ⟨q, hav⟩ := (pointAt_eq_some_iff F (u' ++ [j]) a).mp ha
          have hstep := step_spec_of_append F hpv hav
          have hmem : a ∈ childList F p p' := hstep.2
          have hadj : (factorizationGraph F).Adj p a := ((mem_childList_iff F).mp hmem).1
          have htree := factorizationGraph_isTree hn F
          have ihp : (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) p = u'.length :=
            ih u'.length hu'_lt u' rfl p hu' hp
          have hdistcases := htree.dist_eq_dist_add_one_of_adj (⟨0, by omega⟩ : Fin n) hadj
          rcases hdistcases with hfirst | hsecond
          · have hune : u' ≠ [] := by
              intro hnil
              subst hnil
              have h0 : pointAt F [] = some (⟨0, by omega⟩ : Fin n) := by
                unfold pointAt
                rw [vertexAt_nil hn F]
                simp
              have hproot : p = (⟨0, by omega⟩ : Fin n) := Option.some.inj (hp.symm.trans h0)
              rw [hproot] at ihp hfirst
              simp at ihp hfirst
            let w := u'.dropLast
            let k := u'.getLast hune
            have hu'_eq : u' = w ++ [k] := (List.dropLast_append_getLast hune).symm
            have huw : Present (realizationTree F) w := by
              apply present_of_append hn F (v := [k])
              rw [← hu'_eq]
              exact hu'
            have hw_lt : w.length < m := by
              have hwlen : w.length = u'.length - 1 := by
                dsimp [w]
                simp
              omega
            obtain ⟨r, hr⟩ := pointAt_exists_of_present hn F huw
            obtain ⟨r', hrv⟩ := (pointAt_eq_some_iff F w r).mp hr
            have hstep' : vertexAt F (w ++ [k]) = some (p, p') := by
              rw [← hu'_eq]
              exact hpv
            have hstepw := step_spec_of_append F hrv hstep'
            have hmemw : p ∈ childList F r r' := hstepw.2
            have hp'_eq : p' = some r := hstepw.1
            have ihr : (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) r = w.length :=
              ih w.length hw_lt w rfl r huw hr
            have hadj_rp : (factorizationGraph F).Adj p r :=
              ((mem_childList_iff F).mp hmemw).1.symm
            have hlen : w.length + 1 = u'.length := by
              have hwlen : w.length = u'.length - 1 := by
                dsimp [w]
                simp
              have hpos : 0 < u'.length := List.length_pos_iff.mpr hune
              omega
            have hd_r : (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) r + 1 =
                (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) p := by
              rw [ihr, ihp, hlen]
            have hd_a : (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) a + 1 =
                (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) p := hfirst.symm
            have hra : r = a := tree_adj_dist_pred_unique htree _ p r a hadj_rp hadj hd_r hd_a
            have hne : some a ≠ p' := ((mem_childList_iff F).mp hmem).2
            rw [hp'_eq] at hne
            exact (hne (congrArg some hra.symm)).elim
          · calc (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) a
                = (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) p + 1 := hsecond
              _ = u'.length + 1 := by rw [ihp]
              _ = (u' ++ [j]).length := by simp
  exact fun u a hu ha => hmain u.length u rfl a hu ha


lemma pointAt_injective {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    ∀ m, ∀ (u : Address), u.length = m → ∀ (v : Address) (a : Fin n),
      Present (realizationTree F) u → Present (realizationTree F) v →
      pointAt F u = some a → pointAt F v = some a → u = v := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u hu_len v a hu hv hu_pt hv_pt
    cases u using List.reverseRecOn with
    | nil =>
        have hdist_u := dist_pointAt_eq_length hn F [] a hu hu_pt
        have hdist_v := dist_pointAt_eq_length hn F v a hv hv_pt
        have hv_len : v.length = 0 := by
          rw [← hdist_v]
          simpa using hdist_u
        exact (List.eq_nil_of_length_eq_zero hv_len).symm
    | append_singleton u' j =>
        have hu'_lt : u'.length < m := by
          rw [← hu_len]
          simp
        have hdist_u := dist_pointAt_eq_length hn F (u' ++ [j]) a hu hu_pt
        have hdist_v := dist_pointAt_eq_length hn F v a hv hv_pt
        have hlen_eq : v.length = (u' ++ [j]).length := by omega
        have hvne : v ≠ [] := by
          intro hnil
          subst hnil
          simp at hlen_eq
        obtain ⟨v', k, hv_eq⟩ : ∃ v' k, v = v' ++ [k] := by
          refine ⟨v.dropLast, v.getLast hvne, ?_⟩
          exact (List.dropLast_append_getLast hvne).symm
        have hu' : Present (realizationTree F) u' :=
          present_prefix_of_append_singleton hn F hu
        have hv' : Present (realizationTree F) v' := by
          rw [hv_eq] at hv
          exact present_prefix_of_append_singleton hn F hv
        obtain ⟨p_u, hpu_pt⟩ := pointAt_exists_of_present hn F hu'
        obtain ⟨p_v, hpv_pt⟩ := pointAt_exists_of_present hn F hv'
        obtain ⟨p_u', hpuv⟩ := (pointAt_eq_some_iff F u' p_u).mp hpu_pt
        obtain ⟨p_v', hpvv⟩ := (pointAt_eq_some_iff F v' p_v).mp hpv_pt
        obtain ⟨a_u, hav_u⟩ := (pointAt_eq_some_iff F (u' ++ [j]) a).mp hu_pt
        obtain ⟨a_v, hav_v⟩ := (pointAt_eq_some_iff F (v' ++ [k]) a).mp
          (by rw [← hv_eq]; exact hv_pt)
        have hstep_u := step_spec_of_append F hpuv hav_u
        have hstep_v := step_spec_of_append F hpvv hav_v
        have hmem_u : a ∈ childList F p_u p_u' := hstep_u.2
        have hmem_v : a ∈ childList F p_v p_v' := hstep_v.2
        have hadj_u : (factorizationGraph F).Adj p_u a := ((mem_childList_iff F).mp hmem_u).1
        have hadj_v : (factorizationGraph F).Adj p_v a := ((mem_childList_iff F).mp hmem_v).1
        have htree := factorizationGraph_isTree hn F
        have hdist_pu := dist_pointAt_eq_length hn F u' p_u hu' hpu_pt
        have hdist_pv := dist_pointAt_eq_length hn F v' p_v hv' hpv_pt
        have hd_u : (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) p_u + 1 =
            (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) a := by
          rw [hdist_pu, hdist_u]
          simp
        have hd_v : (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) p_v + 1 =
            (factorizationGraph F).dist (⟨0, by omega⟩ : Fin n) a := by
          rw [hdist_pv, hdist_v, hv_eq]
          simp
        have hp_eq : p_u = p_v :=
          tree_adj_dist_pred_unique htree _ a p_u p_v hadj_u.symm hadj_v.symm hd_u hd_v
        rw [← hp_eq] at hpv_pt
        have hu'eq_v' : u' = v' :=
          ih u'.length hu'_lt u' rfl v' p_u hu' hv' hpu_pt hpv_pt
        rw [← hu'eq_v'] at hv_eq
        have hpt_v' : pointAt F (u' ++ [k]) = some a := by
          rw [← hv_eq]
          exact hv_pt
        obtain ⟨b_v, hb_v⟩ := (pointAt_eq_some_iff F (u' ++ [k]) a).mp hpt_v'
        have hstep_k := step_spec_of_append F hpuv hb_v
        have ha_eq_u : a_u = some p_u := hstep_u.1
        have ha_eq_k : b_v = some p_u := hstep_k.1
        have hv_vert : vertexAt F (u' ++ [k]) = some (a, some p_u) := by
          rw [hb_v, ha_eq_k]
        have hu_vert : vertexAt F (u' ++ [j]) = some (a, some p_u) := by
          rw [hav_u, ha_eq_u]
        have hspec_j_base : addressStep F (vertexAt F u') j = some (a, some p_u) :=
          (vertexAt_append_singleton F u' j).symm.trans hu_vert
        have hspec_k_base : addressStep F (vertexAt F u') k = some (a, some p_u) :=
          (vertexAt_append_singleton F u' k).symm.trans hv_vert
        have hspec_j := (addressStep_some_eq_some_iff F).mp (by rwa [hpuv] at hspec_j_base)
        have hspec_k := (addressStep_some_eq_some_iff F).mp (by rwa [hpuv] at hspec_k_base)
        have hjlt : j - 1 < (childList F p_u p_u').length := hspec_j.2.2.2.choose
        have hklt : k - 1 < (childList F p_u p_u').length := hspec_k.2.2.2.choose
        have hjget : (childList F p_u p_u')[j - 1]'hjlt = a := hspec_j.2.2.2.choose_spec
        have hkget : (childList F p_u p_u')[k - 1]'hklt = a := hspec_k.2.2.2.choose_spec
        have hnodup := childList_nodup F p_u p_u'
        have hidx := (hnodup.getElem_inj_iff).mp (hjget.trans hkget.symm)
        have hjk : j = k := by omega
        rw [hv_eq, hjk]


lemma exists_adj_dist_pred {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (r a : V) (hne : a ≠ r) :
    ∃ w, G.Adj w a ∧ G.dist r w + 1 = G.dist r a := by
  classical
  obtain ⟨p, hp, hplen⟩ := hG.connected.exists_path_of_dist r a
  have hpos : 0 < p.length := by
    rw [hplen]
    by_contra h
    have h0 : G.dist r a = 0 := Nat.eq_zero_of_not_pos h
    exact hne (hG.connected.dist_eq_zero_iff.mp h0).symm
  have hnotnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr hpos
  let w := p.penultimate
  have hadj : G.Adj w a := p.adj_penultimate hnotnil
  have hdist_le : G.dist r w ≤ p.length - 1 := by
    have h := SimpleGraph.dist_le p.dropLast
    rwa [SimpleGraph.Walk.length_dropLast] at h
  have hdist_ge : G.dist r a ≤ G.dist r w + 1 := by
    have htri : G.dist r a ≤ G.dist r w + G.dist w a := hG.connected.dist_triangle
    have hwa : G.dist w a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    rw [hwa] at htri
    exact htri
  refine ⟨w, hadj, ?_⟩
  omega

lemma exists_present_pointAt {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    ∃ u : Address, Present (realizationTree F) u ∧ pointAt F u = some a := by
  classical
  let root : Fin n := ⟨0, by omega⟩
  have htree := factorizationGraph_isTree hn F
  have hroot_pt : pointAt F [] = some root := by
    unfold pointAt
    rw [vertexAt_nil hn F]
    rfl
  have hmain : ∀ d, ∀ a : Fin n, (factorizationGraph F).dist root a = d →
      ∃ u : Address, Present (realizationTree F) u ∧ pointAt F u = some a := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a hd
      by_cases hd0 : d = 0
      · have ha : a = root := by
          apply htree.connected.dist_eq_zero_iff.mp
          rw [SimpleGraph.dist_comm]
          omega
        subst ha
        exact ⟨[], present_nil _, hroot_pt⟩
      · have hne : a ≠ root := by
          intro h
          rw [h] at hd
          simp at hd
          exact hd0 hd.symm
        obtain ⟨w, hwa, hwd⟩ := exists_adj_dist_pred htree root a hne
        have hdw_lt : (factorizationGraph F).dist root w < d := by omega
        obtain ⟨u', hu'pres, hu'pt⟩ :=
          ih ((factorizationGraph F).dist root w) hdw_lt w rfl
        obtain ⟨p, hpv⟩ := (pointAt_eq_some_iff F u' w).mp hu'pt
        by_cases hpar : u' ≠ [] ∧ pointAt F u'.dropLast = some a
        · refine ⟨u'.dropLast, ?_, hpar.2⟩
          apply present_of_append hn F (v := [u'.getLast hpar.1])
          rw [List.dropLast_append_getLast hpar.1]
          exact hu'pres
        · have hpa : some a ≠ p := by
            intro hpa_eq
            apply hpar
            by_cases hune : u' = []
            · subst hune
              rw [vertexAt_nil hn F] at hpv
              have hpair := Option.some.inj hpv
              have hp_none : p = none := (congrArg Prod.snd hpair).symm
              rw [hp_none] at hpa_eq
              cases hpa_eq
            · refine ⟨hune, ?_⟩
              have hv : vertexAt F u' = some (w, some a) := by
                rw [hpv, hpa_eq]
              exact pointAt_dropLast_of_parent F hune hv
          have hmem : a ∈ childList F w p :=
            (mem_childList_iff F).mpr ⟨hwa, hpa⟩
          have hres := present_append_childList hn F hpv hmem
          refine ⟨u' ++ [(childList F w p).idxOf a + 1], hres.1, ?_⟩
          simpa using hres.2
  exact hmain ((factorizationGraph F).dist root a) a rfl


lemma pointAt_injective' {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {u v : Address} {a : Fin n}
    (hu : Present (realizationTree F) u) (hv : Present (realizationTree F) v)
    (hu_pt : pointAt F u = some a) (hv_pt : pointAt F v = some a) : u = v :=
  pointAt_injective hn F u.length u rfl v a hu hv hu_pt hv_pt

noncomputable def presentPointEquiv {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    {u : Address // Present (realizationTree F) u} ≃ Fin n where
  toFun u := Classical.choose (pointAt_exists_of_present hn F u.2)
  invFun a :=
    let u := Classical.choose (exists_present_pointAt hn F a)
    have hu : Present (realizationTree F) u :=
      (Classical.choose_spec (exists_present_pointAt hn F a)).1
    ⟨u, hu⟩
  left_inv u := by
    apply Subtype.ext
    let a := Classical.choose (pointAt_exists_of_present hn F u.2)
    have hu_pt : pointAt F u.1 = some a :=
      Classical.choose_spec (pointAt_exists_of_present hn F u.2)
    let w := Classical.choose (exists_present_pointAt hn F a)
    have hw_spec := Classical.choose_spec (exists_present_pointAt hn F a)
    change w = u.1
    exact (pointAt_injective' hn F u.2 hw_spec.1 hu_pt hw_spec.2).symm
  right_inv a := by
    let u := Classical.choose (exists_present_pointAt hn F a)
    have hu_spec := Classical.choose_spec (exists_present_pointAt hn F a)
    change Classical.choose (pointAt_exists_of_present hn F hu_spec.1) = a
    have hspec := Classical.choose_spec (pointAt_exists_of_present hn F hu_spec.1)
    exact Option.some.inj (hspec.symm.trans hu_spec.2)

lemma finiteVertices_realization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    FiniteVertices (realizationTree F) := by
  exact (Set.finite_coe_iff).mp (Finite.of_equiv (Fin n) (presentPointEquiv hn F).symm)

lemma vertexCount_realization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    vertexCount (realizationTree F) = n := by
  classical
  unfold vertexCount
  let f : (u : Address) → u ∈ {u : Address | Present (realizationTree F) u} → Fin n :=
    fun u hu => Classical.choose (pointAt_exists_of_present hn F hu)
  have hf_mem : ∀ (u : Address) (hu : u ∈ {u : Address | Present (realizationTree F) u}),
      f u hu ∈ (Set.univ : Set (Fin n)) := fun _ _ => trivial
  have hf_inj : ∀ (u v : Address) (hu : u ∈ {u : Address | Present (realizationTree F) u})
      (hv : v ∈ {v : Address | Present (realizationTree F) v}), f u hu = f v hv → u = v := by
    intro u v hu hv heq
    have hu_pt : pointAt F u = some (f u hu) :=
      Classical.choose_spec (pointAt_exists_of_present hn F hu)
    have hv_pt : pointAt F v = some (f v hv) :=
      Classical.choose_spec (pointAt_exists_of_present hn F hv)
    rw [heq] at hu_pt
    exact pointAt_injective' hn F hu hv hu_pt hv_pt
  have hf_surj : ∀ b ∈ (Set.univ : Set (Fin n)), ∃ u, ∃
      (hu : u ∈ {u : Address | Present (realizationTree F) u}), f u hu = b := by
    intro b _
    obtain ⟨u, hu, hu_pt⟩ := exists_present_pointAt hn F b
    refine ⟨u, hu, ?_⟩
    have hspec := Classical.choose_spec (pointAt_exists_of_present hn F hu)
    exact Option.some.inj (hspec.symm.trans hu_pt)
  rw [Set.ncard_congr f hf_mem hf_inj hf_surj]
  simp


lemma vertexAt_dropLast_spec {n : ℕ} (F : Factorization n) {u : Address} {a : Fin n}
    {q : Option (Fin n)} (hune : u ≠ []) (hav : vertexAt F u = some (a, q)) :
    ∃ p p', q = some p ∧ vertexAt F u.dropLast = some (p, p') ∧
      a ∈ childList F p p' := by
  have hu : u.dropLast ++ [u.getLast hune] = u := List.dropLast_append_getLast hune
  rw [← hu] at hav
  obtain ⟨v', p', hv', hp', hmem, -, -⟩ := vertexAt_append_singleton_eq_some F hav
  exact ⟨v', p', hp', hv', hmem⟩

lemma append_singleton_index_eq {n : ℕ} (F : Factorization n) {u : Address} {j k : ℕ}
    {p : Fin n} {p' : Option (Fin n)} {a : Fin n} (hv : vertexAt F u = some (p, p'))
    (hj : pointAt F (u ++ [j]) = some a) (hk : pointAt F (u ++ [k]) = some a) :
    j = k := by
  obtain ⟨aj, haj⟩ := (pointAt_eq_some_iff F (u ++ [j]) a).mp hj
  obtain ⟨ak, hak⟩ := (pointAt_eq_some_iff F (u ++ [k]) a).mp hk
  have sj := step_spec_of_append F hv haj
  have sk := step_spec_of_append F hv hak
  have haj' : vertexAt F (u ++ [j]) = some (a, some p) := by
    rw [haj, sj.1]
  have hak' : vertexAt F (u ++ [k]) = some (a, some p) := by
    rw [hak, sk.1]
  have hj_base : addressStep F (vertexAt F u) j = some (a, some p) :=
    (vertexAt_append_singleton F u j).symm.trans haj'
  have hk_base : addressStep F (vertexAt F u) k = some (a, some p) :=
    (vertexAt_append_singleton F u k).symm.trans hak'
  have hjstep := (addressStep_some_eq_some_iff F).mp (by rwa [hv] at hj_base)
  have hkstep := (addressStep_some_eq_some_iff F).mp (by rwa [hv] at hk_base)
  have hjlt : j - 1 < (childList F p p').length := hjstep.2.2.2.choose
  have hklt : k - 1 < (childList F p p').length := hkstep.2.2.2.choose
  have hjget : (childList F p p')[j - 1]'hjlt = a := hjstep.2.2.2.choose_spec
  have hkget : (childList F p p')[k - 1]'hklt = a := hkstep.2.2.2.choose_spec
  have hnodup := childList_nodup F p p'
  have hidx := (hnodup.getElem_inj_iff).mp (hjget.trans hkget.symm)
  omega

lemma pair_eq_of_swap_eq {n : ℕ} {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b)
    (h : Equiv.swap i j = Equiv.swap a b) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have hi : i = a ∨ i = b := by
    have h' := congrArg (fun τ : Equiv.Perm (Fin n) => τ i) h
    simp only [Equiv.swap_apply_left] at h'
    simp [Equiv.swap_apply_def] at h'
    split_ifs at h' <;> simp_all
  have hj : j = a ∨ j = b := by
    have h' := congrArg (fun τ : Equiv.Perm (Fin n) => τ j) h
    simp only [Equiv.swap_apply_right] at h'
    simp [Equiv.swap_apply_def] at h'
    split_ifs at h' <;> simp_all
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all


lemma genuineLabelsDistinct_realization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) :
    GenuineLabelsDistinct (realization F 1) := by
  classical
  intro u v hune hvne hu hv huv heq
  obtain ⟨a, ha⟩ := pointAt_exists_of_present hn F hu
  obtain ⟨b, hb⟩ := pointAt_exists_of_present hn F hv
  obtain ⟨qa, hav⟩ := (pointAt_eq_some_iff F u a).mp ha
  obtain ⟨qb, hbv⟩ := (pointAt_eq_some_iff F v b).mp hb
  obtain ⟨p0, p0', hqa, hpud, hmu⟩ := vertexAt_dropLast_spec F hune hav
  obtain ⟨q0, q0', hqb, hpvd, hmv⟩ := vertexAt_dropLast_spec F hvne hbv
  have hadj_u : (factorizationGraph F).Adj p0 a := ((mem_childList_iff F).mp hmu).1
  have hadj_v : (factorizationGraph F).Adj q0 b := ((mem_childList_iff F).mp hmv).1
  have huv_some : vertexAt F u = some (a, some p0) := by rw [hav, hqa]
  have hvv_some : vertexAt F v = some (b, some q0) := by rw [hbv, hqb]
  have hm_u : (realization F 1).2 u = (edgeTime F p0 a : ℝ) := by
    rw [realizationMarks_eq F 1 huv_some]
    simp
  have hm_v : (realization F 1).2 v = (edgeTime F q0 b : ℝ) := by
    rw [realizationMarks_eq F 1 hvv_some]
    simp
  have hedge_real : (edgeTime F p0 a : ℝ) = (edgeTime F q0 b : ℝ) := by
    rw [← hm_u, ← hm_v]
    exact heq
  have hedge : edgeTime F p0 a = edgeTime F q0 b := by
    exact_mod_cast hedge_real
  have ht_u := (edgeTime_mem hn F hadj_u).2.2
  have ht_v := (edgeTime_mem hn F hadj_v).2.2
  have hswap : Equiv.swap p0 a = Equiv.swap q0 b := by
    calc Equiv.swap p0 a = transposition F (edgeTime F p0 a) := ht_u.symm
      _ = transposition F (edgeTime F q0 b) := by rw [hedge]
      _ = Equiv.swap q0 b := ht_v
  have hp0a : p0 ≠ a := hadj_u.ne
  have hq0b : q0 ≠ b := hadj_v.ne
  rcases pair_eq_of_swap_eq hp0a hq0b hswap with ⟨hpq, hab⟩ | ⟨hpb, haq⟩
  · subst b
    subst q0
    have hdrop_eq : u.dropLast = v.dropLast := by
      apply pointAt_injective' hn F
      · exact present_of_append hn F (u := u.dropLast) (v := [u.getLast hune]) (by
          rw [List.dropLast_append_getLast hune]; exact hu)
      · exact present_of_append hn F (u := v.dropLast) (v := [v.getLast hvne]) (by
          rw [List.dropLast_append_getLast hvne]; exact hv)
      · exact (pointAt_eq_some_iff F u.dropLast p0).mpr ⟨p0', hpud⟩
      · exact (pointAt_eq_some_iff F v.dropLast p0).mpr ⟨q0', hpvd⟩
    let ju := u.getLast hune
    let jv := v.getLast hvne
    have hu_eq : u = u.dropLast ++ [ju] := by
      dsimp [ju]
      exact (List.dropLast_append_getLast hune).symm
    have hv_eq : v = v.dropLast ++ [jv] := by
      dsimp [jv]
      exact (List.dropLast_append_getLast hvne).symm
    have hv_eq' : v = u.dropLast ++ [jv] := by
      rw [hv_eq, hdrop_eq]
    have hu_pt' : pointAt F (u.dropLast ++ [ju]) = some a := by
      rw [← hu_eq]
      exact ha
    have hv_pt' : pointAt F (u.dropLast ++ [jv]) = some a := by
      rw [← hv_eq']
      exact hb
    have hju_eq : ju = jv := append_singleton_index_eq F hpud hu_pt' hv_pt'
    have huv_eq : u = v := by
      rw [hu_eq, hv_eq', hju_eq]
    exact huv huv_eq
  · have hdrop_u : u.dropLast = v := by
      apply pointAt_injective' hn F
      · exact present_of_append hn F (u := u.dropLast) (v := [u.getLast hune]) (by
          rw [List.dropLast_append_getLast hune]; exact hu)
      · exact hv
      · exact (pointAt_eq_some_iff F u.dropLast p0).mpr ⟨p0', hpud⟩
      · rw [hpb]
        exact hb
    have hdrop_v : v.dropLast = u := by
      apply pointAt_injective' hn F
      · exact present_of_append hn F (u := v.dropLast) (v := [v.getLast hvne]) (by
          rw [List.dropLast_append_getLast hvne]; exact hv)
      · exact hu
      · exact (pointAt_eq_some_iff F v.dropLast q0).mpr ⟨q0', hpvd⟩
      · rw [← haq]
        exact ha
    have hlen1 := congrArg List.length hdrop_u
    have hlen2 := congrArg List.length hdrop_v
    simp only [List.length_dropLast] at hlen1 hlen2
    have hu_pos : 0 < u.length := List.length_pos_iff.mpr hune
    have hv_pos : 0 < v.length := List.length_pos_iff.mpr hvne
    omega


/-! ### Greedy point walks -/

noncomputable def nextEdgeLabel {n : ℕ} (F : Factorization n) (p : Fin n) (t : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ j, t < j ∧ j ≤ n - 1 ∧ transposition F j p ≠ p then
    some (Nat.find h)
  else none

lemma nextEdgeLabel_spec {n : ℕ} (F : Factorization n) {p : Fin n} {t b : ℕ}
    (h : nextEdgeLabel F p t = some b) :
    t < b ∧ b ≤ n - 1 ∧ transposition F b p ≠ p ∧
      ∀ j, t < j → j < b → transposition F j p = p := by
  classical
  unfold nextEdgeLabel at h
  split_ifs at h with hx
  · have hb : b = Nat.find hx := (Option.some.inj h).symm
    subst hb
    obtain ⟨ht, hle, hmove⟩ := Nat.find_spec hx
    refine ⟨ht, hle, hmove, ?_⟩
    intro j hj1 hj2
    by_contra hne
    exact Nat.find_min hx hj2 ⟨hj1, by omega, hne⟩

lemma nextEdgeLabel_none_iff {n : ℕ} (F : Factorization n) (p : Fin n) (t : ℕ) :
    nextEdgeLabel F p t = none ↔
      ∀ j, t < j → j ≤ n - 1 → transposition F j p = p := by
  classical
  unfold nextEdgeLabel
  split_ifs with hx
  · constructor
    · intro heq; cases heq
    · intro hnone
      obtain ⟨j, hj1, hj2, hj3⟩ := hx
      exact (hj3 (hnone j hj1 hj2)).elim
  · simp only [not_exists] at hx
    constructor
    · intro _ j hj1 hj2
      by_contra hne
      exact hx j ⟨hj1, hj2, hne⟩
    · intro _; rfl

def greedyStep {n : ℕ} (F : Factorization n) (s : Fin n × ℕ) : Fin n × ℕ :=
  match nextEdgeLabel F s.1 s.2 with
  | some b => (transposition F b s.1, b)
  | none => s

def greedyState {n : ℕ} (F : Factorization n) (a : Fin n) : ℕ → Fin n × ℕ
  | 0 => (a, 0)
  | k + 1 => greedyStep F (greedyState F a k)

@[simp] lemma greedyState_zero {n : ℕ} (F : Factorization n) (a : Fin n) :
    greedyState F a 0 = (a, 0) := rfl

@[simp] lemma greedyState_succ {n : ℕ} (F : Factorization n) (a : Fin n) (k : ℕ) :
    greedyState F a (k + 1) = greedyStep F (greedyState F a k) := rfl

lemma greedyState_snd_le {n : ℕ} (_hn : 1 ≤ n) (F : Factorization n) (a : Fin n) (k : ℕ) :
    (greedyState F a k).2 ≤ n - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [greedyState_succ]
      unfold greedyStep
      cases h : nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 with
      | none => exact ih
      | some b => exact (nextEdgeLabel_spec F h).2.1

lemma greedyState_prefix_ge {n : ℕ} (F : Factorization n) (a : Fin n) :
    ∀ m, (∀ k < m, nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 ≠ none) →
      m ≤ (greedyState F a m).2 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
      intro hnone
      have hm := ih (fun k hk => hnone k (by omega))
      have hstep_ne := hnone m (by omega)
      rw [greedyState_succ]
      unfold greedyStep
      cases h : nextEdgeLabel F (greedyState F a m).1 (greedyState F a m).2 with
      | none => exact (hstep_ne h).elim
      | some b =>
          have hspec := nextEdgeLabel_spec F h
          simp
          omega

lemma greedyState_exists_stall {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    ∃ r < n, nextEdgeLabel F (greedyState F a r).1 (greedyState F a r).2 = none := by
  classical
  by_contra h
  have hne : ∀ k < n, nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 ≠ none := by
    intro k hk heq
    exact h ⟨k, hk, heq⟩
  have hge := greedyState_prefix_ge F a n hne
  have hle := greedyState_snd_le hn F a n
  omega

lemma greedyState_eq_partialProduct {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    ∀ k, (greedyState F a k).1 = partialProduct F (greedyState F a k).2 a := by
  intro k
  induction k with
  | zero => simp [partialProduct]
  | succ k ih =>
      rw [greedyState_succ]
      unfold greedyStep
      cases h : nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 with
      | none => exact ih
      | some b =>
          have hspec := nextEdgeLabel_spec F h
          obtain ⟨htb, hble, hmove, hfix⟩ := hspec
          have hfixed : ∀ j, (greedyState F a k).2 < j → j ≤ b - 1 →
              transposition F j (partialProduct F (greedyState F a k).2 a) =
                partialProduct F (greedyState F a k).2 a := by
            intro j hj1 hj2
            rw [← ih]
            exact hfix j hj1 (by omega)
          have hprev := partialProduct_eq_of_fixed F (t := (greedyState F a k).2) (b := b - 1)
            (by omega) a hfixed
          have hb_eq : b = (b - 1) + 1 := by omega
          rw [hb_eq, partialProduct_succ hn F (b - 1), Equiv.Perm.mul_apply, hprev]
          rw [← ih]

lemma greedyState_terminal {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (a : Fin n)
    {r : ℕ} (hstall : nextEdgeLabel F (greedyState F a r).1 (greedyState F a r).2 = none) :
    (greedyState F a r).1 = finRotate n a := by
  have hfix : ∀ j, (greedyState F a r).2 < j → j ≤ n - 1 →
      transposition F j (greedyState F a r).1 = (greedyState F a r).1 :=
    (nextEdgeLabel_none_iff F (greedyState F a r).1 (greedyState F a r).2).mp hstall
  have hpart := partialProduct_eq_of_fixed F (t := (greedyState F a r).2) (b := n - 1)
    (greedyState_snd_le hn F a r) a
    (fun j hj1 hj2 => by
      rw [← greedyState_eq_partialProduct hn F a r]
      exact hfix j hj1 hj2)
  have hfin : partialProduct F (n - 1) a = finRotate n a := by
    rw [partialProduct_ge hn F (le_refl (n - 1))]
  exact (greedyState_eq_partialProduct hn F a r).trans (hpart.symm.trans hfin)


lemma pointAt_exists_of_treeAdjacent {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {v w : Address} (hadj : TreeAdjacent (realizationTree F) v w) :
    ∃ p q : Fin n, pointAt F v = some p ∧ pointAt F w = some q ∧
      (factorizationGraph F).Adj p q ∧
      edgeLabel (realization F 1) v w = (edgeTime F p q : ℝ) := by
  have hv : Present (realizationTree F) v := hadj.1
  have hw : Present (realizationTree F) w := hadj.2.1
  obtain ⟨p, hp⟩ := pointAt_exists_of_present hn F hv
  obtain ⟨q, hq⟩ := pointAt_exists_of_present hn F hw
  obtain ⟨p', hpv⟩ := (pointAt_eq_some_iff F v p).mp hp
  obtain ⟨q', hwv⟩ := (pointAt_eq_some_iff F w q).mp hq
  rcases (treeAdjacent_iff_parent_or_child F hv).mp hadj with ⟨-, hcases⟩
  rcases hcases with ⟨hune, hweq⟩ | ⟨j, hweq⟩
  · -- v = w ++ [last], w = v.dropLast
    have hpar : pointAt F v.dropLast = some q := by
      rw [← hweq]
      exact hq
    obtain ⟨p0, p0', hp'_eq, hv_drop, hmem⟩ := vertexAt_dropLast_spec F hune hpv
    have hp0_pt : pointAt F v.dropLast = some p0 :=
      (pointAt_eq_some_iff F v.dropLast p0).mpr ⟨p0', hv_drop⟩
    have hp0q : p0 = q := Option.some.inj (hp0_pt.symm.trans hpar)
    have hadj_qp : (factorizationGraph F).Adj q p := by
      rw [← hp0q]
      exact ((mem_childList_iff F).mp hmem).1
    have hpv_q : vertexAt F v = some (p, some q) := by
      rw [hpv, hp'_eq, hp0q]
    refine ⟨p, q, hp, hq, hadj_qp.symm, ?_⟩
    rw [edgeLabel_eq_mark_left F hadj hune hweq, realizationMarks_eq F 1 hpv_q]
    simp [edgeTime_symm F q p]
  · -- w = v ++ [j]
    have hwne : w ≠ [] := by simp [hweq]
    have hdrop : v = w.dropLast := by rw [hweq, List.dropLast_concat]
    have hpar : pointAt F w.dropLast = some p := by
      rw [← hdrop]
      exact hp
    obtain ⟨q0, q0', hq'_eq, hw_drop, hmem⟩ := vertexAt_dropLast_spec F hwne hwv
    have hq0_pt : pointAt F w.dropLast = some q0 :=
      (pointAt_eq_some_iff F w.dropLast q0).mpr ⟨q0', hw_drop⟩
    have hq0p : q0 = p := Option.some.inj (hq0_pt.symm.trans hpar)
    have hadj_pq : (factorizationGraph F).Adj p q := by
      rw [← hq0p]
      exact ((mem_childList_iff F).mp hmem).1
    have hwv_p : vertexAt F w = some (q, some p) := by
      rw [hwv, hq'_eq, hq0p]
    refine ⟨p, q, hp, hq, hadj_pq, ?_⟩
    rw [edgeLabel_eq_mark_right F hadj hwne hdrop, realizationMarks_eq F 1 hwv_p]
    simp


/-! ### Greedy transitions on the realization tree -/

def FindEligible (x : EdgeMarkedTree ℝ) (b : Option ℝ) (u z : Address) : Prop :=
  TreeAdjacent x.1 u z ∧ ∀ r, b = some r → r < edgeLabel x u z

def FindCandidate (x : EdgeMarkedTree ℝ) (b : Option ℝ) (u z : Address) : Prop :=
  FindEligible x b u z ∧ ∀ y, FindEligible x b u y → edgeLabel x u z ≤ edgeLabel x u y

def FindTrans (x : EdgeMarkedTree ℝ) (s t : Option ℝ × Address) : Prop :=
  (∃! z, FindCandidate x s.1 s.2 z) ∧ FindCandidate x s.1 s.2 t.2 ∧
    t.1 = some (edgeLabel x s.2 t.2)

lemma findReaches_iff_findTrans (x : EdgeMarkedTree ℝ) (v w : Address) :
    FindReaches x v w ↔
      ∃ b : Option ℝ,
        Relation.ReflTransGen (FindTrans x) (none, v) (b, w) ∧
          Present x.1 w ∧ ∀ z, ¬ FindEligible x b w z := by
  rw [findReaches_iff]
  rfl

lemma findEligible_none_iff_some_zero {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    (v z : Address) :
    FindEligible (realization F 1) none v z ↔
      FindEligible (realization F 1) (some ((0 : ℕ) : ℝ)) v z := by
  unfold FindEligible
  by_cases hadj : TreeAdjacent (realizationTree F) v z
  · constructor
    · rintro ⟨-, -⟩
      refine ⟨hadj, ?_⟩
      intro r hr
      have hr0 : r = ((0 : ℕ) : ℝ) := (Option.some.inj hr).symm
      rw [hr0]
      obtain ⟨p, q, -, -, hadjpq, hlabel⟩ := pointAt_exists_of_treeAdjacent hn F hadj
      rw [hlabel]
      exact_mod_cast (edgeTime_mem hn F hadjpq).1
    · rintro ⟨-, hpos⟩
      exact ⟨hadj, fun r hr => by cases hr⟩
  · constructor
    · intro h; exact (hadj h.1).elim
    · intro h; exact (hadj h.1).elim

lemma findCandidate_none_iff_some_zero {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    (v z : Address) :
    FindCandidate (realization F 1) none v z ↔
      FindCandidate (realization F 1) (some ((0 : ℕ) : ℝ)) v z := by
  unfold FindCandidate
  have hiff : ∀ y, FindEligible (realization F 1) none v y ↔
      FindEligible (realization F 1) (some ((0 : ℕ) : ℝ)) v y :=
    fun y => findEligible_none_iff_some_zero hn F v y
  rw [hiff z]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => h2 y ((hiff y).mpr hy)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => h2 y ((hiff y).mp hy)⟩

lemma edgeTime_eq_of_transposition_apply_ne {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {p q : Fin n} {b : ℕ} (hne : q ≠ p) (hτ : transposition F b p = q) :
    edgeTime F p q = b := by
  have hadj : (factorizationGraph F).Adj p q :=
    adj_of_transposition_apply_ne hn F hτ hne
  have hj := transposition_ne_self_of_ge hn F hτ hne
  have hmem : transposition F b ∈ (F.1.1 : List (Equiv.Perm (Fin n))) := by
    rw [transposition_eq_getElem hn F hj.1 hj.2]
    exact List.getElem_mem _
  have hswap : transposition F b = Equiv.swap p q :=
    isSwap_eq_swap_of_apply_ne (F.2.1 (transposition F b) hmem) hτ hne
  exact edgeTime_eq_of_mem hn F ⟨hj.1, hj.2, hswap⟩

lemma nextEdgeLabel_le_of_move {n : ℕ} (F : Factorization n) {p : Fin n} {t b j : ℕ}
    (h : nextEdgeLabel F p t = some b) (hj1 : t < j) (_hj2 : j ≤ n - 1)
    (hmove : transposition F j p ≠ p) : b ≤ j := by
  by_contra hlt
  have hspec := nextEdgeLabel_spec F h
  exact hmove (hspec.2.2.2 j hj1 (by omega))

lemma findCandidate_some {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {v w : Address}
    {p q : Fin n} {t0 b : ℕ} (hv : pointAt F v = some p) (hw : pointAt F w = some q)
    (hnext : nextEdgeLabel F p t0 = some b)
    (hadj : TreeAdjacent (realizationTree F) v w)
    (hτ : transposition F b p = q) :
    FindCandidate (realization F 1) (some (t0 : ℝ)) v w := by
  have hspec := nextEdgeLabel_spec F hnext
  obtain ⟨htb, hble, hmove, hmin⟩ := hspec
  have hqp : q ≠ p := by
    rw [← hτ]
    exact hmove
  have hedge_w : edgeTime F p q = b :=
    edgeTime_eq_of_transposition_apply_ne hn F hqp hτ
  have hlabel_w : edgeLabel (realization F 1) v w = (edgeTime F p q : ℝ) :=
    edgeLabel_eq_edgeTime hn F hv hw hadj
  constructor
  · refine ⟨hadj, ?_⟩
    intro r hr
    have hr_eq : r = (t0 : ℝ) := (Option.some.inj hr).symm
    subst hr_eq
    rw [hlabel_w, hedge_w]
    exact_mod_cast htb
  · intro y hy
    obtain ⟨py, qy, hpy, hqy, hadjpqy, hlabel_y⟩ :=
      pointAt_exists_of_treeAdjacent hn F hy.1
    have hpy_eq : py = p := Option.some.inj (hpy.symm.trans hv)
    rw [hpy_eq] at hadjpqy hlabel_y
    have hy_edge : (t0 : ℝ) < edgeLabel (realization F 1) v y := hy.2 (t0 : ℝ) rfl
    rw [hlabel_y] at hy_edge
    have hy_edge_nat : t0 < edgeTime F p qy := by exact_mod_cast hy_edge
    have hqy_ne : qy ≠ p := hadjpqy.ne.symm
    have hy_le : edgeTime F p qy ≤ n - 1 := (edgeTime_mem hn F hadjpqy).2.1
    have hmove_y : transposition F (edgeTime F p qy) p ≠ p := by
      rw [(edgeTime_mem hn F hadjpqy).2.2, Equiv.swap_apply_left]
      exact hqy_ne
    have hmin_y : b ≤ edgeTime F p qy :=
      nextEdgeLabel_le_of_move F hnext hy_edge_nat hy_le hmove_y
    rw [hlabel_w, hlabel_y, hedge_w]
    exact_mod_cast hmin_y

lemma findCandidate_unique_realization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {v : Address} {p : Fin n} (hp : pointAt F v = some p) {b : Option ℝ}
    {z1 z2 : Address}
    (h1 : FindCandidate (realization F 1) b v z1)
    (h2 : FindCandidate (realization F 1) b v z2) : z1 = z2 := by
  have hle1 : edgeLabel (realization F 1) v z1 ≤ edgeLabel (realization F 1) v z2 :=
    h1.2 z2 h2.1
  have hle2 : edgeLabel (realization F 1) v z2 ≤ edgeLabel (realization F 1) v z1 :=
    h2.2 z1 h1.1
  have hlabel : edgeLabel (realization F 1) v z1 = edgeLabel (realization F 1) v z2 :=
    le_antisymm hle1 hle2
  obtain ⟨p1, q1, hpv1, hz1, hadj1, hl1⟩ := pointAt_exists_of_treeAdjacent hn F h1.1.1
  obtain ⟨p2, q2, hpv2, hz2, hadj2, hl2⟩ := pointAt_exists_of_treeAdjacent hn F h2.1.1
  have hp1 : p1 = p := Option.some.inj (hpv1.symm.trans hp)
  have hp2 : p2 = p := Option.some.inj (hpv2.symm.trans hp)
  have heq_real : (edgeTime F p1 q1 : ℝ) = (edgeTime F p2 q2 : ℝ) := by
    rw [← hl1, ← hl2, hlabel]
  have heq : edgeTime F p1 q1 = edgeTime F p2 q2 := by exact_mod_cast heq_real
  have ht1 := (edgeTime_mem hn F hadj1).2.2
  have ht2 := (edgeTime_mem hn F hadj2).2.2
  have hswap : Equiv.swap p q1 = Equiv.swap p q2 := by
    calc Equiv.swap p q1 = Equiv.swap p1 q1 := by rw [hp1]
      _ = transposition F (edgeTime F p1 q1) := ht1.symm
      _ = transposition F (edgeTime F p2 q2) := by rw [heq]
      _ = Equiv.swap p2 q2 := ht2
      _ = Equiv.swap p q2 := by rw [hp2]
  have hq_eq : q1 = q2 := by
    have := congrArg (fun τ : Equiv.Perm (Fin n) => τ p) hswap
    simpa [Equiv.swap_apply_left] using this
  have hadj1' : (factorizationGraph F).Adj p q1 := by rwa [hp1] at hadj1
  obtain ⟨w, hw, huniq⟩ := existsUnique_treeAdjacent_pointAt hn F hp hadj1'
  have hz1w : z1 = w := huniq z1 ⟨h1.1.1, hz1⟩
  have hz2w : z2 = w := huniq z2 ⟨h2.1.1, by rw [hq_eq]; exact hz2⟩
  exact hz1w.trans hz2w.symm

lemma findTrans_some {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {v w : Address}
    {p q : Fin n} {t0 b : ℕ} (hv : pointAt F v = some p) (hw : pointAt F w = some q)
    (hnext : nextEdgeLabel F p t0 = some b)
    (hadj : TreeAdjacent (realizationTree F) v w)
    (hτ : transposition F b p = q) :
    FindTrans (realization F 1) (some (t0 : ℝ), v) (some (b : ℝ), w) := by
  have hcand := findCandidate_some hn F hv hw hnext hadj hτ
  have hspec := nextEdgeLabel_spec F hnext
  have hqp : q ≠ p := by
    rw [← hτ]
    exact hspec.2.2.1
  have hedge_w : edgeTime F p q = b :=
    edgeTime_eq_of_transposition_apply_ne hn F hqp hτ
  have hlabel_w : edgeLabel (realization F 1) v w = (edgeTime F p q : ℝ) :=
    edgeLabel_eq_edgeTime hn F hv hw hadj
  refine ⟨⟨w, hcand, ?_⟩, hcand, ?_⟩
  · intro z hz
    exact findCandidate_unique_realization hn F hv hz hcand
  · rw [hlabel_w, hedge_w]

lemma findTrans_none {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) {v w : Address}
    {p q : Fin n} {b : ℕ} (hv : pointAt F v = some p) (hw : pointAt F w = some q)
    (hnext : nextEdgeLabel F p 0 = some b)
    (hadj : TreeAdjacent (realizationTree F) v w)
    (hτ : transposition F b p = q) :
    FindTrans (realization F 1) (none, v) (some (b : ℝ), w) := by
  have hcand0 := findCandidate_some hn F hv hw hnext hadj hτ
  have hcand : FindCandidate (realization F 1) none v w :=
    (findCandidate_none_iff_some_zero hn F v w).mpr hcand0
  have hspec := nextEdgeLabel_spec F hnext
  have hqp : q ≠ p := by
    rw [← hτ]
    exact hspec.2.2.1
  have hedge_w : edgeTime F p q = b :=
    edgeTime_eq_of_transposition_apply_ne hn F hqp hτ
  have hlabel_w : edgeLabel (realization F 1) v w = (edgeTime F p q : ℝ) :=
    edgeLabel_eq_edgeTime hn F hv hw hadj
  refine ⟨⟨w, hcand, ?_⟩, hcand, ?_⟩
  · intro z hz
    have hz0 : FindCandidate (realization F 1) (some ((0 : ℕ) : ℝ)) v z :=
      (findCandidate_none_iff_some_zero hn F v z).mp hz
    exact findCandidate_unique_realization hn F hv hz0 hcand0
  · rw [hlabel_w, hedge_w]


lemma reflTransGen_terminal_unique_on {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (hdet : ∀ {a b c}, P a → r a b → r a c → b = c)
    (hpres : ∀ {a b}, P a → r a b → P b)
    {a b c : α} (hPa : P a) (hab : Relation.ReflTransGen r a b)
    (hac : Relation.ReflTransGen r a c)
    (hb : ∀ t, ¬ r b t) (hc : ∀ t, ¬ r c t) : b = c := by
  induction hab using Relation.ReflTransGen.head_induction_on generalizing c with
  | refl =>
      rcases hac.cases_head with heq | ⟨d, had, _⟩
      · exact heq
      · exact (hb d had).elim
  | @head a d had hdb ih =>
      rcases hac.cases_head with heq | ⟨e, hae, hec⟩
      · subst c
        exact (hc d had).elim
      · have hde : d = e := hdet hPa had hae
        subst e
        exact ih (hpres hPa had) hec hc

lemma findTrans_deterministic_realization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {s t1 t2 : Option ℝ × Address}
    (hp : ∃ p, pointAt F s.2 = some p)
    (h1 : FindTrans (realization F 1) s t1) (h2 : FindTrans (realization F 1) s t2) :
    t1 = t2 := by
  obtain ⟨p, hp⟩ := hp
  have hsub : t1.2 = t2.2 :=
    findCandidate_unique_realization hn F hp h1.2.1 h2.2.1
  have hfst : t1.1 = t2.1 := by
    rw [h1.2.2, h2.2.2, hsub]
  exact Prod.ext hfst hsub

lemma findReaches_unique_realization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {v w z : Address} (hv : Present (realizationTree F) v)
    (hw : FindReaches (realization F 1) v w)
    (hz : FindReaches (realization F 1) v z) : w = z := by
  rw [findReaches_iff_findTrans] at hw hz
  obtain ⟨b, hb, _, hbterm⟩ := hw
  obtain ⟨c, hc, _, hcterm⟩ := hz
  let P : Option ℝ × Address → Prop := fun s => Present (realizationTree F) s.2
  have hP0 : P (none, v) := hv
  have hpres : ∀ {a b : Option ℝ × Address}, P a → FindTrans (realization F 1) a b → P b := by
    intro a b ha hab
    exact hab.2.1.1.1.2.1
  have hdet : ∀ {a b c : Option ℝ × Address}, P a →
      FindTrans (realization F 1) a b → FindTrans (realization F 1) a c → b = c := by
    intro a b c ha hab hac
    obtain ⟨p, hp⟩ := pointAt_exists_of_present hn F ha
    exact findTrans_deterministic_realization hn F ⟨p, hp⟩ hab hac
  have hbno : ∀ t, ¬ FindTrans (realization F 1) (b, w) t := by
    intro t ht
    exact hbterm t.2 ht.2.1.1
  have hcno : ∀ t, ¬ FindTrans (realization F 1) (c, z) t := by
    intro t ht
    exact hcterm t.2 ht.2.1.1
  have heq := reflTransGen_terminal_unique_on hdet hpres hP0 hb hc hbno hcno
  exact congrArg Prod.snd heq

lemma findStep_eq_of_findReaches_realization {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {v w : Address} (hv : Present (realizationTree F) v)
    (hw : FindReaches (realization F 1) v w) :
    findStep (realization F 1) v = w := by
  have huniq : ∃! z, FindReaches (realization F 1) v z := by
    refine ⟨w, hw, ?_⟩
    intro z hz
    exact (findReaches_unique_realization hn F hv hw hz).symm
  exact findStep_eq huniq hw


lemma exists_neighbor_of_nontrivial {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n) (a : Fin n) :
    ∃ b, (factorizationGraph F).Adj a b := by
  classical
  have htree := factorizationGraph_isTree (by omega) F
  have hcard : 1 < Fintype.card (Fin n) := by
    simp
    omega
  obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card hcard a
  rcases htree.connected a b with ⟨w⟩
  cases w with
  | nil => exact (hba rfl).elim
  | cons h _ => exact ⟨_, h⟩

lemma nextEdgeLabel_zero_isSome {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n) (a : Fin n) :
    ∃ b, nextEdgeLabel F a 0 = some b := by
  classical
  obtain ⟨v, hv⟩ := exists_neighbor_of_nontrivial hn2 F a
  let j := edgeTime F a v
  have hspec := edgeTime_mem (by omega : 1 ≤ n) F hv
  have hmove : transposition F j a ≠ a := by
    rw [hspec.2.2, Equiv.swap_apply_left]
    exact hv.symm.ne
  have hx : ∃ j, 0 < j ∧ j ≤ n - 1 ∧ transposition F j a ≠ a :=
    ⟨j, hspec.1, hspec.2.1, hmove⟩
  refine ⟨Nat.find hx, ?_⟩
  unfold nextEdgeLabel
  simp [hx]

lemma exists_findReaches_of_present_pointAt {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n)
    {u : Address} {a : Fin n} (hu : Present (realizationTree F) u)
    (ha : pointAt F u = some a) :
    ∃ w : Address, FindReaches (realization F 1) u w ∧
      pointAt F w = some (finRotate n a) := by
  classical
  have hn : 1 ≤ n := by omega
  have hstall_exists := greedyState_exists_stall hn F a
  let r := Nat.find hstall_exists
  have hr_spec := Nat.find_spec hstall_exists
  obtain ⟨hr_lt, hstall_r⟩ := hr_spec
  have hno_stall : ∀ k < r,
      nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 ≠ none := by
    intro k hk heq
    exact Nat.find_min hstall_exists hk ⟨lt_trans hk hr_lt, heq⟩
  let bound : ℕ → Option ℝ
    | 0 => none
    | k + 1 => some (((greedyState F a (k + 1)).2 : ℕ) : ℝ)
  have hmain : ∀ k ≤ r, ∃ v : Address, Present (realizationTree F) v ∧
      pointAt F v = some (greedyState F a k).1 ∧
      Relation.ReflTransGen (FindTrans (realization F 1)) (none, u) (bound k, v) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨u, hu, ha, Relation.ReflTransGen.refl⟩
    | succ k ih =>
        intro hk_le
        have hk_lt : k < r := by omega
        obtain ⟨v, hv, hpt, hchain⟩ := ih (by omega)
        cases hnext : nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 with
        | none => exact (hno_stall k hk_lt hnext).elim
        | some b =>
            have hgs_succ : greedyState F a (k + 1) =
                (transposition F b (greedyState F a k).1, b) := by
              rw [greedyState_succ]
              unfold greedyStep
              rw [hnext]
            have hq_eq : (greedyState F a (k + 1)).1 =
                transposition F b (greedyState F a k).1 := by rw [hgs_succ]
            have ht_succ : (greedyState F a (k + 1)).2 = b := by rw [hgs_succ]
            have hspec := nextEdgeLabel_spec F hnext
            have hqp : (greedyState F a (k + 1)).1 ≠ (greedyState F a k).1 := by
              rw [hq_eq]
              exact hspec.2.2.1
            have hτ : transposition F b (greedyState F a k).1 =
                (greedyState F a (k + 1)).1 := hq_eq.symm
            have hadjpq : (factorizationGraph F).Adj (greedyState F a k).1
                (greedyState F a (k + 1)).1 :=
              adj_of_transposition_apply_ne hn F hτ hqp
            obtain ⟨w, ⟨hw_adj, hw_pt⟩, -⟩ :=
              existsUnique_treeAdjacent_pointAt hn F hpt hadjpq
            have hstep : FindTrans (realization F 1) (bound k, v) (some (b : ℝ), w) := by
              by_cases hk0 : k = 0
              · subst hk0
                have hb0 : bound 0 = none := rfl
                rw [hb0]
                have hnext0 : nextEdgeLabel F (greedyState F a 0).1 0 = some b := by
                  simpa using hnext
                exact findTrans_none hn F hpt hw_pt hnext0 hw_adj hτ
              · have hbk : bound k = some (((greedyState F a k).2 : ℕ) : ℝ) := by
                  cases k with
                  | zero => exact (hk0 rfl).elim
                  | succ k => rfl
                rw [hbk]
                exact findTrans_some hn F hpt hw_pt hnext hw_adj hτ
            have hbound_succ : bound (k + 1) = some (b : ℝ) := by
              simp only [bound, ht_succ]
            refine ⟨w, hw_adj.2.1, hw_pt, ?_⟩
            rw [hbound_succ]
            exact hchain.tail hstep
  obtain ⟨v, hv, hpt, hchain⟩ := hmain r le_rfl
  have hr_pos : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    have hstall_r' : nextEdgeLabel F (greedyState F a r).1 (greedyState F a r).2 = none :=
      hstall_r
    have hnone0 : nextEdgeLabel F a 0 = none := by
      rw [hr0] at hstall_r'
      simpa using hstall_r'
    obtain ⟨b, hb⟩ := nextEdgeLabel_zero_isSome hn2 F a
    rw [hb] at hnone0
    cases hnone0
  have hbound_r : bound r = some (((greedyState F a r).2 : ℕ) : ℝ) := by
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    calc bound r = bound (r' + 1) := by rw [hr']
      _ = some (((greedyState F a (r' + 1)).2 : ℕ) : ℝ) := rfl
      _ = some (((greedyState F a r).2 : ℕ) : ℝ) := by rw [hr']
  have hterminal : ∀ z, ¬ FindEligible (realization F 1) (bound r) v z := by
    intro z hz
    rw [hbound_r] at hz
    have hz_lt : (((greedyState F a r).2 : ℕ) : ℝ) <
        edgeLabel (realization F 1) v z := hz.2 _ rfl
    obtain ⟨p, q, hp, hq, hadjpq, hlabel⟩ :=
      pointAt_exists_of_treeAdjacent hn F hz.1
    have hp_eq : p = (greedyState F a r).1 := Option.some.inj (hp.symm.trans hpt)
    have hq_ne : q ≠ p := hadjpq.ne.symm
    have hle : edgeTime F p q ≤ n - 1 := (edgeTime_mem hn F hadjpq).2.1
    have hmove : transposition F (edgeTime F p q) p ≠ p := by
      rw [(edgeTime_mem hn F hadjpq).2.2, Equiv.swap_apply_left]
      exact hq_ne
    have hedge_lt : (greedyState F a r).2 < edgeTime F p q := by
      rw [hlabel] at hz_lt
      exact_mod_cast hz_lt
    have hedge_lt' : (greedyState F a r).2 < edgeTime F (greedyState F a r).1 q := by
      rw [← hp_eq]
      exact hedge_lt
    have hle' : edgeTime F (greedyState F a r).1 q ≤ n - 1 := by
      rw [← hp_eq]
      exact hle
    have hmove' : transposition F (edgeTime F (greedyState F a r).1 q)
        (greedyState F a r).1 ≠ (greedyState F a r).1 := by
      rw [← hp_eq]
      exact hmove
    have hfix := (nextEdgeLabel_none_iff F (greedyState F a r).1
      (greedyState F a r).2).mp hstall_r
    exact hmove' (hfix (edgeTime F (greedyState F a r).1 q) hedge_lt' hle')
  have hFind : FindReaches (realization F 1) u v := by
    rw [findReaches_iff_findTrans]
    exact ⟨bound r, hchain, hv, hterminal⟩
  refine ⟨v, hFind, ?_⟩
  rw [hpt, greedyState_terminal hn F a hstall_r]


lemma findStep_pointAt_eq_finRotate {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n)
    {u : Address} {a : Fin n} (hu : Present (realizationTree F) u)
    (ha : pointAt F u = some a) :
    pointAt F (findStep (realization F 1) u) = some (finRotate n a) := by
  obtain ⟨w, hw, hwpt⟩ := exists_findReaches_of_present_pointAt hn2 F hu ha
  rw [findStep_eq_of_findReaches_realization (by omega) F hu hw]
  exact hwpt

lemma findStep_iterate_pointAt {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n) (i : ℕ) :
    pointAt F ((findStep (realization F 1))^[i] []) =
      some ((finRotate n)^[i] (⟨0, by omega⟩ : Fin n)) := by
  have hn : 1 ≤ n := by omega
  induction i with
  | zero =>
      have h0 : pointAt F [] = some (⟨0, by omega⟩ : Fin n) := by
        unfold pointAt
        rw [vertexAt_nil hn F]
        rfl
      simpa using h0
  | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hpres : Present (realizationTree F) ((findStep (realization F 1))^[i] []) := by
        rw [present_iff_vertexAt_ne_none hn]
        obtain ⟨p, hp⟩ :=
          (pointAt_eq_some_iff F ((findStep (realization F 1))^[i] [])
            ((finRotate n)^[i] (⟨0, by omega⟩ : Fin n))).mp ih
        rw [hp]
        simp
      exact findStep_pointAt_eq_finRotate hn2 F hpres ih

lemma findStep_iterate_present {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n) (i : ℕ) :
    Present (realizationTree F) ((findStep (realization F 1))^[i] []) := by
  have h := findStep_iterate_pointAt hn2 F i
  rw [present_iff_vertexAt_ne_none (by omega)]
  obtain ⟨p, hp⟩ := (pointAt_eq_some_iff F _ _).mp h
  rw [hp]
  simp

lemma pointedEVShape_congr_labels {x : EdgeMarkedTree ℝ} {l1 l2 : Address → VertexLabel}
    (h : ∀ u, Present x.1 u → l1 u = l2 u) :
    pointedEVShape l1 x = pointedEVShape l2 x := by
  apply PointedEVTree.ext
  · exact h [] (present_nil x.1)
  · apply (pointedShape_eq_iff _ _).mpr
    refine ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, fun u hu hne => ?_⟩
    apply Prod.ext
    · rfl
    · simpa [hne] using h u hu


lemma find?_range_eq_some_of_first {p : ℕ → Bool} {n i : ℕ} (hi : i < n)
    (hp : p i = true) (hprev : ∀ j < i, p j = false) :
    (List.range n).find? p = some i := by
  have hlen_i : i < (List.range n).length := by simpa using hi
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨hp, ⟨i, hlen_i, ?_, ?_⟩⟩
  · rw [List.getElem_range hlen_i]
  · intro j hj
    have hlen_j : j < (List.range n).length := by
      have : j < n := by omega
      simpa using this
    rw [List.getElem_range hlen_j]
    simp [hprev j hj]

lemma findLabel_realization {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n)
    {u : Address} {a : Fin n} (hu : Present (realizationTree F) u)
    (ha : pointAt F u = some a) :
    findLabel n (realization F 1) u = some (a.val + 1 : ℤ) := by
  classical
  have hn : 1 ≤ n := by omega
  let x := realization F 1
  have hiter_pt := findStep_iterate_pointAt hn2 F a.val
  have hfin : (finRotate n)^[a.val] (⟨0, by omega⟩ : Fin n) = a :=
    finRotate_iterate_zero hn a.isLt
  rw [hfin] at hiter_pt
  have hiter_pres : Present (realizationTree F) ((findStep x)^[a.val] []) := by
    rw [present_iff_vertexAt_ne_none hn]
    obtain ⟨p, hp⟩ := (pointAt_eq_some_iff F ((findStep x)^[a.val] []) a).mp hiter_pt
    rw [hp]
    simp
  have hu_eq : (findStep x)^[a.val] [] = u :=
    pointAt_injective' hn F hiter_pres hu hiter_pt ha
  have hp_true : decide ((findStep x)^[a.val] [] = u) = true := by
    simp [hu_eq]
  have hprev : ∀ j < a.val, decide ((findStep x)^[j] [] = u) = false := by
    intro j hj
    have hne : (findStep x)^[j] [] ≠ u := by
      intro heq
      have hptj := findStep_iterate_pointAt hn2 F j
      have hjfin : (finRotate n)^[j] (⟨0, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
        finRotate_iterate_zero hn (by omega)
      rw [hjfin] at hptj
      have ha' : pointAt F u = some (⟨j, by omega⟩ : Fin n) := by
        rw [← heq]
        exact hptj
      have hval := congrArg Fin.val (Option.some.inj (ha'.symm.trans ha))
      exact (by omega : j ≠ a.val) hval
    simp [hne]
  have hfind : (List.range n).find? (fun i => decide ((findStep x)^[i] [] = u)) =
      some a.val :=
    find?_range_eq_some_of_first a.isLt hp_true hprev
  unfold findLabel
  change ((List.range n).find? (fun i => decide ((findStep x)^[i] [] = u))).map
    (fun i => (i + 1 : ℤ)) = some (a.val + 1 : ℤ)
  rw [hfind]
  simp


lemma present_eq_nil_of_n1 {F : Factorization 1} {u : Address}
    (hu : Present (realizationTree F) u) : u = [] := by
  classical
  by_contra hne
  cases u with
  | nil => exact hne rfl
  | cons j rest =>
      have hG : factorizationGraph F = ⊥ := by
        ext i k
        simp [factorizationGraph, transpositionGraph, Subsingleton.elim i k]
      have hroot : vertexAt F [] = some ((⟨0, by omega⟩ : Fin 1), (none : Option (Fin 1))) :=
        vertexAt_nil (by omega) F
      have hstep : addressStep F (vertexAt F []) j = none := by
        rw [hroot]
        by_cases hj0 : j = 0
        · rw [addressStep_some_eq_none_iff]
          exact Or.inl hj0
        · rw [addressStep_some_eq_none_iff]
          right
          have hlen : (childList F (⟨0, by omega⟩ : Fin 1) none).length = 0 := by
            simp [childList, hG]
          omega
      rw [present_iff_vertexAt_ne_none (by omega : 1 ≤ 1)] at hu
      apply hu
      unfold vertexAt
      rw [List.foldl_cons]
      change rest.foldl (addressStep F) (addressStep F (vertexAt F []) j) = none
      rw [hstep]
      exact foldl_addressStep_none F rest

lemma lemma_2_6_n1 (F : Factorization 1) :
    pointedEVShape (findLabel 1 (realization F 1)) (realization F 1) = labelledTree F 1 := by
  classical
  apply pointedEVShape_congr_labels
  intro u hu
  have hunil : u = [] := present_eq_nil_of_n1 hu
  subst hunil
  have hfind : findLabel 1 (realization F 1) [] = some (1 : ℤ) := by
    unfold findLabel
    simp
  rw [hfind]
  unfold addressLabel pointAt vertexAt
  have hroot : (if h : 0 < 1 then
      some ((⟨0, h⟩ : Fin 1), (none : Option (Fin 1))) else none) =
      some ((⟨0, by omega⟩ : Fin 1), none) := by simp
  simpa [hroot]


theorem lemma_2_6 (n : ℕ) (hn : 1 ≤ n) (F : Factorization n) :
    pointedEVShape (findLabel n (realization F 1)) (realization F 1) = labelledTree F 1 := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact lemma_2_6_n1 F
  · apply pointedEVShape_congr_labels
    intro u hu
    obtain ⟨a, ha⟩ := pointAt_exists_of_present (by omega : 1 ≤ n) F hu
    rw [findLabel_realization hn2 F hu ha]
    unfold addressLabel
    rw [ha]
    rfl


end

end MinimalFactorizationTrajectories.Proofs.Lemma26
