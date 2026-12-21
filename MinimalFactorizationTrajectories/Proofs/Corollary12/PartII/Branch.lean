/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.Core

/-!
# Finite branch trees and greedy exploration

Helper lemmas for Corollary 1.2 (ii): the finite tree obtained by attaching a new root above
a subtree, comparisons of greedy `Find` transitions in the attached tree and in the ambient
tree, and the resulting stay/exit properties of greedy walks.
-/

@[expose] public section


open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories.Proofs.Lemma26

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

noncomputable section

lemma subtree_cons (T : Tree) (j : ℕ) (u : Address) :
    subtree (child T j) u = subtree T (j :: u) := by
  apply Subtype.ext
  funext v
  rfl

lemma present_append_iff (T : Tree) (u v : Address) :
    Present T (u ++ v) ↔ Present T u ∧ Present (subtree T u) v := by
  induction u generalizing T with
  | nil => simp
  | cons j u ih =>
    simp only [List.cons_append, present_cons]
    rw [ih, subtree_cons]
    simp only [and_assoc]

lemma present_dropLast {T : Tree} {u : Address} (hu : Present T u) : Present T u.dropLast := by
  induction u using List.reverseRecOn with
  | nil => trivial
  | append_singleton v i ih =>
    rw [List.dropLast_concat]
    exact ((present_append_iff T v [i]).mp (by simpa using hu)).1

lemma treeAdjacent_comm {T : Tree} {u v : Address} (h : TreeAdjacent T u v) :
    TreeAdjacent T v u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma treeAdjacent_iff_comm (T : Tree) (u v : Address) :
    TreeAdjacent T u v ↔ TreeAdjacent T v u :=
  ⟨treeAdjacent_comm, treeAdjacent_comm⟩

lemma treeAdjacent_self_false (T : Tree) (u : Address) : ¬ TreeAdjacent T u u := by
  rintro ⟨_, _, h | h⟩ <;>
  · have hl := congrArg List.length h.2
    simp only [List.length_dropLast] at hl
    have hpos : 0 < u.length := List.length_pos_iff.mpr h.1
    omega

/-- Attach a new root above a tree `S`, with a single child at index 1. -/
def attachTree (S : Tree) : Tree :=
  ⟨fun u => match u with
    | [] => 1
    | 1 :: v => S.val v
    | _ => 0, by
      intro u j hj
      cases u with
      | nil =>
        simp only [List.nil_append] at hj ⊢
        by_cases h1 : j = 1
        · subst j; simp at hj
        · simp [h1]
      | cons a v =>
        cases a with
        | zero => simp
        | succ a =>
          cases a with
          | zero =>
            simp only [List.cons_append] at hj ⊢
            exact S.property v j hj
          | succ a => simp⟩

@[simp] lemma degree_attachTree (S : Tree) : degree (attachTree S) = 1 := rfl

@[simp] lemma attachTree_cons_one (S : Tree) (v : Address) :
    (attachTree S).val (1 :: v) = S.val v := rfl

@[simp] lemma child_attachTree_one (S : Tree) : child (attachTree S) 1 = S := by
  apply Subtype.ext
  funext v
  rfl

lemma present_attachTree_one (S : Tree) (v : Address) :
    Present (attachTree S) (1 :: v) ↔ Present S v := by
  simp [present_cons]

lemma present_attachTree_iff (S : Tree) (u : Address) :
    Present (attachTree S) u ↔ u = [] ∨ ∃ v, u = 1 :: v ∧ Present S v := by
  cases u with
  | nil => simp
  | cons j v =>
    constructor
    · intro h
      simp only [present_cons, degree_attachTree] at h
      have hj : j = 1 := by omega
      subst hj
      rw [child_attachTree_one] at h
      exact Or.inr ⟨v, rfl, h.2.2⟩
    · rintro (h | ⟨w', hw', hp⟩)
      · cases h
      · cases hw'
        exact (present_attachTree_one S v).mpr hp

/-- The marks on the tree attached at a child `c` of `u = c.dropLast`. -/
def attachMarks (x : EdgeMarkedTree ℝ) (c : Address) : EdgeMarks ℝ :=
  fun u => match u with
    | [] => 0
    | 1 :: v => x.2 (c ++ v)
    | _ => 0

/-- Embedding of the attached tree at `c` into the original tree. -/
def attachEmb (u c : Address) : Address → Address
  | [] => u
  | 1 :: v => c ++ v
  | _ => u

/-- The branch tree attached at `c` with parent `c.dropLast`. -/
def branchTree (x : EdgeMarkedTree ℝ) (c : Address) : EdgeMarkedTree ℝ :=
  (attachTree (subtree x.1 c), attachMarks x c)

def branchEmb (c : Address) : Address → Address := attachEmb c.dropLast c

@[simp] lemma branchEmb_nil (c : Address) : branchEmb c [] = c.dropLast := rfl
@[simp] lemma branchEmb_one (c : Address) (v : Address) :
    branchEmb c (1 :: v) = c ++ v := rfl

lemma present_branchTree_iff (x : EdgeMarkedTree ℝ) {c : Address} (hc : Present x.1 c)
    (w : Address) :
    Present (branchTree x c).1 w ↔ w = [] ∨ ∃ v, w = 1 :: v ∧ Present x.1 (c ++ v) := by
  unfold branchTree
  rw [present_attachTree_iff]
  constructor
  · rintro (h | ⟨v, hv, hp⟩)
    · exact Or.inl h
    · refine Or.inr ⟨v, hv, ?_⟩
      exact (present_append_iff x.1 c v).mpr ⟨hc, hp⟩
  · rintro (h | ⟨v, hv, hp⟩)
    · exact Or.inl h
    · refine Or.inr ⟨v, hv, ?_⟩
      exact ((present_append_iff x.1 c v).mp hp).2

lemma treeAdjacent_attachTree_root_child (S : Tree) (v : Address) :
    TreeAdjacent (attachTree S) [] (1 :: v) ↔ v = [] := by
  constructor
  · intro h
    rcases h.2.2 with h | h
    · exact (by simp at h)
    · cases v with
      | nil => rfl
      | cons a u => simp at h
  · intro hv
    subst hv
    refine ⟨trivial, ?_, Or.inr ⟨by simp, by simp⟩⟩
    simp [present_cons]

lemma treeAdjacent_attachTree_child_root (S : Tree) (v : Address) :
    TreeAdjacent (attachTree S) (1 :: v) [] ↔ v = [] := by
  rw [treeAdjacent_iff_comm]
  exact treeAdjacent_attachTree_root_child S v

lemma treeAdjacent_attachTree_child_child (S : Tree) (v1 v2 : Address) :
    TreeAdjacent (attachTree S) (1 :: v1) (1 :: v2) ↔ TreeAdjacent S v1 v2 := by
  unfold TreeAdjacent
  constructor
  · rintro ⟨hp1, hp2, h | h⟩
    · have hp1' := (present_attachTree_one S v1).mp hp1
      have hp2' := (present_attachTree_one S v2).mp hp2
      cases v1 with
      | nil => simp at h
      | cons a w =>
        have h2 := h.2
        simp only [List.dropLast_cons_cons] at h2
        have hdrop : (a :: w).dropLast = v2 := (List.cons.inj h2).2
        exact ⟨hp1', hp2', Or.inl ⟨by simp, hdrop⟩⟩
    · have hp1' := (present_attachTree_one S v1).mp hp1
      have hp2' := (present_attachTree_one S v2).mp hp2
      cases v2 with
      | nil => simp at h
      | cons a w =>
        have h2 := h.2
        simp only [List.dropLast_cons_cons] at h2
        have hdrop : (a :: w).dropLast = v1 := (List.cons.inj h2).2
        exact ⟨hp1', hp2', Or.inr ⟨by simp, hdrop⟩⟩
  · rintro ⟨hp1, hp2, h | h⟩
    · refine ⟨(present_attachTree_one S v1).mpr hp1, (present_attachTree_one S v2).mpr hp2,
        Or.inl ⟨by simp, ?_⟩⟩
      cases v1 with
      | nil => exact (h.1 rfl).elim
      | cons a w =>
        simp only [List.dropLast_cons_cons]
        rw [h.2]
    · refine ⟨(present_attachTree_one S v1).mpr hp1, (present_attachTree_one S v2).mpr hp2,
        Or.inr ⟨by simp, ?_⟩⟩
      cases v2 with
      | nil => exact (h.1 rfl).elim
      | cons a w =>
        simp only [List.dropLast_cons_cons]
        rw [h.2]

lemma treeAdjacent_root_child_of_present (x : EdgeMarkedTree ℝ) {c v : Address}
    (hc : Present x.1 c) (hne : c ≠ []) :
    TreeAdjacent x.1 c.dropLast (c ++ v) ↔ v = [] := by
  have hpd : Present x.1 c.dropLast := present_dropLast hc
  have hcpos : 0 < c.length := List.length_pos_iff.mpr hne
  unfold TreeAdjacent
  constructor
  · rintro ⟨_, hp, h | h⟩
    · exfalso
      have hl := congrArg List.length h.2
      simp only [List.length_append, List.length_dropLast] at hl
      omega
    · cases v with
      | nil => rfl
      | cons a u =>
        exfalso
        have hl := congrArg List.length h.2
        rw [List.dropLast_append_of_ne_nil (by simp : (a :: u : Address) ≠ [])] at hl
        simp only [List.length_append, List.length_dropLast] at hl
        omega
  · rintro rfl
    refine ⟨hpd, by simp [hc], Or.inr ⟨by simp [hne], ?_⟩⟩
    simp

lemma dropLast_ne_append_self {c v : Address} (hc : c ≠ []) : c.dropLast ≠ c ++ v := by
  intro h
  have hcpos : 0 < c.length := List.length_pos_iff.mpr hc
  have hl := congrArg List.length h
  rw [List.length_dropLast, List.length_append] at hl
  omega

lemma treeAdjacent_append_iff (x : EdgeMarkedTree ℝ) {c v1 v2 : Address}
    (hc : Present x.1 c) :
    TreeAdjacent x.1 (c ++ v1) (c ++ v2) ↔
      TreeAdjacent (subtree x.1 c) v1 v2 := by
  unfold TreeAdjacent
  rw [present_append_iff x.1 c v1, present_append_iff x.1 c v2]
  constructor
  · rintro ⟨⟨_, hp1⟩, ⟨_, hp2⟩, h | h⟩
    · refine ⟨hp1, hp2, Or.inl ⟨?_, ?_⟩⟩
      · intro hv
        subst hv
        simp only [List.append_nil] at h
        exact dropLast_ne_append_self h.1 h.2
      · have hv1 : v1 ≠ [] := by
          intro hv; subst hv
          exact dropLast_ne_append_self h.1 (by simpa using h.2)
        rw [List.dropLast_append_of_ne_nil hv1] at h
        exact List.append_cancel_left h.2
    · refine ⟨hp1, hp2, Or.inr ⟨?_, ?_⟩⟩
      · intro hv
        subst hv
        simp only [List.append_nil] at h
        exact dropLast_ne_append_self h.1 h.2
      · have hv2 : v2 ≠ [] := by
          intro hv; subst hv
          exact dropLast_ne_append_self h.1 (by simpa using h.2)
        rw [List.dropLast_append_of_ne_nil hv2] at h
        exact List.append_cancel_left h.2
  · rintro ⟨hp1, hp2, h | h⟩
    · refine ⟨⟨hc, hp1⟩, ⟨hc, hp2⟩, Or.inl ⟨?_, ?_⟩⟩
      · simp [h.1]
      · rw [List.dropLast_append_of_ne_nil (by simpa using h.1)]
        rw [h.2]
    · refine ⟨⟨hc, hp1⟩, ⟨hc, hp2⟩, Or.inr ⟨?_, ?_⟩⟩
      · simp [h.1]
      · rw [List.dropLast_append_of_ne_nil (by simpa using h.1)]
        rw [h.2]

lemma branchTree_adj (x : EdgeMarkedTree ℝ) {c : Address} (hc : Present x.1 c)
    (hne : c ≠ []) {w1 w2 : Address} (h1 : Present (branchTree x c).1 w1)
    (h2 : Present (branchTree x c).1 w2) :
    TreeAdjacent (branchTree x c).1 w1 w2 ↔
      TreeAdjacent x.1 (branchEmb c w1) (branchEmb c w2) := by
  rw [present_branchTree_iff x hc] at h1 h2
  unfold branchTree
  dsimp only
  rcases h1 with rfl | ⟨v1, rfl, hv1⟩
  · rcases h2 with rfl | ⟨v2, rfl, hv2⟩
    · exact iff_of_false (by simp [TreeAdjacent]) (treeAdjacent_self_false x.1 _)
    · rw [branchEmb_nil, branchEmb_one, treeAdjacent_attachTree_root_child,
        treeAdjacent_root_child_of_present x hc hne]
  · rcases h2 with rfl | ⟨v2, rfl, hv2⟩
    · rw [branchEmb_nil, branchEmb_one, treeAdjacent_attachTree_child_root,
        treeAdjacent_iff_comm, treeAdjacent_root_child_of_present x hc hne]
    · rw [branchEmb_one, branchEmb_one, treeAdjacent_attachTree_child_child,
        treeAdjacent_append_iff x hc]

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {x : EdgeMarkedTree ℝ} {c : Address}

lemma edgeLabel_eq_of_parent {x : EdgeMarkedTree ℝ} {u v : Address}
    (hadj : TreeAdjacent x.1 u v) (h : u = v.dropLast) (hv : v ≠ []) :
    edgeLabel x u v = x.2 v := by
  unfold edgeLabel
  rw [ite_eq_left hadj]
  have hnot : ¬ (u ≠ [] ∧ v = u.dropLast) := by
    rintro ⟨-, hvu⟩
    rw [h] at hvu
    have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
    have hl := congrArg List.length hvu
    simp only [List.length_dropLast] at hl
    omega
  rw [ite_eq_right hnot]

lemma edgeLabel_eq_of_child {x : EdgeMarkedTree ℝ} {u v : Address}
    (hadj : TreeAdjacent x.1 u v) (h : v = u.dropLast) (hu : u ≠ []) :
    edgeLabel x u v = x.2 u := by
  unfold edgeLabel
  rw [ite_eq_left hadj, ite_eq_left ⟨hu, h⟩]

lemma edgeLabel_branchTree (x : EdgeMarkedTree ℝ) {c : Address} (hc : Present x.1 c)
    (hne : c ≠ [])
    {w1 w2 : Address} (h1 : Present (branchTree x c).1 w1)
    (h2 : Present (branchTree x c).1 w2)
    (hadj : TreeAdjacent (branchTree x c).1 w1 w2) :
    edgeLabel (branchTree x c) w1 w2 =
      edgeLabel x (branchEmb c w1) (branchEmb c w2) := by
  have hxadj := (branchTree_adj x hc hne h1 h2).mp hadj
  unfold branchTree at hadj
  dsimp only at hadj
  rw [present_branchTree_iff x hc] at h1 h2
  rcases h1 with rfl | ⟨v1, rfl, hv1⟩
  · rcases h2 with rfl | ⟨v2, rfl, hv2⟩
    · exact (treeAdjacent_self_false _ _ hadj).elim
    · have hv2' : v2 = [] := (treeAdjacent_attachTree_root_child _ _).mp hadj
      subst hv2'
      have hxadj0 : TreeAdjacent x.1 c.dropLast c := by
        simpa [branchEmb, attachEmb] using hxadj
      have hx : edgeLabel x c.dropLast c = x.2 c :=
        edgeLabel_eq_of_parent hxadj0 (by simp) hne
      rw [branchEmb_nil, branchEmb_one, List.append_nil, hx]
      unfold branchTree
      unfold edgeLabel
      dsimp only
      rw [ite_eq_left hadj]
      have hnot : ¬ (([] : Address) ≠ [] ∧ (1 :: ([] : Address)) = ([] : Address).dropLast) := by
        simp
      rw [ite_eq_right hnot]
      simp [attachMarks]
  · rcases h2 with rfl | ⟨v2, rfl, hv2⟩
    · have hv1' : v1 = [] := (treeAdjacent_attachTree_child_root _ _).mp hadj
      subst hv1'
      have hxadj0 : TreeAdjacent x.1 c c.dropLast := by
        simpa [branchEmb, attachEmb] using hxadj
      have hx : edgeLabel x c c.dropLast = x.2 c :=
        edgeLabel_eq_of_child hxadj0 (by simp) hne
      rw [branchEmb_nil, branchEmb_one, List.append_nil, hx]
      unfold branchTree
      unfold edgeLabel
      dsimp only
      rw [ite_eq_left hadj]
      have hcond : (1 :: ([] : Address)) ≠ [] ∧ ([] : Address) = (1 :: ([] : Address)).dropLast := by
        simp
      rw [ite_eq_left hcond]
      simp [attachMarks]
    · have hsubadj : TreeAdjacent (subtree x.1 c) v1 v2 :=
        (treeAdjacent_attachTree_child_child _ _ _).mp hadj
      have hxadj' : TreeAdjacent x.1 (c ++ v1) (c ++ v2) :=
        (treeAdjacent_append_iff x hc).mpr hsubadj
      rcases hsubadj.2.2 with ⟨h1ne, h1d⟩ | ⟨h2ne, h2d⟩
      · have hcd : c ++ v2 = (c ++ v1).dropLast := by
          rw [List.dropLast_append_of_ne_nil h1ne, h1d]
        have hx : edgeLabel x (c ++ v1) (c ++ v2) = x.2 (c ++ v1) :=
          edgeLabel_eq_of_child hxadj' hcd (by
            intro h
            exact h1ne (List.append_eq_nil_iff.mp h).2)
        have hcond : (1 :: v1) ≠ [] ∧ (1 :: v2) = (1 :: v1).dropLast := by
          refine ⟨by simp, ?_⟩
          cases v1 with
          | nil => exact (h1ne rfl).elim
          | cons a w => simp only [List.dropLast_cons_cons, h1d]
        rw [branchEmb_one, branchEmb_one, hx]
        unfold branchTree
        unfold edgeLabel
        dsimp only
        rw [ite_eq_left hadj, ite_eq_left hcond]
        simp [attachMarks]
      · have hcd : c ++ v1 = (c ++ v2).dropLast := by
          rw [List.dropLast_append_of_ne_nil h2ne, h2d]
        have hx : edgeLabel x (c ++ v1) (c ++ v2) = x.2 (c ++ v2) :=
          edgeLabel_eq_of_parent hxadj' hcd (by
            intro h
            exact h2ne (List.append_eq_nil_iff.mp h).2)
        have hcond : ¬ ((1 :: v1) ≠ [] ∧ (1 :: v2) = (1 :: v1).dropLast) := by
          rintro ⟨-, heq⟩
          cases v1 with
          | nil => simp at heq
          | cons a w =>
            simp only [List.dropLast_cons_cons] at heq
            have hv2eq : v2 = (a :: w).dropLast := (List.cons.inj heq).2
            have hl := congrArg List.length h2d
            rw [hv2eq, List.length_dropLast, List.length_dropLast] at hl
            have hwpos : 0 < (a :: w).length := by simp
            omega
        rw [branchEmb_one, branchEmb_one, hx]
        unfold branchTree
        unfold edgeLabel
        dsimp only
        rw [ite_eq_left hadj, ite_eq_right hcond]
        simp [attachMarks]

lemma branchEmb_present (hc : Present x.1 c) {w : Address}
    (hw : Present (branchTree x c).1 w) : Present x.1 (branchEmb c w) := by
  rw [present_branchTree_iff x hc] at hw
  rcases hw with rfl | ⟨v, rfl, hv⟩
  · exact present_dropLast hc
  · exact (present_append_iff x.1 c v).mpr ⟨hc, ((present_append_iff x.1 c v).mp hv).2⟩

lemma branchEmb_inj (hc : Present x.1 c) (hne : c ≠ [])
    {w1 w2 : Address} (h1 : Present (branchTree x c).1 w1)
    (h2 : Present (branchTree x c).1 w2)
    (heq : branchEmb c w1 = branchEmb c w2) : w1 = w2 := by
  rw [present_branchTree_iff x hc] at h1 h2
  rcases h1 with rfl | ⟨v1, rfl, hv1⟩
  · rcases h2 with rfl | ⟨v2, rfl, hv2⟩
    · rfl
    · exfalso
      have hv2' : c ++ v2 = c.dropLast := heq.symm
      have hcpos : 0 < c.length := List.length_pos_iff.mpr hne
      have hl := congrArg List.length hv2'
      rw [List.length_append, List.length_dropLast] at hl
      omega
  · rcases h2 with rfl | ⟨v2, rfl, hv2⟩
    · exfalso
      have hv1' : c ++ v1 = c.dropLast := heq
      have hcpos : 0 < c.length := List.length_pos_iff.mpr hne
      have hl := congrArg List.length hv1'
      rw [List.length_append, List.length_dropLast] at hl
      omega
    · simp only [branchEmb_one] at heq
      exact congrArg (fun v => (1 :: v : Address)) (List.append_cancel_left heq)

lemma branchEmb_ne_dropLast (hc : Present x.1 c) (hne : c ≠ [])
    {w : Address} (hw : Present (branchTree x c).1 w) (hwn : w ≠ []) :
    branchEmb c w ≠ c.dropLast := by
  rw [present_branchTree_iff x hc] at hw
  rcases hw with rfl | ⟨v, rfl, hv⟩
  · exact (hwn rfl).elim
  · simp only [branchEmb_one]
    intro h
    have hcpos : 0 < c.length := List.length_pos_iff.mpr hne
    have hl := congrArg List.length h
    rw [List.length_append, List.length_dropLast] at hl
    omega

lemma branchTree_neighbor_preimage (hc : Present x.1 c) (hne : c ≠ [])
    {w1 : Address} (h1 : Present (branchTree x c).1 w1) (h1n : w1 ≠ [])
    {z : Address} (hz : Present x.1 z) (hadj : TreeAdjacent x.1 (branchEmb c w1) z) :
    ∃ w2, Present (branchTree x c).1 w2 ∧ branchEmb c w2 = z := by
  rw [present_branchTree_iff x hc] at h1
  rcases h1 with rfl | ⟨v1, rfl, hv1⟩
  · exact (h1n rfl).elim
  · simp only [branchEmb_one] at hadj
    have hcne : c ++ v1 ≠ [] := by
      intro h
      have := (List.append_eq_nil_iff.mp h).1
      exact hne this
    rcases hadj.2.2 with ⟨_, hzd⟩ | ⟨hzne, hzd⟩
    · have hz' : z = (c ++ v1).dropLast := hzd.symm
      cases v1 with
      | nil =>
        refine ⟨[], ?_, ?_⟩
        · exact (present_branchTree_iff x hc _).mpr (Or.inl rfl)
        · simp [branchEmb, attachEmb, hz']
      | cons a w =>
        rw [List.dropLast_append_of_ne_nil (by simp : (a :: w : Address) ≠ [])] at hz'
        have hpd : Present (subtree x.1 c) (a :: w).dropLast :=
          present_dropLast ((present_append_iff x.1 c (a :: w)).mp hv1).2
        refine ⟨1 :: (a :: w).dropLast, ?_, ?_⟩
        · exact (present_branchTree_iff x hc _).mpr
            (Or.inr ⟨(a :: w).dropLast, rfl,
              (present_append_iff x.1 c (a :: w).dropLast).mpr ⟨hc, hpd⟩⟩)
        · simp [branchEmb, attachEmb, hz']
    · have hzne'' : z ≠ [] := hzne
      have hz' : z = (c ++ v1) ++ [z.getLast hzne''] := by
        rw [← hzd]
        exact (List.dropLast_append_getLast hzne'').symm
      have hcz : c ++ (v1 ++ [z.getLast hzne'']) = z := by
        rw [← List.append_assoc]
        exact hz'.symm
      have hpres : Present x.1 (c ++ (v1 ++ [z.getLast hzne''])) := by
        rw [hcz]
        exact hz
      have hsub : Present (subtree x.1 c) (v1 ++ [z.getLast hzne'']) :=
        ((present_append_iff x.1 c (v1 ++ [z.getLast hzne''])).mp hpres).2
      refine ⟨1 :: (v1 ++ [z.getLast hzne'']), ?_, ?_⟩
      · exact (present_branchTree_iff x hc _).mpr
          (Or.inr ⟨v1 ++ [z.getLast hzne''],
            rfl, (present_append_iff x.1 c (v1 ++ [z.getLast hzne''])).mpr ⟨hc, hsub⟩⟩)
      · simp only [branchEmb_one]
        exact hcz

lemma findEligible_branchTree_iff (hc : Present x.1 c) (hne : c ≠ [])
    {w1 w2 : Address} (h1 : Present (branchTree x c).1 w1) (_h1n : w1 ≠ [])
    (h2 : Present (branchTree x c).1 w2) (b : Option ℝ) :
    FindEligible (branchTree x c) b w1 w2 ↔
      FindEligible x b (branchEmb c w1) (branchEmb c w2) := by
  constructor
  · intro helig
    have hadj := (branchTree_adj x hc hne h1 h2).mp helig.1
    refine ⟨hadj, ?_⟩
    intro r hr
    rw [← edgeLabel_branchTree x hc hne h1 h2 helig.1]
    exact helig.2 r hr
  · intro helig
    refine ⟨(branchTree_adj x hc hne h1 h2).mpr helig.1, ?_⟩
    intro r hr
    rw [edgeLabel_branchTree x hc hne h1 h2 ((branchTree_adj x hc hne h1 h2).mpr helig.1)]
    exact helig.2 r hr

lemma findEligible_branchTree_preimage (hc : Present x.1 c) (hne : c ≠ [])
    {w1 : Address} (h1 : Present (branchTree x c).1 w1) (h1n : w1 ≠ [])
    (b : Option ℝ) {z : Address} (hz : FindEligible x b (branchEmb c w1) z) :
    ∃ w2, Present (branchTree x c).1 w2 ∧ branchEmb c w2 = z ∧
      FindEligible (branchTree x c) b w1 w2 := by
  obtain ⟨w2, h2, h2eq⟩ :=
    branchTree_neighbor_preimage hc hne h1 h1n hz.1.2.1 hz.1
  refine ⟨w2, h2, h2eq, ?_⟩
  exact (findEligible_branchTree_iff hc hne h1 h1n h2 b).mpr (h2eq ▸ hz)

lemma findCandidate_branchTree_iff (hc : Present x.1 c) (hne : c ≠ [])
    {w1 w2 : Address} (h1 : Present (branchTree x c).1 w1) (h1n : w1 ≠ [])
    (h2 : Present (branchTree x c).1 w2) (b : Option ℝ) :
    FindCandidate (branchTree x c) b w1 w2 ↔
      FindCandidate x b (branchEmb c w1) (branchEmb c w2) := by
  constructor
  · intro hcand
    refine ⟨(findEligible_branchTree_iff hc hne h1 h1n h2 b).mp hcand.1, ?_⟩
    intro z hz
    obtain ⟨w3, h3, h3eq, helig3⟩ := findEligible_branchTree_preimage hc hne h1 h1n b hz
    have hle := hcand.2 w3 helig3
    rw [edgeLabel_branchTree x hc hne h1 h2 hcand.1.1,
      edgeLabel_branchTree x hc hne h1 h3 helig3.1] at hle
    rwa [← h3eq]
  · intro hx
    refine ⟨(findEligible_branchTree_iff hc hne h1 h1n h2 b).mpr hx.1, ?_⟩
    intro z hz
    have hzpres : Present (branchTree x c).1 z := hz.1.2.1
    have helig : FindEligible x b (branchEmb c w1) (branchEmb c z) :=
      (findEligible_branchTree_iff hc hne h1 h1n hzpres b).mp hz
    have hle := hx.2 (branchEmb c z) helig
    have hadj2 : TreeAdjacent (branchTree x c).1 w1 w2 :=
      (branchTree_adj x hc hne h1 h2).mpr hx.1.1
    simpa only [edgeLabel_branchTree x hc hne h1 h2 hadj2,
      edgeLabel_branchTree x hc hne h1 hzpres hz.1] using hle

lemma findCandidate_branchTree_preimage (hc : Present x.1 c) (hne : c ≠ [])
    {w1 : Address} (h1 : Present (branchTree x c).1 w1) (h1n : w1 ≠ [])
    (b : Option ℝ) {z : Address} (hz : FindCandidate x b (branchEmb c w1) z) :
    ∃ w2, Present (branchTree x c).1 w2 ∧ branchEmb c w2 = z ∧
      FindCandidate (branchTree x c) b w1 w2 := by
  obtain ⟨w2, h2, h2eq, helig2⟩ :=
    findEligible_branchTree_preimage hc hne h1 h1n b hz.1
  refine ⟨w2, h2, h2eq, ?_⟩
  exact (findCandidate_branchTree_iff hc hne h1 h1n h2 b).mpr (h2eq ▸ hz)

lemma findTrans_branchTree_iff (hc : Present x.1 c) (hne : c ≠ [])
    {s t : Option ℝ × Address} (hs : Present (branchTree x c).1 s.2) (hsn : s.2 ≠ [])
    (ht : Present (branchTree x c).1 t.2) :
    FindTrans (branchTree x c) s t ↔
      FindTrans x (s.1, branchEmb c s.2) (t.1, branchEmb c t.2) := by
  constructor
  · rintro ⟨huniq, hcand, hbound⟩
    let w := huniq.choose
    have hcw : FindCandidate (branchTree x c) s.1 s.2 w := huniq.choose_spec.1
    have hw : Present (branchTree x c).1 w := hcw.1.1.2.1
    have hxw : FindCandidate x s.1 (branchEmb c s.2) (branchEmb c w) :=
      (findCandidate_branchTree_iff hc hne hs hsn hw s.1).mp hcw
    have hxt : FindCandidate x s.1 (branchEmb c s.2) (branchEmb c t.2) :=
      (findCandidate_branchTree_iff hc hne hs hsn ht s.1).mp hcand
    have huniqx : ∃! z, FindCandidate x s.1 (branchEmb c s.2) z := by
      refine ⟨branchEmb c w, hxw, fun z hz => ?_⟩
      obtain ⟨w', hw', hw'eq, hcw'⟩ := findCandidate_branchTree_preimage hc hne hs hsn s.1 hz
      have heq : w' = w := huniq.unique hcw' hcw
      rw [← hw'eq, heq]
    have ht_eq : t.2 = w := branchEmb_inj hc hne ht hw (huniqx.unique hxt hxw)
    refine ⟨huniqx, by rw [ht_eq]; exact hxw, ?_⟩
    rw [hbound, ht_eq]
    exact congrArg some (edgeLabel_branchTree x hc hne hs hw hcw.1.1)
  · rintro ⟨huniqx, hcandx, hboundx⟩
    obtain ⟨wt, hwt, hwteq, hcwt⟩ :=
      findCandidate_branchTree_preimage hc hne hs hsn s.1 hcandx
    have hwt_eq : wt = t.2 := branchEmb_inj hc hne hwt ht hwteq
    have hcwt' : FindCandidate (branchTree x c) s.1 s.2 t.2 := by
      rwa [hwt_eq] at hcwt
    have huniq : ∃! z, FindCandidate (branchTree x c) s.1 s.2 z := by
      refine ⟨t.2, hcwt', fun z hz => ?_⟩
      have hzpres : Present (branchTree x c).1 z := hz.1.1.2.1
      have hxz : FindCandidate x s.1 (branchEmb c s.2) (branchEmb c z) :=
        (findCandidate_branchTree_iff hc hne hs hsn hzpres s.1).mp hz
      have heq : branchEmb c z = branchEmb c t.2 := huniqx.unique hxz hcandx
      exact branchEmb_inj hc hne hzpres ht heq
    refine ⟨huniq, hcwt', ?_⟩
    rw [hboundx]
    exact congrArg some (edgeLabel_branchTree x hc hne hs ht hcwt'.1.1).symm

lemma edgeLabel_comm_adj {u v : Address} (h : TreeAdjacent x.1 u v) :
    edgeLabel x u v = edgeLabel x v u := by
  rcases h.2.2 with ⟨hu, hd⟩ | ⟨hv, hd⟩
  · rw [edgeLabel_eq_of_child h hd.symm hu,
      edgeLabel_eq_of_parent (treeAdjacent_comm h) hd.symm hu]
  · rw [edgeLabel_eq_of_parent h hd.symm hv,
      edgeLabel_eq_of_child (treeAdjacent_comm h) hd.symm hv]

lemma findTrans_bound_step {s t : Option ℝ × Address} (h : FindTrans x s t) :
    (s.1 = none ∨ ∃ r, s.1 = some r ∧ r < edgeLabel x s.2 t.2) ∧
      t.1 = some (edgeLabel x s.2 t.2) := by
  refine ⟨?_, h.2.2⟩
  cases hs : s.1 with
  | none => exact Or.inl rfl
  | some r => exact Or.inr ⟨r, rfl, h.2.1.1.2 r hs⟩

lemma findTrans_bound_le {s t : Option ℝ × Address} (h : FindTrans x s t)
    {r : ℝ} (hr : s.1 = some r) : r < edgeLabel x s.2 t.2 :=
  h.2.1.1.2 r hr

lemma chain_bound_some_lt {s t : Option ℝ × Address}
    (h : Relation.ReflTransGen (FindTrans x) s t) :
    ∀ {r : ℝ}, s.1 = some r → s ≠ t → ∃ R, t.1 = some R ∧ r < R := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro r hs hne; exact (hne rfl).elim
  | @head a b hab hbc ih =>
    intro r hs hne
    have hL : b.1 = some (edgeLabel x a.2 b.2) := (findTrans_bound_step hab).2
    have hlt : r < edgeLabel x a.2 b.2 := findTrans_bound_le hab hs
    by_cases hbt : b = t
    · subst hbt
      exact ⟨_, hL, hlt⟩
    · obtain ⟨R, hR, hLR⟩ := ih hL hbt
      exact ⟨R, hR, lt_trans hlt hLR⟩

lemma chain_edgeLabel_lt {s t u v : Option ℝ × Address}
    (hst : FindTrans x s t) (htu : Relation.ReflTransGen (FindTrans x) t u)
    (huv : FindTrans x u v) :
    edgeLabel x s.2 t.2 < edgeLabel x u.2 v.2 := by
  have hL : t.1 = some (edgeLabel x s.2 t.2) := (findTrans_bound_step hst).2
  by_cases htu_eq : t = u
  · subst htu_eq
    exact findTrans_bound_le huv hL
  · obtain ⟨R, hR, hlt⟩ := chain_bound_some_lt htu hL htu_eq
    exact lt_trans hlt (findTrans_bound_le huv hR)

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {x : EdgeMarkedTree ℝ} {c : Address}

lemma branchTree_present_one (hc : Present x.1 c) :
    Present (branchTree x c).1 [1] := by
  rw [present_branchTree_iff x hc]
  refine Or.inr ⟨[], rfl, ?_⟩
  simpa using hc

lemma branchTree_adj_root_one (_hc : Present x.1 c) :
    TreeAdjacent (branchTree x c).1 [] [1] := by
  unfold branchTree
  dsimp only
  exact (treeAdjacent_attachTree_root_child (subtree x.1 c) []).mpr rfl

lemma branchTree_adj_root_iff (S : Tree) {z : Address}
    (hz : Present (attachTree S) z) :
    TreeAdjacent (attachTree S) [] z ↔ z = 1 :: ([] : Address) := by
  rw [present_attachTree_iff] at hz
  rcases hz with rfl | ⟨v, rfl, hv⟩
  · exact iff_of_false (treeAdjacent_self_false _ _) (by simp)
  · rw [treeAdjacent_attachTree_root_child]
    constructor
    · intro hv'; rw [hv']
    · intro h; exact List.cons.inj h |>.2

lemma branchTree_findTrans_to_root (hc : Present x.1 c) (_hne : c ≠ [])
    {s t : Option ℝ × Address} (h : FindTrans (branchTree x c) s t) (ht : t.2 = []) :
    s.2 = [1] ∧ t.1 = some (edgeLabel (branchTree x c) [] [1]) := by
  have hcand : FindCandidate (branchTree x c) s.1 s.2 t.2 := h.2.1
  have hadj : TreeAdjacent (branchTree x c).1 s.2 t.2 := hcand.1.1
  have hs_pres : Present (branchTree x c).1 s.2 := hadj.1
  rw [ht] at hadj
  have hneighbor : TreeAdjacent (branchTree x c).1 [] s.2 := treeAdjacent_comm hadj
  unfold branchTree at hneighbor hs_pres
  dsimp only at hneighbor hs_pres
  have hs1 := (branchTree_adj_root_iff (subtree x.1 c) hs_pres).mp hneighbor
  refine ⟨hs1, ?_⟩
  have hcomm : edgeLabel (branchTree x c) [1] [] =
      edgeLabel (branchTree x c) [] [1] :=
    edgeLabel_comm_adj (treeAdjacent_comm (branchTree_adj_root_one hc))
  rw [h.2.2, ht, hs1, hcomm]

lemma branchTree_not_findTrans_root_bound (_hc : Present x.1 c) (_hne : c ≠ [])
    (t : Option ℝ × Address) :
    ¬ FindTrans (branchTree x c) (some (edgeLabel (branchTree x c) [] [1]), []) t := by
  intro h
  have hcand := h.2.1
  have hadj : TreeAdjacent (branchTree x c).1 [] t.2 := hcand.1.1
  have htpres : Present (branchTree x c).1 t.2 := hadj.2.1
  unfold branchTree at hadj htpres
  dsimp only at hadj htpres
  have ht1 := (branchTree_adj_root_iff (subtree x.1 c) htpres).mp hadj
  have hlt := hcand.1.2 (edgeLabel (branchTree x c) [] [1]) rfl
  rw [ht1] at hlt
  dsimp only at hlt
  exact lt_irrefl _ hlt

lemma branchTree_chain_stays_nonroot (hc : Present x.1 c) (hne : c ≠ [])
    {s t : Option ℝ × Address}
    (_h : Relation.ReflTransGen (FindTrans (branchTree x c)) s t)
    (hs : s.2 ≠ []) (ht : t.2 ≠ []) :
    ∀ u, Relation.ReflTransGen (FindTrans (branchTree x c)) s u →
      Relation.ReflTransGen (FindTrans (branchTree x c)) u t → u.2 ≠ [] := by
  have aux : ∀ {s u : Option ℝ × Address},
      Relation.ReflTransGen (FindTrans (branchTree x c)) s u →
      ∀ {t : Option ℝ × Address},
        Relation.ReflTransGen (FindTrans (branchTree x c)) u t →
        s.2 ≠ [] → t.2 ≠ [] → u.2 ≠ [] := by
    intro s u hsu
    induction hsu using Relation.ReflTransGen.head_induction_on with
    | refl => intro t hut hs ht; exact hs
    | @head a b hab hbu ih =>
      intro t hut hs ht
      by_cases hb : b.2 = []
      · exfalso
        have hbL := branchTree_findTrans_to_root hc hne hab hb
        have hbt : Relation.ReflTransGen (FindTrans (branchTree x c)) b t :=
          Relation.ReflTransGen.trans hbu hut
        have hbt_eq : b = t := by
          rcases hbt.cases_head with heq | ⟨d, hbd, _⟩
          · exact heq
          · have hb_eq : b = (some (edgeLabel (branchTree x c) [] [1]), []) :=
              Prod.ext hbL.2 hb
            rw [hb_eq] at hbd
            exact (branchTree_not_findTrans_root_bound hc hne d hbd).elim
        exact ht (by rw [← hbt_eq]; exact hb)
      · exact ih hut hb ht
  exact fun u hsu hut => aux hsu hut hs ht

/-- A chain from a nonroot start only meets the root as its final state. -/
lemma branchTree_chain_root_only_final (hc : Present x.1 c) (hne : c ≠ [])
    {s t : Option ℝ × Address}
    (_h : Relation.ReflTransGen (FindTrans (branchTree x c)) s t)
    (hs : s.2 ≠ []) (ht : t.2 = []) :
    ∀ u, Relation.ReflTransGen (FindTrans (branchTree x c)) s u →
      Relation.ReflTransGen (FindTrans (branchTree x c)) u t → u.2 ≠ [] ∨ u = t := by
  have aux : ∀ {s u : Option ℝ × Address},
      Relation.ReflTransGen (FindTrans (branchTree x c)) s u →
      ∀ {t : Option ℝ × Address},
        Relation.ReflTransGen (FindTrans (branchTree x c)) u t →
        s.2 ≠ [] → t.2 = [] → u.2 ≠ [] ∨ u = t := by
    intro s u hsu
    induction hsu using Relation.ReflTransGen.head_induction_on with
    | refl => intro t hut hs ht; exact Or.inl hs
    | @head a b hab hbu ih =>
      intro t hut hs ht
      by_cases hb : b.2 = []
      · have hbL := branchTree_findTrans_to_root hc hne hab hb
        have hb_eq : b = (some (edgeLabel (branchTree x c) [] [1]), []) :=
          Prod.ext hbL.2 hb
        have hbu_eq : u = b := by
          rcases hbu.cases_head with heq | ⟨d, hbd, _⟩
          · exact heq.symm
          · rw [hb_eq] at hbd
            exact (branchTree_not_findTrans_root_bound hc hne d hbd).elim
        have hut_eq : u = t := by
          rcases hut.cases_head with heq | ⟨d, hud, _⟩
          · exact heq
          · rw [hbu_eq, hb_eq] at hud
            exact (branchTree_not_findTrans_root_bound hc hne d hud).elim
        exact Or.inr hut_eq
      · exact ih hut hb ht
  exact fun u hsu hut => aux hsu hut hs ht

lemma x_adj_boundary_inside_out (_hc : Present x.1 c) (_hne : c ≠ [])
    {y z : Address} (_hy : Present x.1 y) (_hz : Present x.1 z)
    (hpre : c <+: y) (hnpre : ¬ c <+: z)
    (hadj : TreeAdjacent x.1 y z) :
    y = c ∧ z = c.dropLast := by
  obtain ⟨v, rfl⟩ := List.prefix_iff_exists_eq_append.mp hpre
  rcases hadj.2.2 with ⟨_, hzd⟩ | ⟨hzne, hzd⟩
  · cases v with
    | nil => exact ⟨by simp, by simpa using hzd.symm⟩
    | cons a w =>
      exfalso
      apply hnpre
      rw [← hzd, List.dropLast_append_of_ne_nil (by simp : (a :: w : Address) ≠ [])]
      exact List.prefix_append c _
  · exfalso
    have hz' : z = (c ++ v) ++ [z.getLast hzne] := by
      rw [← hzd]
      exact (List.dropLast_append_getLast hzne).symm
    apply hnpre
    rw [hz', List.append_assoc]
    exact List.prefix_append c _

lemma x_adj_boundary_outside_in (hc : Present x.1 c) (hne : c ≠ [])
    {y z : Address} (hy : Present x.1 y) (hz : Present x.1 z)
    (hnpre : ¬ c <+: y) (hpre : c <+: z)
    (hadj : TreeAdjacent x.1 y z) :
    y = c.dropLast ∧ z = c := by
  have h := x_adj_boundary_inside_out hc hne hz hy hpre hnpre (treeAdjacent_comm hadj)
  exact ⟨h.2, h.1⟩

lemma exists_crossing_into {α : Type*} {r : α → α → Prop} {P : α → Prop} {s t : α}
    (h : Relation.ReflTransGen r s t) (hs : ¬ P s) (ht : P t) :
    ∃ u v, Relation.ReflTransGen r s u ∧ r u v ∧ ¬ P u ∧ P v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hs ht).elim
  | @head a b hab hbc ih =>
    by_cases hb : P b
    · exact ⟨a, b, Relation.ReflTransGen.refl, hab, hs, hb⟩
    · obtain ⟨u, v, hbu, huv, huP, hvP⟩ := ih hb
      exact ⟨u, v, Relation.ReflTransGen.head hab hbu, huv, huP, hvP⟩

/-- A state at the parent of `c` with bound `x.2 c` cannot lead back into the subtree `c`. -/
lemma x_no_entry_from_outside_bound (hc : Present x.1 c) (hne : c ≠ [])
    {s t : Option ℝ × Address}
    (hst : Relation.ReflTransGen (FindTrans x) s t)
    (hs : ¬ c <+: s.2) (hsb : s.1 = some (x.2 c)) : ¬ c <+: t.2 := by
  intro ht
  have hcross := exists_crossing_into (r := FindTrans x)
    (P := fun u : Option ℝ × Address => c <+: u.2) hst hs ht
  obtain ⟨u, v, hsu, huv, huP, hvP⟩ := hcross
  have hadj : TreeAdjacent x.1 u.2 v.2 := huv.2.1.1.1
  have hub := x_adj_boundary_outside_in hc hne hadj.1 hadj.2.1 huP hvP hadj
  have hvbound : v.1 = some (edgeLabel x u.2 v.2) := (findTrans_bound_step huv).2
  have hL : edgeLabel x u.2 v.2 = x.2 c := by
    rw [hub.1, hub.2]
    exact edgeLabel_eq_of_parent (by simpa [hub.1, hub.2] using hadj) (by simp) hne
  have hstepbound : FindEligible x u.1 u.2 v.2 := huv.2.1.1
  by_cases hsu_eq : s = u
  · subst hsu_eq
    have hlt := hstepbound.2 (x.2 c) hsb
    rw [hL] at hlt
    exact lt_irrefl _ hlt
  · obtain ⟨R, hR, hlt⟩ := chain_bound_some_lt hsu hsb hsu_eq
    have hRlt := hstepbound.2 R hR
    rw [hL] at hRlt
    exact absurd (lt_trans hlt hRlt) (lt_irrefl _)

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {x : EdgeMarkedTree ℝ} {c : Address}

/-- A greedy chain starting and ending in the subtree of `c` stays in that subtree. -/
lemma x_chain_stays_in_subtree (hc : Present x.1 c) (hne : c ≠ [])
    {s t : Option ℝ × Address}
    (_hst : Relation.ReflTransGen (FindTrans x) s t)
    (hs : c <+: s.2) (ht : c <+: t.2) :
    ∀ u, Relation.ReflTransGen (FindTrans x) s u →
      Relation.ReflTransGen (FindTrans x) u t → c <+: u.2 := by
  have aux : ∀ {s u : Option ℝ × Address},
      Relation.ReflTransGen (FindTrans x) s u →
      ∀ {t : Option ℝ × Address},
        Relation.ReflTransGen (FindTrans x) u t →
        c <+: s.2 → c <+: t.2 → c <+: u.2 := by
    intro s u hsu
    induction hsu using Relation.ReflTransGen.head_induction_on with
    | refl => intro t hut hs ht; exact hs
    | @head a b hab hbu ih =>
      intro t hut hs ht
      by_cases hb : c <+: b.2
      · exact ih hut hb ht
      · exfalso
        have hadj : TreeAdjacent x.1 a.2 b.2 := hab.2.1.1.1
        have hapres : Present x.1 a.2 := hadj.1
        have hbpres : Present x.1 b.2 := hadj.2.1
        obtain ⟨hac, hbc⟩ := x_adj_boundary_inside_out hc hne hapres hbpres hs hb hadj
        have hbnd : b.1 = some (x.2 c) := by
          rw [hab.2.2, hac, hbc]
          congr 1
          have hadj' : TreeAdjacent x.1 c c.dropLast := by
            simpa [hac, hbc] using hadj
          exact edgeLabel_eq_of_child hadj' (by simp) hne
        have hbt : Relation.ReflTransGen (FindTrans x) b t :=
          Relation.ReflTransGen.trans hbu hut
        exact x_no_entry_from_outside_bound hc hne hbt hb hbnd ht
  exact fun u hsu hut => aux hsu hut hs ht

/-- Mapping a greedy chain in the attached branch tree into the ambient tree. -/
lemma map_branchTree_chain_to_x (hc : Present x.1 c) (hne : c ≠ [])
    {s t : Option ℝ × Address}
    (h : Relation.ReflTransGen (FindTrans (branchTree x c)) s t)
    (hs : s.2 ≠ []) (ht : t.2 ≠ []) :
    Relation.ReflTransGen (FindTrans x)
      (s.1, branchEmb c s.2) (t.1, branchEmb c t.2) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b hab hbt ih =>
    have habt : Relation.ReflTransGen (FindTrans (branchTree x c)) a t :=
      Relation.ReflTransGen.head hab hbt
    have hb : b.2 ≠ [] := branchTree_chain_stays_nonroot hc hne habt hs ht b
      (Relation.ReflTransGen.head hab Relation.ReflTransGen.refl) hbt
    have ha_pres : Present (branchTree x c).1 a.2 := hab.2.1.1.1.1
    have hb_pres : Present (branchTree x c).1 b.2 := hab.2.1.1.1.2.1
    have hstep : FindTrans x (a.1, branchEmb c a.2) (b.1, branchEmb c b.2) :=
      (findTrans_branchTree_iff hc hne ha_pres hs hb_pres).mp hab
    exact Relation.ReflTransGen.head hstep (ih hb)

/-- Greedy reachability in the attached branch tree implies greedy reachability in the
ambient tree. -/
lemma findReaches_branchTree_to_x (hc : Present x.1 c) (hne : c ≠ [])
    {v w : Address} (_hv : Present (branchTree x c).1 v) (hvn : v ≠ [])
    (hw : Present (branchTree x c).1 w) (hwn : w ≠ [])
    (h : FindReaches (branchTree x c) v w) :
    FindReaches x (branchEmb c v) (branchEmb c w) := by
  rw [findReaches_iff_findTrans] at h ⊢
  obtain ⟨b, hchain, _, hterm⟩ := h
  refine ⟨b, map_branchTree_chain_to_x hc hne hchain hvn hwn,
    branchEmb_present hc hw, ?_⟩
  intro z hz
  have hzpres : Present x.1 z := hz.1.2.1
  obtain ⟨w2, hw2, hw2eq⟩ := branchTree_neighbor_preimage hc hne hw hwn hzpres hz.1
  exact hterm w2 ((findEligible_branchTree_iff hc hne hw hwn hw2 b).mpr (by
    rw [hw2eq]; exact hz))

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {x : EdgeMarkedTree ℝ} {c : Address}

lemma findTrans_rightUnique {s t u : Option ℝ × Address}
    (ht : FindTrans x s t) (hu : FindTrans x s u) : t = u := by
  have hcu : t.2 = u.2 := ht.1.unique ht.2.1 hu.2.1
  refine Prod.ext ?_ hcu
  rw [ht.2.2, hu.2.2, hcu]

lemma terminal_unique_of_rightUnique {r : Option ℝ × Address → Option ℝ × Address → Prop}
    (hr : ∀ {s t u}, r s t → r s u → t = u) :
    ∀ {s t u : Option ℝ × Address}, Relation.ReflTransGen r s t → Relation.ReflTransGen r s u →
      (∀ v, ¬ r t v) → (∀ v, ¬ r u v) → t = u := by
  intro s t u ht
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hu htu huu
    rcases hu.cases_head with heq | ⟨v, hsv, _⟩
    · exact heq
    · exact (htu v hsv).elim
  | @head a b hab hbt ih =>
    intro hu htu huu
    rcases hu.cases_head with heq | ⟨v, hsv, hvu⟩
    · subst heq
      exact (huu b hab).elim
    · have hbv : b = v := hr hab hsv
      subst hbv
      exact ih hvu htu huu

lemma not_findTrans_of_terminal {s : Option ℝ × Address}
    (h : ∀ z, ¬ FindEligible x s.1 s.2 z) (t : Option ℝ × Address) : ¬ FindTrans x s t := by
  intro ht
  exact h t.2 ht.2.1.1

lemma findReaches_unique {v w z : Address}
    (hw : FindReaches x v w) (hz : FindReaches x v z) : w = z := by
  rw [findReaches_iff_findTrans] at hw hz
  obtain ⟨b, hb, _, hbt⟩ := hw
  obtain ⟨c', hc', _, hct⟩ := hz
  have h := terminal_unique_of_rightUnique (@findTrans_rightUnique x) hb hc'
    (not_findTrans_of_terminal hbt) (not_findTrans_of_terminal hct)
  exact congrArg Prod.snd h

lemma existsUnique_findReaches (hI : NoInfiniteIncreasingPath x)
    (hd : GenuineLabelsDistinct x) {v : Address} (hv : Present x.1 v) :
    ∃! w, FindReaches x v w := by
  obtain ⟨w, hw⟩ := exists_findReaches_of_noInfiniteIncreasingPath x hI hd hv
  exact ⟨w, hw, fun z hz => findReaches_unique hz hw⟩

lemma findStep_eq_emb_of_branchReaches (hI : NoInfiniteIncreasingPath x)
    (hd : GenuineLabelsDistinct x) (hc : Present x.1 c) (hne : c ≠ [])
    {v w : Address} (hv : Present (branchTree x c).1 v) (hvn : v ≠ [])
    (hw : Present (branchTree x c).1 w) (hwn : w ≠ [])
    (h : FindReaches (branchTree x c) v w) :
    findStep x (branchEmb c v) = branchEmb c w := by
  have hxw := findReaches_branchTree_to_x hc hne hv hvn hw hwn h
  have huniq := existsUnique_findReaches hI hd (branchEmb_present hc hv)
  exact findStep_eq huniq hxw

/-- Decompose a chain at the first transition crossing into a predicate `P`. -/
lemma first_crossing_decomp {α : Type*} {r : α → α → Prop} {P : α → Prop} {s t : α}
    (h : Relation.ReflTransGen r s t) (hs : ¬ P s) (ht : P t) :
    ∃ a b, Relation.ReflTransGen r s a ∧ r a b ∧ ¬ P a ∧ P b ∧ Relation.ReflTransGen r b t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hs ht).elim
  | @head a b hab hbc ih =>
    by_cases hb : P b
    · exact ⟨a, b, Relation.ReflTransGen.refl, hab, hs, hb, hbc⟩
    · obtain ⟨u, v, hbu, huv, huP, hvP, hvt⟩ := ih hb
      exact ⟨u, v, Relation.ReflTransGen.head hab hbu, huv, huP, hvP, hvt⟩

/-- A preimage in the attached branch tree of a state in the subtree of `c`. -/
noncomputable def unbranch (c : Address) (q : Option ℝ × Address) : Option ℝ × Address :=
  if h : c <+: q.2 then
    (q.1, 1 :: Classical.choose (List.prefix_iff_exists_eq_append.mp h))
  else (q.1, [])

lemma unbranch_fst (c : Address) (q : Option ℝ × Address) : (unbranch c q).1 = q.1 := by
  unfold unbranch
  split <;> rfl

lemma unbranch_eq (c : Address) (q : Option ℝ × Address) (h : c <+: q.2) :
    (unbranch c q).2 = 1 :: Classical.choose (List.prefix_iff_exists_eq_append.mp h) := by
  simp [unbranch, h]

lemma branchEmb_unbranch (c : Address) (q : Option ℝ × Address) (h : c <+: q.2) :
    branchEmb c (unbranch c q).2 = q.2 := by
  rw [unbranch_eq c q h, branchEmb_one]
  exact (Classical.choose_spec (List.prefix_iff_exists_eq_append.mp h)).symm

lemma unbranch_present (hc : Present x.1 c) {q : Option ℝ × Address}
    (hq : Present x.1 q.2) (h : c <+: q.2) :
    Present (branchTree x c).1 (unbranch c q).2 ∧ (unbranch c q).2 ≠ [] := by
  rw [unbranch_eq c q h]
  have heq := branchEmb_unbranch c q h
  rw [unbranch_eq c q h, branchEmb_one] at heq
  have hpres : Present x.1 (c ++ Classical.choose (List.prefix_iff_exists_eq_append.mp h)) := by
    rw [heq]
    exact hq
  refine ⟨?_, by simp⟩
  exact (present_branchTree_iff x hc _).mpr (Or.inr ⟨_, rfl, hpres⟩)

lemma map_x_chain_to_branchTree (hc : Present x.1 c) (hne : c ≠ [])
    {s t : Option ℝ × Address}
    (h : Relation.ReflTransGen (FindTrans x) s t)
    (hsp : c <+: s.2) (htp : c <+: t.2) :
    Relation.ReflTransGen (FindTrans (branchTree x c)) (unbranch c s) (unbranch c t) := by
  have aux : ∀ {s u : Option ℝ × Address},
      Relation.ReflTransGen (FindTrans x) s u →
      ∀ {t : Option ℝ × Address},
        Relation.ReflTransGen (FindTrans x) u t →
        c <+: s.2 → c <+: t.2 →
        Relation.ReflTransGen (FindTrans (branchTree x c)) (unbranch c s) (unbranch c u) := by
    intro s u hsu
    induction hsu using Relation.ReflTransGen.head_induction_on with
    | refl => intro t hut hs ht; exact Relation.ReflTransGen.refl
    | @head a b hab hbu ih =>
      intro t hut hs ht
      have habt : Relation.ReflTransGen (FindTrans x) a t :=
        Relation.ReflTransGen.head hab (Relation.ReflTransGen.trans hbu hut)
      have hbpre : c <+: b.2 := x_chain_stays_in_subtree hc hne habt hs ht b
        (Relation.ReflTransGen.head hab Relation.ReflTransGen.refl)
        (Relation.ReflTransGen.trans hbu hut)
      have ha_pres : Present x.1 a.2 := hab.2.1.1.1.1
      have hb_pres : Present x.1 b.2 := hab.2.1.1.1.2.1
      have hunba := unbranch_present hc ha_pres hs
      have hunbb := unbranch_present hc hb_pres hbpre
      have hstep : FindTrans (branchTree x c) (unbranch c a) (unbranch c b) := by
        apply (findTrans_branchTree_iff hc hne hunba.1 hunba.2 hunbb.1).mpr
        have haeq := branchEmb_unbranch c a hs
        have hbeq := branchEmb_unbranch c b hbpre
        have hx := hab
        rw [unbranch_fst c a, unbranch_fst c b, haeq, hbeq]
        exact hx
      exact Relation.ReflTransGen.head hstep (ih hut hbpre ht)
  exact aux h Relation.ReflTransGen.refl hsp htp

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {x : EdgeMarkedTree ℝ} {c : Address}

lemma edgeLabel_branchTree_root_one (hc : Present x.1 c) :
    edgeLabel (branchTree x c) [] [1] = x.2 c := by
  unfold branchTree edgeLabel
  dsimp only
  rw [ite_eq_left (by simpa [branchTree] using branchTree_adj_root_one hc)]
  have hnot : ¬ (([] : Address) ≠ [] ∧ (1 :: ([] : Address)) = ([] : Address).dropLast) := by simp
  rw [ite_eq_right hnot]
  simp [attachMarks]

lemma findCandidate_branchTree_root_one (hc : Present x.1 c) :
    FindCandidate (branchTree x c) none [] [1] := by
  refine ⟨⟨branchTree_adj_root_one hc, by intro r hr; cases hr⟩, ?_⟩
  intro y hy
  have hy1 : y = [1] := by
    have hpres : Present (branchTree x c).1 y := hy.1.2.1
    unfold branchTree at hy hpres
    dsimp only at hy hpres
    exact (branchTree_adj_root_iff (subtree x.1 c) hpres).mp hy.1
  subst hy1
  exact le_rfl

lemma findCandidate_branchTree_root_unique (_hc : Present x.1 c) {z : Address}
    (hz : FindCandidate (branchTree x c) none [] z) : z = [1] := by
  have hpres : Present (branchTree x c).1 z := hz.1.1.2.1
  unfold branchTree at hz hpres
  dsimp only at hz hpres
  exact (branchTree_adj_root_iff (subtree x.1 c) hpres).mp hz.1.1

lemma findTrans_branchTree_root_one (hc : Present x.1 c) :
    FindTrans (branchTree x c) (none, []) (some (x.2 c), [1]) := by
  refine ⟨?_, findCandidate_branchTree_root_one hc, ?_⟩
  · refine ⟨[1], findCandidate_branchTree_root_one hc, ?_⟩
    intro z hz
    exact findCandidate_branchTree_root_unique hc hz
  · rw [edgeLabel_branchTree_root_one hc]

/-- Entry through the attachment edge: if the ambient greedy walk from outside the subtree
terminates at a vertex of the attached branch tree, then that vertex is the first vertex of
the branch-tree cycle. -/
lemma findStep_branchTree_root_eq (hI : NoInfiniteIncreasingPath x)
    (hd : GenuineLabelsDistinct x) (hc : Present x.1 c) (hne : c ≠ [])
    {v : Address} (hv : Present (branchTree x c).1 v) (hvn : v ≠ [])
    {y : Address} (hy : Present x.1 y) (hyout : ¬ c <+: y)
    (hfind : findStep x y = branchEmb c v) :
    findStep (branchTree x c) [] = v := by
  have huniq := existsUnique_findReaches hI hd hy
  have hreach : FindReaches x y (branchEmb c v) := by
    rw [← hfind]
    exact findStep_spec huniq
  rw [findReaches_iff_findTrans] at hreach
  obtain ⟨b, hchain, _, hterm⟩ := hreach
  have htprefix : c <+: branchEmb c v := by
    rw [present_branchTree_iff x hc] at hv
    rcases hv with rfl | ⟨v0, rfl, hv0⟩
    · exact (hvn rfl).elim
    · rw [branchEmb_one]
      exact List.prefix_append c v0
  obtain ⟨u0, u1, hpre, hstep, hu0out, hu1in, hsuf⟩ :=
    first_crossing_decomp (r := FindTrans x) (P := fun q : Option ℝ × Address => c <+: q.2)
      hchain hyout htprefix
  have hadj : TreeAdjacent x.1 u0.2 u1.2 := hstep.2.1.1.1
  have hbd := x_adj_boundary_outside_in hc hne hadj.1 hadj.2.1 hu0out hu1in hadj
  have hu1bound : u1.1 = some (x.2 c) := by
    rw [(findTrans_bound_step hstep).2, hbd.1, hbd.2]
    congr 1
    have hadj' : TreeAdjacent x.1 c.dropLast c := by simpa [hbd.1, hbd.2] using hadj
    exact edgeLabel_eq_of_parent hadj' rfl hne
  -- suffix stays in the subtree
  have hsuf_prefix_start : c <+: u1.2 := by rw [hbd.2]
  have hsuf_branch : Relation.ReflTransGen (FindTrans (branchTree x c))
      (unbranch c u1) (unbranch c (b, branchEmb c v)) :=
    map_x_chain_to_branchTree hc hne hsuf hsuf_prefix_start htprefix
  have hunb_u1 : unbranch c u1 = (some (x.2 c), [1]) := by
    apply Prod.ext
    · rw [unbranch_fst, hu1bound]
    · have hbr := branchEmb_unbranch c u1 hsuf_prefix_start
      have hpres1 : Present (branchTree x c).1 (unbranch c u1).2 :=
        (unbranch_present hc hadj.2.1 hsuf_prefix_start).1
      have hpres1' : Present (branchTree x c).1 [1] := branchTree_present_one hc
      have heq : branchEmb c (unbranch c u1).2 = branchEmb c [1] := by
        rw [hbr, hbd.2, branchEmb_one, List.append_nil]
      exact branchEmb_inj hc hne hpres1 hpres1' heq
  have hunb_end : unbranch c (b, branchEmb c v) = (b, v) := by
    apply Prod.ext
    · rw [unbranch_fst]
    · have hbr := branchEmb_unbranch c (b, branchEmb c v) htprefix
      have hpres1 : Present (branchTree x c).1 (unbranch c (b, branchEmb c v)).2 :=
        (unbranch_present hc (branchEmb_present hc hv) htprefix).1
      exact branchEmb_inj hc hne hpres1 hv hbr
  rw [hunb_u1, hunb_end] at hsuf_branch
  have hterm_branch : ∀ z, ¬ FindEligible (branchTree x c) b v z := by
    intro z hz
    exact hterm (branchEmb c z)
      ((findEligible_branchTree_iff hc hne hv hvn hz.1.2.1 b).mp hz)
  have hchain_branch : Relation.ReflTransGen (FindTrans (branchTree x c)) (none, []) (b, v) :=
    Relation.ReflTransGen.head (findTrans_branchTree_root_one hc) hsuf_branch
  have hreach_branch : FindReaches (branchTree x c) [] v := by
    rw [findReaches_iff_findTrans]
    exact ⟨b, hchain_branch, hv, hterm_branch⟩
  have hex : ∃! w, FindReaches (branchTree x c) [] w :=
    ⟨v, hreach_branch, fun z hz => findReaches_unique hz hreach_branch⟩
  exact findStep_eq hex hreach_branch

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {x : EdgeMarkedTree ℝ} {c : Address}

lemma finiteVertices_branchTree (x : EdgeMarkedTree ℝ) {c : Address}
    (hfin : FiniteVertices (subtree x.1 c)) :
    FiniteVertices (branchTree x c).1 := by
  unfold branchTree
  dsimp only
  have himg : ((fun v : Address => (1 :: v : Address)) ''
      {v : Address | Present (subtree x.1 c) v}).Finite := hfin.image _
  apply (Set.finite_singleton ([] : Address) |>.union himg).subset
  intro w hw
  have hw' := (present_attachTree_iff (subtree x.1 c) w).mp hw
  rcases hw' with rfl | ⟨v, rfl, hv⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨v, hv, rfl⟩

lemma genuineLabelsDistinct_branchTree (x : EdgeMarkedTree ℝ) {c : Address}
    (hc : Present x.1 c) (hne : c ≠ []) (hd : GenuineLabelsDistinct x) :
    GenuineLabelsDistinct (branchTree x c) := by
  intro w1 w2 hw1n hw2n hw1 hw2 hne12
  rw [present_branchTree_iff x hc] at hw1 hw2
  rcases hw1 with rfl | ⟨v1, rfl, hv1⟩
  · exact (hw1n rfl).elim
  · rcases hw2 with rfl | ⟨v2, rfl, hv2⟩
    · exact (hw2n rfl).elim
    · have hv1x : Present x.1 (c ++ v1) := hv1
      have hv2x : Present x.1 (c ++ v2) := hv2
      have hne1 : c ++ v1 ≠ [] := by
        intro h; exact hne (List.append_eq_nil_iff.mp h).1
      have hne2 : c ++ v2 ≠ [] := by
        intro h; exact hne (List.append_eq_nil_iff.mp h).1
      have hne12' : c ++ v1 ≠ c ++ v2 := by
        intro heq
        apply hne12
        have := List.append_cancel_left heq
        rw [this]
      unfold branchTree
      dsimp only
      change (attachMarks x c) (1 :: v1) ≠ (attachMarks x c) (1 :: v2)
      simp only [attachMarks]
      exact hd _ _ hne1 hne2 hv1x hv2x hne12'

lemma noInfiniteIncreasingPath_of_finite (x : EdgeMarkedTree ℝ) (hfin : FiniteVertices x.1) :
    NoInfiniteIncreasingPath x := by
  rintro ⟨p, hp, hpth⟩
  exact (Set.infinite_of_injective_forall_mem hp (fun n => (hpth n).1.1)) hfin

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {x : EdgeMarkedTree ℝ} {c : Address}

lemma branchTree_findStep_cycle (hc : Present x.1 c) (hne : c ≠ [])
    (hfin : FiniteVertices (subtree x.1 c)) (hd : GenuineLabelsDistinct x) {w : Address}
    (hw : Present (branchTree x c).1 w) (hwn : w ≠ []) :
    ∃ k, (findStep (branchTree x c))^[k] (findStep (branchTree x c) []) = w := by
  have hfin_b := finiteVertices_branchTree x hfin
  have hd_b := genuineLabelsDistinct_branchTree x hc hne hd
  obtain ⟨i, hi, _⟩ := findStep_iterate_unique_of_finite (branchTree x c) hfin_b hd_b hw
  have hi0 : i.1 ≠ 0 := by
    intro h0
    apply hwn
    have h := hi
    rw [h0] at h
    simpa using h.symm
  refine ⟨i.1 - 1, ?_⟩
  have hk : i.1 - 1 + 1 = i.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)
  calc
    (findStep (branchTree x c))^[i.1 - 1] (findStep (branchTree x c) [])
        = (findStep (branchTree x c))^[(i.1 - 1) + 1] [] :=
          (Function.iterate_succ_apply (findStep (branchTree x c)) (i.1 - 1) []).symm
    _ = (findStep (branchTree x c))^[i.1] [] := by rw [hk]
    _ = w := hi

/-- Every vertex on the initial segment of the branch-tree cycle from its head to a nonroot
vertex is nonroot. -/
lemma branchTree_iterate_head_nonroot (hc : Present x.1 c) (hne : c ≠ [])
    (hfin : FiniteVertices (subtree x.1 c)) (hd : GenuineLabelsDistinct x) {w : Address}
    (hw : Present (branchTree x c).1 w) (hwn : w ≠ []) :
    ∃ k, (findStep (branchTree x c))^[k] (findStep (branchTree x c) []) = w ∧
      ∀ j ≤ k, (findStep (branchTree x c))^[j] (findStep (branchTree x c) []) ≠ [] := by
  have hfin_b := finiteVertices_branchTree x hfin
  have hd_b := genuineLabelsDistinct_branchTree x hc hne hd
  obtain ⟨i, hi, huniq⟩ := findStep_iterate_unique_of_finite (branchTree x c) hfin_b hd_b hw
  have hi0 : i.1 ≠ 0 := by
    intro h0
    apply hwn
    have h := hi
    rw [h0] at h
    simpa using h.symm
  let k := i.1 - 1
  have hk : k + 1 = i.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)
  have hwk : (findStep (branchTree x c))^[k] (findStep (branchTree x c) []) = w := by
    calc
      (findStep (branchTree x c))^[k] (findStep (branchTree x c) [])
          = (findStep (branchTree x c))^[k + 1] [] :=
            (Function.iterate_succ_apply (findStep (branchTree x c)) k []).symm
      _ = (findStep (branchTree x c))^[i.1] [] := by rw [hk]
      _ = w := hi
  refine ⟨k, hwk, ?_⟩
  -- uniqueness for the root index
  obtain ⟨a0, ha0, huniq0⟩ := findStep_iterate_unique_of_finite (branchTree x c) hfin_b hd_b
    (present_nil (branchTree x c).1)
  have ha0_zero : a0.1 = 0 := by
    have h : (⟨0, by omega⟩ : Fin (vertexCount (branchTree x c).1)) = a0 :=
      huniq0 ⟨0, by omega⟩ (by simp)
    exact (congrArg Fin.val h).symm
  intro j hj hjroot
  have hrootj : (findStep (branchTree x c))^[j + 1] [] = [] := by
    rw [Function.iterate_succ_apply]
    simpa using hjroot
  have hjN : j + 1 < vertexCount (branchTree x c).1 := by
    have := i.isLt
    omega
  have h : (⟨j + 1, hjN⟩ : Fin (vertexCount (branchTree x c).1)) = a0 :=
    huniq0 ⟨j + 1, hjN⟩ hrootj
  have hval : j + 1 = 0 := by
    have h' := congrArg Fin.val h
    rw [ha0_zero] at h'
    exact h'
  omega

lemma branchTree_present_iterate_head (_hc : Present x.1 c) (j : ℕ) :
    Present (branchTree x c).1
      ((findStep (branchTree x c))^[j] (findStep (branchTree x c) [])) := by
  induction j with
  | zero => exact findStep_present (branchTree x c) (present_nil (branchTree x c).1)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact findStep_present (branchTree x c) ih

/-- If the finite branch attached at `c` is entered by the ambient Find orbit, then every
vertex of the branch is in the ambient Find orbit. -/
lemma fringe_findOrbit_all (hI : NoInfiniteIncreasingPath x) (hd : GenuineLabelsDistinct x)
    (hc : Present x.1 c) (hne : c ≠ [])
    (hfin : FiniteVertices (subtree x.1 c))
    {y v : Address} (hy : Present x.1 y) (hyout : ¬ c <+: y)
    (hv : Present (branchTree x c).1 v) (hvn : v ≠ [])
    (hfind : findStep x y = branchEmb c v)
    (hyfind : ∃ m, (findStep x)^[m] [] = y) :
    ∀ w, Present (branchTree x c).1 w → w ≠ [] →
      ∃ m, (findStep x)^[m] [] = branchEmb c w := by
  have hhead : findStep (branchTree x c) [] = v :=
    findStep_branchTree_root_eq hI hd hc hne hv hvn hy hyout hfind
  have hfin_b := finiteVertices_branchTree x hfin
  have hI_b := noInfiniteIncreasingPath_of_finite (branchTree x c) hfin_b
  have hd_b := genuineLabelsDistinct_branchTree x hc hne hd
  intro w hw hwn
  obtain ⟨k, hwk, hnonroot⟩ := branchTree_iterate_head_nonroot hc hne hfin hd hw hwn
  rw [← hwk, hhead]
  have hprefix : ∀ j ≤ k, ∃ m,
      (findStep x)^[m] [] = branchEmb c ((findStep (branchTree x c))^[j] (findStep (branchTree x c) [])) := by
    intro j hj
    induction j with
    | zero =>
      obtain ⟨m, hm⟩ := hyfind
      refine ⟨m + 1, ?_⟩
      simp only [Function.iterate_zero, id_eq]
      rw [Function.iterate_succ_apply', hm, hfind, hhead]
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih (by omega)
      have hj_le : j ≤ k := by omega
      let u := (findStep (branchTree x c))^[j] (findStep (branchTree x c) [])
      have hupres : Present (branchTree x c).1 u := by
        simpa [u] using branchTree_present_iterate_head (x := x) (c := c) hc j
      have hune : u ≠ [] := hnonroot j hj_le
      have hstep_b : FindReaches (branchTree x c) u
          ((findStep (branchTree x c))^[j + 1] (findStep (branchTree x c) [])) := by
        rw [Function.iterate_succ_apply']
        exact findStep_spec (existsUnique_findReaches hI_b hd_b hupres)
      have hstep_x : findStep x (branchEmb c u) =
          branchEmb c ((findStep (branchTree x c))^[j + 1] (findStep (branchTree x c) [])) := by
        have hpres_next : Present (branchTree x c).1
            ((findStep (branchTree x c))^[j + 1] (findStep (branchTree x c) [])) :=
          branchTree_present_iterate_head hc (j + 1)
        have hne_next : (findStep (branchTree x c))^[j + 1] (findStep (branchTree x c) []) ≠ [] :=
          hnonroot (j + 1) (by omega)
        exact findStep_eq_emb_of_branchReaches hI hd hc hne hupres hune hpres_next hne_next hstep_b
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply', hm, hstep_x]
  simpa [hhead] using hprefix k le_rfl

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII
