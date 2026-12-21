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
# Sweep, labels and path properties of the limiting trajectories

Helper module for the proof of Theorem 1.1.
-/

@[expose] public section

open Filter BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

/-! ### Edge-label calculus -/

theorem treeAdjacent_comm {T : Tree} {u v : Address} (h : TreeAdjacent T u v) :
    TreeAdjacent T v u := by
  obtain ⟨hu, hv, huv⟩ := h
  exact ⟨hv, hu, huv.symm⟩

theorem edgeLabel_eq_mark_left {x : EdgeMarkedTree ℝ} {u v : Address}
    (hadj : TreeAdjacent x.1 u v) (hu : u ≠ []) (h : v = u.dropLast) :
    edgeLabel x u v = x.2 u := by
  rw [edgeLabel, ite_eq_left hadj, ite_eq_left ⟨hu, h⟩]

theorem edgeLabel_eq_mark_right {x : EdgeMarkedTree ℝ} {u v : Address}
    (hadj : TreeAdjacent x.1 u v) (hv : v ≠ []) (h : u = v.dropLast) :
    edgeLabel x u v = x.2 v := by
  rw [edgeLabel, ite_eq_left hadj, ite_eq_right]
  rintro ⟨-, heq⟩
  have hlen := congrArg List.length heq
  have hlen' := congrArg List.length h
  simp only [List.length_dropLast] at hlen hlen'
  have hpos : 0 < v.length := List.length_pos_iff.mpr hv
  omega

theorem edgeLabel_comm {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : edgeLabel x u v = edgeLabel x v u := by
  have hs := treeAdjacent_comm h
  rcases h.2.2 with huv | hvu
  · rw [edgeLabel_eq_mark_left h huv.1 huv.2.symm,
      edgeLabel_eq_mark_right hs huv.1 huv.2.symm]
  · rw [edgeLabel_eq_mark_right h hvu.1 hvu.2.symm,
      edgeLabel_eq_mark_left hs hvu.1 hvu.2.symm]

theorem treeAdjacent_ne {T : Tree} {u v : Address} (h : TreeAdjacent T u v) : u ≠ v := by
  intro heq
  subst v
  rcases h.2.2 with h | h
  · have hlen := congrArg List.length h.2
    have hpos : 0 < u.length := List.length_pos_iff.mpr h.1
    simp only [List.length_dropLast] at hlen
    omega
  · have hlen := congrArg List.length h.2
    have hpos : 0 < u.length := List.length_pos_iff.mpr h.1
    simp only [List.length_dropLast] at hlen
    omega

theorem eq_dropLast_of_treeAdjacent_of_length_le {T : Tree} {u v : Address}
    (h : TreeAdjacent T u v) (hlen : v.length ≤ u.length) :
    u ≠ [] ∧ v = u.dropLast := by
  rcases h.2.2 with huv | hvu
  · exact ⟨huv.1, huv.2.symm⟩
  · exfalso
    have hlen' := congrArg List.length hvu.2
    have hpos : 0 < v.length := List.length_pos_iff.mpr hvu.1
    simp only [List.length_dropLast] at hlen'
    omega

theorem injective_of_treeAdjacent_of_injective_edgeLabel {x : EdgeMarkedTree ℝ} {p : ℕ → Address}
    (hadj : ∀ n, TreeAdjacent x.1 (p n) (p (n + 1)))
    (hstep : Function.Injective (fun n => edgeLabel x (p n) (p (n + 1)))) :
    Function.Injective p := by
  intro i j hij
  by_contra hijidx
  wlog hijlt : i < j generalizing i j with H
  · have hji : j < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hijlt) (Ne.symm hijidx)
    exact H hij.symm (Ne.symm hijidx) hji
  have hIJ : i + 2 ≤ j := by
    have hne : i + 1 ≠ j := by
      intro heq
      have hself := hadj i
      rw [heq, ← hij] at hself
      exact treeAdjacent_ne hself rfl
    omega
  have hnonempty : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hijlt⟩⟩
  obtain ⟨d, hd, hdmax⟩ := Finset.exists_max_image (Finset.Ico i j)
    (fun n => (p n).length) hnonempty
  have hdi : i ≤ d ∧ d < j := Finset.mem_Ico.mp hd
  let prev := if d = i then j - 1 else d - 1
  let next := if d + 1 = j then i else d + 1
  have hprev_mem : prev ∈ Finset.Ico i j := by
    apply Finset.mem_Ico.mpr
    by_cases hdeq : d = i <;> simp only [prev, hdeq, ite_true, ite_false] <;> omega
  have hnext_mem : next ∈ Finset.Ico i j := by
    apply Finset.mem_Ico.mpr
    by_cases hdeq : d + 1 = j <;> simp only [next, hdeq, ite_true, ite_false] <;> omega
  have hprev_succ : p (prev + 1) = p d := by
    by_cases hdeq : d = i
    · have hprevj : prev + 1 = j := by simp only [prev, hdeq, ite_true]; omega
      rw [hprevj, ← hij, hdeq]
    · have hprevj : prev + 1 = d := by simp only [prev, hdeq, ite_false]; omega
      exact congrArg p hprevj
  have hnext_succ : p (d + 1) = p next := by
    by_cases hdeq : d + 1 = j
    · rw [hdeq, ← hij]
      simp only [next, hdeq, ite_true]
    · simp only [next, hdeq, ite_false]
  have hadjprev : TreeAdjacent x.1 (p prev) (p d) := by
    simpa only [hprev_succ] using hadj prev
  have hadjnext : TreeAdjacent x.1 (p d) (p next) := by
    simpa only [hnext_succ] using hadj d
  have hprev := eq_dropLast_of_treeAdjacent_of_length_le (treeAdjacent_comm hadjprev)
    (hdmax prev hprev_mem)
  have hnext := eq_dropLast_of_treeAdjacent_of_length_le hadjnext
    (hdmax next hnext_mem)
  have hpn : p next = p prev := hnext.2.trans hprev.2.symm
  have hlabels : edgeLabel x (p prev) (p d) = edgeLabel x (p d) (p next) := by
    calc
      edgeLabel x (p prev) (p d) = edgeLabel x (p d) (p prev) := edgeLabel_comm hadjprev
      _ = edgeLabel x (p d) (p next) := by rw [hpn]
  have hprevd : prev ≠ d := by
    by_cases hdeq : d = i <;> simp only [prev, hdeq, ite_true, ite_false] <;> omega
  apply hprevd
  apply hstep
  change edgeLabel x (p prev) (p (prev + 1)) = edgeLabel x (p d) (p (d + 1))
  rw [hprev_succ, hnext_succ]
  exact hlabels

theorem eq_of_edgeLabel_eq_left {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {u v w : Address}
    (hu : TreeAdjacent x.1 u v) (hw : TreeAdjacent x.1 u w)
    (h : edgeLabel x u v = edgeLabel x u w) : v = w := by
  by_cases hvw : v = w
  · exact hvw
  exfalso
  rcases hu.2.2 with huv | hvv
  · rcases hw.2.2 with huw | hww
    · exact hvw (huv.2.symm.trans huw.2)
    · have huwne : u ≠ w := by
        intro heq
        subst w
        exact hvw (huv.2.symm.trans hww.2)
      apply hdistinct u w huv.1 hww.1 hu.1 hw.2.1 huwne
      rw [edgeLabel_eq_mark_left hu huv.1 huv.2.symm,
        edgeLabel_eq_mark_right hw hww.1 hww.2.symm] at h
      exact h
  · rcases hw.2.2 with huw | hww
    · have hvune : v ≠ u := by
        intro heq
        subst v
        exact hvw (hvv.2.symm.trans huw.2)
      apply hdistinct v u hvv.1 huw.1 hu.2.1 hu.1 hvune
      rw [edgeLabel_eq_mark_right hu hvv.1 hvv.2.symm,
        edgeLabel_eq_mark_left hw huw.1 huw.2.symm] at h
      exact h
    · apply hdistinct v w hvv.1 hww.1 hu.2.1 hw.2.1 hvw
      rw [edgeLabel_eq_mark_right hu hvv.1 hvv.2.symm,
        edgeLabel_eq_mark_right hw hww.1 hww.2.symm] at h
      exact h

theorem present_append_singleton_iff {T : Tree} {v : Address} (hv : Present T v) (j : ℕ) :
    Present T (v ++ [j]) ↔ 1 ≤ j ∧ j ≤ T.val v := by
  induction v generalizing T with
  | nil => simp [degree]
  | cons k u ih =>
      have hk : 1 ≤ k ∧ k ≤ degree T := ⟨hv.1, hv.2.1⟩
      have hchild : Present (child T k) u := hv.2.2
      rw [List.cons_append, present_cons]
      have ih' := ih (T := child T k) hchild
      constructor
      · rintro ⟨-, -, h⟩
        exact ih'.mp h
      · intro h
        exact ⟨hk.1, hk.2, ih'.mpr h⟩

/-! ### Sweep candidates and steps -/

theorem sweepCandidate_eq_of_genuineLabelsDistinct {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {b : Option ℝ} {v w z : Address}
    (hw : SweepCandidate x b v w) (hz : SweepCandidate x b v z) : w = z := by
  apply eq_of_edgeLabel_eq_left hdistinct hw.1.1 hz.1.1
  exact le_antisymm (hw.2 z hz.1) (hz.2 w hw.1)

theorem finite_treeAdjacents {T : Tree} (v : Address) :
    {w | TreeAdjacent T v w}.Finite := by
  classical
  have hsub : {w | TreeAdjacent T v w} ⊆
      {v.dropLast} ∪ ((fun j => v ++ [j]) '' Set.Iic (T.val v)) := by
    intro z hz
    rcases hz.2.2 with hvz | hzv
    · exact Or.inl hvz.2.symm
    · right
      refine ⟨z.getLast hzv.1, ?_, ?_⟩
      · have hz_eq : z = v ++ [z.getLast hzv.1] := by
          calc z = z.dropLast ++ [z.getLast hzv.1] :=
                (List.dropLast_append_getLast hzv.1).symm
            _ = v ++ [z.getLast hzv.1] :=
                congrArg (fun w => w ++ [z.getLast hzv.1]) hzv.2
        have hpres : Present T (v ++ [z.getLast hzv.1]) := hz_eq ▸ hz.2.1
        exact ((present_append_singleton_iff hz.1 _).mp hpres).2
      · have hz_eq : z = v ++ [z.getLast hzv.1] := by
          calc z = z.dropLast ++ [z.getLast hzv.1] :=
                (List.dropLast_append_getLast hzv.1).symm
            _ = v ++ [z.getLast hzv.1] :=
                congrArg (fun w => w ++ [z.getLast hzv.1]) hzv.2
        exact hz_eq.symm
  exact ((Set.finite_singleton v.dropLast).union
    (Set.Finite.image _ (Set.finite_Iic (T.val v)))).subset hsub

theorem exists_sweepCandidate {x : EdgeMarkedTree ℝ} {b : Option ℝ} {v : Address}
    (h : ∃ z, SweepEligible x b v z) : ∃ w, SweepCandidate x b v w := by
  classical
  have hfin : {z | SweepEligible x b v z}.Finite :=
    (finite_treeAdjacents v).subset fun z hz => hz.1
  obtain ⟨z, hz⟩ := h
  have hs : hfin.toFinset.Nonempty := ⟨z, hfin.mem_toFinset.mpr hz⟩
  obtain ⟨w, hw, hmin⟩ := hfin.toFinset.exists_min_image (edgeLabel x v) hs
  refine ⟨w, hfin.mem_toFinset.mp hw, fun y hy => ?_⟩
  exact hmin y (hfin.mem_toFinset.mpr hy)

theorem exists_sweepStep_of_exists_candidate {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {s : Option ℝ × Address}
    (h : ∃ z, SweepEligible x s.1 s.2 z) :
    ∃ t, SweepStep x s t := by
  obtain ⟨w, hw⟩ := exists_sweepCandidate h
  refine ⟨(some (edgeLabel x s.2 w), w), ⟨⟨w, hw, ?_⟩, hw, rfl⟩⟩
  intro z hz
  exact sweepCandidate_eq_of_genuineLabelsDistinct hdistinct hz hw

theorem sweepStep_deterministic {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {s t u : Option ℝ × Address}
    (ht : SweepStep x s t) (hu : SweepStep x s u) : t = u := by
  have heq : t.2 = u.2 :=
    sweepCandidate_eq_of_genuineLabelsDistinct hdistinct ht.2.1 hu.2.1
  apply Prod.ext
  · rw [ht.2.2, hu.2.2, heq]
  · exact heq

theorem sweepStep_eligible {x : EdgeMarkedTree ℝ} {s t : Option ℝ × Address}
    (h : SweepStep x s t) : TreeAdjacent x.1 s.2 t.2 := h.2.1.1.1

theorem sweepStep_present_right {x : EdgeMarkedTree ℝ} {s t : Option ℝ × Address}
    (h : SweepStep x s t) : Present x.1 t.2 := h.2.1.1.1.2.1

theorem sweepStep_present_left {x : EdgeMarkedTree ℝ} {s t : Option ℝ × Address}
    (h : SweepStep x s t) : Present x.1 s.2 := h.2.1.1.1.1

theorem sweepStep_bound_eq {x : EdgeMarkedTree ℝ} {s t : Option ℝ × Address}
    (h : SweepStep x s t) : t.1 = some (edgeLabel x s.2 t.2) := h.2.2

theorem sweepStep_strict {x : EdgeMarkedTree ℝ} {s t : Option ℝ × Address}
    (h : SweepStep x s t) : s.1 < some (edgeLabel x s.2 t.2) := by
  cases hb : s.1 with
  | none => simp
  | some r =>
      have hr : r < edgeLabel x s.2 t.2 := h.2.1.1.2 r hb
      simp only [Option.some_lt_some]
      exact hr

/-! ### Uniqueness of Find/OFind reachability -/

theorem reflTransGen_terminal_eq {α : Type*} {r : α → α → Prop}
    (hdet : ∀ {a b c}, r a b → r a c → b = c) {a b c : α}
    (hab : Relation.ReflTransGen r a b) (hac : Relation.ReflTransGen r a c)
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
      · have hde : d = e := hdet had hae
        subst e
        exact ih hec hc

theorem findReaches_unique_of_genuineLabelsDistinct {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {v w z : Address}
    (hw : FindReaches x v w) (hz : FindReaches x v z) : w = z := by
  rw [findReaches_iff] at hw hz
  obtain ⟨b, hb, _, hbterm⟩ := hw
  obtain ⟨c, hc, _, hcterm⟩ := hz
  have hbnext : ∀ t, ¬ (fun s t : Option ℝ × Address =>
      (∃! z, SweepCandidate x s.1 s.2 z) ∧ SweepCandidate x s.1 s.2 t.2 ∧
        t.1 = some (edgeLabel x s.2 t.2)) (b, w) t := by
    intro t ht
    exact hbterm t.2 ht.2.1.1
  have hcnext : ∀ t, ¬ (fun s t : Option ℝ × Address =>
      (∃! z, SweepCandidate x s.1 s.2 z) ∧ SweepCandidate x s.1 s.2 t.2 ∧
        t.1 = some (edgeLabel x s.2 t.2)) (c, z) t := by
    intro t ht
    exact hcterm t.2 ht.2.1.1
  have heq := reflTransGen_terminal_eq
    (r := fun s t : Option ℝ × Address =>
      (∃! z, SweepCandidate x s.1 s.2 z) ∧ SweepCandidate x s.1 s.2 t.2 ∧
        t.1 = some (edgeLabel x s.2 t.2))
    (fun ht hu => sweepStep_deterministic hdistinct ht hu) hb hc hbnext hcnext
  exact congrArg Prod.snd heq

theorem findReaches_existsUnique_of_genuineLabelsDistinct {x : EdgeMarkedTree ℝ}
    (hI : NoInfiniteIncreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {v : Address} (hv : Present x.1 v) : ∃! w, FindReaches x v w := by
  obtain ⟨w, hw⟩ := exists_findReaches_of_noInfiniteIncreasingPath x hI hdistinct hv
  exact ⟨w, hw, fun z hz => findReaches_unique_of_genuineLabelsDistinct hdistinct hz hw⟩

theorem ofindReaches_unique_of_genuineLabelsDistinct {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {v w z : Address}
    (hw : OFindReaches x v w) (hz : OFindReaches x v z) : w = z := by
  rw [ofindReaches_iff] at hw hz
  obtain ⟨b, hb, _, hbterm⟩ := hw
  obtain ⟨c, hc, _, hcterm⟩ := hz
  have hbnext : ∀ t, ¬ (fun s t : Option ℝ × Address =>
      (∃! z, (TreeAdjacent x.1 s.2 z ∧ ∀ r, s.1 = some r → edgeLabel x s.2 z < r) ∧
        ∀ y, (TreeAdjacent x.1 s.2 y ∧ ∀ r, s.1 = some r → edgeLabel x s.2 y < r) →
          edgeLabel x s.2 y ≤ edgeLabel x s.2 z) ∧
      ((TreeAdjacent x.1 s.2 t.2 ∧ ∀ r, s.1 = some r → edgeLabel x s.2 t.2 < r) ∧
        ∀ y, (TreeAdjacent x.1 s.2 y ∧ ∀ r, s.1 = some r → edgeLabel x s.2 y < r) →
          edgeLabel x s.2 y ≤ edgeLabel x s.2 t.2) ∧
      t.1 = some (edgeLabel x s.2 t.2)) (b, w) t := by
    intro t ht
    exact hbterm t.2 ht.2.1.1
  have hcnext : ∀ t, ¬ (fun s t : Option ℝ × Address =>
      (∃! z, (TreeAdjacent x.1 s.2 z ∧ ∀ r, s.1 = some r → edgeLabel x s.2 z < r) ∧
        ∀ y, (TreeAdjacent x.1 s.2 y ∧ ∀ r, s.1 = some r → edgeLabel x s.2 y < r) →
          edgeLabel x s.2 y ≤ edgeLabel x s.2 z) ∧
      ((TreeAdjacent x.1 s.2 t.2 ∧ ∀ r, s.1 = some r → edgeLabel x s.2 t.2 < r) ∧
        ∀ y, (TreeAdjacent x.1 s.2 y ∧ ∀ r, s.1 = some r → edgeLabel x s.2 y < r) →
          edgeLabel x s.2 y ≤ edgeLabel x s.2 t.2) ∧
      t.1 = some (edgeLabel x s.2 t.2)) (c, z) t := by
    intro t ht
    exact hcterm t.2 ht.2.1.1
  have hdet : ∀ {a b c : Option ℝ × Address},
      (fun s t : Option ℝ × Address =>
        (∃! z, (TreeAdjacent x.1 s.2 z ∧ ∀ r, s.1 = some r → edgeLabel x s.2 z < r) ∧
          ∀ y, (TreeAdjacent x.1 s.2 y ∧ ∀ r, s.1 = some r → edgeLabel x s.2 y < r) →
            edgeLabel x s.2 y ≤ edgeLabel x s.2 z) ∧
        ((TreeAdjacent x.1 s.2 t.2 ∧ ∀ r, s.1 = some r → edgeLabel x s.2 t.2 < r) ∧
          ∀ y, (TreeAdjacent x.1 s.2 y ∧ ∀ r, s.1 = some r → edgeLabel x s.2 y < r) →
            edgeLabel x s.2 y ≤ edgeLabel x s.2 t.2) ∧
        t.1 = some (edgeLabel x s.2 t.2)) a b →
      (fun s t : Option ℝ × Address =>
        (∃! z, (TreeAdjacent x.1 s.2 z ∧ ∀ r, s.1 = some r → edgeLabel x s.2 z < r) ∧
          ∀ y, (TreeAdjacent x.1 s.2 y ∧ ∀ r, s.1 = some r → edgeLabel x s.2 y < r) →
            edgeLabel x s.2 y ≤ edgeLabel x s.2 z) ∧
        ((TreeAdjacent x.1 s.2 t.2 ∧ ∀ r, s.1 = some r → edgeLabel x s.2 t.2 < r) ∧
          ∀ y, (TreeAdjacent x.1 s.2 y ∧ ∀ r, s.1 = some r → edgeLabel x s.2 y < r) →
            edgeLabel x s.2 y ≤ edgeLabel x s.2 t.2) ∧
        t.1 = some (edgeLabel x s.2 t.2)) a c → b = c := by
    intro a b c hb hc
    have heq : b.2 = c.2 := by
      apply eq_of_edgeLabel_eq_left hdistinct hb.2.1.1.1 hc.2.1.1.1
      exact le_antisymm (hc.2.1.2 b.2 hb.2.1.1) (hb.2.1.2 c.2 hc.2.1.1)
    apply Prod.ext
    · rw [hb.2.2, hc.2.2, heq]
    · exact heq
  have heq := reflTransGen_terminal_eq (r := fun s t : Option ℝ × Address =>
      (∃! z, (TreeAdjacent x.1 s.2 z ∧ ∀ r, s.1 = some r → edgeLabel x s.2 z < r) ∧
        ∀ y, (TreeAdjacent x.1 s.2 y ∧ ∀ r, s.1 = some r → edgeLabel x s.2 y < r) →
          edgeLabel x s.2 y ≤ edgeLabel x s.2 z) ∧
      ((TreeAdjacent x.1 s.2 t.2 ∧ ∀ r, s.1 = some r → edgeLabel x s.2 t.2 < r) ∧
        ∀ y, (TreeAdjacent x.1 s.2 y ∧ ∀ r, s.1 = some r → edgeLabel x s.2 y < r) →
          edgeLabel x s.2 y ≤ edgeLabel x s.2 t.2) ∧
      t.1 = some (edgeLabel x s.2 t.2))
    (fun ht hu => hdet ht hu) hb hc hbnext hcnext
  exact congrArg Prod.snd heq

theorem ofindReaches_existsUnique_of_genuineLabelsDistinct {x : EdgeMarkedTree ℝ}
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {v : Address} (hv : Present x.1 v) : ∃! w, OFindReaches x v w := by
  obtain ⟨w, hw⟩ := exists_ofindReaches_of_noInfiniteDecreasingPath x hD hdistinct hv
  exact ⟨w, hw, fun z hz => ofindReaches_unique_of_genuineLabelsDistinct hdistinct hz hw⟩

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Orbit

variable {x : EdgeMarkedTree ℝ}

/-- The `n`-th vertex visited by the forward Find orbit, starting at the root. -/
noncomputable def findOrbit (x : EdgeMarkedTree ℝ) (n : ℕ) : Address := (findStep x)^[n] []

/-- The `n`-th nonpositive vertex visited by the reverse OFind orbit (label `-n`). -/
noncomputable def ofindOrbit (x : EdgeMarkedTree ℝ) (n : ℕ) : Address := (ofindStep x)^[n + 1] []

@[simp] theorem findOrbit_zero (x : EdgeMarkedTree ℝ) : findOrbit x 0 = [] := rfl

@[simp] theorem findOrbit_succ (x : EdgeMarkedTree ℝ) (n : ℕ) :
    findOrbit x (n + 1) = findStep x (findOrbit x n) := by
  simp [findOrbit, Function.iterate_succ_apply']

theorem findOrbit_present (x : EdgeMarkedTree ℝ) (n : ℕ) : Present x.1 (findOrbit x n) := by
  induction n with
  | zero => exact present_nil x.1
  | succ n ih => rw [findOrbit_succ]; exact findStep_present x ih

theorem findStep_iterate_present (x : EdgeMarkedTree ℝ) (n : ℕ) {u : Address}
    (hu : Present x.1 u) : Present x.1 ((findStep x)^[n] u) := by
  induction n generalizing u with
  | zero => exact hu
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih (findStep_present x hu)

theorem ofindStep_iterate_present (x : EdgeMarkedTree ℝ) (n : ℕ) {u : Address}
    (hu : Present x.1 u) : Present x.1 ((ofindStep x)^[n] u) := by
  induction n generalizing u with
  | zero => exact hu
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih (ofindStep_present x hu)

theorem ofindOrbit_present (x : EdgeMarkedTree ℝ) (n : ℕ) : Present x.1 (ofindOrbit x n) := by
  have h : ofindOrbit x n = (ofindStep x)^[n] (ofindStep x []) := by
    simp only [ofindOrbit, Function.iterate_succ_apply]
  rw [h]
  exact ofindStep_iterate_present x n (ofindStep_present x (present_nil x.1))

theorem findStep_injective_on_present (hI : NoInfiniteIncreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {u v : Address}
    (hu : Present x.1 u) (hv : Present x.1 v) (h : findStep x u = findStep x v) : u = v := by
  have hru := findReaches_existsUnique_of_genuineLabelsDistinct hI hdistinct hu
  have hrv := findReaches_existsUnique_of_genuineLabelsDistinct hI hdistinct hv
  rw [← ofindStep_findStep hdistinct (ExistsUnique.exists hru), h]
  exact ofindStep_findStep hdistinct (ExistsUnique.exists hrv)

theorem ofindStep_injective_on_present (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {u v : Address}
    (hu : Present x.1 u) (hv : Present x.1 v) (h : ofindStep x u = ofindStep x v) : u = v := by
  have hru := ofindReaches_existsUnique_of_genuineLabelsDistinct hD hdistinct hu
  have hrv := ofindReaches_existsUnique_of_genuineLabelsDistinct hD hdistinct hv
  rw [← findStep_ofindStep hdistinct (ExistsUnique.exists hru), h]
  exact findStep_ofindStep hdistinct (ExistsUnique.exists hrv)

theorem findStep_iterate_injective {n : ℕ} (hI : NoInfiniteIncreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {u v : Address}
    (hu : Present x.1 u) (hv : Present x.1 v)
    (h : (findStep x)^[n] u = (findStep x)^[n] v) : u = v := by
  induction n generalizing u v with
  | zero => simpa using h
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have hu' : Present x.1 ((findStep x)^[n] u) := findStep_iterate_present x n hu
      have hv' : Present x.1 ((findStep x)^[n] v) := findStep_iterate_present x n hv
      exact ih hu hv (findStep_injective_on_present hI hdistinct hu' hv' h)

theorem ofindStep_iterate_injective {n : ℕ} (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {u v : Address}
    (hu : Present x.1 u) (hv : Present x.1 v)
    (h : (ofindStep x)^[n] u = (ofindStep x)^[n] v) : u = v := by
  induction n generalizing u v with
  | zero => simpa using h
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have hu' : Present x.1 ((ofindStep x)^[n] u) := ofindStep_iterate_present x n hu
      have hv' : Present x.1 ((ofindStep x)^[n] v) := ofindStep_iterate_present x n hv
      exact ih hu hv (ofindStep_injective_on_present hD hdistinct hu' hv' h)

theorem findLabelInfty_findOrbit_of_first {k : ℕ}
    (hfirst : ∀ i < k, findOrbit x i ≠ findOrbit x k) :
    findLabelInfty x (findOrbit x k) = some ((k : ℤ) + 1) := by
  have h : ∃ i, (findStep x)^[i] [] = findOrbit x k := ⟨k, rfl⟩
  have hmin : Nat.find h = k := by
    apply le_antisymm
    · exact Nat.find_min' h rfl
    · by_contra hlt
      have hlt' : Nat.find h < k := by omega
      exact hfirst (Nat.find h) hlt' (Nat.find_spec h)
  unfold findLabelInfty
  rw [dite_eq_left h]
  simp only [Option.some.injEq]
  rw [hmin]

theorem ofindLabelInfty_ofindOrbit_of_first {k : ℕ}
    (hfirst : ∀ i < k, ofindOrbit x i ≠ ofindOrbit x k) :
    ofindLabelInfty x (ofindOrbit x k) = some (-(k : ℤ)) := by
  have h : ∃ i, (ofindStep x)^[i + 1] [] = ofindOrbit x k := ⟨k, rfl⟩
  have hmin : Nat.find h = k := by
    apply le_antisymm
    · exact Nat.find_min' h rfl
    · by_contra hlt
      have hlt' : Nat.find h < k := by omega
      exact hfirst (Nat.find h) hlt' (Nat.find_spec h)
  unfold ofindLabelInfty
  rw [dite_eq_left h]
  simp only [Option.some.injEq]
  rw [hmin]

theorem findLabelInfty_eq_none_of_not_findOrbit {u : Address}
    (h : ∀ i, findOrbit x i ≠ u) : findLabelInfty x u = none := by
  have hn : ¬∃ i, (findStep x)^[i] [] = u := by
    rintro ⟨i, hi⟩
    exact h i hi
  unfold findLabelInfty
  rw [dite_eq_right hn]

theorem ofindLabelInfty_eq_none_of_not_ofindOrbit {u : Address}
    (h : ∀ i, ofindOrbit x i ≠ u) : ofindLabelInfty x u = none := by
  have hn : ¬∃ i, (ofindStep x)^[i + 1] [] = u := by
    rintro ⟨i, hi⟩
    exact h i hi
  unfold ofindLabelInfty
  rw [dite_eq_right hn]

end Orbit

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Orbit

variable {x : EdgeMarkedTree ℝ}

theorem findOrbit_add (i j : ℕ) : (findStep x)^[i] (findOrbit x j) = findOrbit x (i + j) := by
  simp only [findOrbit, ← Function.iterate_add_apply]

theorem ofindOrbit_add (i j : ℕ) :
    (ofindStep x)^[i] (ofindOrbit x j) = ofindOrbit x (i + j) := by
  simp only [ofindOrbit, ← Function.iterate_add_apply]
  congr 1

theorem findOrbit_eq_nil_of_eq {i j : ℕ} (hij : i ≤ j) (h : findOrbit x i = findOrbit x j)
    (hI : NoInfiniteIncreasingPath x) (hdistinct : GenuineLabelsDistinct x) :
    findOrbit x (j - i) = [] := by
  have h' : (findStep x)^[i] (findOrbit x (j - i)) = (findStep x)^[i] [] := by
    rw [findOrbit_add, Nat.add_sub_of_le hij, ← h]
    rfl
  exact findStep_iterate_injective (n := i) hI hdistinct
    (findOrbit_present x (j - i)) (present_nil x.1) h'

theorem ofindOrbit_eq_zero_of_eq {i j : ℕ} (hij : i ≤ j)
    (h : ofindOrbit x i = ofindOrbit x j)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) :
    ofindOrbit x (j - i) = ofindOrbit x 0 := by
  have h' : (ofindStep x)^[i] (ofindOrbit x (j - i)) =
      (ofindStep x)^[i] (ofindOrbit x 0) := by
    rw [ofindOrbit_add, Nat.add_sub_of_le hij, ← h]
    simp [ofindOrbit, Function.iterate_succ_apply]
  exact ofindStep_iterate_injective (n := i) hD hdistinct
    (ofindOrbit_present x (j - i)) (ofindOrbit_present x 0) h'

theorem findLabelInfty_eq_none_of_ofindLabelInfty_ne_none (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {u : Address} (hu : Present x.1 u)
    (ho : ofindLabelInfty x u ≠ none) : findLabelInfty x u = none := by
  obtain ⟨z, hz, -⟩ := findOFindInfty_label_exists_unique x hone hI hD hdistinct hu
  rcases hz with ⟨hf, ho'⟩ | ⟨hf, ho'⟩
  · exact (ho ho').elim
  · exact hf

theorem ofindLabelInfty_eq_none_of_findLabelInfty_ne_none (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {u : Address} (hu : Present x.1 u)
    (hf : findLabelInfty x u ≠ none) : ofindLabelInfty x u = none := by
  obtain ⟨z, hz, -⟩ := findOFindInfty_label_exists_unique x hone hI hD hdistinct hu
  rcases hz with ⟨hf', ho⟩ | ⟨hn, -⟩
  · exact ho
  · exact absurd (hn ▸ rfl) hf

theorem findLabelInfty_ne_none_of_mem_findOrbit {u : Address} (h : ∃ i, findOrbit x i = u) :
    findLabelInfty x u ≠ none := by
  obtain ⟨i, rfl⟩ := h
  unfold findLabelInfty
  rw [dite_eq_left ⟨i, rfl⟩]
  exact Option.some_ne_none _

theorem ofindLabelInfty_ne_none_of_mem_ofindOrbit {u : Address}
    (h : ∃ i, ofindOrbit x i = u) : ofindLabelInfty x u ≠ none := by
  obtain ⟨i, rfl⟩ := h
  unfold ofindLabelInfty
  rw [dite_eq_left ⟨i, rfl⟩]
  exact Option.some_ne_none _

theorem findLabelInfty_nil : findLabelInfty x [] = some 1 := by
  have h : ∃ i, (findStep x)^[i] [] = ([] : Address) := ⟨0, rfl⟩
  have hmin : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h rfl)
  unfold findLabelInfty
  rw [dite_eq_left h]
  simp [hmin]

theorem ofindLabelInfty_ofindStep_nil : ofindLabelInfty x (ofindStep x []) = some 0 := by
  have h : ∃ i, (ofindStep x)^[i + 1] [] = ofindStep x [] := ⟨0, rfl⟩
  have hmin : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h rfl)
  unfold ofindLabelInfty
  rw [dite_eq_left h]
  simp

theorem findOrbit_injective (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) :
    Function.Injective (findOrbit x) := by
  intro i j hij
  by_contra hne
  have hex : ∃ k, 0 < k ∧ findOrbit x k = [] := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j - i, by omega, findOrbit_eq_nil_of_eq (by omega) hij hI hdistinct⟩
    · exact ⟨i - j, by omega, findOrbit_eq_nil_of_eq (by omega) hij.symm hI hdistinct⟩
  let k := Nat.find hex
  have hkpos : 0 < k := (Nat.find_spec hex).1
  have hknil : findOrbit x k = [] := (Nat.find_spec hex).2
  let m := k - 1
  have hm_succ : m + 1 = k := by omega
  have hstep1 : findStep x (findOrbit x m) = [] := by
    rw [← findOrbit_succ, hm_succ, hknil]
  have hstep2 : findStep x (ofindStep x []) = [] := by
    have hru := ofindReaches_existsUnique_of_genuineLabelsDistinct hD hdistinct
      (present_nil x.1)
    exact findStep_ofindStep hdistinct (ExistsUnique.exists hru)
  have heq : findOrbit x m = ofindStep x [] :=
    findStep_injective_on_present hI hdistinct (findOrbit_present x m)
      (ofindStep_present x (present_nil x.1)) (hstep1.trans hstep2.symm)
  have hf : findLabelInfty x (ofindStep x []) ≠ none := by
    rw [← heq]
    exact findLabelInfty_ne_none_of_mem_findOrbit ⟨m, rfl⟩
  have ho := ofindLabelInfty_ofindStep_nil (x := x)
  have hfn : findLabelInfty x (ofindStep x []) = none :=
    findLabelInfty_eq_none_of_ofindLabelInfty_ne_none hone hI hD hdistinct
      (ofindStep_present x (present_nil x.1)) (by rw [ho]; exact Option.some_ne_none _)
  exact hf hfn

theorem ofindOrbit_injective (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) :
    Function.Injective (ofindOrbit x) := by
  intro i j hij
  by_contra hne
  have hex : ∃ k, 0 < k ∧ ofindOrbit x k = ofindOrbit x 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j - i, by omega, ofindOrbit_eq_zero_of_eq (by omega) hij hD hdistinct⟩
    · exact ⟨i - j, by omega, ofindOrbit_eq_zero_of_eq (by omega) hij.symm hD hdistinct⟩
  let k := Nat.find hex
  have hkpos : 0 < k := (Nat.find_spec hex).1
  have hkeq : ofindOrbit x k = ofindOrbit x 0 := (Nat.find_spec hex).2
  let m := k - 1
  have hm_succ : m + 1 = k := by omega
  have hstep1 : ofindStep x (ofindOrbit x m) = ofindStep x [] := by
    have h1 : ofindOrbit x k = ofindStep x (ofindOrbit x m) := by
      simp only [ofindOrbit, ← Function.iterate_succ_apply']
      congr 1
      omega
    have h2 : ofindOrbit x 0 = ofindStep x [] := rfl
    rw [← h1, hkeq, h2]
  have heq : ofindOrbit x m = [] :=
    ofindStep_injective_on_present hD hdistinct (ofindOrbit_present x m)
      (present_nil x.1) hstep1
  have ho : ofindLabelInfty x [] ≠ none := by
    rw [← heq]
    exact ofindLabelInfty_ne_none_of_mem_ofindOrbit ⟨m, rfl⟩
  have hf := findLabelInfty_nil (x := x)
  have hfn : ofindLabelInfty x [] = none :=
    ofindLabelInfty_eq_none_of_findLabelInfty_ne_none hone hI hD hdistinct
      (present_nil x.1) (by rw [hf]; exact Option.some_ne_none _)
  exact ho hfn

end Orbit

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Orbit

variable {x : EdgeMarkedTree ℝ}

theorem findOrbit_eq_labelledVertex_of_pos (i : ℤ) (hi : 1 ≤ i) :
    findOrbit x (i - 1).toNat = labelledVertex x i := by
  unfold labelledVertex
  rw [ite_eq_left hi]
  rfl

theorem ofindOrbit_eq_labelledVertex_of_nonpos (i : ℤ) (hi : i ≤ 0) :
    ofindOrbit x (-i).toNat = labelledVertex x i := by
  unfold labelledVertex
  rw [ite_eq_right (by omega : ¬ (1 ≤ i))]
  have h : (1 - i).toNat = (-i).toNat + 1 := by omega
  rw [h]
  rfl

theorem labelledVertex_present (i : ℤ) : Present x.1 (labelledVertex x i) := by
  by_cases hi : 1 ≤ i
  · rw [← findOrbit_eq_labelledVertex_of_pos i hi]
    exact findOrbit_present x _
  · have hi' : i ≤ 0 := by omega
    rw [← ofindOrbit_eq_labelledVertex_of_nonpos i hi']
    exact ofindOrbit_present x _

theorem findLabelInfty_labelledVertex_of_pos (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {i : ℤ} (hi : 1 ≤ i) :
    findLabelInfty x (labelledVertex x i) = some i := by
  rw [← findOrbit_eq_labelledVertex_of_pos i hi]
  have hinj := findOrbit_injective (x := x) hone hI hD hdistinct
  have hfirst : ∀ j < (i - 1).toNat, findOrbit x j ≠ findOrbit x (i - 1).toNat := by
    intro j hj h
    exact (Nat.ne_of_lt hj) (hinj h)
  rw [findLabelInfty_findOrbit_of_first hfirst]
  congr 2
  have hk : (((i - 1).toNat : ℕ) : ℤ) = i - 1 := by
    rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem ofindLabelInfty_labelledVertex_of_nonpos (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {i : ℤ} (hi : i ≤ 0) :
    ofindLabelInfty x (labelledVertex x i) = some i := by
  rw [← ofindOrbit_eq_labelledVertex_of_nonpos i hi]
  have hinj := ofindOrbit_injective (x := x) hone hI hD hdistinct
  have hfirst : ∀ j < (-i).toNat, ofindOrbit x j ≠ ofindOrbit x (-i).toNat := by
    intro j hj h
    exact (Nat.ne_of_lt hj) (hinj h)
  rw [ofindLabelInfty_ofindOrbit_of_first hfirst]
  congr 2
  have hk : (((-i).toNat : ℕ) : ℤ) = -i := by
    rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem findOFindLabelInfty_labelledVertex (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) (i : ℤ) :
    findOFindLabelInfty x (labelledVertex x i) = some i := by
  by_cases hi : 1 ≤ i
  · have hf := findLabelInfty_labelledVertex_of_pos hone hI hD hdistinct hi
    unfold findOFindLabelInfty
    rw [hf]
    rfl
  · have hi' : i ≤ 0 := by omega
    have ho := ofindLabelInfty_labelledVertex_of_nonpos hone hI hD hdistinct hi'
    have hf : findLabelInfty x (labelledVertex x i) = none :=
      findLabelInfty_eq_none_of_ofindLabelInfty_ne_none hone hI hD hdistinct
        (labelledVertex_present i) (by rw [ho]; exact Option.some_ne_none _)
    unfold findOFindLabelInfty
    rw [hf, ho]
    rfl

theorem labelledVertex_injective (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) :
    Function.Injective (labelledVertex x) := by
  intro i j hij
  have hi := findOFindLabelInfty_labelledVertex hone hI hD hdistinct i
  have hj := findOFindLabelInfty_labelledVertex hone hI hD hdistinct j
  rw [hij] at hi
  exact Option.some.inj (hi.symm.trans hj)

theorem exists_findOrbit_of_findLabelInfty_eq_some {u : Address} {z : ℤ}
    (h : findLabelInfty x u = some z) :
    ∃ k, findOrbit x k = u ∧ z = (k : ℤ) + 1 := by
  by_cases hx : ∃ i, (findStep x)^[i] [] = u
  · unfold findLabelInfty at h
    rw [dite_eq_left hx] at h
    injection h with hz
    exact ⟨Nat.find hx, Nat.find_spec hx, hz.symm⟩
  · unfold findLabelInfty at h
    rw [dite_eq_right hx] at h
    cases h

theorem exists_ofindOrbit_of_ofindLabelInfty_eq_some {u : Address} {z : ℤ}
    (h : ofindLabelInfty x u = some z) :
    ∃ k, ofindOrbit x k = u ∧ z = -(k : ℤ) := by
  by_cases hx : ∃ i, (ofindStep x)^[i + 1] [] = u
  · unfold ofindLabelInfty at h
    rw [dite_eq_left hx] at h
    injection h with hz
    exact ⟨Nat.find hx, Nat.find_spec hx, hz.symm⟩
  · unfold ofindLabelInfty at h
    rw [dite_eq_right hx] at h
    cases h

theorem eq_labelledVertex_of_findOFindLabelInfty_eq_some {u : Address} {i : ℤ}
    (h : findOFindLabelInfty x u = some i) : u = labelledVertex x i := by
  unfold findOFindLabelInfty at h
  cases hf : findLabelInfty x u with
  | some z =>
      rw [hf] at h
      injection h with hzi
      obtain ⟨k, hk, hzk⟩ := exists_findOrbit_of_findLabelInfty_eq_some hf
      have hz : z = (k : ℤ) + 1 := hzk
      have hpos : 1 ≤ z := by omega
      have hk' : (z - 1).toNat = k := by omega
      rw [← hk, ← hzi, ← findOrbit_eq_labelledVertex_of_pos z hpos]
      congr 1
      exact hk'.symm
  | none =>
      rw [hf] at h
      obtain ⟨k, hk, hik⟩ := exists_ofindOrbit_of_ofindLabelInfty_eq_some h
      have hi : i = -(k : ℤ) := hik
      have hnpos : i ≤ 0 := by omega
      rw [← hk, ← ofindOrbit_eq_labelledVertex_of_nonpos i hnpos]
      congr 1
      omega

theorem exists_labelledVertex_eq (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {u : Address} (hu : Present x.1 u) :
    ∃ i : ℤ, labelledVertex x i = u := by
  obtain ⟨z, hz, -⟩ := findOFindInfty_label_exists_unique x hone hI hD hdistinct hu
  rcases hz with ⟨hf, ho⟩ | ⟨hf, ho⟩
  · have h0 : findOFindLabelInfty x u = some z := by
      simp [findOFindLabelInfty, hf]
    exact ⟨z, (eq_labelledVertex_of_findOFindLabelInfty_eq_some h0).symm⟩
  · have h0 : findOFindLabelInfty x u = some z := by
      simp [findOFindLabelInfty, hf, ho]
    exact ⟨z, (eq_labelledVertex_of_findOFindLabelInfty_eq_some h0).symm⟩

end Orbit

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

variable {x : EdgeMarkedTree ℝ}

theorem sweepAtFrom_exists_of_chain
    {s0 s : Option ℝ × Address}
    (hchain : Relation.ReflTransGen (SweepStep x) s0 s)
    (hpres0 : Present x.1 s0.2)
    (hterm : ∀ z, ¬ SweepEligible x s.1 s.2 z) (t : ℝ) :
    ∃ b w, Relation.ReflTransGen
        (fun s s' => SweepStep x s s' ∧ edgeLabel x s.2 s'.2 ≤ t)
        s0 (b, w) ∧ Present x.1 w ∧
      ∀ z, SweepCandidate x b w z → t < edgeLabel x w z := by
  let r_t : Option ℝ × Address → Option ℝ × Address → Prop :=
    fun s s' => SweepStep x s s' ∧ edgeLabel x s.2 s'.2 ≤ t
  revert hpres0
  refine Relation.ReflTransGen.head_induction_on (motive := fun a _ =>
    Present x.1 a.2 → ∃ b w, Relation.ReflTransGen r_t a (b, w) ∧ Present x.1 w ∧
      ∀ z, SweepCandidate x b w z → t < edgeLabel x w z) hchain ?_ ?_
  · intro hp
    refine ⟨s.1, s.2, Relation.ReflTransGen.refl, hp, ?_⟩
    intro z hz
    exact (hterm z hz.1).elim
  · intro a c hstep hrest ih hp
    have hcand : SweepCandidate x a.1 a.2 c.2 := hstep.2.1
    rcases a with ⟨ba, ua⟩
    rcases c with ⟨bc, wc⟩
    have hw : Present x.1 wc := sweepStep_present_right hstep
    by_cases hle : edgeLabel x ua wc ≤ t
    · obtain ⟨b', w', hchain', hpres', hterm'⟩ := ih hw
      refine ⟨b', w', Relation.ReflTransGen.head ⟨hstep, hle⟩ hchain', hpres', hterm'⟩
    · have hlt : t < edgeLabel x ua wc := by linarith
      refine ⟨ba, ua, Relation.ReflTransGen.refl, hp, ?_⟩
      intro z hz
      obtain ⟨w0, hw0, huniq⟩ := hstep.1
      have hz_eq : z = wc := by
        have h1 : wc = w0 := huniq wc hcand
        have h2 : z = w0 := huniq z hz
        exact h2.trans h1.symm
      rw [hz_eq]
      exact hlt

theorem sweepAt_unique (hdistinct : GenuineLabelsDistinct x) {v : Address} {t : ℝ}
    {w₁ w₂ : Address} (h₁ : SweepAt x v t w₁) (h₂ : SweepAt x v t w₂) : w₁ = w₂ := by
  obtain ⟨b₁, hc₁, _, ht₁⟩ := h₁
  obtain ⟨b₂, hc₂, _, ht₂⟩ := h₂
  have hdet : ∀ {a b c : Option ℝ × Address},
      (fun s s' => SweepStep x s s' ∧ edgeLabel x s.2 s'.2 ≤ t) a b →
      (fun s s' => SweepStep x s s' ∧ edgeLabel x s.2 s'.2 ≤ t) a c → b = c := by
    intro a b c hb hc
    exact sweepStep_deterministic hdistinct hb.1 hc.1
  have hterm₁ : ∀ s', ¬ (fun s s' => SweepStep x s s' ∧ edgeLabel x s.2 s'.2 ≤ t) (b₁, w₁) s' := by
    intro s' hs'
    exact absurd hs'.2 (not_le.mpr (ht₁ s'.2 hs'.1.2.1))
  have hterm₂ : ∀ s', ¬ (fun s s' => SweepStep x s s' ∧ edgeLabel x s.2 s'.2 ≤ t) (b₂, w₂) s' := by
    intro s' hs'
    exact absurd hs'.2 (not_le.mpr (ht₂ s'.2 hs'.1.2.1))
  have heq := reflTransGen_terminal_eq (r := fun s s' => SweepStep x s s' ∧ edgeLabel x s.2 s'.2 ≤ t)
    hdet hc₁ hc₂ hterm₁ hterm₂
  exact congrArg Prod.snd heq

theorem sweepAt_existsUnique (hI : NoInfiniteIncreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {v : Address} (hv : Present x.1 v) (t : ℝ) :
    ∃! w, SweepAt x v t w := by
  obtain ⟨w, hw⟩ := exists_findReaches_of_noInfiniteIncreasingPath x hI hdistinct hv
  rw [findReaches_iff] at hw
  obtain ⟨b, hchain, hpres, hterm⟩ := hw
  obtain ⟨b', w', hchain', hpres', hterm'⟩ :=
    sweepAtFrom_exists_of_chain (s0 := (none, v)) hchain hv hterm t
  refine ⟨w', ⟨b', hchain', hpres', hterm'⟩, fun z hz => ?_⟩
  exact sweepAt_unique hdistinct hz ⟨b', hchain', hpres', hterm'⟩

/-- The unique vertex where the sweep from `v` stands at time `t`. -/
noncomputable def sweepVertex (x : EdgeMarkedTree ℝ) (v : Address) (t : ℝ) : Address :=
  by classical
  exact if h : ∃ w, SweepAt x v t w then Classical.choose h else v

theorem sweepAt_sweepVertex (hI : NoInfiniteIncreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {v : Address} (hv : Present x.1 v) (t : ℝ) :
    SweepAt x v t (sweepVertex x v t) := by
  classical
  have h := sweepAt_existsUnique hI hdistinct hv t
  unfold sweepVertex
  rw [dite_eq_left h.exists]
  exact (Classical.choose_spec h.exists)

theorem eq_sweepVertex_of_sweepAt (hdistinct : GenuineLabelsDistinct x) {v w : Address} {t : ℝ}
    (h : SweepAt x v t w) :
    w = sweepVertex x v t := by
  classical
  by_cases hex : ∃ w, SweepAt x v t w
  · unfold sweepVertex
    rw [dite_eq_left hex]
    exact sweepAt_unique hdistinct h (Classical.choose_spec hex)
  · exact (hex ⟨w, h⟩).elim

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

theorem eventually_eq_right_of_stepFinset {f : ℝ → ℝ} {S : Finset ℝ}
    (hstep : ∀ t₁ t₂, t₁ ≤ t₂ → (∀ r ∈ S, ¬(t₁ < r ∧ r ≤ t₂)) → f t₁ = f t₂)
    (x : ℝ) : ∀ᶠ y in 𝓝[>] x, f y = f x := by
  classical
  let S' := S.filter (fun r => x < r)
  by_cases hne : S'.Nonempty
  · let m := S'.min' hne
    have hm_mem : m ∈ S' := S'.min'_mem hne
    have hm_gt : x < m := (Finset.mem_filter.mp hm_mem).2
    have hmem : Set.Ioo x m ∈ 𝓝[>] x := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio m, Iio_mem_nhds hm_gt, ?_⟩
      intro y hy
      exact ⟨hy.2, hy.1⟩
    filter_upwards [hmem] with y hy
    exact (hstep x y (le_of_lt hy.1) (by
      intro r hr hry
      have hrm : m ≤ r := Finset.min'_le S' r (Finset.mem_filter.mpr ⟨hr, hry.1⟩)
      linarith [hy.2])).symm
  · have hS' : S' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hmem : Set.Ioo x (x + 1) ∈ 𝓝[>] x := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio (x + 1), Iio_mem_nhds (by linarith), ?_⟩
      intro y hy
      exact ⟨hy.2, hy.1⟩
    filter_upwards [hmem] with y hy
    exact (hstep x y (le_of_lt hy.1) (by
      intro r hr hry
      have hmem' : r ∈ S' := Finset.mem_filter.mpr ⟨hr, hry.1⟩
      rw [hS'] at hmem'
      exact Finset.notMem_empty r hmem')).symm

theorem eventually_eq_left_of_stepFinset {f : ℝ → ℝ} {S : Finset ℝ}
    (hstep : ∀ t₁ t₂, t₁ ≤ t₂ → (∀ r ∈ S, ¬(t₁ < r ∧ r ≤ t₂)) → f t₁ = f t₂)
    (x : ℝ) : ∃ l, ∀ᶠ y in 𝓝[<] x, f y = l := by
  classical
  let S' := S.filter (fun r => r < x)
  by_cases hne : S'.Nonempty
  · let m := S'.max' hne
    have hm_mem : m ∈ S' := S'.max'_mem hne
    have hm_lt : m < x := (Finset.mem_filter.mp hm_mem).2
    refine ⟨f m, ?_⟩
    have hmem : Set.Ioo m x ∈ 𝓝[<] x := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Ioi m, isOpen_Ioi.mem_nhds hm_lt, ?_⟩
      intro y hy
      exact ⟨hy.1, hy.2⟩
    filter_upwards [hmem] with y hy
    have hstep' : f m = f y := hstep m y (le_of_lt hy.1) (by
      intro r hr hry
      have hrx : r < x := by linarith [hry.2, hy.2]
      have hrm : r ≤ m := Finset.le_max' S' r (Finset.mem_filter.mpr ⟨hr, hrx⟩)
      linarith [hry.1])
    exact hstep'.symm
  · have hS' : S' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨f (x - 1), ?_⟩
    have hmem : Set.Ioo (x - 1) x ∈ 𝓝[<] x := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      have hx : x ∈ Set.Ioi (x - 1) := by simp
      refine ⟨Set.Ioi (x - 1), isOpen_Ioi.mem_nhds hx, ?_⟩
      intro y hy
      exact ⟨hy.1, hy.2⟩
    filter_upwards [hmem] with y hy
    have hstep' : f (x - 1) = f y := hstep (x - 1) y (le_of_lt hy.1) (by
      intro r hr hry
      have hrx : r < x := by linarith [hry.2, hy.2]
      have hmem' : r ∈ S' := Finset.mem_filter.mpr ⟨hr, hrx⟩
      rw [hS'] at hmem'
      exact Finset.notMem_empty r hmem')
    exact hstep'.symm

theorem isCadlag_of_stepFinset {T : ℝ} {f : ℝ → ℝ} {S : Finset ℝ}
    (hstep : ∀ t₁ t₂, t₁ ≤ t₂ → (∀ r ∈ S, ¬(t₁ < r ∧ r ≤ t₂)) → f t₁ = f t₂) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) T => f t) := by
  constructor
  · intro x
    rw [ContinuousWithinAt]
    have hR := eventually_eq_right_of_stepFinset hstep (x : ℝ)
    have hcoe : Tendsto (fun t : Set.Icc (0 : ℝ) T => (t : ℝ)) (𝓝[>] x) (𝓝[>] (x : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ht
    have hev : (fun t : Set.Icc (0 : ℝ) T => f (x : ℝ)) =ᶠ[𝓝[>] x]
        (fun t : Set.Icc (0 : ℝ) T => f (t : ℝ)) :=
      (hcoe.eventually hR).mono fun t ht => ht.symm
    exact tendsto_const_nhds.congr' hev
  · intro x
    obtain ⟨l, hl⟩ := eventually_eq_left_of_stepFinset hstep (x : ℝ)
    have hcoe : Tendsto (fun t : Set.Icc (0 : ℝ) T => (t : ℝ)) (𝓝[<] x) (𝓝[<] (x : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ht
    have hev : (fun t : Set.Icc (0 : ℝ) T => l) =ᶠ[𝓝[<] x]
        (fun t : Set.Icc (0 : ℝ) T => f (t : ℝ)) :=
      (hcoe.eventually hl).mono fun t ht => ht.symm
    exact ⟨l, tendsto_const_nhds.congr' hev⟩

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

variable {x : EdgeMarkedTree ℝ}

/-- A finite list of successive states of a sweep, starting at `s0` and ending at `sEnd`. -/
def SweepChainFrom (x : EdgeMarkedTree ℝ) (s0 : Option ℝ × Address) :
    List (Option ℝ × Address) → Option ℝ × Address → Prop
  | [], sEnd => sEnd = s0
  | s1 :: L, sEnd => SweepStep x s0 s1 ∧ SweepChainFrom x s1 L sEnd

theorem exists_sweepChainFrom_of_reflTransGen {s0 s : Option ℝ × Address}
    (h : Relation.ReflTransGen (SweepStep x) s0 s) :
    ∃ L, SweepChainFrom x s0 L s := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | @head a c hstep hrest ih =>
      obtain ⟨L, hL⟩ := ih
      exact ⟨c :: L, hstep, hL⟩

theorem exists_sweepChain_to_findStep (hI : NoInfiniteIncreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {v : Address} (hv : Present x.1 v) :
    ∃ (b : Option ℝ) (L : List (Option ℝ × Address)),
      SweepChainFrom x (none, v) L (b, findStep x v) ∧
      ∀ z, ¬ SweepEligible x b (findStep x v) z := by
  have hex := findReaches_existsUnique_of_genuineLabelsDistinct hI hdistinct hv
  have hspec := findStep_spec hex
  rw [findReaches_iff] at hspec
  obtain ⟨b, hchain, hpres, hterm⟩ := hspec
  obtain ⟨L, hL⟩ := exists_sweepChainFrom_of_reflTransGen hchain
  exact ⟨b, L, hL, hterm⟩

/-- State of the sweep at time `t` computed along a finite chain of steps. -/
noncomputable def prefixState (x : EdgeMarkedTree ℝ) (t : ℝ) (s0 : Option ℝ × Address) :
    List (Option ℝ × Address) → Option ℝ × Address
  | [] => s0
  | s1 :: L =>
      if edgeLabel x s0.2 s1.2 ≤ t then prefixState x t s1 L else s0

theorem prefixState_spec {s0 sEnd : Option ℝ × Address} {L : List (Option ℝ × Address)}
    (hL : SweepChainFrom x s0 L sEnd) (hpres : Present x.1 s0.2)
    (hterm : ∀ z, ¬ SweepEligible x sEnd.1 sEnd.2 z) (t : ℝ) :
    let s := prefixState x t s0 L
    Relation.ReflTransGen (fun a b => SweepStep x a b ∧ edgeLabel x a.2 b.2 ≤ t) s0 s ∧
      Present x.1 s.2 ∧ ∀ z, SweepCandidate x s.1 s.2 z → t < edgeLabel x s.2 z := by
  induction L generalizing s0 with
  | nil =>
      have hs0 : sEnd = s0 := hL
      subst hs0
      simp only [prefixState]
      refine ⟨Relation.ReflTransGen.refl, hpres, ?_⟩
      intro z hz
      exact (hterm z hz.1).elim
  | cons s1 L ih =>
      obtain ⟨hstep, hL'⟩ := hL
      have hpres1 : Present x.1 s1.2 := sweepStep_present_right hstep
      simp only [prefixState]
      by_cases hle : edgeLabel x s0.2 s1.2 ≤ t
      · rw [ite_eq_left hle]
        obtain ⟨hchain, hpres', hterm'⟩ := ih hL' hpres1
        exact ⟨Relation.ReflTransGen.head ⟨hstep, hle⟩ hchain, hpres', hterm'⟩
      · rw [ite_eq_right hle]
        refine ⟨Relation.ReflTransGen.refl, hpres, ?_⟩
        intro z hz
        obtain ⟨w0, hw0, huniq⟩ := hstep.1
        have hz_eq : z = s1.2 := by
          have h1 : s1.2 = w0 := huniq s1.2 hstep.2.1
          have h2 : z = w0 := huniq z hz
          exact h2.trans h1.symm
        rw [hz_eq]
        exact lt_of_not_ge hle

theorem sweepAt_prefixState {v : Address} {L : List (Option ℝ × Address)}
    {b_f : Option ℝ} {w_f : Address} (hL : SweepChainFrom x (none, v) L (b_f, w_f))
    (hpres : Present x.1 v)
    (hterm : ∀ z, ¬ SweepEligible x b_f w_f z) (t : ℝ) :
    SweepAt x v t (prefixState x t (none, v) L).2 := by
  obtain ⟨hchain, hpres', hterm'⟩ := prefixState_spec hL hpres hterm t
  exact ⟨(prefixState x t (none, v) L).1, hchain, hpres', hterm'⟩

theorem sweepVertex_eq_prefixState (hdistinct : GenuineLabelsDistinct x)
    {v : Address} (hv : Present x.1 v) {b_f : Option ℝ} {L : List (Option ℝ × Address)}
    (hL : SweepChainFrom x (none, v) L (b_f, findStep x v))
    (hterm : ∀ z, ¬ SweepEligible x b_f (findStep x v) z) (t : ℝ) :
    sweepVertex x v t = (prefixState x t (none, v) L).2 := by
  have h1 : SweepAt x v t (prefixState x t (none, v) L).2 :=
    sweepAt_prefixState hL hv hterm t
  have h2 : SweepAt x v t (sweepVertex x v t) := by
    by_cases hex : ∃ w, SweepAt x v t w
    · unfold sweepVertex
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    · exact (hex ⟨_, h1⟩).elim
  exact (sweepAt_unique hdistinct h1 h2).symm

/-- All edge labels of a chain are larger than `c`. -/
def ChainLabelsGt (x : EdgeMarkedTree ℝ) :
    Option ℝ × Address → List (Option ℝ × Address) → ℝ → Prop
  | _, [], _ => True
  | s0, s1 :: L, c => c < edgeLabel x s0.2 s1.2 ∧ ChainLabelsGt x s1 L c

/-- All edge labels of a chain are at most `c`. -/
def ChainLabelsLe (x : EdgeMarkedTree ℝ) :
    Option ℝ × Address → List (Option ℝ × Address) → ℝ → Prop
  | _, [], _ => True
  | s0, s1 :: L, c => edgeLabel x s0.2 s1.2 ≤ c ∧ ChainLabelsLe x s1 L c

theorem chainLabelsGt_of_treeAdjacent_gt (hpos : ∀ u v, TreeAdjacent x.1 u v → 0 < edgeLabel x u v)
    {s0 sEnd L} (hL : SweepChainFrom x s0 L sEnd) :
    ChainLabelsGt x s0 L 0 := by
  induction L generalizing s0 with
  | nil => trivial
  | cons s1 L ih =>
      obtain ⟨hstep, hL'⟩ := hL
      exact ⟨hpos _ _ (sweepStep_eligible hstep), ih hL'⟩

theorem chainLabelsLe_of_lt_one (hle1 : ∀ u v, TreeAdjacent x.1 u v → edgeLabel x u v ≤ 1)
    {s0 sEnd L} (hL : SweepChainFrom x s0 L sEnd) :
    ChainLabelsLe x s0 L 1 := by
  induction L generalizing s0 with
  | nil => trivial
  | cons s1 L ih =>
      obtain ⟨hstep, hL'⟩ := hL
      exact ⟨hle1 _ _ (sweepStep_eligible hstep), ih hL'⟩

theorem prefixState_eq_self_of_chainLabelsGt {s0 : Option ℝ × Address}
    {L : List (Option ℝ × Address)} {c : ℝ} (hgt : ChainLabelsGt x s0 L c) :
    prefixState x c s0 L = s0 := by
  induction L generalizing s0 with
  | nil => rfl
  | cons s1 L ih =>
      obtain ⟨hlt, hgt'⟩ := hgt
      simp only [prefixState]
      exact ite_eq_right (not_le.mpr hlt)

theorem prefixState_eq_end_of_chainLabelsLe {s0 sEnd : Option ℝ × Address}
    {L : List (Option ℝ × Address)} {c : ℝ}
    (hL : SweepChainFrom x s0 L sEnd) (hle : ChainLabelsLe x s0 L c) :
    prefixState x c s0 L = sEnd := by
  induction L generalizing s0 with
  | nil =>
      exact hL.symm
  | cons s1 L ih =>
      obtain ⟨hstep, hL'⟩ := hL
      obtain ⟨hle1, hle'⟩ := hle
      simp only [prefixState]
      rw [ite_eq_left hle1]
      exact ih hL' hle'

/-- The finite set of edge labels of a chain. -/
noncomputable def ChainLabelSet (x : EdgeMarkedTree ℝ) (s0 : Option ℝ × Address) :
    List (Option ℝ × Address) → Finset ℝ
  | [] => ∅
  | s1 :: L => insert (edgeLabel x s0.2 s1.2) (ChainLabelSet x s1 L)

theorem prefixState_eq_of_no_between {s0 : Option ℝ × Address}
    {L : List (Option ℝ × Address)} {t₁ t₂ : ℝ} (hts : t₁ ≤ t₂)
    (hno : ∀ r ∈ ChainLabelSet x s0 L, ¬ (t₁ < r ∧ r ≤ t₂)) :
    prefixState x t₁ s0 L = prefixState x t₂ s0 L := by
  induction L generalizing s0 with
  | nil => rfl
  | cons s1 L ih =>
      simp only [prefixState]
      by_cases hle : edgeLabel x s0.2 s1.2 ≤ t₁
      · have hle2 : edgeLabel x s0.2 s1.2 ≤ t₂ := le_trans hle hts
        rw [ite_eq_left hle, ite_eq_left hle2]
        exact ih (by
          intro r hr
          exact hno r (Finset.mem_insert_of_mem hr))
      · have hgt1 : t₁ < edgeLabel x s0.2 s1.2 := lt_of_not_ge hle
        have hle2 : ¬ edgeLabel x s0.2 s1.2 ≤ t₂ := by
          intro h
          exact hno _ (Finset.mem_insert_self _ _) ⟨hgt1, h⟩
        rw [ite_eq_right hle, ite_eq_right hle2]

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Orbit

variable {x : EdgeMarkedTree ℝ}

theorem ofindOrbit_succ (n : ℕ) :
    ofindOrbit x (n + 1) = ofindStep x (ofindOrbit x n) := by
  simp only [ofindOrbit, Function.iterate_succ_apply']

theorem findStep_labelledVertex (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) (i : ℤ) :
    findStep x (labelledVertex x i) = labelledVertex x (i + 1) := by
  by_cases hi : 0 < i
  · have h1 : 1 ≤ i := by omega
    have h2 : 1 ≤ i + 1 := by omega
    rw [← findOrbit_eq_labelledVertex_of_pos (x := x) i h1,
      ← findOrbit_eq_labelledVertex_of_pos (x := x) (i + 1) h2,
      ← findOrbit_succ]
    congr 1
    omega
  · have hi' : i ≤ 0 := by omega
    by_cases h0 : i = 0
    · subst i
      have h0' : labelledVertex x 0 = ofindStep x [] := by
        simp [labelledVertex]
      have h1' : labelledVertex x (0 + 1) = [] := by
        unfold labelledVertex
        norm_num
      rw [h0', h1']
      have hru := ofindReaches_existsUnique_of_genuineLabelsDistinct hD hdistinct
        (present_nil x.1)
      rw [findStep_ofindStep hdistinct (ExistsUnique.exists hru)]
    · have hi1 : i + 1 ≤ 0 := by omega
      rw [← ofindOrbit_eq_labelledVertex_of_nonpos (x := x) i hi',
        ← ofindOrbit_eq_labelledVertex_of_nonpos (x := x) (i + 1) hi1]
      have hn : (-i).toNat = (-(i + 1)).toNat + 1 := by omega
      have ho : ofindOrbit x (-i).toNat = ofindStep x (ofindOrbit x (-(i + 1)).toNat) := by
        rw [hn]
        exact ofindOrbit_succ _
      rw [ho]
      have hru := ofindReaches_existsUnique_of_genuineLabelsDistinct hD hdistinct
        (ofindOrbit_present x (-(i + 1)).toNat)
      rw [findStep_ofindStep hdistinct (ExistsUnique.exists hru)]

end Orbit

namespace Sweep

variable {x : EdgeMarkedTree ℝ}

/-- The label of a present vertex under `Find_∞ ∘ OFind_∞` (zero at absent vertices). -/
noncomputable def vertexLabel (x : EdgeMarkedTree ℝ) (w : Address) : ℤ :=
  (findOFindLabelInfty x w).getD 0

theorem findOFindLabelInfty_eq_some_vertexLabel (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) {w : Address} (hw : Present x.1 w) :
    findOFindLabelInfty x w = some (vertexLabel x w) := by
  obtain ⟨z, hz, -⟩ := findOFindInfty_label_exists_unique x hone hI hD hdistinct hw
  unfold vertexLabel
  rcases hz with ⟨hf, ho⟩ | ⟨hf, ho⟩
  · have h : findOFindLabelInfty x w = some z := by simp [findOFindLabelInfty, hf]
    rw [h]
    rfl
  · have h : findOFindLabelInfty x w = some z := by simp [findOFindLabelInfty, hf, ho]
    rw [h]
    rfl

theorem limitTrajectory_eq_vertexLabel (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) (i : ℤ) (t : ℝ) :
    limitTrajectory x i t = vertexLabel x (sweepVertex x (labelledVertex x i) t) := by
  classical
  have hv := Orbit.labelledVertex_present (x := x) i
  have hex := sweepAt_existsUnique hI hdistinct hv t
  have hch : Classical.choose hex.exists = sweepVertex x (labelledVertex x i) t :=
    sweepAt_unique hdistinct (Classical.choose_spec hex.exists)
      (sweepAt_sweepVertex hI hdistinct hv t)
  unfold limitTrajectory
  rw [dite_eq_left hex, hch]
  have hsw : Present x.1 (sweepVertex x (labelledVertex x i) t) := by
    obtain ⟨_, _, hpres, _⟩ := sweepAt_sweepVertex hI hdistinct hv t
    exact hpres
  rw [findOFindLabelInfty_eq_some_vertexLabel hone hI hD hdistinct hsw]
  rfl

theorem limitTrajectory_zero (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    (hpos : ∀ u v, TreeAdjacent x.1 u v → 0 < edgeLabel x u v) (i : ℤ) :
    limitTrajectory x i 0 = i := by
  rw [limitTrajectory_eq_vertexLabel hone hI hD hdistinct]
  obtain ⟨b_f, L, hL, hterm⟩ :=
    exists_sweepChain_to_findStep (x := x) hI hdistinct (Orbit.labelledVertex_present (x := x) i)
  rw [sweepVertex_eq_prefixState hdistinct (Orbit.labelledVertex_present (x := x) i) hL hterm 0]
  have hgt : ChainLabelsGt x (none, labelledVertex x i) L 0 :=
    chainLabelsGt_of_treeAdjacent_gt hpos hL
  have h0 : prefixState x 0 (none, labelledVertex x i) L = (none, labelledVertex x i) :=
    prefixState_eq_self_of_chainLabelsGt hgt
  rw [h0]
  unfold vertexLabel
  rw [Orbit.findOFindLabelInfty_labelledVertex (x := x) hone hI hD hdistinct i]
  rfl

theorem limitTrajectory_one (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    (hle1 : ∀ u v, TreeAdjacent x.1 u v → edgeLabel x u v ≤ 1) (i : ℤ) :
    limitTrajectory x i 1 = i + 1 := by
  rw [limitTrajectory_eq_vertexLabel hone hI hD hdistinct]
  obtain ⟨b_f, L, hL, hterm⟩ :=
    exists_sweepChain_to_findStep (x := x) hI hdistinct (Orbit.labelledVertex_present (x := x) i)
  rw [sweepVertex_eq_prefixState hdistinct (Orbit.labelledVertex_present (x := x) i) hL hterm 1]
  have hle : ChainLabelsLe x (none, labelledVertex x i) L 1 :=
    chainLabelsLe_of_lt_one hle1 hL
  have h1 : prefixState x 1 (none, labelledVertex x i) L = (b_f, findStep x (labelledVertex x i)) :=
    prefixState_eq_end_of_chainLabelsLe hL hle
  rw [h1, Orbit.findStep_labelledVertex hD hdistinct i]
  unfold vertexLabel
  rw [Orbit.findOFindLabelInfty_labelledVertex (x := x) hone hI hD hdistinct (i + 1)]
  rfl

theorem limitTrajectory_stepFinset (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) (i : ℤ) :
    ∃ s : Finset ℝ, ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → (∀ r ∈ s, ¬ (t₁ < r ∧ r ≤ t₂)) →
      limitTrajectory x i t₁ = limitTrajectory x i t₂ := by
  obtain ⟨b_f, L, hL, hterm⟩ :=
    exists_sweepChain_to_findStep (x := x) hI hdistinct (Orbit.labelledVertex_present (x := x) i)
  refine ⟨ChainLabelSet x (none, labelledVertex x i) L, fun t₁ t₂ hts hno => ?_⟩
  have h := prefixState_eq_of_no_between (x := x)
    (s0 := (none, labelledVertex x i)) (L := L) hts hno
  rw [limitTrajectory_eq_vertexLabel hone hI hD hdistinct,
    limitTrajectory_eq_vertexLabel hone hI hD hdistinct,
    sweepVertex_eq_prefixState hdistinct (Orbit.labelledVertex_present (x := x) i) hL hterm t₁,
    sweepVertex_eq_prefixState hdistinct (Orbit.labelledVertex_present (x := x) i) hL hterm t₂,
    h]

theorem limitTrajectory_cadlag (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x) (i : ℤ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (limitTrajectory x i t : ℝ)) := by
  obtain ⟨S, hS⟩ := limitTrajectory_stepFinset hone hI hD hdistinct i
  have hstep : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → (∀ r ∈ S, ¬ (t₁ < r ∧ r ≤ t₂)) →
      (fun t => (limitTrajectory x i t : ℝ)) t₁ = (fun t => (limitTrajectory x i t : ℝ)) t₂ := by
    intro t₁ t₂ hts hno
    exact congrArg (fun z : ℤ => (z : ℝ)) (hS t₁ t₂ hts hno)
  exact isCadlag_of_stepFinset (T := 1) (f := fun t => (limitTrajectory x i t : ℝ)) (S := S) hstep

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11
