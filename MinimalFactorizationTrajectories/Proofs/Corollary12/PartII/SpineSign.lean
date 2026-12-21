/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartII.Branch
public import MinimalFactorizationTrajectories.Proofs.Theorem11

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine Set
open MinimalFactorizationTrajectories.Proofs.Lemma26
open MinimalFactorizationTrajectories.Proofs.Theorem11 (GoodLimitTree)
open MinimalFactorizationTrajectories.Proofs.Theorem11.Orbit
open scoped Function

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

noncomputable section

/-- Descendants in finite branches whose attachment marks exceed the incoming mark at w. -/
def upperBranches (x : EdgeMarkedTree ℝ) (w : Address) : Set Address :=
  {v | Present x.1 v ∧ ∃ c, c ≠ [] ∧ c.dropLast = w ∧ x.2 w < x.2 c ∧ c <+: v}

lemma upperBranches_finite {x : EdgeMarkedTree ℝ} {w : Address}
    (hfin : ∀ c, Present x.1 c → c ≠ [] → c.dropLast = w →
      x.2 w < x.2 c → FiniteVertices (subtree x.1 c)) :
    (upperBranches x w).Finite := by
  let J := {c | TreeAdjacent x.1 w c ∧ c ≠ [] ∧ c.dropLast = w ∧ x.2 w < x.2 c}
  have hJ : J.Finite := (Theorem11.finite_treeAdjacents (T := x.1) w).subset fun _ h => h.1
  have hB : (⋃ c ∈ J, (c ++ ·) '' {v | Present (subtree x.1 c) v}).Finite :=
    hJ.biUnion fun c hc => (hfin c hc.1.2.1 hc.2.1 hc.2.2.1 hc.2.2.2).image _
  apply hB.subset
  rintro v ⟨hv, c, hcn, hcw, hlt, u, rfl⟩
  obtain ⟨hc, hu⟩ := (present_append_iff x.1 c u).mp hv
  have hw : Present x.1 w := hcw ▸ present_dropLast hc
  exact Set.mem_iUnion₂.mpr ⟨c, ⟨⟨hw, hc, Or.inr ⟨hcn, hcw⟩⟩, hcn, hcw, hlt⟩,
      u, hu, rfl⟩

/-- A sweep started inside an upper branch or arriving at w from below cannot leave the
union of w and its upper branches before a fresh sweep starts at w. -/
lemma upperBranches_step {x : EdgeMarkedTree ℝ} {w : Address} (hwn : w ≠ [])
    {s t : Option ℝ × Address} (hst : FindTrans x s t)
    (hs : s.2 ∈ upperBranches x w ∨
      s.2 = w ∧ ∃ b, s.1 = some b ∧ x.2 w ≤ b) :
    t.2 ∈ upperBranches x w ∨
      t.2 = w ∧ ∃ b, t.1 = some b ∧ x.2 w ≤ b := by
  have ha := hst.2.1.1.1
  rcases hs with ⟨_, c, hcn, hcw, hlt, hpre⟩ | ⟨hw, b, hb, hle⟩
  · by_cases ht : c <+: t.2
    · exact Or.inl ⟨ha.2.1, c, hcn, hcw, hlt, ht⟩
    · have hcp : Present x.1 c := by
        obtain ⟨v, hv⟩ := hpre
        exact ((present_append_iff x.1 c v).mp (hv ▸ ha.1)).1
      obtain ⟨he, he'⟩ := x_adj_boundary_inside_out hcp hcn ha.1 ha.2.1 hpre ht ha
      have hm := edgeLabel_eq_of_child ha (by rw [he, he']) (he.symm ▸ hcn)
      exact Or.inr ⟨he'.trans hcw, x.2 c, hst.2.2.trans (congrArg some (hm.trans (congrArg x.2 he))), hlt.le⟩
  · have hlt := hst.2.1.1.2 b hb
    rcases ha.2.2 with ⟨_, hp⟩ | ⟨htn, hp⟩
    · rw [edgeLabel_eq_of_child ha hp.symm (hw.symm ▸ hwn), hw] at hlt
      exact (hlt.not_ge hle).elim
    · have he := edgeLabel_eq_of_parent ha hp.symm htn
      exact Or.inl ⟨ha.2.1, t.2, htn, hp.trans hw, hle.trans_lt (he ▸ hlt), List.prefix_rfl⟩

lemma upperBranches_chain {x : EdgeMarkedTree ℝ} {w : Address} (hwn : w ≠ [])
    {s t : Option ℝ × Address} (hst : Relation.ReflTransGen (FindTrans x) s t)
    (hs : s.2 ∈ upperBranches x w ∨
      s.2 = w ∧ ∃ b, s.1 = some b ∧ x.2 w ≤ b) :
    t.2 ∈ upperBranches x w ∨
      t.2 = w ∧ ∃ b, t.1 = some b ∧ x.2 w ≤ b := by
  induction hst with
  | refl => exact hs
  | tail _ hstep ih => exact upperBranches_step hwn hstep ih

lemma terminal_suffix {α : Type*} {r : α → α → Prop}
    (hu : ∀ {s t u}, r s t → r s u → t = u)
    {s t u : α} (hst : Relation.ReflTransGen r s t) (hsu : Relation.ReflTransGen r s u)
    (ht : ∀ v, ¬ r u v) : Relation.ReflTransGen r t u := by
  induction hst using Relation.ReflTransGen.head_induction_on with
  | refl => exact hsu
  | @head a b hab hbt ih =>
    rcases hsu.cases_head with rfl | ⟨c, hac, hcu⟩
    · exact (ht b hab).elim
    · cases hu hab hac
      exact ih hcu

lemma findOrbit_findReaches {x : EdgeMarkedTree ℝ} (hI : NoInfiniteIncreasingPath x)
    (hd : GenuineLabelsDistinct x) (n : ℕ) :
    FindReaches x (findOrbit x n) (findOrbit x (n + 1)) := by
  rw [findOrbit_succ]
  exact findStep_spec (existsUnique_findReaches hI hd (findOrbit_present x n))

/-- After crossing into w, the orbit must visit w as an endpoint if every higher
branch is finite. Otherwise its injective tail would remain in those branches forever. -/
lemma findOrbit_visits_of_arrival {x : EdgeMarkedTree ℝ} {w : Address}
    (hwn : w ≠ []) (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hd : GenuineLabelsDistinct x)
    (hfin : (upperBranches x w).Finite) {n : ℕ} {b : Option ℝ}
    (hchain : Relation.ReflTransGen (FindTrans x) (none, findOrbit x n) (b, w))
    (hb : ∃ a, b = some a ∧ x.2 w ≤ a) :
    ∃ i, findOrbit x i = w := by
  by_contra! hno
  have htail : ∀ i, findOrbit x (n + 1 + i) ∈ upperBranches x w := by
    intro i
    induction i with
    | zero =>
      obtain ⟨a, ha, _, hz⟩ :=
        (findReaches_iff_findTrans _ _ _).mp (findOrbit_findReaches hI hd n)
      have hs := terminal_suffix (@findTrans_rightUnique x) hchain ha (not_findTrans_of_terminal hz)
      simpa only [Nat.add_zero] using
        (upperBranches_chain hwn hs (Or.inr ⟨rfl, hb⟩)).resolve_right
          (fun h => hno _ h.1)
    | succ i ih =>
      obtain ⟨a, ha, _, _⟩ :=
        (findReaches_iff_findTrans _ _ _).mp (findOrbit_findReaches hI hd (n + 1 + i))
      exact (upperBranches_chain hwn ha (Or.inl ih)).resolve_right (fun h => hno _ h.1)
  let f : ℕ → upperBranches x w := fun i => ⟨_, htail i⟩
  let : Finite (upperBranches x w) := hfin.to_subtype
  exact (not_injective_infinite_finite f) fun i j h => by
    have := findOrbit_injective hone hI hD hd (congrArg Subtype.val h)
    change n + 1 + i = n + 1 + j at this
    omega

lemma outside_first_child_finite {T : Tree} {j : ℕ}
    (hfin : ∀ i, i ≠ j → FiniteVertices (subtree T [i])) :
    {v : Address | Present T v ∧ ¬ [j] <+: v}.Finite := by
  let J := {i | i ≤ degree T ∧ i ≠ j}
  have hJ : J.Finite := (Set.finite_Iic (degree T)).subset fun _ h => h.1
  have hB : (⋃ i ∈ J, (List.cons i) '' {v | Present (subtree T [i]) v}).Finite :=
    hJ.biUnion fun i hi => (hfin i hi.2).image _
  apply ((Set.finite_singleton ([] : Address)).union hB).subset
  rintro (_ | ⟨i, u⟩) ⟨hp, hout⟩
  · exact Or.inl rfl
  · apply Or.inr
    have hu := (present_append_iff T [i] u).mp hp
    have hi : i ∈ J := ⟨by rw [present_cons] at hp; exact hp.2.1, fun h => hout ⟨u, by simp [h]⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hi, u, hu.2, rfl⟩

/-- An orbit must cross into the spine child because the root side of this edge is finite. -/
lemma findOrbit_arrival {x : EdgeMarkedTree ℝ} {w : Address} (hwn : w ≠ [])
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hd : GenuineLabelsDistinct x)
    (hfin : {v : Address | Present x.1 v ∧ ¬ w <+: v}.Finite) :
    ∃ n, Relation.ReflTransGen (FindTrans x) (none, findOrbit x n) (some (x.2 w), w) := by
  classical
  have hex : ∃ i, w <+: findOrbit x i := by
    by_contra! hno
    let f : ℕ → {v : Address | Present x.1 v ∧ ¬ w <+: v} :=
      fun i => ⟨findOrbit x i, findOrbit_present x i, hno i⟩
    let : Finite {v : Address | Present x.1 v ∧ ¬ w <+: v} := hfin.to_subtype
    exact (not_injective_infinite_finite f) fun i j h =>
      findOrbit_injective hone hI hD hd (congrArg Subtype.val h)
  let k := Nat.find hex
  have hk : w <+: findOrbit x k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro he
    apply hwn
    simpa [he, findOrbit] using hk
  let n := k - 1
  have hnk : n + 1 = k := by omega
  have hn : ¬ w <+: findOrbit x n := Nat.find_min hex (by omega)
  obtain ⟨b, hb, _, _⟩ := (findReaches_iff_findTrans _ _ _).mp (findOrbit_findReaches hI hd n)
  rw [hnk] at hb
  obtain ⟨u, v, hu, huv, huu, hvv⟩ :=
    exists_crossing_into (P := fun s : Option ℝ × Address => w <+: s.2) hb hn hk
  have hadj := huv.2.1.1.1
  have hpw : Present x.1 w := by
    obtain ⟨a, ha⟩ := hvv
    exact ((present_append_iff x.1 w a).mp (ha ▸ hadj.2.1)).1
  obtain ⟨hu', hv'⟩ := x_adj_boundary_outside_in hpw hwn hadj.1 hadj.2.1 huu hvv hadj
  have hmark := edgeLabel_eq_of_parent hadj (by rw [hu', hv']) (hv'.symm ▸ hwn)
  have he : v = (some (x.2 w), w) := Prod.ext (huv.2.2.trans (congrArg some (hmark.trans (congrArg x.2 hv')))) hv'
  exact ⟨n, he ▸ hu.tail huv⟩

lemma findEligible_neg_iff {x : EdgeMarkedTree ℝ} {b : Option ℝ} {u v : Address} :
    FindEligible (Theorem11.Sweep.negMarks x) b u v ↔
      TreeAdjacent x.1 u v ∧ ∀ r, b.map Neg.neg = some r → edgeLabel x u v < r := by
  unfold FindEligible
  rw [Theorem11.Sweep.edgeLabel_negMarks]
  cases b <;> simp [Theorem11.Sweep.negMarks]
  intro _
  constructor <;> intro h <;> linarith

lemma ofindReaches_of_findReaches_neg {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : FindReaches (Theorem11.Sweep.negMarks x) u v) : OFindReaches x u v := by
  obtain ⟨b, hb, hv, ht⟩ := (findReaches_iff_findTrans _ _ _).mp h
  rw [ofindReaches_iff]
  dsimp only
  refine ⟨b.map Neg.neg, ?_, hv, fun z hz => ht z (findEligible_neg_iff.mpr hz)⟩
  have hc (b : Option ℝ) (u v : Address) :
      FindCandidate (Theorem11.Sweep.negMarks x) b u v ↔
      (TreeAdjacent x.1 u v ∧ ∀ r, b.map Neg.neg = some r → edgeLabel x u v < r) ∧
        ∀ z, (TreeAdjacent x.1 u z ∧ ∀ r, b.map Neg.neg = some r → edgeLabel x u z < r) →
          edgeLabel x u z ≤ edgeLabel x u v := by
    simp only [FindCandidate, findEligible_neg_iff, Theorem11.Sweep.edgeLabel_negMarks,
      neg_le_neg_iff]
  refine hb.lift (fun s : Option ℝ × Address => (s.1.map Neg.neg, s.2)) ?_
  intro s t hst
  refine ⟨(existsUnique_congr (hc s.1 s.2)).mp hst.1, (hc s.1 s.2 t.2).mp hst.2.1, ?_⟩
  simp [hst.2.2, Theorem11.Sweep.edgeLabel_negMarks]

lemma findStep_neg_eq {x : EdgeMarkedTree ℝ} (hI : NoInfiniteIncreasingPath
    (Theorem11.Sweep.negMarks x)) (hD : NoInfiniteDecreasingPath x)
    (hd : GenuineLabelsDistinct x) (hd' : GenuineLabelsDistinct (Theorem11.Sweep.negMarks x))
    {u : Address} (hu : Present x.1 u) :
    findStep (Theorem11.Sweep.negMarks x) u = ofindStep x u := by
  have hfind := findStep_spec (existsUnique_findReaches hI hd' hu)
  exact (ofindStep_eq (Theorem11.ofindReaches_existsUnique_of_genuineLabelsDistinct hD hd hu)
    (ofindReaches_of_findReaches_neg hfind)).symm

lemma negMarks_noInfiniteIncreasingPath {x : EdgeMarkedTree ℝ}
    (hD : NoInfiniteDecreasingPath x) :
    NoInfiniteIncreasingPath (Theorem11.Sweep.negMarks x) := by
  rintro ⟨p, hp, h⟩
  refine hD ⟨p, hp, fun n => ⟨(h n).1, ?_⟩⟩
  simpa only [Theorem11.Sweep.edgeLabel_negMarks, neg_lt_neg_iff] using (h n).2

lemma negMarks_distinct {x : EdgeMarkedTree ℝ} (hd : GenuineLabelsDistinct x) :
    GenuineLabelsDistinct (Theorem11.Sweep.negMarks x) := by
  intro u v hu hv hpu hpv hne
  exact fun h => hd u v hu hv hpu hpv hne (neg_injective h)

/-- The directions are interchanged by negating every mark. -/
lemma findOrbit_neg_eq_iterate_ofind {x : EdgeMarkedTree ℝ}
    (hD : NoInfiniteDecreasingPath x) (hd : GenuineLabelsDistinct x) (i : ℕ) :
    findOrbit (Theorem11.Sweep.negMarks x) i = (ofindStep x)^[i] [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [findOrbit_succ,
      findStep_neg_eq (negMarks_noInfiniteIncreasingPath hD) hD hd (negMarks_distinct hd)
        (findOrbit_present (Theorem11.Sweep.negMarks x) i), ih, Function.iterate_succ_apply']

lemma upperBranches_finite_firstSpine {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (hf : OffSpineFinite x.1 r) (hs : x.2 [r 0, r 1] ≤ x.2 [r 0]) :
    (upperBranches x [r 0]).Finite := by
  apply upperBranches_finite
  intro c _ hcn hcw hc
  let j := c.getLast hcn
  have he : c = [r 0, j] := by
    calc c = c.dropLast ++ [j] := (List.dropLast_append_getLast hcn).symm
         _ = _ := by rw [hcw]; rfl
  rw [he]
  have hne : j ≠ r 1 := fun h => hc.not_ge (by simpa only [he, h] using hs)
  exact hf 1 j hne

/-- When the second spine mark exceeds the first, the first spine vertex belongs to the
backward orbit and carries a nonpositive label. -/
lemma firstSpine_nonpositive {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (hg : GoodLimitTree x) (hf : OffSpineFinite x.1 r)
    (hs : x.2 [r 0] < x.2 [r 0, r 1]) :
    ∃ i, ofindOrbit x i = [r 0] := by
  let y := Theorem11.Sweep.negMarks x
  obtain ⟨hone, hI, hD, hd, _⟩ := hg
  have hyI : NoInfiniteIncreasingPath y := negMarks_noInfiniteIncreasingPath hD
  have hyD : NoInfiniteDecreasingPath y := Theorem11.Sweep.noInfiniteDecreasingPath_negMarks hI
  have hyd : GenuineLabelsDistinct y := negMarks_distinct hd
  have hroot : {v : Address | Present y.1 v ∧ ¬ [r 0] <+: v}.Finite :=
    outside_first_child_finite (hf 0)
  obtain ⟨n, hn⟩ := findOrbit_arrival (x := y) (w := [r 0]) (by simp) hone hyI hyD hyd hroot
  have hf' : OffSpineFinite y.1 r := hf
  obtain ⟨i, hi⟩ := findOrbit_visits_of_arrival (x := y) (by simp) hone hyI hyD hyd
    (upperBranches_finite_firstSpine (x := y) hf' (neg_le_neg hs.le)) hn ⟨_, rfl, le_rfl⟩
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp [findOrbit] at hi
  refine ⟨i - 1, ?_⟩
  rwa [ofindOrbit, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0),
    ← findOrbit_neg_eq_iterate_ofind hD hd]

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII
