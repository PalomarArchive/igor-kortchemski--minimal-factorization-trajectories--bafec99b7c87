/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.LocalStatistics
public import MinimalFactorizationTrajectories.Proofs.Corollary12.MarkedBranching

/-! # The increasing Find chain in rooted child coordinates -/

@[expose] public section

open MeasureTheory Set BGW.LocallyFinite BGW.Spine

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

/-- The selected child subtree, with the original child-edge label used only as threshold. -/
def markedChild (x : EdgeMarkedTree unitInterval) (i : ℕ) : EdgeMarkedTree unitInterval :=
  (child x.1 i, fun u => x.2 (childMarkAddress i u))

theorem measurable_markedChild (i : ℕ) :
    Measurable (fun x : EdgeMarkedTree unitInterval => markedChild x i) :=
  ((continuous_child i).measurable.comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).comp measurable_snd)

/-- A child wins the first step if its mark is the strict minimum among marks above the
incoming threshold. -/
def childIsChosen (x : EdgeMarkedTree unitInterval) (t : unitInterval) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ degree x.1 ∧ t < x.2 [i] ∧
    ∀ j, 1 ≤ j → j ≤ degree x.1 → j ≠ i → x.2 [j] ≤ t ∨ x.2 [i] < x.2 [j]

/-- Termination of the thresholded Find procedure at a specific relative address. -/
def findPath (x : EdgeMarkedTree unitInterval) (t : unitInterval) : Address → Prop
  | [] => ∀ j, 1 ≤ j → j ≤ degree x.1 → x.2 [j] ≤ t
  | i :: u => childIsChosen x t i ∧ findPath (markedChild x i) (x.2 [i]) u

theorem childIsChosen_unique {x : EdgeMarkedTree unitInterval} {t : unitInterval} {i j : ℕ}
    (hi : childIsChosen x t i) (hj : childIsChosen x t j) : i = j := by
  by_contra hne
  have hij := hi.2.2.2 j hj.1 hj.2.1 (Ne.symm hne)
  have hji := hj.2.2.2 i hi.1 hi.2.1 hne
  exact ((hij.resolve_left (not_le_of_gt hj.2.2.1)).trans
    (hji.resolve_left (not_le_of_gt hi.2.2.1))).false

theorem findPath_unique {x : EdgeMarkedTree unitInterval} {t : unitInterval}
    {u v : Address} (hu : findPath x t u) (hv : findPath x t v) : u = v := by
  induction u generalizing x t v with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v =>
      exact ((not_lt_of_ge (hu j hv.1.1 hv.1.2.1)) hv.1.2.2.1).elim
  | cons i u ih =>
    cases v with
    | nil =>
      exact ((not_lt_of_ge (hv i hu.1.1 hu.1.2.1)) hu.1.2.2.1).elim
    | cons j v =>
      obtain rfl := childIsChosen_unique hu.1 hv.1
      rw [ih hu.2 hv.2]

theorem findPath_present {x : EdgeMarkedTree unitInterval} {t : unitInterval} {u : Address}
    (hu : findPath x t u) : Present x.1 u := by
  induction u generalizing x t with
  | nil => exact present_nil _
  | cons i u ih => exact ⟨hu.1.1, hu.1.2.1, ih hu.2⟩

theorem measurableSet_childIsChosen (i : ℕ) :
    MeasurableSet {p : unitInterval × EdgeMarkedTree unitInterval |
      childIsChosen p.2 p.1 i} := by
  let D : unitInterval × EdgeMarkedTree unitInterval → ℕ := fun p => degree p.2.1
  let L : ℕ → unitInterval × EdgeMarkedTree unitInterval → unitInterval := fun j p => p.2.2 [j]
  have hD : Measurable D := continuous_degree.measurable.comp (measurable_fst.comp measurable_snd)
  have hL (j : ℕ) : Measurable (L j) := (measurable_pi_apply _).comp
    (measurable_snd.comp measurable_snd)
  have he : {p : unitInterval × EdgeMarkedTree unitInterval | childIsChosen p.2 p.1 i} =
      {p | 1 ≤ i} ∩ {p | i ≤ D p} ∩ {p | p.1 < L i p} ∩
        ⋂ j, ({p | 1 ≤ j} ∩ {p | j ≤ D p} ∩ {p | j ≠ i})ᶜ ∪
          ({p | L j p ≤ p.1} ∪ {p | L i p < L j p}) := by
    ext p
    simp only [childIsChosen, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
      D, L]
    grind
  rw [he]
  refine (((MeasurableSet.const _).inter (measurableSet_le measurable_const hD)).inter
    (measurableSet_lt measurable_fst (hL i))).inter (.iInter fun j => ?_)
  exact ((((MeasurableSet.const _).inter (measurableSet_le measurable_const hD)).inter
    (MeasurableSet.const _)).compl).union
    ((measurableSet_le (hL j) measurable_fst).union (measurableSet_lt (hL i) (hL j)))

theorem measurableSet_findPath (u : Address) :
    MeasurableSet {p : unitInterval × EdgeMarkedTree unitInterval | findPath p.2 p.1 u} := by
  induction u with
  | nil =>
    have he : {p : unitInterval × EdgeMarkedTree unitInterval | findPath p.2 p.1 []} =
        ⋂ j, ({p | 1 ≤ j} ∩ {p | j ≤ degree p.2.1})ᶜ ∪ {p | p.2.2 [j] ≤ p.1} := by
      ext p
      simp only [findPath, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff]
      exact forall_congr' fun _ => by tauto
    rw [he]
    exact .iInter fun j => ((MeasurableSet.const _).inter (measurableSet_le measurable_const
      (continuous_degree.measurable.comp (measurable_fst.comp measurable_snd)))).compl.union
      (measurableSet_le ((measurable_pi_apply [j]).comp (measurable_snd.comp measurable_snd))
        measurable_fst)
  | cons i u ih =>
    exact (measurableSet_childIsChosen i).inter (ih.preimage
      (((measurable_pi_apply [i]).comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_markedChild i).comp measurable_snd)))

theorem subtree_child (T : Tree) (u : Address) (i : ℕ) :
    subtree T (u ++ [i]) = child (subtree T u) i := by
  apply Subtype.ext
  funext v
  change T.val ((u ++ [i]) ++ v) = T.val (u ++ i :: v)
  rw [List.append_assoc]
  rfl

/-- Real edge labels attached to the original tree. -/
def realMarked (x : EdgeMarkedTree unitInterval) : EdgeMarkedTree ℝ :=
  (x.1, fun u => (x.2 u : ℝ))

/-- The remaining marked subtree at an address, retaining genuine child marks. -/
def markedBelow (x : EdgeMarkedTree unitInterval) (u : Address) : EdgeMarkedTree unitInterval :=
  (subtree x.1 u, fun v => if v = [] then 0 else x.2 (u ++ v))

/-- Find paths ignore the mark stored at the current root. -/
theorem findPath_congr_rootMark {x y : EdgeMarkedTree unitInterval} (hT : x.1 = y.1)
    (h : ∀ u, u ≠ [] → x.2 u = y.2 u) (t : unitInterval) (w : Address) :
    findPath x t w ↔ findPath y t w := by
  induction w generalizing x y t with
  | nil => simp only [findPath, hT, h _ (List.cons_ne_nil _ _)]
  | cons i w ih =>
    simp only [findPath, childIsChosen, hT, h _ (List.cons_ne_nil _ _)]
    apply and_congr_right'
    exact ih (x := markedChild x i) (y := markedChild y i)
      (congrArg (fun T => child T i) hT)
      (fun u hu => h _ (by cases u <;> simp_all [childMarkAddress])) _

theorem findPath_markedChild_below (x : EdgeMarkedTree unitInterval)
    (u : Address) (i : ℕ) (t : unitInterval) (w : Address) :
    findPath (markedChild (markedBelow x u) i) t w ↔
      findPath (markedBelow x (u ++ [i])) t w := by
  apply findPath_congr_rootMark
  · exact (subtree_child x.1 u i).symm
  · rintro (_ | ⟨a, v⟩) hne
    · exact (hne rfl).elim
    · simp [markedChild, markedBelow, childMarkAddress, List.append_assoc]

/-- The label carried into a non-root vertex in an increasing walk. At the root the
threshold is zero, which agrees with no bound when every genuine mark is positive. -/
def pathThreshold (x : EdgeMarkedTree unitInterval) (u : Address) : unitInterval :=
  if u = [] then 0 else x.2 u

def pathBound (x : EdgeMarkedTree unitInterval) (u : Address) : Option ℝ :=
  if u = [] then none else some (x.2 u : ℝ)

/-- The increasing transition relation used by `findReaches_iff`. -/
def findEligible (x : EdgeMarkedTree ℝ) (s : Option ℝ × Address) (z : Address) : Prop :=
  TreeAdjacent x.1 s.2 z ∧ ∀ r, s.1 = some r → r < edgeLabel x s.2 z

def findCandidate (x : EdgeMarkedTree ℝ) (s : Option ℝ × Address) (z : Address) : Prop :=
  findEligible x s z ∧ ∀ y, findEligible x s y → edgeLabel x s.2 z ≤ edgeLabel x s.2 y

def findTransition (x : EdgeMarkedTree ℝ) (s t : Option ℝ × Address) : Prop :=
  (∃! z, findCandidate x s z) ∧ findCandidate x s t.2 ∧ t.1 = some (edgeLabel x s.2 t.2)

theorem edgeLabel_snoc {x : EdgeMarkedTree ℝ} {u : Address} {j : ℕ}
    (hu : Present x.1 u) (hv : Present x.1 (u ++ [j])) :
    edgeLabel x u (u ++ [j]) = x.2 (u ++ [j]) := by
  have ha : TreeAdjacent x.1 u (u ++ [j]) := ⟨hu, hv, Or.inr ⟨by simp, by simp⟩⟩
  have hn : ¬(u ≠ [] ∧ u ++ [j] = u.dropLast) := by
    rintro ⟨_, he⟩
    have hl := congrArg List.length he
    simp at hl
    omega
  rw [edgeLabel, ite_eq_left ha, ite_eq_right hn]

theorem findEligible_pathBound (x : EdgeMarkedTree unitInterval)
    (hpos : ∀ i, Present x.1 [i] → 0 < x.2 [i]) {u z : Address} (hu : Present x.1 u) :
    findEligible (realMarked x) (pathBound x u, u) z ↔
      ∃ j, z = u ++ [j] ∧ Present x.1 z ∧ pathThreshold x u < x.2 z := by
  constructor
  · rintro ⟨ha, he⟩
    rcases ha.2.2 with ⟨hne, hz⟩ | ⟨hne, hz⟩
    · have hlabel : edgeLabel (realMarked x) u z = (x.2 u : ℝ) := by
        rw [edgeLabel, ite_eq_left ha, ite_eq_left ⟨hne, hz.symm⟩]
        rfl
      have hh := he (x.2 u : ℝ) (by simp [pathBound, hne])
      rw [hlabel] at hh
      exact (lt_irrefl _ hh).elim
    · let j := z.getLast hne
      have hzu : u ++ [j] = z := by
        change z.dropLast = u at hz
        rw [← hz]
        exact List.dropLast_concat_getLast hne
      have hchild : Present x.1 (u ++ [j]) := hzu.symm ▸ ha.2.1
      refine ⟨j, hzu.symm, ha.2.1, ?_⟩
      by_cases hnil : u = []
      · have hp : Present x.1 [j] := by simpa [hnil] using hchild
        simpa [pathThreshold, hnil, ← hzu] using hpos j hp
      · have hh := he (x.2 u : ℝ) (by simp [pathBound, hnil])
        rw [← hzu, edgeLabel_snoc hu hchild] at hh
        simpa [pathThreshold, hnil, hzu, realMarked] using hh
  · rintro ⟨j, rfl, hz, ht⟩
    refine ⟨⟨hu, hz, Or.inr ⟨by simp, by simp⟩⟩, ?_⟩
    intro r hr
    by_cases hnil : u = []
    · simp [pathBound, hnil] at hr
    · have hr' : (x.2 u : ℝ) = r := by simpa [pathBound, hnil] using hr
      rw [← hr', edgeLabel_snoc hu hz]
      simpa [pathThreshold, hnil, realMarked] using ht

theorem findCandidate_childIsChosen (x : EdgeMarkedTree unitInterval)
    (hpos : ∀ i, Present x.1 [i] → 0 < x.2 [i]) (hinj : Function.Injective x.2)
    {u z : Address} (hu : Present x.1 u)
    (hc : findCandidate (realMarked x) (pathBound x u, u) z) :
    ∃ i, z = u ++ [i] ∧ childIsChosen (markedBelow x u) (pathThreshold x u) i := by
  obtain ⟨i, rfl, hv, hi⟩ := (findEligible_pathBound x hpos hu).mp hc.1
  obtain ⟨_, hi₁, hi₂⟩ := (present_snoc_iff _ _ _).mp hv
  refine ⟨i, rfl, hi₁, by simpa [markedBelow, degree, subtree] using hi₂, ?_, ?_⟩
  · simpa [markedBelow] using hi
  · intro j hj₁ hj₂ hji
    have hjp := (present_snoc_iff x.1 u j).mpr ⟨hu, hj₁, by simpa [markedBelow, degree, subtree] using hj₂⟩
    by_cases ht : x.2 (u ++ [j]) ≤ pathThreshold x u
    · exact Or.inl (by simpa [markedBelow] using ht)
    · have hj := (findEligible_pathBound x hpos hu).mpr
        ⟨j, rfl, hjp, lt_of_not_ge ht⟩
      have hle := hc.2 _ hj
      rw [edgeLabel_snoc hu hv, edgeLabel_snoc hu hjp] at hle
      have hne : x.2 (u ++ [i]) ≠ x.2 (u ++ [j]) := by
        intro he
        have h := hinj he
        simp at h
        exact hji h.symm
      change x.2 (u ++ [i]) ≤ x.2 (u ++ [j]) at hle
      exact Or.inr (by simpa [markedBelow] using lt_of_le_of_ne hle hne)

theorem findTransition_rightUnique (x : EdgeMarkedTree ℝ) :
    Relator.RightUnique (findTransition x) := by
  intro s t u ht hu
  have he := ht.1.unique ht.2.1 hu.2.1
  exact Prod.ext (by rw [ht.2.2, hu.2.2, he]) he

theorem findReaches_unique {x : EdgeMarkedTree ℝ} {v : Address}
    (h : ∃ w, FindReaches x v w) : ∃! w, FindReaches x v w := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, hw, fun z hz => ?_⟩
  rw [findReaches_iff] at hw hz
  change ∃ b, Relation.ReflTransGen (findTransition x) (none, v) (b, w) ∧
    Present x.1 w ∧ ∀ t, ¬findEligible x (b, w) t at hw
  change ∃ b, Relation.ReflTransGen (findTransition x) (none, v) (b, z) ∧
    Present x.1 z ∧ ∀ t, ¬findEligible x (b, z) t at hz
  obtain ⟨b, hb, _, hb'⟩ := hw
  obtain ⟨c, hc, _, hc'⟩ := hz
  rcases hb.total_of_right_unique (findTransition_rightUnique x) hc with hr | hr
  · have he := (Relation.reflTransGen_iff_eq
      (fun t ht => hb' t.2 ht.2.1.1)).mp hr
    exact congrArg Prod.snd he
  · have he := (Relation.reflTransGen_iff_eq
      (fun t ht => hc' t.2 ht.2.1.1)).mp hr
    exact (congrArg Prod.snd he).symm

theorem findPath_of_chain (x : EdgeMarkedTree unitInterval)
    (hpos : ∀ i, Present x.1 [i] → 0 < x.2 [i]) (hinj : Function.Injective x.2)
    {s t : Option ℝ × Address}
    (h : Relation.ReflTransGen (findTransition (realMarked x)) s t)
    (htp : Present x.1 t.2) (ht : ∀ z, ¬findEligible (realMarked x) t z)
    (hs : s.1 = pathBound x s.2) :
    ∃ w, t.2 = s.2 ++ w ∧ findPath (markedBelow x s.2) (pathThreshold x s.2) w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[], by simp, fun j hj₁ hj₂ => ?_⟩
    have hp := (present_snoc_iff x.1 t.2 j).mpr
      ⟨htp, hj₁, by simpa [markedBelow, degree, subtree] using hj₂⟩
    apply le_of_not_gt
    intro hn
    obtain ⟨b, u⟩ := t
    change b = pathBound x u at hs
    subst b
    exact ht _ ((findEligible_pathBound x hpos htp).mpr
      ⟨j, rfl, hp, by simpa [markedBelow] using hn⟩)
  | @head s s' hstep _ ih =>
    obtain ⟨b, u⟩ := s
    change b = pathBound x u at hs
    subst b
    have hadj := hstep.2.1.1.1
    have hu : Present x.1 u := hadj.1
    obtain ⟨i, hi, hchoose⟩ := findCandidate_childIsChosen x hpos hinj hu hstep.2.1
    have hv : Present x.1 (u ++ [i]) := hi ▸ hadj.2.1
    have hnext : s'.1 = pathBound x s'.2 := by
      rw [hstep.2.2, hi]
      change some (edgeLabel (realMarked x) u (u ++ [i])) = _
      rw [edgeLabel_snoc hu hv]
      simp [realMarked, pathBound]
    obtain ⟨w, hw, hp⟩ := ih hnext
    refine ⟨i :: w, by simpa [hi, List.append_assoc] using hw, hchoose, ?_⟩
    apply (findPath_markedChild_below x u i _ w).mpr
    simpa [hi, pathThreshold, markedBelow] using hp

/-- The endpoint of BGW's increasing walk satisfies the child-recursive `findPath`
description used for the marked branching calculation. -/
theorem findPath_findStep (x : EdgeMarkedTree unitInterval)
    (hpos : ∀ i, Present x.1 [i] → 0 < x.2 [i]) (hinj : Function.Injective x.2)
    (hI : NoInfiniteIncreasingPath (realMarked x)) :
    findPath x 0 (findStep (realMarked x) []) := by
  have hd : GenuineLabelsDistinct (realMarked x) := by
    intro u v _ _ _ _ hne h
    exact hne (hinj (Subtype.ext h))
  have he := findReaches_unique
    (exists_findReaches_of_noInfiniteIncreasingPath _ hI hd (present_nil x.1))
  have hr := findStep_spec he
  rw [findReaches_iff] at hr
  change ∃ b, Relation.ReflTransGen (findTransition (realMarked x)) (none, [])
      (b, findStep (realMarked x) []) ∧ Present x.1 (findStep (realMarked x) []) ∧
        ∀ z, ¬findEligible (realMarked x) (b, findStep (realMarked x) []) z at hr
  obtain ⟨b, hb, hp, ht⟩ := hr
  obtain ⟨w, hw, hpath⟩ := findPath_of_chain x hpos hinj hb hp ht rfl
  simp only [List.nil_append] at hw
  rw [hw]
  exact (findPath_congr_rootMark (x := markedBelow x []) (y := x) (by
    apply Subtype.ext; rfl) (fun u hu => by simp [markedBelow, hu]) 0 w).mp hpath

end
end MinimalFactorizationTrajectories.Proofs.Corollary12
