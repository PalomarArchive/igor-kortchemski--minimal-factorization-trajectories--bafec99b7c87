/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartII.SpineSign

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine Set
open MinimalFactorizationTrajectories.Proofs.Lemma26
open MinimalFactorizationTrajectories.Proofs.Theorem11 (GoodLimitTree)
open MinimalFactorizationTrajectories.Proofs.Theorem11.Orbit
open MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep
open scoped Function

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartII

noncomputable section

lemma findOrbit_vertexLabel_positive {x : EdgeMarkedTree ℝ} (hg : GoodLimitTree x)
    {v : Address} (hv : ∃ n, findOrbit x n = v) : 1 ≤ vertexLabel x v := by
  obtain ⟨hone, hI, hD, hd, _⟩ := hg
  obtain ⟨n, rfl⟩ := hv
  have he := findLabelInfty_findOrbit_of_first (k := n) (fun i hi =>
    fun h => hi.ne (findOrbit_injective hone hI hD hd h))
  unfold vertexLabel findOFindLabelInfty
  rw [he]
  change 1 ≤ (n : ℤ) + 1
  omega

lemma ofindOrbit_vertexLabel_nonpositive {x : EdgeMarkedTree ℝ} (hg : GoodLimitTree x)
    {v : Address} (hv : ∃ n, ofindOrbit x n = v) : vertexLabel x v ≤ 0 := by
  obtain ⟨hone, hI, hD, hd, _⟩ := hg
  obtain ⟨n, rfl⟩ := hv
  have he := ofindLabelInfty_ofindOrbit_of_first (k := n) (fun i hi =>
    fun h => hi.ne (ofindOrbit_injective hone hI hD hd h))
  have hn := findLabelInfty_eq_none_of_ofindLabelInfty_ne_none hone hI hD hd
    (ofindOrbit_present x n) (by rw [he]; exact Option.some_ne_none _)
  unfold vertexLabel findOFindLabelInfty
  rw [hn, he]
  change -(n : ℤ) ≤ 0
  omega

lemma chain_stays_after_entry {x : EdgeMarkedTree ℝ} {c : Address}
    (hc : Present x.1 c) (hcn : c ≠ []) {s : Option ℝ × Address}
    (hs : Relation.ReflTransGen (FindTrans x) (some (x.2 c), c) s) :
    c <+: s.2 := by
  induction hs with
  | refl => exact List.prefix_rfl
  | @tail u v hu huv ih =>
    by_contra hv
    have ha := huv.2.1.1.1
    obtain ⟨he, he'⟩ := x_adj_boundary_inside_out hc hcn ha.1 ha.2.1 ih hv ha
    have hm := edgeLabel_eq_of_child ha (by rw [he, he']) (he.symm ▸ hcn)
    have hm' : edgeLabel x u.2 v.2 = x.2 c := hm.trans (congrArg x.2 he)
    by_cases h : (some (x.2 c), c) = u
    · have hlt := findTrans_bound_le huv (congrArg Prod.fst h.symm)
      rw [hm'] at hlt
      exact lt_irrefl _ hlt
    · obtain ⟨b, hb, hlt⟩ := chain_bound_some_lt hu rfl h
      have hh := findTrans_bound_le huv hb
      rw [hm'] at hh
      exact hlt.not_gt hh

lemma root_findOrbit_entire_fringe {x : EdgeMarkedTree ℝ} {c : Address}
    (hI : NoInfiniteIncreasingPath x) (hd : GenuineLabelsDistinct x)
    (hc : Present x.1 c) (hcn : c ≠ []) (hfin : FiniteVertices (subtree x.1 c))
    (hroot : Relation.ReflTransGen (FindTrans x) (none, []) (some (x.2 c), c))
    {v : Address} (hv : Present x.1 v) (hp : c <+: v) :
    ∃ n, findOrbit x n = v := by
  have hr := findStep_spec (existsUnique_findReaches hI hd (present_nil x.1))
  obtain ⟨b, hb, hw, hterm⟩ := (findReaches_iff_findTrans _ _ _).mp hr
  have ht := terminal_suffix (@findTrans_rightUnique x) hroot hb (not_findTrans_of_terminal hterm)
  obtain ⟨d, he⟩ := chain_stays_after_entry hc hcn ht
  have hwd := ((present_append_iff x.1 c d).mp (he ▸ hw)).2
  obtain ⟨e, he'⟩ := hp
  have hve := ((present_append_iff x.1 c e).mp (he' ▸ hv)).2
  have hpres (a : Address) (ha : Present (subtree x.1 c) a) :
      Present (branchTree x c).1 (1 :: a) :=
    (present_branchTree_iff x hc _).mpr (Or.inr ⟨a, rfl,
      (present_append_iff x.1 c a).mpr ⟨hc, ha⟩⟩)
  have heq : findStep x [] = branchEmb c (1 :: d) := by
    rw [branchEmb_one]
    exact he.symm
  have horb := fringe_findOrbit_all hI hd hc hcn hfin (present_nil x.1)
    (fun h => hcn (by simpa using h)) (hpres d hwd) (by simp) heq ⟨0, rfl⟩
      (1 :: e) (hpres e hve) (by simp)
  simpa only [findOrbit, branchEmb_one, ← he'] using horb

lemma labelledVertex_one_eq_nil (x : EdgeMarkedTree ℝ) : labelledVertex x 1 = [] :=
  (findOrbit_eq_labelledVertex_of_pos 1 le_rfl).symm

lemma limitTrajectory_one_eq_of_sweepAt {x : EdgeMarkedTree ℝ} (hg : GoodLimitTree x)
    {v : Address} {t : ℝ} (hs : SweepAt x [] t v) :
    limitTrajectory x 1 t = vertexLabel x v := by
  rw [limitTrajectory_eq_vertexLabel hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1,
    labelledVertex_one_eq_nil, ← eq_sweepVertex_of_sweepAt hg.2.2.2.1 hs]

lemma root_sweepAt_reachable {x : EdgeMarkedTree ℝ} {t : ℝ} {v : Address}
    (hs : SweepAt x [] t v) :
    ∃ b, Relation.ReflTransGen (FindTrans x) (none, []) (b, v) := by
  obtain ⟨b, hb, _, _⟩ := hs
  exact ⟨b, Relation.ReflTransGen.mono (fun _ _ h => findTrans_iff_sweepStep.mpr h.1) _ _ hb⟩

lemma root_firstStep_of_min {x : EdgeMarkedTree ℝ} (hd : GenuineLabelsDistinct x)
    {c : Address} (hc : TreeAdjacent x.1 [] c)
    (hm : ∀ z, TreeAdjacent x.1 [] z → edgeLabel x [] c ≤ edgeLabel x [] z) :
    FindTrans x (none, []) (some (edgeLabel x [] c), c) := by
  have hel (z : Address) : FindEligible x none [] z ↔ TreeAdjacent x.1 [] z := by
    simp [FindEligible]
  have hcan : FindCandidate x none [] c :=
    ⟨(hel c).mpr hc, fun z hz => hm z ((hel z).mp hz)⟩
  refine ⟨⟨c, hcan, fun z hz => ?_⟩, hcan, rfl⟩
  exact Theorem11.eq_of_edgeLabel_eq_left hd hz.1.1 hc
    (le_antisymm (hz.2 c hcan.1) (hm z hz.1.1))

lemma root_positive_if_finite_fringe {x : EdgeMarkedTree ℝ} (hg : GoodLimitTree x)
    {c : Address} (hc : Present x.1 c) (hcn : c ≠ [])
    (hfin : FiniteVertices (subtree x.1 c))
    (hstep : FindTrans x (none, []) (some (x.2 c), c)) :
    ∀ t : Icc (0 : ℝ) 1, 1 ≤ limitTrajectory x 1 t := by
  intro t
  obtain ⟨v, hv, hp, hn⟩ :=
    sweepAt_sweepVertex hg.2.1 hg.2.2.2.1 (present_nil x.1) (t : ℝ)
  let w := sweepVertex x [] (t : ℝ)
  have hs : SweepAt x [] t w := ⟨v, hv, hp, hn⟩
  rw [limitTrajectory_one_eq_of_sweepAt hg hs]
  apply findOrbit_vertexLabel_positive hg
  obtain ⟨b, hb⟩ := root_sweepAt_reachable hs
  rcases hb.cases_head with he | ⟨s, hs', hsw⟩
  · exact ⟨0, congrArg Prod.snd he⟩
  · have he := findTrans_rightUnique hstep hs'
    rw [← he] at hsw
    exact root_findOrbit_entire_fringe hg.2.1 hg.2.2.2.1 hc hcn hfin
      (Relation.ReflTransGen.single hstep) hp (chain_stays_after_entry hc hcn hsw)

/-- If the root search starts with the spine edge and its mark exceeds the next spine
mark, the first sweep stays on positive vertices. -/
lemma root_positive_if_spine_descends {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (hg : GoodLimitTree x) (hf : OffSpineFinite x.1 r)
    (hs : x.2 [r 0, r 1] ≤ x.2 [r 0])
    (hstep : FindTrans x (none, []) (some (x.2 [r 0]), [r 0])) :
    ∀ t : Icc (0 : ℝ) 1, 1 ≤ limitTrajectory x 1 t := by
  have hw := findOrbit_visits_of_arrival (w := [r 0]) (by simp) hg.1 hg.2.1 hg.2.2.1
    hg.2.2.2.1 (upperBranches_finite_firstSpine hf hs)
    (n := 0) (Relation.ReflTransGen.single hstep) ⟨_, rfl, le_rfl⟩
  intro t
  let v := sweepVertex x [] (t : ℝ)
  have hv := sweepAt_sweepVertex hg.2.1 hg.2.2.2.1 (present_nil x.1) (t : ℝ)
  rw [limitTrajectory_one_eq_of_sweepAt hg hv]
  apply findOrbit_vertexLabel_positive hg
  obtain ⟨b, hb⟩ := root_sweepAt_reachable hv
  rcases hb.cases_head with he | ⟨s, hfirst, htail⟩
  · exact ⟨0, congrArg Prod.snd he⟩
  · have he := findTrans_rightUnique hstep hfirst
    rw [← he] at htail
    rcases htail.cases_head with he' | ⟨q, hq, hqtail⟩
    · have hEq : [r 0] = sweepVertex x [] (t : ℝ) := congrArg Prod.snd he'
      rw [← hEq]
      exact hw
    · have ha := hq.2.1.1.1
      have hm := hq.2.1.1.2 _ rfl
      rcases ha.2.2 with ⟨_, hp⟩ | ⟨hqn, hp⟩
      · rw [edgeLabel_eq_of_child ha hp.symm (by simp)] at hm
        exact (lt_irrefl _ hm).elim
      · have hm' := edgeLabel_eq_of_parent ha hp.symm hqn
        rw [hm'] at hm
        let j := q.2.getLast hqn
        have hchild : q.2 = [r 0, j] := by
          calc q.2 = q.2.dropLast ++ [j] := (List.dropLast_append_getLast hqn).symm
               _ = _ := by rw [hp]; rfl
        have hfin : FiniteVertices (subtree x.1 q.2) := by
          rw [hchild]
          apply hf 1 j
          intro h
          rw [hchild, h] at hm
          exact hm.not_ge hs
        have hbound : q.1 = some (x.2 q.2) := hq.2.2.trans (congrArg some hm')
        have hstate : q = (some (x.2 q.2), q.2) := Prod.ext hbound rfl
        have hchain := (Relation.ReflTransGen.single hstep).tail hq
        rw [hstate] at hchain
        have hqtail' : Relation.ReflTransGen (FindTrans x) (some (x.2 q.2), q.2) (b, v) :=
          hstate ▸ hqtail
        exact root_findOrbit_entire_fringe hg.2.1 hg.2.2.2.1 ha.2.1 hqn hfin hchain
          hv.choose_spec.2.1 (chain_stays_after_entry ha.2.1 hqn hqtail')

/-- Positivity fails when the root search starts along an increasing pair of spine edges. -/
lemma root_not_positive_if_spine_ascends {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (hg : GoodLimitTree x) (hf : OffSpineFinite x.1 r)
    (hs : x.2 [r 0] < x.2 [r 0, r 1])
    (hstep : FindTrans x (none, []) (some (x.2 [r 0]), [r 0])) :
    ¬ ∀ t : Icc (0 : ℝ) 1, 1 ≤ limitTrajectory x 1 t := by
  have ha := hstep.2.1.1.1
  have hmark : edgeLabel x [] [r 0] = x.2 [r 0] :=
    edgeLabel_eq_of_parent ha rfl (by simp)
  have hmem : x.2 [r 0] ∈ Icc (0 : ℝ) 1 := hmark ▸ Ioo_subset_Icc_self (hg.2.2.2.2 _ _ ha)
  have hw : SweepAt x [] (x.2 [r 0]) [r 0] :=
    ⟨_, Relation.ReflTransGen.single ⟨findTrans_iff_sweepStep.mp hstep, hmark.le⟩,
      ha.2.1, fun _ hz => hz.1.2 _ rfl⟩
  intro h
  have ht := h ⟨_, hmem⟩
  rw [limitTrajectory_one_eq_of_sweepAt hg hw] at ht
  have hn := ofindOrbit_vertexLabel_nonpositive hg (firstSpine_nonpositive hg hf hs)
  omega

/-- The trajectory fails positivity precisely when the first spine edge is the minimum
among the root edges and the second spine edge. -/
theorem root_not_positive_iff {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (hg : GoodLimitTree x) (hr : IsInfiniteRay x.1 r) (hf : OffSpineFinite x.1 r) :
    (¬ ∀ t : Icc (0 : ℝ) 1, 1 ≤ limitTrajectory x 1 t) ↔
      x.2 [r 0] < x.2 [r 0, r 1] ∧
        ∀ j, 1 ≤ j → j ≤ degree x.1 → j ≠ r 0 → x.2 [r 0] < x.2 [j] := by
  have hadj (j : ℕ) (hj : Present x.1 [j]) : TreeAdjacent x.1 [] [j] :=
    ⟨present_nil _, hj, Or.inr ⟨by simp, rfl⟩⟩
  have hlabel {j : ℕ} (hj : Present x.1 [j]) :
      edgeLabel x [] [j] = x.2 [j] := edgeLabel_eq_of_parent (hadj j hj) rfl (by simp)
  have hspine : Present x.1 [r 0] := hr 1
  have hlo (z : Address) (hz : TreeAdjacent x.1 [] z) :
      ∃ j, z = [j] ∧ 1 ≤ j ∧ j ≤ degree x.1 := by
    rcases hz.2.2 with ⟨hn, _⟩ | ⟨hn, hp⟩
    · exact (hn rfl).elim
    · let j := z.getLast hn
      have he : z = [j] := by
        calc z = z.dropLast ++ [j] := (List.dropLast_append_getLast hn).symm
             _ = _ := by rw [hp]; rfl
      have hj := hz.2.1
      rw [he, present_cons] at hj
      exact ⟨j, he, hj.1, hj.2.1⟩
  constructor
  · intro hn
    obtain ⟨z, hz⟩ := Theorem11.exists_sweepCandidate
      (x := x) (b := none) (v := []) ⟨[r 0], hadj _ hspine, by simp⟩
    obtain ⟨j, rfl, hj₁, hj₂⟩ := hlo z hz.1.1
    have hjp := hz.1.1.2.1
    have ht : FindTrans x (none, []) (some (x.2 [j]), [j]) := by
      rw [← hlabel hjp]
      exact root_firstStep_of_min hg.2.2.2.1 hz.1.1
        (fun z hz' => hz.2 z ⟨hz', by simp⟩)
    by_cases h : j = r 0
    · subst j
      refine ⟨lt_of_not_ge (fun h => hn (root_positive_if_spine_descends hg hf h ht)),
        fun j hj₁ hj₂ hne => ?_⟩
      have hc : Present x.1 [j] := by simp [present_cons, hj₁, hj₂]
      have hle := hz.2 [j] ⟨hadj j hc, by simp⟩
      rw [hlabel hspine, hlabel hc] at hle
      exact hle.lt_of_ne (hg.2.2.2.1 _ _ (by simp) (by simp) hspine hc (by simpa using hne.symm))
    · exact (hn (root_positive_if_finite_fringe hg hjp (by simp) (hf 0 j h) ht)).elim
  · rintro ⟨hs, hm⟩
    apply root_not_positive_if_spine_ascends hg hf hs
    rw [← hlabel hspine]
    apply root_firstStep_of_min hg.2.2.2.1 (hadj _ hspine)
    intro z hz
    obtain ⟨j, rfl, hj₁, hj₂⟩ := hlo z hz
    rw [hlabel hspine, hlabel hz.2.1]
    by_cases h : j = r 0
    · rw [h]
    · exact (hm j hj₁ hj₂ h).le

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartII
