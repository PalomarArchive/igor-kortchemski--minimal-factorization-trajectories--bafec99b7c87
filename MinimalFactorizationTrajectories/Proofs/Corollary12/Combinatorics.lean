/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Lemma26

/-!
# Finite-tree identification of the statistics `#T_i` and `#M_i`

For a minimal factorization `F`, the number of transpositions moving a point `a` is the
(unrooted) degree of the corresponding vertex in `Tree(F)`, and the number of times the
trajectory of `a` moves is the number of steps of the greedy Find walk from `a` until its
first stall.
-/

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories.Proofs.Lemma26

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

noncomputable section

variable {n : ℕ}

/-- Unrooted degree of the vertex at address `u` in a locally finite rooted tree. -/
def unrootedDegree (T : Tree) (u : Address) : ℕ :=
  degree (subtree T u) + if u = [] then 0 else 1

/-- Degree of a vertex of a simple graph on `Fin n`, with classical decidability. -/
def finDegree (G : SimpleGraph (Fin n)) (a : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun b : Fin n => G.Adj a b).card

/-- The number of transpositions of `F` moving a point `a` equals its degree in the
factorization graph. -/
lemma card_transpositionTimes_eq_finDegree (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    (transpositionTimes F a).card = finDegree (factorizationGraph F) a := by
  classical
  unfold finDegree
  unfold transpositionTimes
  refine Finset.card_bij (fun j _ => transposition F j a) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hjIcc, hjne⟩ := hj
    rw [Finset.mem_Icc] at hjIcc
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, adj_of_transposition_apply_ne hn F rfl hjne⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
    have hmem₁ : transposition F j₁ ∈ (F.1.1 : List (Equiv.Perm (Fin n))) := by
      have h := List.getElem_mem (l := (F.1.1 : List (Equiv.Perm (Fin n))))
        (n := j₁ - 1) (h := by rw [factorization_length hn F]; omega)
      rwa [← transposition_eq_getElem hn F hj₁.1.1 (by omega)] at h
    have hmem₂ : transposition F j₂ ∈ (F.1.1 : List (Equiv.Perm (Fin n))) := by
      have h := List.getElem_mem (l := (F.1.1 : List (Equiv.Perm (Fin n))))
        (n := j₂ - 1) (h := by rw [factorization_length hn F]; omega)
      rwa [← transposition_eq_getElem hn F hj₂.1.1 (by omega)] at h
    let b := transposition F j₁ a
    have hbne : b ≠ a := hj₁.2
    have hτ₁ : transposition F j₁ = Equiv.swap a b :=
      isSwap_eq_swap_of_apply_ne (F.2.1 _ hmem₁) rfl hbne
    have hτ₂ : transposition F j₂ = Equiv.swap a b :=
      isSwap_eq_swap_of_apply_ne (F.2.1 _ hmem₂) heq.symm hbne
    have h1 : edgeTime F a b = j₁ :=
      edgeTime_eq_of_mem hn F ⟨hj₁.1.1, hj₁.1.2, hτ₁⟩
    have h2 : edgeTime F a b = j₂ :=
      edgeTime_eq_of_mem hn F ⟨hj₂.1.1, hj₂.1.2, hτ₂⟩
    omega
  · intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨-, hab⟩ := hb
    refine ⟨edgeTime F a b, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      obtain ⟨h1, h2, h3⟩ := edgeTime_mem hn F hab
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [h3, Equiv.swap_apply_left]
      exact hab.ne.symm
    · obtain ⟨_, _, h3⟩ := edgeTime_mem hn F hab
      rw [h3, Equiv.swap_apply_left]

/-- The number of times the trajectory of `a` moves equals the unrooted degree of the
corresponding vertex in `Tree(F)`. -/
lemma card_transpositionTimes_eq_unrootedDegree [NeZero n] (hn : 1 ≤ n) (F : Factorization n)
    (a : Fin n) :
    (transpositionTimes F a).card =
      unrootedDegree (realizationTree F)
        (Classical.choose (exists_present_pointAt hn F a)) := by
  classical
  let u := Classical.choose (exists_present_pointAt hn F a)
  have hu : Present (realizationTree F) u :=
    (Classical.choose_spec (exists_present_pointAt hn F a)).1
  have hpt : pointAt F u = some a :=
    (Classical.choose_spec (exists_present_pointAt hn F a)).2
  rw [card_transpositionTimes_eq_finDegree hn F a]
  obtain ⟨p, hv⟩ := (pointAt_eq_some_iff F u a).mp hpt
  have hdeg : degree (subtree (realizationTree F) u) = (childList F a p).length := by
    have h1 : degree (subtree (realizationTree F) u) = (realizationTree F).val u := by
      simp [degree, subtree]
    rw [h1]
    change realizationOffspring F u = _
    unfold realizationOffspring
    rw [hv]
  rw [unrootedDegree, hdeg]
  unfold finDegree
  have hu_def : Classical.choose (exists_present_pointAt hn F a) = u := rfl
  by_cases hroot : u = []
  · rw [hroot] at hv
    rw [hu_def]
    simp only [hroot, ↓reduceIte, add_zero]
    have hp_none : p = none := by
      have hv0 := hv
      rw [vertexAt_nil hn F] at hv0
      have hpair := Option.some.inj hv0
      exact (congrArg Prod.snd hpair).symm
    rw [hp_none]
    -- children list length equals number of neighbors in graph
    have hchild : (Finset.univ.filter fun b : Fin n => (factorizationGraph F).Adj a b).card =
        (childList F a none).length := by
      rw [childList, Finset.length_sort]
      congr 1
      ext w
      simp
    exact hchild
  · have hp_some : ∃ q, p = some q := by
      by_contra h
      have hp_none : p = none := by cases p <;> simp_all
      have hune : u ≠ [] := hroot
      obtain ⟨q, q', hq, -, -⟩ := vertexAt_dropLast_spec F hune hv
      rw [hp_none] at hq
      cases hq
    obtain ⟨q, rfl⟩ := hp_some
    rw [hu_def]
    simp only [hroot, ↓reduceIte]
    -- neighbor set is {q} union children
    have hneigh : (Finset.univ.filter fun w : Fin n => (factorizationGraph F).Adj a w).card =
        1 + (childList F a (some q)).length := by
      let S : Finset (Fin n) :=
        Finset.univ.filter fun w : Fin n => (factorizationGraph F).Adj a w ∧ w ≠ q
      have hS : S.card = (childList F a (some q)).length := by
        rw [childList, Finset.length_sort]
        dsimp [S]
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [eq_comm]
      rw [← hS]
      have hset : (Finset.univ.filter fun w : Fin n => (factorizationGraph F).Adj a w) =
          insert q S := by
        ext w
        by_cases hwq : w = q
        · subst w
          have hparpt : pointAt F u.dropLast = some q := by
            have hune : u ≠ [] := hroot
            rw [show u = u.dropLast ++ [u.getLast hune] from
              (List.dropLast_append_getLast hune).symm] at hv
            obtain ⟨v', p', hv', hp', -, -, -⟩ := vertexAt_append_singleton_eq_some F hv
            have hvq : v' = q := Option.some.inj hp'.symm
            have hpt' : pointAt F u.dropLast = some v' :=
              (pointAt_eq_some_iff F u.dropLast v').mpr ⟨p', hv'⟩
            rwa [hvq] at hpt'
          have hpres_drop : Present (realizationTree F) u.dropLast := by
            rw [present_iff_vertexAt_ne_none hn]
            rw [pointAt_eq_some_iff] at hparpt
            obtain ⟨q', hq'⟩ := hparpt
            rw [hq']
            simp
          have hadj_tree : TreeAdjacent (realizationTree F) u u.dropLast := by
            rw [treeAdjacent_iff_parent_or_child F hu]
            exact ⟨hpres_drop, Or.inl ⟨hroot, rfl⟩⟩
          obtain ⟨a', b', ha', hb', hadj, -⟩ := pointAt_exists_of_treeAdjacent hn F hadj_tree
          have haq : a' = a := Option.some.inj (ha'.symm.trans hpt)
          have hbq : b' = q := Option.some.inj (hb'.symm.trans hparpt)
          rw [haq, hbq] at hadj
          simp [hadj]
        · simp [S, hwq]
      rw [hset, Finset.card_insert_of_notMem]
      · omega
      · simp [S]
    rw [hneigh]
    omega

end

end MinimalFactorizationTrajectories.Proofs.Corollary12

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {n : ℕ}

/-- Number of greedy Find steps from `a` until the first stall. -/
def greedyLength (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) : ℕ :=
  Nat.find (greedyState_exists_stall hn F a)

/-- Time of the `k`-th greedy step from `a`. -/
def greedyStepTime (F : Factorization n) (a : Fin n) (k : ℕ) : ℕ :=
  (greedyState F a (k + 1)).2

lemma partialProduct_succ_apply (hn : 1 ≤ n) (F : Factorization n) (k : ℕ) (a : Fin n) :
    partialProduct F (k + 1) a = transposition F (k + 1) (partialProduct F k a) := by
  rw [partialProduct_succ hn F k]
  rfl

lemma partialProduct_eq_transposition_apply (hn : 1 ≤ n) (F : Factorization n)
    {j : ℕ} (hj : 1 ≤ j) (a : Fin n) :
    partialProduct F j a = transposition F j (partialProduct F (j - 1) a) := by
  have h := partialProduct_succ_apply hn F (j - 1) a
  rwa [show j - 1 + 1 = j by omega] at h

lemma greedyLength_spec (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    greedyLength hn F a < n ∧
      nextEdgeLabel F (greedyState F a (greedyLength hn F a)).1
        (greedyState F a (greedyLength hn F a)).2 = none :=
  Nat.find_spec (greedyState_exists_stall hn F a)

lemma nextEdgeLabel_ne_none_of_lt (hn : 1 ≤ n) (F : Factorization n) (a : Fin n)
    {k : ℕ} (hk : k < greedyLength hn F a) :
    nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 ≠ none := by
  intro h
  exact Nat.find_min (greedyState_exists_stall hn F a) hk ⟨lt_trans hk (greedyLength_spec hn F a).1, h⟩

lemma greedyState_snd_mono (F : Factorization n) (a : Fin n) {i j : ℕ} (hij : i ≤ j) :
    (greedyState F a i).2 ≤ (greedyState F a j).2 := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
      rw [greedyState_succ]
      unfold greedyStep
      cases h : nextEdgeLabel F (greedyState F a j).1 (greedyState F a j).2 with
      | none => exact ih
      | some b =>
          have hspec := nextEdgeLabel_spec F h
          exact le_trans ih (le_of_lt hspec.1)

lemma greedyStepTime_strictMono (hn : 1 ≤ n) (F : Factorization n) (a : Fin n)
    {i j : ℕ} (hij : i < j) (hj : j < greedyLength hn F a) :
    greedyStepTime F a i < greedyStepTime F a j := by
  have hne := nextEdgeLabel_ne_none_of_lt hn F a (lt_trans hij hj)
  cases h : nextEdgeLabel F (greedyState F a i).1 (greedyState F a i).2 with
  | none => exact (hne h).elim
  | some b =>
      have hspec := nextEdgeLabel_spec F h
      have hb : greedyStepTime F a i = b := by
        simp [greedyStepTime, greedyState_succ, greedyStep, h]
      have hb' : (greedyState F a (i + 1)).2 = b := by
        simpa [greedyStepTime] using hb
      have hmono : (greedyState F a (i + 1)).2 ≤ (greedyState F a j).2 :=
        greedyState_snd_mono F a (by omega)
      have hne2 := nextEdgeLabel_ne_none_of_lt hn F a hj
      cases h2 : nextEdgeLabel F (greedyState F a j).1 (greedyState F a j).2 with
      | none => exact (hne2 h2).elim
      | some c =>
          have hspec2 := nextEdgeLabel_spec F h2
          have hc : greedyStepTime F a j = c := by
            simp [greedyStepTime, greedyState_succ, greedyStep, h2]
          rw [hb, hc]
          have hlt1 := hspec.1
          have hlt2 := hspec2.1
          rw [hb'] at hmono
          omega

lemma greedyStepTime_mem_movingTimes (hn : 1 ≤ n) (F : Factorization n) (a : Fin n)
    {k : ℕ} (hk : k < greedyLength hn F a) :
    greedyStepTime F a k ∈ movingTimes F a := by
  classical
  let t := (greedyState F a k).2
  let b := greedyStepTime F a k
  have hne := nextEdgeLabel_ne_none_of_lt hn F a hk
  have hnext : nextEdgeLabel F (greedyState F a k).1 t = some b := by
    dsimp [b, greedyStepTime, t]
    unfold greedyStep
    cases h : nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 with
    | none => exact (hne h).elim
    | some c => rfl
  have hspec := nextEdgeLabel_spec F hnext
  obtain ⟨htb, hble, hmove, hfix⟩ := hspec
  have hpart := greedyState_eq_partialProduct hn F a k
  have hfix' : ∀ j, t < j → j ≤ b - 1 →
      transposition F j (partialProduct F t a) = partialProduct F t a := by
    intro j hj1 hj2
    rw [← hpart]
    exact hfix j hj1 (by omega)
  have hprev := partialProduct_eq_of_fixed F (t := t) (b := b - 1) (by omega) a hfix'
  simp only [movingTimes, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, hble⟩, ?_⟩
  intro heq
  have hb_succ : partialProduct F b a =
      transposition F b (partialProduct F (b - 1) a) :=
    partialProduct_eq_transposition_apply hn F (by omega) a
  have hbprev : partialProduct F (b - 1) a = (greedyState F a k).1 := by
    rw [hprev, hpart]
  have hcontr : transposition F b (greedyState F a k).1 = (greedyState F a k).1 := by
    calc
      transposition F b (greedyState F a k).1
          = partialProduct F b a := by rw [hb_succ, hbprev]
      _ = partialProduct F (b - 1) a := heq.symm
      _ = (greedyState F a k).1 := hbprev
  exact hmove hcontr

lemma mem_movingTimes_eq_stepTime (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    movingTimes F a =
      (Finset.range (greedyLength hn F a)).image (fun k => greedyStepTime F a k) := by
  classical
  let r := greedyLength hn F a
  have hr_lt : r < n := (greedyLength_spec hn F a).1
  have hstall : nextEdgeLabel F (greedyState F a r).1 (greedyState F a r).2 = none :=
    (greedyLength_spec hn F a).2
  ext j
  constructor
  · intro hj
    simp only [movingTimes, Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨hj1, hjle⟩, hmove⟩ := hj
    -- j ≤ t_r, else the stall fixes it
    have hj_le_tr : j ≤ (greedyState F a r).2 := by
      by_contra hle
      have hgt : (greedyState F a r).2 < j := Nat.lt_of_not_ge hle
      have hfix := (nextEdgeLabel_none_iff F (greedyState F a r).1
        (greedyState F a r).2).mp hstall
      have hpart := greedyState_eq_partialProduct hn F a r
      have hfix' : ∀ m, (greedyState F a r).2 < m → m ≤ j - 1 →
          transposition F m (partialProduct F (greedyState F a r).2 a) =
            partialProduct F (greedyState F a r).2 a := by
        intro m hm1 hm2
        rw [← hpart]
        exact hfix m hm1 (by omega)
      have hprev := partialProduct_eq_of_fixed F (t := (greedyState F a r).2) (b := j - 1)
        (by omega) a hfix'
      have hj_succ : partialProduct F j a =
          transposition F j (partialProduct F (j - 1) a) :=
        partialProduct_eq_transposition_apply hn F (by omega) a
      have hfixedj : transposition F j (partialProduct F (j - 1) a) =
          partialProduct F (j - 1) a := by
        rw [hprev]
        simpa [hpart] using hfix j hgt (by omega)
      exact hmove (hj_succ.trans hfixedj).symm
    -- minimal k with j ≤ t_k
    have hex : ∃ k, j ≤ (greedyState F a k).2 := ⟨r, hj_le_tr⟩
    let k := Nat.find hex
    have hk_spec : j ≤ (greedyState F a k).2 := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq, greedyState_zero] at hk_spec
      simp at hk_spec
      omega
    have hk_le_r : k ≤ r := Nat.find_min' hex hj_le_tr
    have hk_min : ¬ j ≤ (greedyState F a (k - 1)).2 := by
      have hlt : k - 1 < k := by omega
      exact Nat.find_min hex hlt
    have hk_lt_prev : (greedyState F a (k - 1)).2 < j := Nat.lt_of_not_ge hk_min
    have hk'_lt_r : k - 1 < r := by omega
    have hne := nextEdgeLabel_ne_none_of_lt hn F a hk'_lt_r
    have hnext : nextEdgeLabel F (greedyState F a (k - 1)).1 (greedyState F a (k - 1)).2 =
        some (greedyState F a k).2 := by
      have hksucc : (k - 1) + 1 = k := by omega
      cases h : nextEdgeLabel F (greedyState F a (k - 1)).1 (greedyState F a (k - 1)).2 with
      | none => exact (hne h).elim
      | some c =>
          have hc : (greedyState F a ((k - 1) + 1)).2 = c := by
            rw [greedyState_succ]
            unfold greedyStep
            rw [h]
          rw [hksucc] at hc
          rw [hc]
    have hspec := nextEdgeLabel_spec F hnext
    have hj_eq : j = (greedyState F a k).2 := by
      by_contra hne_eq
      have hj_lt : j < (greedyState F a k).2 := by omega
      have hfix := hspec.2.2.2
      have hpart := greedyState_eq_partialProduct hn F a (k - 1)
      have hfix' : ∀ m, (greedyState F a (k - 1)).2 < m → m ≤ j - 1 →
          transposition F m (partialProduct F (greedyState F a (k - 1)).2 a) =
            partialProduct F (greedyState F a (k - 1)).2 a := by
        intro m hm1 hm2
        rw [← hpart]
        exact hfix m hm1 (by omega)
      have hprev := partialProduct_eq_of_fixed F (t := (greedyState F a (k - 1)).2) (b := j - 1)
        (by omega) a hfix'
      have hj_succ : partialProduct F j a =
          transposition F j (partialProduct F (j - 1) a) :=
        partialProduct_eq_transposition_apply hn F (by omega) a
      have hfixedj : transposition F j (partialProduct F (j - 1) a) =
          partialProduct F (j - 1) a := by
        rw [hprev]
        simpa [hpart] using hfix j hk_lt_prev (by omega)
      exact hmove (hj_succ.trans hfixedj).symm
    rw [Finset.mem_image]
    refine ⟨k - 1, Finset.mem_range.mpr hk'_lt_r, ?_⟩
    simp [greedyStepTime, show (k - 1) + 1 = k by omega, hj_eq]
  · intro hj
    rw [Finset.mem_image] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    rw [Finset.mem_range] at hk
    exact greedyStepTime_mem_movingTimes hn F a hk

/-- The number of moving times of the trajectory of `a` equals the number of greedy Find
steps from `a` until the first stall. -/
lemma card_movingTimes_eq_greedyLength (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    (movingTimes F a).card = greedyLength hn F a := by
  classical
  rw [mem_movingTimes_eq_stepTime hn F a]
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (greedyStepTime_strictMono hn F a hlt hj)) hij
    · exact (ne_of_lt (greedyStepTime_strictMono hn F a hgt hi)) hij.symm

end

end MinimalFactorizationTrajectories.Proofs.Corollary12

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {n : ℕ}

lemma signedPoint_one [NeZero n] (hn : 1 ≤ n) :
    signedPoint n 1 = (⟨0, by omega⟩ : Fin n) := by
  apply Fin.ext
  simp [signedPoint]

lemma signedPoint_two [NeZero n] (hn : 2 ≤ n) :
    signedPoint n 2 = (⟨1, by omega⟩ : Fin n) := by
  apply Fin.ext
  unfold signedPoint
  simp only
  have hn' : (1 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 1 < n)
  have hmod : ((2 : ℤ) - 1) % (n : ℤ) = 1 := by
    rw [show (2 : ℤ) - 1 = 1 by norm_num]
    exact Int.emod_eq_of_lt (by norm_num) hn'
  rw [hmod]
  norm_num

lemma signedLabel_zero (hn : 2 ≤ n) :
    signedLabel (⟨0, by omega⟩ : Fin n) = 1 := by
  unfold signedLabel
  have hle : 0 + 1 ≤ n / 2 := by omega
  simp [hle]

lemma signedLabel_one (hn : 4 ≤ n) :
    signedLabel (⟨1, by omega⟩ : Fin n) = 2 := by
  unfold signedLabel
  have hle : 1 + 1 ≤ n / 2 := by omega
  simp [hle]

lemma signedTranspositionTimes_one_card [NeZero n] (hn : 1 ≤ n) (F : Factorization n) :
    (signedTranspositionTimes F 1).card = degree (realizationTree F) := by
  classical
  unfold signedTranspositionTimes
  rw [card_transpositionTimes_eq_unrootedDegree hn F (signedPoint n 1)]
  -- the chosen address for the root is the empty address
  let a : Fin n := signedPoint n 1
  let u := Classical.choose (exists_present_pointAt hn F a)
  have hu : Present (realizationTree F) u :=
    (Classical.choose_spec (exists_present_pointAt hn F a)).1
  have hpt : pointAt F u = some a :=
    (Classical.choose_spec (exists_present_pointAt hn F a)).2
  have hroot_pt : pointAt F [] = some a := by
    have ha : a = (⟨0, by omega⟩ : Fin n) := by
      cases n with
      | zero => omega
      | succ m => exact signedPoint_one (by omega)
    rw [ha]
    unfold pointAt
    rw [vertexAt_nil hn F]
    simp
  have hu_eq : u = [] := pointAt_injective' hn F hu (present_nil _) hpt hroot_pt
  have hch : Classical.choose (exists_present_pointAt hn F (signedPoint n 1)) = [] := by
    simpa [u, a] using hu_eq
  rw [hch]
  unfold unrootedDegree
  simp

lemma signedMovingTimes_one_card [NeZero n] (hn : 1 ≤ n) (F : Factorization n) :
    (signedMovingTimes F 1).card = greedyLength hn F (signedPoint n 1) := by
  unfold signedMovingTimes
  exact card_movingTimes_eq_greedyLength hn F (signedPoint n 1)

end

end MinimalFactorizationTrajectories.Proofs.Corollary12

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {n : ℕ}

lemma signedTranspositionTimes_two_card [NeZero n] (hn : 1 ≤ n) (F : Factorization n) :
    (signedTranspositionTimes F 2).card =
      unrootedDegree (realizationTree F)
        (Classical.choose (exists_present_pointAt hn F (signedPoint n 2))) := by
  unfold signedTranspositionTimes
  exact card_transpositionTimes_eq_unrootedDegree hn F (signedPoint n 2)

lemma signedPoint_one_ne_two [NeZero n] (hn : 2 ≤ n) :
    signedPoint n 1 ≠ signedPoint n 2 := by
  intro h
  have h1 := congrArg Fin.val h
  rw [signedPoint_one (by omega), signedPoint_two hn] at h1
  norm_num at h1

end

end MinimalFactorizationTrajectories.Proofs.Corollary12


namespace MinimalFactorizationTrajectories.Proofs.Corollary12

open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {n : ℕ}

def greedyPoint (F : Factorization n) (a : Fin n) (k : ℕ) : Fin n :=
  (greedyState F a k).1

lemma greedyStep_adj (hn : 1 ≤ n) (F : Factorization n) (a : Fin n)
    {k : ℕ} (hk : k < greedyLength hn F a) :
    (factorizationGraph F).Adj (greedyPoint F a k) (greedyPoint F a (k + 1)) := by
  classical
  have hne := nextEdgeLabel_ne_none_of_lt hn F a hk
  cases h : nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 with
  | none => exact (hne h).elim
  | some b =>
      have hspec := nextEdgeLabel_spec F h
      have hnext : greedyPoint F a (k + 1) =
          transposition F b (greedyPoint F a k) := by
        unfold greedyPoint
        rw [greedyState_succ]
        unfold greedyStep
        rw [h]
      have hne2 : greedyPoint F a (k + 1) ≠ greedyPoint F a k := by
        rw [hnext]
        simpa [greedyPoint] using hspec.2.2.1
      exact adj_of_transposition_apply_ne hn F hnext.symm hne2

lemma greedyStepTime_eq_edgeTime (hn : 1 ≤ n) (F : Factorization n) (a : Fin n)
    {k : ℕ} (hk : k < greedyLength hn F a) :
    edgeTime F (greedyPoint F a k) (greedyPoint F a (k + 1)) = greedyStepTime F a k := by
  classical
  have hne := nextEdgeLabel_ne_none_of_lt hn F a hk
  cases h : nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 with
  | none => exact (hne h).elim
  | some b =>
      have hspec := nextEdgeLabel_spec F h
      have htime : greedyStepTime F a k = b := by
        simp [greedyStepTime, greedyState_succ, greedyStep, h]
      have hadj := greedyStep_adj hn F a hk
      have hb1 : 1 ≤ b := by omega
      have hb2 : b ≤ n - 1 := hspec.2.1
      have hmem₁ : transposition F b ∈ (F.1.1 : List (Equiv.Perm (Fin n))) := by
        have hlen := factorization_length hn F
        have h := List.getElem_mem (l := (F.1.1 : List (Equiv.Perm (Fin n))))
          (n := b - 1) (h := by omega)
        rwa [← transposition_eq_getElem hn F hb1 (by omega)] at h
      have hnext : greedyPoint F a (k + 1) = transposition F b (greedyPoint F a k) := by
        unfold greedyPoint
        rw [greedyState_succ]
        unfold greedyStep
        rw [h]
      have hswap : transposition F b = Equiv.swap (greedyPoint F a k) (greedyPoint F a (k + 1)) := by
        apply isSwap_eq_swap_of_apply_ne (F.2.1 _ hmem₁) hnext.symm
        exact hadj.ne.symm
      have heq := edgeTime_eq_of_mem hn F ⟨hb1, hb2, hswap⟩
      rw [heq, htime]

end

end MinimalFactorizationTrajectories.Proofs.Corollary12

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {n : ℕ}

def greedyWalk (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    (k : ℕ) → k ≤ greedyLength hn F a →
      (factorizationGraph F).Walk (greedyPoint F a 0) (greedyPoint F a k)
  | 0, _ => SimpleGraph.Walk.nil
  | k + 1, hk =>
      (greedyWalk hn F a k (le_trans (Nat.le_succ k) hk)).concat
        (greedyStep_adj hn F a (Nat.lt_of_succ_le hk))

lemma greedyWalk_length (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ greedyLength hn F a),
      (greedyWalk hn F a k hk).length = k := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
      intro hk
      simp [greedyWalk, ih]

lemma mem_edges_greedyWalk (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ greedyLength hn F a) (e : Sym2 (Fin n)),
      e ∈ (greedyWalk hn F a k hk).edges ↔
        ∃ i, i < k ∧ e = s(greedyPoint F a i, greedyPoint F a (i + 1)) := by
  intro k
  induction k with
  | zero =>
      intro hk e
      simp [greedyWalk]
  | succ k ih =>
      intro hk e
      rw [greedyWalk, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append]
      constructor
      · intro he
        rcases he with hmem | heq
        · obtain ⟨i, hi, rfl⟩ := (ih (le_trans (Nat.le_succ k) hk) e).mp hmem
          exact ⟨i, by omega, rfl⟩
        · refine ⟨k, by omega, ?_⟩
          simpa using heq
      · rintro ⟨i, hi, rfl⟩
        by_cases hik : i = k
        · subst i
          exact Or.inr (by simp)
        · exact Or.inl ((ih (le_trans (Nat.le_succ k) hk) _).mpr ⟨i, by omega, rfl⟩)

lemma greedyWalk_isTrail (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ greedyLength hn F a),
      (greedyWalk hn F a k hk).IsTrail := by
  intro k
  induction k with
  | zero => intro hk; exact SimpleGraph.Walk.IsTrail.nil
  | succ k ih =>
      intro hk
      rw [greedyWalk]
      apply SimpleGraph.Walk.IsTrail.concat (ih (le_trans (Nat.le_succ k) hk)) _
      intro hmem
      rw [mem_edges_greedyWalk hn F a k (le_trans (Nat.le_succ k) hk)] at hmem
      obtain ⟨i, hi, heq⟩ := hmem
      have hlt : i < greedyLength hn F a := by omega
      have hltk : k < greedyLength hn F a := lt_of_lt_of_le (Nat.lt_succ_self k) hk
      have htime_i : edgeTime F (greedyPoint F a i) (greedyPoint F a (i + 1)) =
          greedyStepTime F a i := greedyStepTime_eq_edgeTime hn F a hlt
      have htime_k : edgeTime F (greedyPoint F a k) (greedyPoint F a (k + 1)) =
          greedyStepTime F a k := greedyStepTime_eq_edgeTime hn F a hltk
      let edgeTimeSym2 : Sym2 (Fin n) → ℕ :=
        Sym2.lift ⟨fun u v => edgeTime F u v, fun u v => edgeTime_symm F u v⟩
      have hsym : edgeTime F (greedyPoint F a i) (greedyPoint F a (i + 1)) =
          edgeTime F (greedyPoint F a k) (greedyPoint F a (k + 1)) := by
        have h := congrArg edgeTimeSym2 heq
        simpa [edgeTimeSym2] using h.symm
      have hstep : greedyStepTime F a i = greedyStepTime F a k := by
        rw [← htime_i, ← htime_k, hsym]
      exact (ne_of_lt (greedyStepTime_strictMono hn F a hi hltk)) hstep

lemma greedyWalk_isPath (hn : 1 ≤ n) (F : Factorization n) (a : Fin n)
    (k : ℕ) (hk : k ≤ greedyLength hn F a) :
    (greedyWalk hn F a k hk).IsPath :=
  ((factorizationGraph_isTree hn F).isAcyclic.isPath_iff_isTrail _).mpr
    (greedyWalk_isTrail hn F a k hk)

lemma greedyLength_eq_dist (hn : 1 ≤ n) (F : Factorization n) (a : Fin n) :
    (factorizationGraph F).dist (greedyPoint F a 0)
      (greedyPoint F a (greedyLength hn F a)) = greedyLength hn F a := by
  classical
  let r := greedyLength hn F a
  let w := greedyWalk hn F a r le_rfl
  have hwlen : w.length = r := greedyWalk_length hn F a r le_rfl
  have hwpath : w.IsPath := greedyWalk_isPath hn F a r le_rfl
  have htree := factorizationGraph_isTree hn F
  obtain ⟨q, hqpath, hqlen⟩ :=
    htree.connected.exists_path_of_dist (greedyPoint F a 0) (greedyPoint F a r)
  have huniq : (⟨w, hwpath⟩ : (factorizationGraph F).Path _ _) = ⟨q, hqpath⟩ :=
    htree.isAcyclic.subsingleton_path _ _ |>.elim _ _
  have hwq : w = q := congrArg Subtype.val huniq
  change (factorizationGraph F).dist (greedyPoint F a 0) (greedyPoint F a r) = r
  rw [← hqlen, ← hwq, hwlen]

end

end MinimalFactorizationTrajectories.Proofs.Corollary12

namespace MinimalFactorizationTrajectories.Proofs.Corollary12

open MinimalFactorizationTrajectories.Proofs.Lemma26

noncomputable section

variable {n : ℕ}

lemma finRotate_signedPoint_one [NeZero n] (hn : 2 ≤ n) :
    finRotate n (signedPoint n 1) = signedPoint n 2 := by
  have hn1 : 1 ≤ n := by omega
  rw [signedPoint_one hn1, signedPoint_two hn]
  have h := finRotate_iterate_zero hn1 (i := 1) (by omega)
  simpa using h

lemma signedMovingTimes_one_card_eq_dist [NeZero n] (hn : 4 ≤ n) (F : Factorization n) :
    (signedMovingTimes F 1).card =
      (factorizationGraph F).dist (signedPoint n 1) (signedPoint n 2) := by
  have hn1 : 1 ≤ n := by omega
  let a := signedPoint n 1
  let r := greedyLength hn1 F a
  have hterm : (greedyState F a r).1 = finRotate n a :=
    greedyState_terminal hn1 F a (greedyLength_spec hn1 F a).2
  have hdist := greedyLength_eq_dist hn1 F a
  rw [signedMovingTimes_one_card hn1 F]
  change greedyLength hn1 F a = (factorizationGraph F).dist (signedPoint n 1) (signedPoint n 2)
  rw [← hdist]
  unfold greedyPoint
  simp only [greedyState_zero]
  have hterm' : (greedyState F a (greedyLength hn1 F a)).1 = finRotate n a := hterm
  rw [hterm']
  exact congrArg (fun x => (factorizationGraph F).dist (signedPoint n 1) x)
    (finRotate_signedPoint_one (by omega))

end

end MinimalFactorizationTrajectories.Proofs.Corollary12
