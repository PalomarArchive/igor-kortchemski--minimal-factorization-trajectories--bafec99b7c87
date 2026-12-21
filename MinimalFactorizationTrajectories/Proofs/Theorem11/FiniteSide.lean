/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.WindowFinite
public import MinimalFactorizationTrajectories.Proofs.Lemma26

/-!
# Finite trajectories and greedy sweeps

For a minimal factorization `F` of size `n`, the rescaled trajectory `X^{(n)}_i(⌊n t⌋)` is the
signed label of the vertex where the greedy `Find` sweep on the realization tree `realization F 1`
stands at time `n t`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

open MinimalFactorizationTrajectories.Proofs.Lemma26

/-- The bound sequence of the greedy walk of a point `a`, as in Lemma 2.6. -/
noncomputable def greedyBound {n : ℕ} (F : Factorization n) (a : Fin n) : ℕ → Option ℝ
  | 0 => none
  | k + 1 => some (((greedyState F a (k + 1)).2 : ℕ) : ℝ)

theorem greedyBound_zero {n : ℕ} (F : Factorization n) (a : Fin n) :
    greedyBound F a 0 = none := rfl

theorem greedyBound_succ {n : ℕ} (F : Factorization n) (a : Fin n) (k : ℕ) :
    greedyBound F a (k + 1) = some (((greedyState F a (k + 1)).2 : ℕ) : ℝ) := rfl

theorem greedyStall_pos {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n) (a : Fin n) :
    1 ≤ Nat.find (greedyState_exists_stall (by omega : 1 ≤ n) F a) := by
  have hn : 1 ≤ n := by omega
  by_contra h
  have h0 : Nat.find (greedyState_exists_stall hn F a) = 0 := by omega
  have hstall := (Nat.find_spec (greedyState_exists_stall hn F a)).2
  rw [h0] at hstall
  simp only [greedyState_zero] at hstall
  obtain ⟨b, hb⟩ := nextEdgeLabel_zero_isSome hn2 F a
  rw [hb] at hstall
  cases hstall

/-- The greedy walk of `a` gives a bounded `FindTrans` chain from the vertex of `a`. -/
theorem greedyChain_aux {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n)
    {u : Address} {a : Fin n} (hu : Present (realizationTree F) u)
    (ha : pointAt F u = some a) (r : ℕ)
    (hr : r = Nat.find (greedyState_exists_stall (by omega : 1 ≤ n) F a)) :
    ∀ k ≤ r, ∃ v : Address, Present (realizationTree F) v ∧
      pointAt F v = some (greedyState F a k).1 ∧
      Relation.ReflTransGen (fun s t => FindTrans (realization F 1) s t ∧
        edgeLabel (realization F 1) s.2 t.2 ≤ ((greedyState F a k).2 : ℝ))
        (none, u) (greedyBound F a k, v) := by
  classical
  have hn : 1 ≤ n := by omega
  have hstall_exists := greedyState_exists_stall hn F a
  have hr_lt : r < n := by rw [hr]; exact (Nat.find_spec hstall_exists).1
  have hstall_r : nextEdgeLabel F (greedyState F a r).1 (greedyState F a r).2 = none := by
    rw [hr]; exact (Nat.find_spec hstall_exists).2
  have hno_stall : ∀ k < r,
      nextEdgeLabel F (greedyState F a k).1 (greedyState F a k).2 ≠ none := by
    intro k hk heq
    have hk' : k < Nat.find hstall_exists := hr ▸ hk
    exact Nat.find_min hstall_exists hk' ⟨lt_trans hk hr_lt, heq⟩
  let C : ℕ → ℝ := fun k => ((greedyState F a k).2 : ℝ)
  let Q : ℕ → Prop := fun k => k ≤ r → ∃ v : Address, Present (realizationTree F) v ∧
      pointAt F v = some (greedyState F a k).1 ∧
      Relation.ReflTransGen (fun s t => FindTrans (realization F 1) s t ∧
        edgeLabel (realization F 1) s.2 t.2 ≤ C k)
        (none, u) (greedyBound F a k, v)
  have hQ : ∀ k, Q k := by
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
            have hstep : FindTrans (realization F 1) (greedyBound F a k, v)
                (some (b : ℝ), w) := by
              by_cases hk0 : k = 0
              · subst hk0
                have hb0 : greedyBound F a 0 = none := rfl
                rw [hb0]
                have hnext0 : nextEdgeLabel F (greedyState F a 0).1 0 = some b := by
                  simpa using hnext
                exact findTrans_none hn F hpt hw_pt hnext0 hw_adj hτ
              · have hbk : greedyBound F a k =
                    some (((greedyState F a k).2 : ℕ) : ℝ) := by
                  cases k with
                  | zero => exact (hk0 rfl).elim
                  | succ k => rfl
                rw [hbk]
                exact findTrans_some hn F hpt hw_pt hnext hw_adj hτ
            have hbound_succ : greedyBound F a (k + 1) = some (b : ℝ) := by
              simp only [greedyBound, ht_succ]
            have hlabel : edgeLabel (realization F 1) v w = (b : ℝ) := by
              injection hstep.2.2 with h
              exact h.symm
            have hlt_CN : C k < C (k + 1) := by
              simp only [C]
              rw [ht_succ]
              exact_mod_cast hspec.1
            have hchain' : Relation.ReflTransGen (fun s t => FindTrans (realization F 1) s t ∧
                edgeLabel (realization F 1) s.2 t.2 ≤ C (k + 1)) (none, u)
                (greedyBound F a (k + 1), w) := by
              rw [hbound_succ]
              exact (Relation.ReflTransGen.mono (by
                intro s t hst
                exact ⟨hst.1, le_trans hst.2 (le_of_lt hlt_CN)⟩)
                (none, u) (greedyBound F a k, v) hchain).tail
                ⟨hstep, by rw [hlabel, ← ht_succ]⟩
            exact ⟨w, hw_adj.2.1, hw_pt, hchain'⟩
  exact hQ

/-- The `j`-th greedy state of `a` on the realization tree is at the vertex of
`partialProduct F (greedyState F a j).2 a`, and the chain reaches it. -/
theorem greedyChain_vertex {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n)
    {u : Address} {a : Fin n} (hu : Present (realizationTree F) u)
    (ha : pointAt F u = some a) (j : ℕ) :
    ∃ v : Address, Present (realizationTree F) v ∧
      pointAt F v = some (greedyState F a j).1 ∧
      Relation.ReflTransGen (fun s t => FindTrans (realization F 1) s t ∧
        edgeLabel (realization F 1) s.2 t.2 ≤ ((greedyState F a j).2 : ℝ))
        (none, u) (greedyBound F a j, v) := by
  classical
  have hn : 1 ≤ n := by omega
  let r := Nat.find (greedyState_exists_stall hn F a)
  have hr_lt : r < n := (Nat.find_spec (greedyState_exists_stall hn F a)).1
  have hstall : nextEdgeLabel F (greedyState F a r).1 (greedyState F a r).2 = none :=
    (Nat.find_spec (greedyState_exists_stall hn F a)).2
  by_cases hj : j ≤ r
  · exact greedyChain_aux hn2 F hu ha r rfl j hj
  · have hconst : ∀ k, r ≤ k → greedyState F a k = greedyState F a r := by
      intro k hk
      induction k with
      | zero =>
          have hr0 : r = 0 := by omega
          rw [hr0]
      | succ k ih =>
          by_cases hkr : r ≤ k
          · have hstep_const : greedyStep F (greedyState F a r) = greedyState F a r := by
              unfold greedyStep
              rw [hstall]
            rw [greedyState_succ, ih hkr, hstep_const]
          · have hkeq : k + 1 = r := by omega
            rw [hkeq]
    have hjr : r ≤ j := by omega
    have hgs : greedyState F a j = greedyState F a r := hconst j hjr
    obtain ⟨v, hv, hpt, hchain⟩ :=
      greedyChain_aux hn2 F hu ha r rfl r le_rfl
    have hgb : greedyBound F a j = greedyBound F a r := by
      cases j with
      | zero => omega
      | succ j =>
          have hr_pos : 1 ≤ r := by
            have h := greedyStall_pos hn2 F a
            change 1 ≤ Nat.find (greedyState_exists_stall (by omega : 1 ≤ n) F a)
            exact h
          obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          simp only [greedyBound, hgs]
          rw [hr']
    refine ⟨v, hv, ?_, ?_⟩
    · rw [hgs]; exact hpt
    · rw [hgb, hgs]
      exact hchain

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

open MinimalFactorizationTrajectories.Proofs.Lemma26

theorem findTrans_iff_sweepStep {x : EdgeMarkedTree ℝ} {s t : Option ℝ × Address} :
    FindTrans x s t ↔ SweepStep x s t := by
  rfl

/-- At an integer time `time`, the sweep from the vertex of `a` is at a vertex whose point is
`partialProduct F time a`. -/
theorem sweepAt_greedyChain {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n)
    {u : Address} {a : Fin n} (hu : Present (realizationTree F) u)
    (ha : pointAt F u = some a) (time : ℕ) :
    ∃ w : Address, SweepAt (realization F 1) u (time : ℝ) w ∧
      pointAt F w = some (partialProduct F time a) := by
  classical
  have hn : 1 ≤ n := by omega
  let x := realization F 1
  let r := Nat.find (greedyState_exists_stall hn F a)
  have hr_spec := Nat.find_spec (greedyState_exists_stall hn F a)
  obtain ⟨hr_lt, hstall_r⟩ := hr_spec
  have hr_pos : 1 ≤ r := by
    have h := greedyStall_pos hn2 F a
    change 1 ≤ Nat.find (greedyState_exists_stall (by omega : 1 ≤ n) F a)
    exact h
  let P : ℕ → Prop := fun j => (greedyState F a j).2 ≤ time
  let j := Nat.findGreatest P r
  have hj_le : j ≤ r := Nat.findGreatest_le r
  have hjP : P j := Nat.findGreatest_spec (Nat.zero_le r) (by simp [P, greedyState_zero])
  have hj_time : (greedyState F a j).2 ≤ time := hjP
  have hjP1_aux : j < r → ¬ P (j + 1) := by
    intro hjr
    exact Nat.findGreatest_is_greatest (P := P) (n := r) (k := j + 1)
      (by show j < j + 1; omega) (by omega)
  obtain ⟨v, hv, hpt, hchain⟩ := greedyChain_vertex hn2 F hu ha j
  have hchain' : Relation.ReflTransGen (fun s s' => SweepStep x s s' ∧
      edgeLabel x s.2 s'.2 ≤ (time : ℝ)) (none, u) (greedyBound F a j, v) := by
    refine Relation.ReflTransGen.mono ?_ (none, u) (greedyBound F a j, v) hchain
    intro s t hst
    refine ⟨findTrans_iff_sweepStep.mp hst.1, le_trans hst.2 ?_⟩
    exact_mod_cast hj_time
  have hterm : ∀ z, SweepCandidate x (greedyBound F a j) v z → (time : ℝ) < edgeLabel x v z := by
    intro z hz
    obtain ⟨p, q, hp, hq, hadjpq, hlabel⟩ := pointAt_exists_of_treeAdjacent hn F hz.1.1
    have hp_eq : p = (greedyState F a j).1 := Option.some.inj (hp.symm.trans hpt)
    subst p
    have hq_ne : q ≠ (greedyState F a j).1 := hadjpq.ne.symm
    have hmove : transposition F (edgeTime F (greedyState F a j).1 q) (greedyState F a j).1 ≠
        (greedyState F a j).1 := by
      rw [(edgeTime_mem hn F hadjpq).2.2, Equiv.swap_apply_left]
      exact hq_ne
    have hle : edgeTime F (greedyState F a j).1 q ≤ n - 1 := (edgeTime_mem hn F hadjpq).2.1
    rw [hlabel]
    cases hgb : greedyBound F a j with
    | none =>
        have hj0 : j = 0 := by
          by_contra hjne
          obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [hj'] at hgb
          simp [greedyBound] at hgb
        have hjl : j < r := by omega
        have hP1 : ¬ P (j + 1) := hjP1_aux hjl
        have htime_lt_next : time < (greedyState F a (j + 1)).2 := by
          have : ¬ (greedyState F a (j + 1)).2 ≤ time := by simpa [P] using hP1
          omega
        cases hnext : nextEdgeLabel F (greedyState F a j).1 (greedyState F a j).2 with
        | none =>
            have hmin : j < Nat.find (greedyState_exists_stall hn F a) := by omega
            exact (Nat.find_min (greedyState_exists_stall hn F a) hmin ⟨by omega, hnext⟩).elim
        | some b =>
            have hgs_succ : (greedyState F a (j + 1)).2 = b := by
              rw [greedyState_succ]; unfold greedyStep; rw [hnext]
            have hzero_lt : (0 : ℕ) < edgeTime F (greedyState F a j).1 q :=
              (edgeTime_mem hn F hadjpq).1
            have hj_zero : (greedyState F a j).2 = 0 := by rw [hj0]; rfl
            have hmin_move : b ≤ edgeTime F (greedyState F a j).1 q := by
              apply nextEdgeLabel_le_of_move F hnext
              · rw [hj_zero]; exact hzero_lt
              · exact hle
              · exact hmove
            have htime_lt_b : time < b := by rw [← hgs_succ]; exact htime_lt_next
            exact_mod_cast lt_of_lt_of_le htime_lt_b hmin_move
    | some t0 =>
        have hj0 : j ≠ 0 := by
          intro h0; rw [h0] at hgb; cases hgb
        have ht_eq : t0 = ((greedyState F a j).2 : ℝ) := by
          obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [hj'] at hgb ⊢
          simp only [greedyBound, Option.some.injEq] at hgb
          exact hgb.symm
        have hedge_gt : (greedyState F a j).2 < edgeTime F (greedyState F a j).1 q := by
          have hreal : ((greedyState F a j).2 : ℝ) <
              (edgeTime F (greedyState F a j).1 q : ℝ) := by
            have := hz.1.2 t0 hgb
            rw [hlabel] at this
            rw [← ht_eq]
            exact this
          exact_mod_cast hreal
        by_cases hjr : j < r
        · have hjP1 : ¬ P (j + 1) := hjP1_aux hjr
          have htime_lt_next : time < (greedyState F a (j + 1)).2 := by
            have : ¬ (greedyState F a (j + 1)).2 ≤ time := by simpa [P] using hjP1
            omega
          cases hnext : nextEdgeLabel F (greedyState F a j).1 (greedyState F a j).2 with
          | none =>
              have hmin : j < Nat.find (greedyState_exists_stall hn F a) := by omega
              exact (Nat.find_min (greedyState_exists_stall hn F a) hmin ⟨by omega, hnext⟩).elim
          | some b =>
              have hgs_succ : (greedyState F a (j + 1)).2 = b := by
                rw [greedyState_succ]; unfold greedyStep; rw [hnext]
              have hmin_move : b ≤ edgeTime F (greedyState F a j).1 q :=
                nextEdgeLabel_le_of_move F hnext hedge_gt hle hmove
              have htime_lt_b : time < b := by rw [← hgs_succ]; exact htime_lt_next
              exact_mod_cast lt_of_lt_of_le htime_lt_b hmin_move
        · have hjeq : j = r := by omega
          have hstall_j : nextEdgeLabel F (greedyState F a j).1 (greedyState F a j).2 = none := by
            rw [hjeq]; exact hstall_r
          have hfix := (nextEdgeLabel_none_iff F (greedyState F a j).1
            (greedyState F a j).2).mp hstall_j
          exact absurd (hfix (edgeTime F (greedyState F a j).1 q) hedge_gt hle) hmove
  have hSweepAt : SweepAt x u (time : ℝ) v := ⟨greedyBound F a j, hchain', hv, hterm⟩
  have hpoint : pointAt F v = some (partialProduct F time a) := by
    have hgb : greedyBound F a j = some (((greedyState F a j).2 : ℕ) : ℝ) ∨ j = 0 := by
      cases j with
      | zero => right; rfl
      | succ j' => left; rfl
    have hfix : ∀ m, (greedyState F a j).2 < m → m ≤ time →
        transposition F m (greedyState F a j).1 = (greedyState F a j).1 := by
      intro m hm1 hm2
      by_cases hmn : n ≤ m
      · rw [transposition_eq_one_of_ge hn F hmn]
        rfl
      · have hmle : m ≤ n - 1 := by omega
        by_cases hjr : j < r
        · cases hnext : nextEdgeLabel F (greedyState F a j).1 (greedyState F a j).2 with
          | none =>
              have hmin : j < Nat.find (greedyState_exists_stall hn F a) := by omega
              exact (Nat.find_min (greedyState_exists_stall hn F a) hmin ⟨by omega, hnext⟩).elim
          | some b =>
              have hspec := nextEdgeLabel_spec F hnext
              have hjP1 : ¬ P (j + 1) := hjP1_aux hjr
              have hgs : (greedyState F a (j + 1)).2 = b := by
                rw [greedyState_succ]; unfold greedyStep; rw [hnext]
              have htime_lt_b : time < b := by
                have : ¬ (greedyState F a (j + 1)).2 ≤ time := by simpa [P] using hjP1
                omega
              have hm_lt_b : m < b := by omega
              exact hspec.2.2.2 m hm1 hm_lt_b
        · have hjeq : j = r := by omega
          have hstall_j : nextEdgeLabel F (greedyState F a j).1 (greedyState F a j).2 = none := by
            rw [hjeq]; exact hstall_r
          exact (nextEdgeLabel_none_iff F (greedyState F a j).1
            (greedyState F a j).2).mp hstall_j m hm1 hmle
    have hp_part : (greedyState F a j).1 = partialProduct F ((greedyState F a j).2) a :=
      greedyState_eq_partialProduct hn F a j
    have hpart : partialProduct F time a = partialProduct F ((greedyState F a j).2) a := by
      apply partialProduct_eq_of_fixed F (t := (greedyState F a j).2) (b := time) hj_time
      intro m hm1 hm2
      rw [← hp_part]
      exact hfix m hm1 hm2
    rw [hpt, hp_part, ← hpart]
  exact ⟨v, hSweepAt, hpoint⟩

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

open MinimalFactorizationTrajectories.Proofs.Lemma26

/-- The address of the point `a` in the realization tree of `F`, obtained from the Find orbit. -/
noncomputable def addressOfPoint {n : ℕ} (F : Factorization n) (a : Fin n) : Address :=
  (findStep (realization F 1))^[a.val] []

theorem pointAt_addressOfPoint {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n) (a : Fin n) :
    pointAt F (addressOfPoint F a) = some a := by
  have hn : 1 ≤ n := by omega
  have h := findStep_iterate_pointAt hn2 F a.val
  have hfin : (finRotate n)^[a.val] (⟨0, by omega⟩ : Fin n) = a :=
    finRotate_iterate_zero hn a.isLt
  rw [hfin] at h
  exact h

theorem present_addressOfPoint {n : ℕ} (hn2 : 2 ≤ n) (F : Factorization n) (a : Fin n) :
    Present (realizationTree F) (addressOfPoint F a) :=
  findStep_iterate_present hn2 F a.val

/-- The finite trajectory `X^{(n)}_i(k)` is the signed label of the vertex where the greedy sweep
from the vertex of `signedPoint n i` stands at time `k`. -/
theorem trajectory_eq_sweepVertex {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (F : Factorization n)
    (i : ℤ) (k : ℕ) :
    trajectory F i k = signedLabel ((pointAt F
      (sweepVertex (realization F 1) (addressOfPoint F (signedPoint n i)) (k : ℝ))).getD 0) := by
  let a := signedPoint n i
  obtain ⟨w, hSweep, hpoint⟩ :=
    sweepAt_greedyChain hn2 F (present_addressOfPoint hn2 F a)
      (pointAt_addressOfPoint hn2 F a) k
  have hw : sweepVertex (realization F 1) (addressOfPoint F a) (k : ℝ) = w := by
    classical
    unfold sweepVertex
    have hex : ∃ w', SweepAt (realization F 1) (addressOfPoint F a) (k : ℝ) w' := ⟨w, hSweep⟩
    rw [dite_eq_left hex]
    exact sweepAt_unique (genuineLabelsDistinct_realization (by omega) F)
      (Classical.choose_spec hex) hSweep
  rw [hw, hpoint]
  rfl

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11
