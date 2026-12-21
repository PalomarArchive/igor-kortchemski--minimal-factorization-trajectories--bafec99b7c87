/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.AEPaths

/-!
# Finiteness of the limiting window index set

On a locally finite tree with distinct edge labels and no infinite decreasing path, the set of
vertices reachable from a fixed vertex by a finite decreasing path is finite. This yields the
almost-sure finiteness of `𝓘_A`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

variable {x : EdgeMarkedTree ℝ}

/-- One non-greedy decreasing step, updating the previous-label bound. -/
def DecStep (x : EdgeMarkedTree ℝ) (s t : Option ℝ × Address) : Prop :=
  TreeAdjacent x.1 s.2 t.2 ∧
    (∀ ℓ, s.1 = some ℓ → edgeLabel x s.2 t.2 < ℓ) ∧
    t.1 = some (edgeLabel x s.2 t.2)

theorem decStep_flip_wf (hD : NoInfiniteDecreasingPath x) :
    WellFounded (fun s t : Option ℝ × Address => DecStep x t s) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  -- `hf n : DecStep x (f n) (f (n + 1))` is a forward decreasing path
  let q : ℕ → Address := fun n => (f n).2
  have hqadj : ∀ n, TreeAdjacent x.1 (q n) (q (n + 1)) := fun n => (hf n).1
  have hqdec : ∀ n, edgeLabel x (q (n + 1)) (q (n + 2)) < edgeLabel x (q n) (q (n + 1)) := by
    intro n
    have hbound : (f (n + 1)).1 = some (edgeLabel x (q n) (q (n + 1))) := (hf n).2.2
    exact (hf (n + 1)).2.1 (edgeLabel x (q n) (q (n + 1))) hbound
  have hdec_to : ∀ m d, edgeLabel x (q (m + d + 1)) (q (m + d + 2)) <
      edgeLabel x (q m) (q (m + 1)) := by
    intro m d
    induction d with
    | zero => simpa using hqdec m
    | succ d ih =>
        have hstep := hqdec (m + d + 1)
        have heq : m + (d + 1) + 1 = (m + d + 1) + 1 := by omega
        rw [heq]
        exact lt_trans hstep ih
  have hqinj : Function.Injective (fun n => edgeLabel x (q n) (q (n + 1))) := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hn1 : m + (n - m - 1) + 1 = n := by omega
      have hn2 : m + (n - m - 1) + 2 = n + 1 := by omega
      have h := hdec_to m (n - m - 1)
      rw [hn1, hn2] at h
      exact (ne_of_lt h) hmn.symm
    · have hm1 : n + (m - n - 1) + 1 = m := by omega
      have hm2 : n + (m - n - 1) + 2 = m + 1 := by omega
      have h := hdec_to n (m - n - 1)
      rw [hm1, hm2] at h
      exact (ne_of_lt h) hmn
  have hqinj' := injective_of_treeAdjacent_of_injective_edgeLabel hqadj hqinj
  exact hD ⟨q, hqinj', fun n => ⟨hqadj n, hqdec n⟩⟩

theorem decStep_descendants_finite (hD : NoInfiniteDecreasingPath x) (s : Option ℝ × Address) :
    {t | Relation.ReflTransGen (DecStep x) s t}.Finite := by
  have hwf := decStep_flip_wf (x := x) hD
  induction s using hwf.induction with
  | _ s ih =>
      have hfinNext : {t | DecStep x s t}.Finite := by
        have hsub : {t | DecStep x s t} ⊆
            (fun v => (some (edgeLabel x s.2 v), v)) '' {v | TreeAdjacent x.1 s.2 v} := by
          rintro t ⟨hadj, helig, hb⟩
          exact ⟨t.2, hadj, Prod.ext (by rw [hb]) rfl⟩
        exact ((finite_treeAdjacents s.2).image _).subset hsub
      have hsub : {u | Relation.ReflTransGen (DecStep x) s u} ⊆
          {s} ∪ ⋃ t ∈ {t | DecStep x s t},
            {u | Relation.ReflTransGen (DecStep x) t u} := by
        intro u hu
        rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨t, hst, htu⟩
        · exact Or.inl rfl
        · exact Or.inr (Set.mem_biUnion hst htu)
      exact (Set.finite_singleton s |>.union
        (hfinNext.biUnion fun t ht => ih t ht)).subset hsub

/-- Vertices reachable from `w` by a finite decreasing path (with the final edge included). -/
def reachSet (x : EdgeMarkedTree ℝ) (w : Address) : Set Address :=
  {v | ∃ s : Option ℝ × Address,
    Relation.ReflTransGen (DecStep x) (none, w) s ∧
      (s.2 = v ∨ TreeAdjacent x.1 s.2 v)}

theorem reachSet_finite (hD : NoInfiniteDecreasingPath x) (w : Address) :
    (reachSet x w).Finite := by
  have hdesc := decStep_descendants_finite (x := x) hD (none, w)
  have hsub : reachSet x w ⊆ ⋃ s ∈ {s | Relation.ReflTransGen (DecStep x) (none, w) s},
      ({s.2} ∪ {v | TreeAdjacent x.1 s.2 v}) := by
    intro v hv
    obtain ⟨s, hs, hvs⟩ := hv
    refine Set.mem_biUnion hs ?_
    rcases hvs with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr hadj
  refine (hdesc.biUnion ?_).subset hsub
  intro s hs
  exact (Set.finite_singleton s.2).union (finite_treeAdjacents s.2)

/-- Reversing a prefix of a sweep chain gives a decreasing chain from the current vertex to the
starting vertex. -/
theorem prefixState_reach_aux {s0 : Option ℝ × Address} {s1 : Option ℝ × Address}
    {L' : List (Option ℝ × Address)} {sEnd : Option ℝ × Address}
    (hL : SweepChainFrom x s0 (s1 :: L') sEnd) (t : ℝ) :
    let s := prefixState x t s0 (s1 :: L')
    s = s0 ∨ Relation.ReflTransGen (DecStep x) (none, s.2)
      (some (edgeLabel x s0.2 s1.2), s0.2) := by
  dsimp only
  induction L' generalizing s0 s1 with
  | nil =>
      obtain ⟨hstep, hL'⟩ := hL
      change (if edgeLabel x s0.2 s1.2 ≤ t then s1 else s0) = s0 ∨
        Relation.ReflTransGen (DecStep x) (none, (if edgeLabel x s0.2 s1.2 ≤ t then s1 else s0).2)
          (some (edgeLabel x s0.2 s1.2), s0.2)
      by_cases hle : edgeLabel x s0.2 s1.2 ≤ t
      · rw [ite_eq_left hle]
        right
        refine Relation.ReflTransGen.single ⟨treeAdjacent_comm hstep.2.1.1.1, ?_, ?_⟩
        · intro ℓ hℓ
          cases hℓ
        · rw [edgeLabel_comm hstep.2.1.1.1]
      · rw [ite_eq_right hle]
        exact Or.inl rfl
  | cons s2 L'' ih =>
      rcases hL with ⟨hstep, hstep2, hrest2⟩
      change (if edgeLabel x s0.2 s1.2 ≤ t then prefixState x t s1 (s2 :: L'') else s0) = s0 ∨
        Relation.ReflTransGen (DecStep x)
          (none, (if edgeLabel x s0.2 s1.2 ≤ t then prefixState x t s1 (s2 :: L'') else s0).2)
          (some (edgeLabel x s0.2 s1.2), s0.2)
      by_cases hle : edgeLabel x s0.2 s1.2 ≤ t
      · rw [ite_eq_left hle]
        by_cases hs1 : prefixState x t s1 (s2 :: L'') = s1
        · rw [hs1]
          right
          refine Relation.ReflTransGen.single ⟨treeAdjacent_comm hstep.2.1.1.1, ?_, ?_⟩
          · intro ℓ hℓ
            cases hℓ
          · rw [edgeLabel_comm hstep.2.1.1.1]
        · have ih' := ih (s0 := s1) (s1 := s2) ⟨hstep2, hrest2⟩
          rcases ih' with h | h
          · exact (hs1 h).elim
          · right
            have hb : s1.1 = some (edgeLabel x s0.2 s1.2) := sweepStep_bound_eq hstep
            have hlt : edgeLabel x s0.2 s1.2 < edgeLabel x s1.2 s2.2 :=
              hstep2.2.1.1.2 (edgeLabel x s0.2 s1.2) hb
            refine Relation.ReflTransGen.tail h ⟨treeAdjacent_comm hstep.2.1.1.1, ?_, ?_⟩
            · intro ℓ hℓ
              injection hℓ with hℓ'
              change edgeLabel x s1.2 s0.2 < ℓ
              rw [← hℓ', ← edgeLabel_comm hstep.2.1.1.1]
              exact hlt
            · rw [edgeLabel_comm hstep.2.1.1.1]
      · rw [ite_eq_right hle]
        exact Or.inl rfl

theorem labelledVertex_mem_reachSet (hI : NoInfiniteIncreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) (i : ℤ) (t : ℝ) :
    labelledVertex x i ∈ reachSet x (sweepVertex x (labelledVertex x i) t) := by
  have hv := Orbit.labelledVertex_present (x := x) i
  obtain ⟨b_f, L, hL, hterm⟩ := exists_sweepChain_to_findStep (x := x) hI hdistinct hv
  have hsw := sweepVertex_eq_prefixState hdistinct hv hL hterm t
  cases L with
  | nil =>
      have h_eq : (b_f, findStep x (labelledVertex x i)) = (none, labelledVertex x i) := hL
      have h2 : findStep x (labelledVertex x i) = labelledVertex x i := congrArg Prod.snd h_eq
      rw [hsw]
      simp only [prefixState]
      exact ⟨(none, labelledVertex x i), Relation.ReflTransGen.refl, Or.inl rfl⟩
  | cons s1 L' =>
      have hReach := prefixState_reach_aux (x := x) hL t
      rw [hsw]
      rcases hReach with h0 | hpos
      · refine ⟨(none, (prefixState x t (none, labelledVertex x i) (s1 :: L')).2),
          Relation.ReflTransGen.refl, Or.inl ?_⟩
        have h2 : (prefixState x t (none, labelledVertex x i) (s1 :: L')).2 =
            labelledVertex x i := by rw [h0]
        exact h2
      · refine ⟨(some (edgeLabel x (none, labelledVertex x i).2 s1.2),
          labelledVertex x i), hpos, Or.inl rfl⟩

/-- The set of integers `z` with `|z| ≤ A` is finite. -/
theorem finite_int_abs_le (A : ℝ) : {z : ℤ | |(z : ℝ)| ≤ A}.Finite := by
  by_cases hA0 : 0 ≤ A
  · have hsub : {z : ℤ | |(z : ℝ)| ≤ A} ⊆
        (Finset.Icc (-(Nat.floor A : ℤ)) (Nat.floor A : ℤ) : Finset ℤ) := by
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_Icc]
      have hzle : (z : ℝ) ≤ A := le_of_abs_le hz
      have hzge : -A ≤ (z : ℝ) := neg_le_of_abs_le hz
      have hfA : (Nat.floor A : ℝ) ≤ A := Nat.floor_le hA0
      have hA_lt : A < (Nat.floor A : ℝ) + 1 := Nat.lt_floor_add_one A
      constructor
      · by_contra h
        have hlt : z ≤ -(Nat.floor A : ℤ) - 1 := by omega
        have hlt' : (z : ℝ) ≤ -(Nat.floor A : ℝ) - 1 := by exact_mod_cast hlt
        linarith
      · by_contra h
        have hlt : (Nat.floor A : ℤ) + 1 ≤ z := by omega
        have hlt' : (Nat.floor A : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hlt
        linarith
    exact (Finset.finite_toSet _).subset hsub
  · have hempty : {z : ℤ | |(z : ℝ)| ≤ A} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have h0 : 0 ≤ |(z : ℝ)| := abs_nonneg _
      linarith [not_le.mp hA0]
    rw [hempty]
    exact Set.finite_empty

/-- Almost surely, for every `A ≥ 1`, the limiting window index set `𝓘_A` is finite. -/
theorem ae_limitWindowSet_finite :
    ∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), ∀ A : ℝ, 1 ≤ A →
      (limitWindowSet x A).Finite := by
  filter_upwards [ae_findOfind_total_poissonOne] with x hstruct
  obtain ⟨hone, hI, hD, hdistinct⟩ := hstruct
  intro A hA
  have hZfin := finite_int_abs_le A
  let U : Set Address := {w | Present x.1 w ∧ |(vertexLabel x w : ℝ)| ≤ A}
  have hUfin : U.Finite := by
    have himg : (vertexLabel x) '' U ⊆ {z : ℤ | |(z : ℝ)| ≤ A} := by
      rintro z ⟨w, hw, rfl⟩
      exact hw.2
    have hinjOn : Set.InjOn (vertexLabel x) U := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 := Orbit.eq_labelledVertex_of_findOFindLabelInfty_eq_some
        (findOFindLabelInfty_eq_some_vertexLabel hone hI hD hdistinct hw₁.1)
      have h2 := Orbit.eq_labelledVertex_of_findOFindLabelInfty_eq_some
        (findOFindLabelInfty_eq_some_vertexLabel hone hI hD hdistinct hw₂.1)
      rw [h1, h2, heq]
    exact Set.Finite.of_finite_image (hZfin.subset himg) hinjOn
  let V : Set Address := ⋃ w ∈ U, reachSet x w
  have hVfin : V.Finite := hUfin.biUnion fun w hw => reachSet_finite (x := x) hD w
  have hsub : limitWindowSet x A ⊆ (labelledVertex x) ⁻¹' V := by
    intro i hi
    obtain ⟨t, ht, hval⟩ := hi
    have hlab : limitTrajectory x i t =
        vertexLabel x (sweepVertex x (labelledVertex x i) t) :=
      limitTrajectory_eq_vertexLabel hone hI hD hdistinct i t
    have hpres : Present x.1 (sweepVertex x (labelledVertex x i) t) := by
      obtain ⟨_, _, hp, _⟩ := sweepAt_sweepVertex hI hdistinct
        (Orbit.labelledVertex_present (x := x) i) t
      exact hp
    have hmem : |(vertexLabel x (sweepVertex x (labelledVertex x i) t) : ℝ)| ≤ A := by
      rw [← hlab]
      exact hval
    exact Set.mem_biUnion ⟨hpres, hmem⟩
      (labelledVertex_mem_reachSet (x := x) hI hdistinct i t)
  have hinj : Set.InjOn (labelledVertex x) ((labelledVertex x) ⁻¹' V) := by
    intro i _ j _ h
    exact Orbit.labelledVertex_injective hone hI hD hdistinct h
  exact (Set.Finite.preimage hinj hVfin).subset hsub

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

/-- Combined almost-sure path properties and finiteness of the limiting window index sets. -/
theorem ae_limitTrajectory_and_windowSet :
    (∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), ∀ i : ℤ,
      IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (limitTrajectory x i t : ℝ)) ∧
      (∃ s : Finset ℝ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
        (∀ r ∈ s, ¬ (t₁ < r ∧ r ≤ t₂)) → limitTrajectory x i t₁ = limitTrajectory x i t₂) ∧
      limitTrajectory x i 0 = i ∧ limitTrajectory x i 1 = i + 1) ∧
    (∀ A : ℝ, 1 ≤ A →
      ∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), (limitWindowSet x A).Finite) := by
  refine ⟨ae_limitTrajectory_properties, fun A hA => ?_⟩
  exact ae_limitWindowSet_finite.mono fun x hx => hx A hA

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11
