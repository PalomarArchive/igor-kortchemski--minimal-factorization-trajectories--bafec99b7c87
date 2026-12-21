/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.WindowFinite
public import MinimalFactorizationTrajectories.Proofs.Theorem11.FiniteEV

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine
open Set

namespace MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep

/-- One step of an arbitrary increasing path, retaining the last edge mark. -/
def IncStep (x : EdgeMarkedTree ℝ) (s t : Option ℝ × Address) : Prop :=
  SweepEligible x s.1 s.2 t.2 ∧ t.1 = some (edgeLabel x s.2 t.2)

/-- Reversing the mark order interchanges increasing and decreasing paths. -/
def negMarks (x : EdgeMarkedTree ℝ) : EdgeMarkedTree ℝ := (x.1, fun u => -x.2 u)

theorem edgeLabel_negMarks (x : EdgeMarkedTree ℝ) (u v : Address) :
    edgeLabel (negMarks x) u v = -edgeLabel x u v := by
  by_cases h : TreeAdjacent x.1 u v
  · have hn : TreeAdjacent (negMarks x).1 u v := h
    rcases h.2.2 with hu | hv
    · rw [edgeLabel_eq_mark_left hn hu.1 hu.2.symm,
        edgeLabel_eq_mark_left h hu.1 hu.2.symm]
      rfl
    · rw [edgeLabel_eq_mark_right hn hv.1 hv.2.symm,
        edgeLabel_eq_mark_right h hv.1 hv.2.symm]
      rfl
  · have hn : ¬ TreeAdjacent (negMarks x).1 u v := h
    rw [edgeLabel, ite_eq_right hn, edgeLabel, ite_eq_right h, neg_zero]

theorem noInfiniteDecreasingPath_negMarks {x : EdgeMarkedTree ℝ}
    (hI : NoInfiniteIncreasingPath x) : NoInfiniteDecreasingPath (negMarks x) := by
  rintro ⟨p, hp, h⟩
  apply hI
  refine ⟨p, hp, fun n => ⟨(h n).1, ?_⟩⟩
  have hn := (h n).2
  rw [edgeLabel_negMarks, edgeLabel_negMarks, neg_lt_neg_iff] at hn
  exact hn

/-- Change the mark component of a sweep state while preserving its address. -/
def mapState (f : ℝ → ℝ) (g : Address → Address) (s : Option ℝ × Address) :
    Option ℝ × Address := (s.1.map f, g s.2)

theorem neg_incStep_iff {x : EdgeMarkedTree ℝ} {s t : Option ℝ × Address} :
    DecStep (negMarks x) (mapState Neg.neg id s) (mapState Neg.neg id t) ↔ IncStep x s t := by
  rcases s with ⟨b, u⟩
  rcases t with ⟨c, v⟩
  simp only [DecStep, IncStep, SweepEligible, mapState, edgeLabel_negMarks, id_eq]
  cases b <;> cases c <;> simp [negMarks, and_assoc]

theorem incStep_descendants_finite {x : EdgeMarkedTree ℝ}
    (hI : NoInfiniteIncreasingPath x) (s : Option ℝ × Address) :
    {t | Relation.ReflTransGen (IncStep x) s t}.Finite := by
  let f := mapState Neg.neg id
  have hf : Function.Involutive f := by
    rintro ⟨b, u⟩
    cases b <;> simp [f, mapState]
  refine ((decStep_descendants_finite (noInfiniteDecreasingPath_negMarks hI) (f s)).preimage
    hf.injective.injOn).subset ?_
  intro t ht
  change Relation.ReflTransGen (IncStep x) s t at ht
  change Relation.ReflTransGen (DecStep (negMarks x)) (f s) (f t)
  induction ht with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail (neg_incStep_iff.mpr h)

/-- The set of states that a sweep can visit from a vertex is bounded by the increasing descendants. -/
theorem sweepAt_vertices_within {x : EdgeMarkedTree ℝ} {v w : Address} {t : ℝ}
    (h : SweepAt x v t w) : ∃ b, Relation.ReflTransGen (IncStep x) (none, v) (b, w) := by
  obtain ⟨b, hsteps, _, _⟩ := h
  exact ⟨b, Relation.ReflTransGen.mono
    (fun _ _ h => ⟨h.1.2.1.1, sweepStep_bound_eq h.1⟩) _ _ hsteps⟩

/-- The reversal of an increasing path is a decreasing path. Its initial bound can be
any value greater than the last edge of the increasing path. -/
theorem reverse_incStep {x : EdgeMarkedTree ℝ} {a b : Option ℝ × Address}
    (h : Relation.ReflTransGen (IncStep x) a b) :
    ∀ c : Option ℝ, (∀ r q, b.1 = some r → c = some q → r < q) →
      ∃ d, Relation.ReflTransGen (DecStep x) (c, b.2) (d, a.2) := by
  induction h with
  | refl => exact fun c _ => ⟨c, Relation.ReflTransGen.refl⟩
  | @tail b b' h hb ih =>
      intro c hc
      have hadj := hb.1.1
      have hmark := edgeLabel_comm hadj
      obtain ⟨d, hd⟩ := ih (some (edgeLabel x b.2 b'.2)) (by
        intro r q hr hq
        rw [← Option.some.inj hq]
        exact hb.1.2 r hr)
      refine ⟨d, Relation.ReflTransGen.head
        (b := (some (edgeLabel x b.2 b'.2), b.2)) ⟨treeAdjacent_comm hadj, ?_, ?_⟩ hd⟩
      · intro q hq
        rw [← hmark]
        exact hc _ _ hb.2 hq
      · exact congrArg some hmark

/-- A trajectory entering a vertex must have started at a decreasing descendant of it. -/
theorem sweepAt_reverse {x : EdgeMarkedTree ℝ} {v w : Address} {t : ℝ}
    (h : SweepAt x v t w) : ∃ b, Relation.ReflTransGen (DecStep x) (none, w) (b, v) := by
  obtain ⟨b, hb⟩ := sweepAt_vertices_within h
  exact reverse_incStep hb none (by simp)

/-- A finite family of decreasing searches, together with all increasing paths from their
endpoints, stays strictly inside some ball. -/
theorem exists_height_dec_inc {x : EdgeMarkedTree ℝ} (hD : NoInfiniteDecreasingPath x)
    (hI : NoInfiniteIncreasingPath x) {U : Set Address} (hU : U.Finite) :
    ∃ H : ℕ, ∀ w ∈ U, ∀ s, Relation.ReflTransGen (DecStep x) (none, w) s →
      ∀ t, Relation.ReflTransGen (IncStep x) (none, s.2) t → t.2.length < H := by
  let S : Set Address := ⋃ w ∈ U, ⋃ s ∈ {s | Relation.ReflTransGen (DecStep x) (none, w) s},
    Prod.snd '' {t | Relation.ReflTransGen (IncStep x) (none, s.2) t}
  have hS : S.Finite := hU.biUnion fun w _ =>
    (decStep_descendants_finite hD (none, w)).biUnion fun s _ =>
      (incStep_descendants_finite hI (none, s.2)).image Prod.snd
  refine ⟨(hS.toFinset.sup List.length) + 1, fun w hw s hs t ht => Nat.lt_succ_of_le ?_⟩
  refine Finset.le_sup (f := List.length) (hS.mem_toFinset.mpr ?_)
  exact mem_iUnion₂.mpr ⟨w, hw, mem_iUnion₂.mpr ⟨s, hs, ⟨t, ht, rfl⟩⟩⟩


/-- The two balls agree as labelled graphs, with edge marks transported by an increasing
change of time. The adjacency hypotheses apply to all neighbors of interior vertices. -/
structure SweepBallComparison (x y : EdgeMarkedTree ℝ) (H : ℕ) (θ : ℝ ≃o ℝ) where
  forward : Address → Address
  backward : Address → Address
  bij_forward : ∀ u, Present x.1 u → u.length ≤ H → backward (forward u) = u
  bij_backward : ∀ v, Present y.1 v → v.length ≤ H → forward (backward v) = v
  present_forward : ∀ u, Present x.1 u → u.length ≤ H → Present y.1 (forward u)
  depth_forward : ∀ u, Present x.1 u → u.length ≤ H → (forward u).length = u.length
  adj_forward : ∀ u v, u.length < H → TreeAdjacent x.1 u v →
    TreeAdjacent y.1 (forward u) (forward v)
  adj_backward : ∀ u v, u.length < H → TreeAdjacent y.1 (forward u) v →
    Present x.1 u → TreeAdjacent x.1 u (backward v)
  edge : ∀ u v, u.length < H → TreeAdjacent x.1 u v →
    edgeLabel y (forward u) (forward v) = θ (edgeLabel x u v)

theorem length_le_of_adjacent {T : Tree} {u v : Address} (h : TreeAdjacent T u v) :
    v.length ≤ u.length + 1 := by
  rcases h.2.2 with ⟨_, h⟩ | ⟨_, h⟩
  · rw [← h, List.length_dropLast]
    omega
  · rw [← h, List.length_dropLast]
    omega

namespace SweepBallComparison

variable {x y : EdgeMarkedTree ℝ} {H : ℕ} {θ : ℝ ≃o ℝ}
variable (B : SweepBallComparison x y H θ)

theorem adj_transport {u v : Address} (hu : Present x.1 u) (hd : u.length < H)
    (h : TreeAdjacent y.1 (B.forward u) v) :
    TreeAdjacent x.1 u (B.backward v) ∧ B.forward (B.backward v) = v := by
  refine ⟨B.adj_backward _ _ hd h hu, B.bij_backward _ h.2.1 ?_⟩
  have hh := length_le_of_adjacent h
  rw [B.depth_forward u hu hd.le] at hh
  omega

theorem eligible_transport {b : Option ℝ} {u v : Address} (_hu : Present x.1 u)
    (hd : u.length < H) (hv : TreeAdjacent x.1 u v) :
    SweepEligible y (b.map θ) (B.forward u) (B.forward v) ↔ SweepEligible x b u v := by
  cases b <;> simp [SweepEligible, B.adj_forward _ _ hd hv, hv, B.edge _ _ hd hv]

theorem candidate_forward {b : Option ℝ} {u v : Address} (hd : u.length < H)
    (h : SweepCandidate x b u v) : SweepCandidate y (b.map θ) (B.forward u) (B.forward v) := by
  have hv := h.1.1
  refine ⟨(B.eligible_transport hv.1 hd hv).mpr h.1, ?_⟩
  intro w hw
  obtain ⟨ha, he⟩ := B.adj_transport hv.1 hd hw.1
  have hw' := (B.eligible_transport hv.1 hd ha).mp (he.symm ▸ hw)
  rw [← he, B.edge _ _ hd hv, B.edge _ _ hd ha]
  exact θ.monotone (h.2 _ hw')

theorem candidate_backward {b : Option ℝ} {u v : Address} (hu : Present x.1 u)
    (hd : u.length < H) (h : SweepCandidate y (b.map θ) (B.forward u) v) :
    SweepCandidate x b u (B.backward v) := by
  obtain ⟨ha, he⟩ := B.adj_transport hu hd h.1.1
  refine ⟨(B.eligible_transport hu hd ha).mp (he.symm ▸ h.1), ?_⟩
  intro w hw
  apply θ.le_iff_le.mp
  rw [← B.edge _ _ hd ha, ← B.edge _ _ hd hw.1, he]
  exact h.2 _ ((B.eligible_transport hu hd hw.1).mpr hw)

theorem step_forward (hy : GenuineLabelsDistinct y) {s t : Option ℝ × Address}
    (hd : s.2.length < H) (h : SweepStep x s t) :
    SweepStep y (mapState θ B.forward s) (mapState θ B.forward t) := by
  have hc := B.candidate_forward hd h.2.1
  refine ⟨⟨B.forward t.2, hc, fun w hw => sweepCandidate_eq_of_genuineLabelsDistinct hy hw hc⟩,
    hc, ?_⟩
  change t.1.map θ = some (edgeLabel y (B.forward s.2) (B.forward t.2))
  rw [B.edge _ _ hd (sweepStep_eligible h), sweepStep_bound_eq h, Option.map_some]

/-- Every increasing prefix from a controlled start transports across the matched ball. -/
theorem sweep_forward (hy : GenuineLabelsDistinct y) {v w : Address} {t : ℝ}
    (hheight : ∀ s, Relation.ReflTransGen (IncStep x) (none, v) s → s.2.length < H)
    (h : SweepAt x v t w) : SweepAt y (B.forward v) (θ t) (B.forward w) := by
  obtain ⟨b, hsteps, hw, hstop⟩ := h
  let r (a b : Option ℝ × Address) := SweepStep x a b ∧ edgeLabel x a.2 b.2 ≤ t
  have hinc (s : Option ℝ × Address) (hs : Relation.ReflTransGen r (none, v) s) :
      Relation.ReflTransGen (IncStep x) (none, v) s :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1.2.1.1, h.1.2.2⟩) _ _ hs
  have hsteps' (s : Option ℝ × Address) (hs : Relation.ReflTransGen r (none, v) s) :
      Relation.ReflTransGen (fun a b => SweepStep y a b ∧ edgeLabel y a.2 b.2 ≤ θ t)
        (none, B.forward v) (mapState θ B.forward s) := by
    induction hs with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a c hpre hstep ih =>
        have hd := hheight _ (hinc a hpre)
        refine ih.tail ⟨B.step_forward hy hd hstep.1, ?_⟩
        change edgeLabel y (B.forward a.2) (B.forward c.2) ≤ θ t
        rw [B.edge _ _ hd (sweepStep_eligible hstep.1)]
        exact θ.monotone hstep.2
  have hd := hheight _ (hinc (b, w) hsteps)
  refine ⟨b.map θ, hsteps' (b, w) hsteps, B.present_forward w hw hd.le, ?_⟩
  intro z hz
  obtain ⟨hadj, he⟩ := B.adj_transport hw hd hz.1.1
  rw [← he, B.edge _ _ hd hadj]
  exact θ.strictMono (hstop _ (B.candidate_backward hw hd hz))

/-- A decreasing path in the second tree starting at the image of a controlled vertex
lifts to a decreasing path in the first tree. -/
theorem dec_lift {w : Address} (hw : Present x.1 w)
    (hheight : ∀ s, Relation.ReflTransGen (DecStep x) (none, w) s → s.2.length < H)
    {t : Option ℝ × Address}
    (h : Relation.ReflTransGen (DecStep y) (none, B.forward w) t) :
    ∃ s, Relation.ReflTransGen (DecStep x) (none, w) s ∧ Present x.1 s.2 ∧
      mapState θ B.forward s = t := by
  induction h with
  | refl => exact ⟨(none, w), Relation.ReflTransGen.refl, hw, rfl⟩
  | @tail a b hpre hstep ih =>
      obtain ⟨s, hs, hps, rfl⟩ := ih
      have hd := hheight s hs
      obtain ⟨hadj, he⟩ := B.adj_transport hps hd hstep.1
      let z := B.backward b.2
      have hm : edgeLabel y (B.forward s.2) b.2 = θ (edgeLabel x s.2 z) := by
        rw [← he]
        exact B.edge _ _ hd hadj
      have hdec : DecStep x s (some (edgeLabel x s.2 z), z) := by
        refine ⟨hadj, ?_, rfl⟩
        intro r hr
        apply θ.lt_iff_lt.mp
        rw [← hm]
        exact hstep.2.1 (θ r) (by change s.1.map θ = _; simp [hr])
      refine ⟨_, hs.tail hdec, hadj.2.1, Prod.ext ?_ he⟩
      change some (θ (edgeLabel x s.2 z)) = b.1
      exact (congrArg some hm.symm).trans hstep.2.2.symm

end SweepBallComparison

end MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep
