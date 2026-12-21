/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.FiniteSide
public import MinimalFactorizationTrajectories.Proofs.Theorem212

/-!
# Scaling invariance of the sweep

Positive scaling of edge marks scales the time parameter of the sweep by the same factor.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Spine
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11

namespace Sweep

open MinimalFactorizationTrajectories.Proofs.Theorem212

theorem sweepCandidate_iff_scaledCandidate (x : EdgeMarkedTree ℝ) (b : Option ℝ)
    (v w : Address) :
    SweepCandidate x b v w ↔ scaledCandidate true x b v w := by
  simp [SweepCandidate, scaledCandidate, SweepEligible, scaledEligible]

theorem sweepStep_iff_scaledTransition (x : EdgeMarkedTree ℝ) (s t : Option ℝ × Address) :
    SweepStep x s t ↔ scaledTransition true x s t := by
  simp [SweepStep, scaledTransition, SweepCandidate, scaledCandidate, SweepEligible, scaledEligible]

theorem sweepStep_scaleMarks_iff {c : ℝ} (hc : 0 < c) {x : EdgeMarkedTree ℝ}
    {s t : Option ℝ × Address} :
    SweepStep (scaleMarks c x) s t ↔
      SweepStep x (scaleState c⁻¹ s) (scaleState c⁻¹ t) := by
  have h := transition_scaleMarks hc true x (scaleState c⁻¹ s) (scaleState c⁻¹ t)
  have h1 : scaleState c (scaleState c⁻¹ s) = s := scaleState_scaleState_inv hc.ne' s
  have h2 : scaleState c (scaleState c⁻¹ t) = t := scaleState_scaleState_inv hc.ne' t
  rw [h1, h2] at h
  rw [sweepStep_iff_scaledTransition, sweepStep_iff_scaledTransition]
  exact h

theorem edgeLabel_scaleMarks_mk {c : ℝ} (x : EdgeMarkedTree ℝ) (s t : Option ℝ × Address) :
    edgeLabel (scaleMarks c x) s.2 t.2 = c * edgeLabel x s.2 t.2 :=
  edgeLabel_scaleMarks c x s.2 t.2

theorem reflTransGen_scaleMarks_le_bwd {c : ℝ} (hc : 0 < c) {x : EdgeMarkedTree ℝ}
    {t : ℝ} {s s' : Option ℝ × Address}
    (h : Relation.ReflTransGen (fun a b => SweepStep x a b ∧
      edgeLabel x a.2 b.2 ≤ t / c) s s') :
    Relation.ReflTransGen (fun a b => SweepStep (scaleMarks c x) a b ∧
      edgeLabel (scaleMarks c x) a.2 b.2 ≤ t) (scaleState c s) (scaleState c s') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b d hbd hbt ih =>
      refine ih.tail ⟨(sweepStep_scaleMarks_iff hc).mpr ?_, ?_⟩
      · have hbinv : scaleState c⁻¹ (scaleState c b) = b := by
          have h := scaleState_scaleState_inv (c := c⁻¹) (inv_ne_zero hc.ne') b
          rwa [inv_inv] at h
        have hdinv : scaleState c⁻¹ (scaleState c d) = d := by
          have h := scaleState_scaleState_inv (c := c⁻¹) (inv_ne_zero hc.ne') d
          rwa [inv_inv] at h
        simpa only [hbinv, hdinv] using hbt.1
      · have h2 := hbt.2
        rw [le_div_iff₀ hc] at h2
        rw [edgeLabel_scaleMarks_mk]
        simpa [scaleState, mul_comm] using h2

theorem reflTransGen_scaleMarks_le_fwd {c : ℝ} (hc : 0 < c) {x : EdgeMarkedTree ℝ}
    {t : ℝ} {s s' : Option ℝ × Address}
    (h : Relation.ReflTransGen (fun a b => SweepStep (scaleMarks c x) a b ∧
      edgeLabel (scaleMarks c x) a.2 b.2 ≤ t) (scaleState c s) s') :
    ∃ s'', s' = scaleState c s'' ∧
      Relation.ReflTransGen (fun a b => SweepStep x a b ∧
        edgeLabel x a.2 b.2 ≤ t / c) s s'' := by
  induction h with
  | refl => exact ⟨s, rfl, Relation.ReflTransGen.refl⟩
  | @tail b d hbd hbt ih =>
      obtain ⟨s', rfl, hs'⟩ := ih
      have hinv : scaleState c⁻¹ (scaleState c s') = s' := by
        have h := scaleState_scaleState_inv (c := c⁻¹) (inv_ne_zero hc.ne') s'
        rwa [inv_inv] at h
      let t' : Option ℝ × Address := scaleState c⁻¹ d
      have hd : d = scaleState c t' := (scaleState_scaleState_inv hc.ne' d).symm
      refine ⟨t', hd, hs'.tail ?_⟩
      have hbt' := hbt
      rw [sweepStep_scaleMarks_iff hc] at hbt'
      refine ⟨by simpa [t', hinv] using hbt'.1, ?_⟩
      have h2 := hbt'.2
      rw [edgeLabel_scaleMarks_mk] at h2
      rw [le_div_iff₀ hc]
      simpa [t', hinv, scaleState, mul_comm] using h2

theorem sweepAt_scaleMarks {c : ℝ} (hc : 0 < c) {x : EdgeMarkedTree ℝ} {u w : Address}
    {t : ℝ} :
    SweepAt (scaleMarks c x) u t w ↔ SweepAt x u (t / c) w := by
  have hmap_inv : ∀ b : Option ℝ, (b.map (c⁻¹ * ·)).map (c * ·) = b := by
    intro b
    cases b with
    | none => rfl
    | some r =>
        simp only [Option.map_some, Option.some.injEq]
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  constructor
  · rintro ⟨b, hchain, hpres, hterm⟩
    let b' := b.map (c⁻¹ * ·)
    obtain ⟨s'', hs'', hchain'⟩ :=
      reflTransGen_scaleMarks_le_fwd hc (s := (none, u)) (s' := (b, w)) (by
        simpa [scaleState] using hchain)
    have hs''_eq : s'' = (b', w) := by
      have h1 := congrArg (scaleState c⁻¹) hs''
      have h2 : scaleState c⁻¹ (scaleState c s'') = s'' := by
        have h := scaleState_scaleState_inv (c := c⁻¹) (inv_ne_zero hc.ne') s''
        rwa [inv_inv] at h
      rw [h2] at h1
      simpa [scaleState, b', Prod.mk.eta] using h1.symm
    rw [hs''_eq] at hchain'
    refine ⟨b', hchain', by simpa [scaleMarks] using hpres, ?_⟩
    intro z hz
    have hz' : SweepCandidate (scaleMarks c x) b w z := by
      have h1 : scaledCandidate true (scaleMarks c x) b w z := by
        have h2 := (candidate_scaleMarks hc true x b' w z).mpr
          ((sweepCandidate_iff_scaledCandidate x b' w z).mp hz)
        simpa [b', hmap_inv b] using h2
      exact (sweepCandidate_iff_scaledCandidate (scaleMarks c x) b w z).mpr h1
    have ht := hterm z hz'
    rw [edgeLabel_scaleMarks c x w z] at ht
    rw [div_lt_iff₀ hc]
    simpa [mul_comm] using ht
  · rintro ⟨b, hchain, hpres, hterm⟩
    refine ⟨b.map (c * ·), ?_, by simpa [scaleMarks] using hpres, ?_⟩
    · have hchain' := reflTransGen_scaleMarks_le_bwd hc hchain
      simpa [scaleState, Prod.mk.eta] using hchain'
    · intro z hz
      have hz' : SweepCandidate x b w z := by
        have h1 : SweepCandidate x b w z := by
          refine (sweepCandidate_iff_scaledCandidate x b w z).mpr ?_
          have h2 := (candidate_scaleMarks hc true x b w z).mp ?_
          · simpa [sweepCandidate_iff_scaledCandidate] using h2
          · simpa [scaledCandidate, SweepCandidate, scaledEligible, SweepEligible] using hz
        exact h1
      have ht := hterm z hz'
      rw [div_lt_iff₀ hc] at ht
      rw [edgeLabel_scaleMarks c x w z]
      simpa [mul_comm] using ht

theorem sweepVertex_scaleMarks (x : EdgeMarkedTree ℝ) (hdistinct : GenuineLabelsDistinct x)
    {c : ℝ} (hc : 0 < c) (u : Address) (t : ℝ) :
    sweepVertex (scaleMarks c x) u t = sweepVertex x u (t / c) := by
  classical
  by_cases hex : ∃ w, SweepAt x u (t / c) w
  · have hex' : ∃ w, SweepAt (scaleMarks c x) u t w := by
      obtain ⟨w, hw⟩ := hex
      exact ⟨w, (sweepAt_scaleMarks hc).mpr hw⟩
    unfold sweepVertex
    rw [dite_eq_left hex', dite_eq_left hex]
    exact sweepAt_unique (x := x) (v := u) (t := t / c) hdistinct
      ((sweepAt_scaleMarks (x := x) (u := u) (w := Classical.choose hex') (t := t) (c := c) hc).mp
        (Classical.choose_spec hex'))
      (Classical.choose_spec hex)
  · have hex' : ¬ ∃ w, SweepAt (scaleMarks c x) u t w := by
      intro h
      obtain ⟨w, hw⟩ := h
      exact hex ⟨w, (sweepAt_scaleMarks hc).mp hw⟩
    unfold sweepVertex
    rw [dite_eq_right hex', dite_eq_right hex]

end Sweep

end MinimalFactorizationTrajectories.Proofs.Theorem11
