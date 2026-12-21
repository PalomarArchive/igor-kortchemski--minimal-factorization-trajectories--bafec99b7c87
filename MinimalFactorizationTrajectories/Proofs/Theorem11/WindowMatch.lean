/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.SweepBall
public import BGW.Skorokhod.Continuous

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine BGW.Skorokhod Set
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep

/-- Every present vertex has a label, and each realized integer labels just one vertex. -/
def EVLabelsUnique (r : VertexLabel) (x : EdgeMarkedTree (ℝ × VertexLabel)) : Prop :=
  (∀ u, Present x.1 u → ∃ i : ℤ, evVertexLabel r x u = some i) ∧
  ∀ u v, Present x.1 u → Present x.1 v → evVertexLabel r x u = evVertexLabel r x v → u = v

theorem evVertex_of_label {r : VertexLabel} {x : EdgeMarkedTree (ℝ × VertexLabel)}
    (h : EVLabelsUnique r x) {u : Address} (hu : Present x.1 u) {i : ℤ}
    (hi : evVertexLabel r x u = some i) : evVertex r x i = u := by
  classical
  have hex : ∃ v, Present x.1 v ∧ evVertexLabel r x v = some i := ⟨u, hu, hi⟩
  unfold evVertex
  rw [dite_eq_left hex]
  have hc := Classical.choose_spec hex
  exact h.2 _ _ hc.1 hu (hc.2.trans hi.symm)

theorem evTrajectory_of_sweep {r : VertexLabel} {x : EdgeMarkedTree (ℝ × VertexLabel)}
    (hl : EVLabelsUnique r x) (hd : GenuineLabelsDistinct (evReal x)) {i : ℤ}
    {u v : Address} (hu : Present x.1 u) (hi : evVertexLabel r x u = some i)
    {t : ℝ} (hs : SweepAt (evReal x) u t v) :
    evTrajectory r x i t = (evVertexLabel r x v).getD 0 := by
  rw [evTrajectory, evVertex_of_label hl hu hi, ← eq_sweepVertex_of_sweepAt hd hs]

theorem evWindowSet_of_sweep {r : VertexLabel} {x : EdgeMarkedTree (ℝ × VertexLabel)}
    (hl : EVLabelsUnique r x) (hd : GenuineLabelsDistinct (evReal x)) {i : ℤ}
    {u v : Address} (hu : Present x.1 u) (hi : evVertexLabel r x u = some i)
    {t A : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : SweepAt (evReal x) u t v)
    (htv : |((evVertexLabel r x v).getD 0 : ℝ)| ≤ A) : i ∈ evWindowSet r x A :=
  ⟨⟨u, hu, hi⟩, t, ht, evTrajectory_of_sweep hl hd hu hi hs ▸ htv⟩

theorem exists_sweep_of_evWindowSet {r : VertexLabel} {x : EdgeMarkedTree (ℝ × VertexLabel)}
    (hl : EVLabelsUnique r x) (hI : NoInfiniteIncreasingPath (evReal x))
    (hd : GenuineLabelsDistinct (evReal x)) {i : ℤ} {A : ℝ} (hi : i ∈ evWindowSet r x A) :
    ∃ (u v : Address) (t : ℝ), Present x.1 u ∧ Present x.1 v ∧
      evVertexLabel r x u = some i ∧ t ∈ Icc (0 : ℝ) 1 ∧ SweepAt (evReal x) u t v ∧
      |((evVertexLabel r x v).getD 0 : ℝ)| ≤ A := by
  obtain ⟨⟨u, hu, hlabel⟩, t, ht, hw⟩ := hi
  have hs := sweepAt_sweepVertex hI hd hu t
  exact ⟨u, _, t, hu, hs.choose_spec.2.1, hlabel, ht, hs,
    evTrajectory_of_sweep hl hd hu hlabel hs ▸ hw⟩

theorem evTrajectory_cadlag {r : VertexLabel} {x : EdgeMarkedTree (ℝ × VertexLabel)}
    (hI : NoInfiniteIncreasingPath (evReal x)) (hd : GenuineLabelsDistinct (evReal x))
    {i : ℤ} {u : Address} (hu : Present x.1 u) (hi : evVertex r x i = u) :
    IsCadlag (fun t : Icc (0 : ℝ) 1 => (evTrajectory r x i t : ℝ)) := by
  obtain ⟨b, L, hL, hstop⟩ := exists_sweepChain_to_findStep hI hd hu
  refine isCadlag_of_stepFinset (T := 1) (f := fun t => (evTrajectory r x i t : ℝ))
    (S := ChainLabelSet (evReal x) (none, u) L) ?_
  intro t₁ t₂ hle hno
  simp only [evTrajectory, hi, sweepVertex_eq_prefixState hd hu hL hstop,
    prefixState_eq_of_no_between hle hno]

/-- A ball containing all decreasing searches from window vertices and all increasing paths
from the discovered vertices determines the indices and aligns their trajectories. -/
theorem evWindow_match {rx ry : VertexLabel} {x y : EdgeMarkedTree (ℝ × VertexLabel)}
    {A : ℝ} {H : ℕ} {θ : ℝ ≃o ℝ}
    (B : SweepBallComparison (evReal x) (evReal y) H θ)
    (h0 : θ 0 = 0) (h1 : θ 1 = 1)
    (hlx : EVLabelsUnique rx x) (hly : EVLabelsUnique ry y)
    (hIx : NoInfiniteIncreasingPath (evReal x)) (hIy : NoInfiniteIncreasingPath (evReal y))
    (hdx : GenuineLabelsDistinct (evReal x)) (hdy : GenuineLabelsDistinct (evReal y))
    (hlabels : ∀ u, Present x.1 u → u.length ≤ H →
      evVertexLabel ry y (B.forward u) = evVertexLabel rx x u)
    (hall : ∀ j : ℤ, |(j : ℝ)| ≤ A → ∃ v, Present x.1 v ∧ evVertexLabel rx x v = some j)
    (hheight : ∀ v, Present x.1 v → |((evVertexLabel rx x v).getD 0 : ℝ)| ≤ A →
      ∀ s, Relation.ReflTransGen (DecStep (evReal x)) (none, v) s →
      ∀ t, Relation.ReflTransGen (IncStep (evReal x)) (none, s.2) t → t.2.length < H) :
    evWindowSet ry y A = evWindowSet rx x A ∧
      ∀ i ∈ evWindowSet rx x A, ∀ t ∈ Icc (0 : ℝ) 1,
        evTrajectory ry y i (θ t) = evTrajectory rx x i t := by
  have ht_iff (t : ℝ) : θ t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
    change (0 ≤ θ t ∧ θ t ≤ 1) ↔ (0 ≤ t ∧ t ≤ 1)
    have ha : θ 0 ≤ θ t ↔ 0 ≤ t := θ.le_iff_le
    have hb : θ t ≤ θ 1 ↔ t ≤ 1 := θ.le_iff_le
    rw [h0] at ha
    rw [h1] at hb
    exact and_congr ha hb
  have hforward (u : Address) (i : ℤ) (hu : Present x.1 u)
      (huLabel : evVertexLabel rx x u = some i)
      (huH : ∀ s, Relation.ReflTransGen (IncStep (evReal x)) (none, u) s → s.2.length < H)
      (t : ℝ) : evTrajectory ry y i (θ t) = evTrajectory rx x i t := by
    have hu' := huH _ Relation.ReflTransGen.refl
    have hsy := B.present_forward _ hu hu'.le
    have hly' := (hlabels _ hu hu'.le).trans huLabel
    have hs := sweepAt_sweepVertex hIx hdx hu t
    have hw := hs.choose_spec.2.1
    obtain ⟨b, hb⟩ := sweepAt_vertices_within hs
    have hw' := huH (b, _) hb
    rw [evTrajectory_of_sweep hly hdy hsy hly' (B.sweep_forward hdy huH hs),
      evTrajectory_of_sweep hlx hdx hu huLabel hs, hlabels _ hw hw'.le]
  refine ⟨Set.ext (fun i => ?_), fun i hi t _ => ?_⟩
  · constructor
    · intro hi
      obtain ⟨u, v, t, hu, hv, hl, ht, hs, hval⟩ := exists_sweep_of_evWindowSet hly hIy hdy hi
      obtain ⟨j, hj⟩ := hly.1 v hv
      have hjA : |(j : ℝ)| ≤ A := by simpa [hj] using hval
      obtain ⟨v₀, hv₀, hl₀⟩ := hall j hjA
      have hval₀ : |((evVertexLabel rx x v₀).getD 0 : ℝ)| ≤ A := by simpa [hl₀] using hjA
      have hh := hheight v₀ hv₀ hval₀
      have hvH := hh (none, v₀) Relation.ReflTransGen.refl (none, v₀) Relation.ReflTransGen.refl
      have he : B.forward v₀ = v := hly.2 _ _ (B.present_forward _ hv₀ hvH.le) hv
        ((hlabels _ hv₀ hvH.le).trans (hl₀.trans hj.symm))
      obtain ⟨b, hb⟩ := sweepAt_reverse hs
      rw [← he] at hb
      obtain ⟨a, ha, hp, hm⟩ := B.dec_lift hv₀ (fun s hs =>
        hh s hs (none, s.2) Relation.ReflTransGen.refl) hb
      have hfu : B.forward a.2 = u := congrArg Prod.snd hm
      have haH := hh _ ha (none, a.2) Relation.ReflTransGen.refl
      have hla : evVertexLabel rx x a.2 = some i := by
        rw [← hlabels _ hp haH.le, hfu, hl]
      refine ⟨⟨a.2, hp, hla⟩, θ.symm t, (ht_iff _).mp (by rwa [OrderIso.apply_symm_apply]),
        ?_⟩
      have htraj := hforward a.2 i hp hla (hh _ ha) (θ.symm t)
      rw [OrderIso.apply_symm_apply] at htraj
      rw [← htraj, evTrajectory_of_sweep hly hdy hu hl hs]
      exact hval
    · intro hi
      obtain ⟨u, v, t, hu, hv, hl, ht, hs, hval⟩ := exists_sweep_of_evWindowSet hlx hIx hdx hi
      obtain ⟨b, hb⟩ := sweepAt_reverse hs
      have hh := hheight v hv hval (b, u) hb
      have huH := hh _ Relation.ReflTransGen.refl
      refine ⟨⟨B.forward u, B.present_forward _ hu huH.le,
        (hlabels _ hu huH.le).trans hl⟩, θ t, (ht_iff _).mpr ht, ?_⟩
      rw [hforward u i hu hl hh, evTrajectory_of_sweep hlx hdx hu hl hs]
      exact hval
  · obtain ⟨u, v, _, hu, hv, hl, _, hs, hval⟩ := exists_sweep_of_evWindowSet hlx hIx hdx hi
    obtain ⟨b, hb⟩ := sweepAt_reverse hs
    exact hforward u i hu hl (hheight v hv hval (b, u) hb) t

end MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep
