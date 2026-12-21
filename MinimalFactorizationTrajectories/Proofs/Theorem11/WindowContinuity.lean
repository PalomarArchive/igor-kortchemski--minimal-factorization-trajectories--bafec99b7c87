/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Theorem11.BallTopology

@[expose] public section

open BGW BGW.LocallyFinite BGW.Spine BGW.Skorokhod Filter Set
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep

theorem mem_evWindowSet_of_mem_index {r : VertexLabel} {x : EdgeMarkedTree (ℝ × VertexLabel)}
    {A : ℝ} {i : ℤ} (hi : i ∈ evWindowIndex r x A) : i ∈ evWindowSet r x A := by
  classical
  unfold evWindowIndex at hi
  split at hi
  · rename_i h
    exact h.mem_toFinset.mp hi
  · exact (Finset.notMem_empty i hi).elim

theorem evTrajectory_cadlag_of_mem_window {r : VertexLabel} {x : EdgeMarkedTree (ℝ × VertexLabel)}
    (hlabel : EVLabelsUnique r x) (hI : NoInfiniteIncreasingPath (evReal x))
    (hd : GenuineLabelsDistinct (evReal x)) {i : ℤ} {A : ℝ} (hi : i ∈ evWindowSet r x A) :
    IsCadlag (fun t : Icc (0 : ℝ) 1 => (evTrajectory r x i t : ℝ)) := by
  obtain ⟨⟨u, hu, hi⟩, _⟩ := hi
  exact evTrajectory_cadlag hI hd hu (evVertex_of_label hlabel hu hi)

theorem dist_toPath_le_of_alignment {f g : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc (0 : ℝ) 1 => f t))
    (hg : IsCadlag (fun t : Icc (0 : ℝ) 1 => g t))
    (σ : TimeChange 1) (hval : ∀ t : Icc (0 : ℝ) 1, g (σ t) = f t)
    {ε : ℝ} (hε : 0 ≤ ε) (hσ : ∀ t : Icc (0 : ℝ) 1, |(σ t : ℝ) - t| ≤ ε) :
    dist (toPath g) (toPath f) ≤ ε := by
  rw [dist_comm, dist_eq_j1Dist, toPath, toPath, dite_eq_left hf, dite_eq_left hg]
  refine (j1Dist_le_timeChange_cost zero_le_one _ _ σ).trans (max_le ?_ ?_)
  · exact ciSup_le hσ
  · simp [hval, hε]

/-- At a labelled tree with terminating monotone searches, nearby explored trees whose sweeps
are defined give nearby windows in the disjoint union of Skorokhod products. -/
theorem eventually_evWindow_mem_nhds (r : VertexLabel) (x : EdgeMarkedTree (ℝ × VertexLabel))
    (A : ℝ) (hlx : EVLabelsUnique r x) (hIx : NoInfiniteIncreasingPath (evReal x))
    (hDx : NoInfiniteDecreasingPath (evReal x)) (hdx : GenuineLabelsDistinct (evReal x))
    (hmark : ∀ u v, TreeAdjacent x.1 u v → edgeLabel (evReal x) u v ∈ Ioo (0 : ℝ) 1)
    (hall : ∀ j : ℤ, |(j : ℝ)| ≤ A → ∃ v, Present x.1 v ∧ evVertexLabel r x v = some j)
    {V : Set WindowSpace} (hV : V ∈ 𝓝 (evWindow r x A)) :
    ∀ᶠ q in 𝓝 (⟨r, pointedShape x⟩ : PointedEVTree),
      ∀ (s : VertexLabel) (y : EdgeMarkedTree (ℝ × VertexLabel)),
        q = ⟨s, pointedShape y⟩ → EVLabelsUnique s y →
        NoInfiniteIncreasingPath (evReal y) → GenuineLabelsDistinct (evReal y) →
        evWindow s y A ∈ V := by
  classical
  let U := {v | Present x.1 v ∧ |((evVertexLabel r x v).getD 0 : ℝ)| ≤ A}
  let l := fun v => (evVertexLabel r x v).getD 0
  have hU : U.Finite := by
    refine Set.Finite.of_finite_image (f := l) ((finite_int_abs_le A).subset ?_) ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact hv.2
    · intro u hu v hv he
      obtain ⟨i, hi⟩ := hlx.1 u hu.1
      obtain ⟨j, hj⟩ := hlx.1 v hv.1
      have h : i = j := by simpa [l, hi, hj] using he
      exact hlx.2 _ _ hu.1 hv.1 (by rw [hi, hj, h])
  obtain ⟨H, hH⟩ := exists_height_dec_inc hDx hIx hU
  let I := evWindowIndex r x A
  let p : I → D 1 ℝ := fun i => toPath fun t => (evTrajectory r x i t : ℝ)
  let mk : (I → D 1 ℝ) → WindowSpace := @Sigma.mk (Finset ℤ) (fun J => J → D 1 ℝ) I
  have hcont : Continuous mk := continuous_sigmaMk
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp
    (show mk ⁻¹' V ∈ 𝓝 p from hcont.continuousAt hV)
  have he : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_sweepBallComparison r x H hdx hmark he] with q hq
  intro s y hqy hly hIy hdy
  obtain ⟨θ, σ, B, h0, h1, hθσ, hdisp, hl⟩ := hq s y hqy
  obtain ⟨hset, htraj⟩ := evWindow_match B h0 h1 hlx hly hIx hIy hdx hdy hl hall
    (fun v hv hval => hH v ⟨hv, hval⟩)
  have hidx : evWindowIndex s y A = I := by
    unfold I evWindowIndex
    rw [hset]
  let py : I → D 1 ℝ := fun i => toPath fun t => (evTrajectory s y i t : ℝ)
  have heq : evWindow s y A = mk py := by
    let W (J : Finset ℤ) : WindowSpace :=
      ⟨J, fun i => toPath fun t => (evTrajectory s y i t : ℝ)⟩
    exact congrArg W hidx
  rw [heq]
  apply hεV
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  have hix := mem_evWindowSet_of_mem_index i.2
  have hiy : (i : ℤ) ∈ evWindowSet s y A := hset.symm ▸ hix
  have hxCad := evTrajectory_cadlag_of_mem_window hlx hIx hdx hix
  have hyCad := evTrajectory_cadlag_of_mem_window hly hIy hdy hiy
  refine (dist_toPath_le_of_alignment hxCad hyCad σ ?_ he.le hdisp).trans_lt (half_lt_self hε)
  intro t
  rw [← hθσ t, htraj i hix t t.2]

theorem evLabelsUnique_limitEVBody {x : EdgeMarkedTree ℝ} (hone : OneEnded x.1)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x)
    (hdistinct : GenuineLabelsDistinct x) :
    EVLabelsUnique (findOFindLabelInfty x []) (limitEVBody x) := by
  constructor
  · intro u hu
    exact ⟨vertexLabel x u, (evVertexLabel_limitEVBody x u).trans
      (findOFindLabelInfty_eq_some_vertexLabel hone hI hD hdistinct hu)⟩
  · intro u v hu hv he
    rw [evVertexLabel_limitEVBody, evVertexLabel_limitEVBody] at he
    have hu' := findOFindLabelInfty_eq_some_vertexLabel hone hI hD hdistinct hu
    exact (Orbit.eq_labelledVertex_of_findOFindLabelInfty_eq_some hu').trans
      (Orbit.eq_labelledVertex_of_findOFindLabelInfty_eq_some (he.symm.trans hu')).symm

theorem evLabelsUnique_signedEVBody {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (c : ℝ) :
    EVLabelsUnique (signedEVRoot F) (signedEVBody F c) := by
  open MinimalFactorizationTrajectories.Proofs.Lemma26 in
  let _ : NeZero n := ⟨by omega⟩
  constructor
  · intro u hu
    obtain ⟨a, ha⟩ := pointAt_exists_of_present hn F hu
    exact ⟨signedLabel a, by rw [evVertexLabel_signedEVBody, addressLabel, ha]; rfl⟩
  · intro u v hu hv h
    obtain ⟨a, ha⟩ := pointAt_exists_of_present hn F hu
    obtain ⟨b, hb⟩ := pointAt_exists_of_present hn F hv
    rw [evVertexLabel_signedEVBody, evVertexLabel_signedEVBody, addressLabel, ha,
      addressLabel, hb] at h
    have he : signedLabel a = signedLabel b := Option.some.inj h
    have hab : a = b := by rw [← signedPoint_signedLabel a, ← signedPoint_signedLabel b, he]
    exact pointAt_injective' hn F hu hv ha (hab.symm ▸ hb)

theorem signedEVBody_noInfiniteIncreasingPath {n : ℕ} (hn : 1 ≤ n) (F : Factorization n) (c : ℝ) :
    NoInfiniteIncreasingPath (evReal (signedEVBody F c)) := by
  open MinimalFactorizationTrajectories.Proofs.Lemma26 in
  rintro ⟨p, hp, hpath⟩
  exact (Set.infinite_of_injective_forall_mem hp (fun m => (hpath m).1.1))
    (finiteVertices_realization hn F)

theorem signedEVBody_genuineLabelsDistinct {n : ℕ} (hn : 1 ≤ n) (F : Factorization n)
    {c : ℝ} (hc : 0 < c) : GenuineLabelsDistinct (evReal (signedEVBody F c)) := by
  open MinimalFactorizationTrajectories.Proofs.Lemma26 in
  rw [evReal_signedEVBody, realization_eq_scaleMarks]
  intro u v hune hvne hu hv hne heq
  exact genuineLabelsDistinct_realization hn F u v hune hvne hu hv hne
    (mul_left_cancel₀ hc.ne' heq)

end MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep
