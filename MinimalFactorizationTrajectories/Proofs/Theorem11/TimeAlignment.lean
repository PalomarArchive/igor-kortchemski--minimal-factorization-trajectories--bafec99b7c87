/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.CompleteMetricInterpolation
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

open BGW.Skorokhod Filter Set
open scoped Topology

namespace MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep

/-- Extend an interval time change by the identity off the interval. -/
noncomputable def extendTimeChange (σ : TimeChange 1) : ℝ → ℝ :=
  fun t => if h : t ∈ Icc (0 : ℝ) 1 then σ ⟨t, h⟩ else t

theorem extendTimeChange_apply (σ : TimeChange 1) (t : Icc (0 : ℝ) 1) :
    extendTimeChange σ t = σ t := by
  simp [extendTimeChange, t.2]

theorem extendTimeChange_strictMono (σ : TimeChange 1) : StrictMono (extendTimeChange σ) := by
  intro u v huv
  by_cases hu : u ∈ Icc (0 : ℝ) 1 <;> by_cases hv : v ∈ Icc (0 : ℝ) 1
  · rw [← Subtype.coe_mk u hu, ← Subtype.coe_mk v hv, extendTimeChange_apply,
      extendTimeChange_apply]
    exact σ.strictMono huv
  · have hgv : 1 < v := lt_of_not_ge fun hv' => hv ⟨hu.1.trans huv.le, hv'⟩
    rw [extendTimeChange, dite_eq_left hu, extendTimeChange, dite_eq_right hv]
    exact (σ ⟨u, hu⟩).2.2.trans_lt hgv
  · have hgu : u < 0 := lt_of_not_ge fun hu' => hu ⟨hu', huv.le.trans hv.2⟩
    rw [extendTimeChange, dite_eq_right hu, extendTimeChange, dite_eq_left hv]
    exact hgu.trans_le (σ ⟨v, hv⟩).2.1
  · simp [extendTimeChange, hu, hv, huv]

theorem extendTimeChange_surjective (σ : TimeChange 1) :
    Function.Surjective (extendTimeChange σ) := by
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · refine ⟨σ.symm ⟨t, ht⟩, ?_⟩
    rw [extendTimeChange_apply, OrderIso.apply_symm_apply]
  · exact ⟨t, dite_eq_right ht⟩

noncomputable def realTimeChange (σ : TimeChange 1) : ℝ ≃o ℝ :=
  (extendTimeChange_strictMono σ).orderIsoOfSurjective _ (extendTimeChange_surjective σ)

theorem realTimeChange_apply (σ : TimeChange 1) (t : Icc (0 : ℝ) 1) :
    realTimeChange σ t = σ t := extendTimeChange_apply σ t

/-- Small perturbations of a finite family of distinct interior marks have a uniformly
small common time change. The two endpoints are included in the interpolation. -/
theorem exists_aligning_timeChange {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ b : ι → ℝ, (∀ i, |b i - a i| < δ) →
      ∃ (θ : ℝ ≃o ℝ) (σ : TimeChange 1), θ 0 = 0 ∧ θ 1 = 1 ∧
        (∀ i, θ (a i) = b i) ∧ (∀ t : Icc (0 : ℝ) 1, θ t = σ t) ∧
        ∀ t : Icc (0 : ℝ) 1, |(σ t : ℝ) - t| ≤ ε := by
  classical
  let J := Bool ⊕ ι
  let z : J → ℝ := Sum.elim (fun b => if b then 1 else 0) a
  let w (b : ι → ℝ) : J → ℝ := Sum.elim (fun b => if b then 1 else 0) b
  let η := min ε (1 / 2 : ℝ)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη' : η ≤ 1 / 2 := min_le_right _ _
  have hz : ∀ i, z i ∈ Icc (0 : ℝ) 1 := by
    rintro (c | i)
    · cases c <;> norm_num [z]
    · exact Ioo_subset_Icc_self (ha i)
  have hzi : Function.Injective z := by
    rintro (c | i) (d | j) h
    · cases c <;> cases d <;> simp_all [z]
    · cases c <;> simp [z] at h <;> linarith [(ha j).1, (ha j).2]
    · cases d <;> simp [z] at h <;> linarith [(ha i).1, (ha i).2]
    · exact congrArg Sum.inr (hinj h)
  have hnear : ∀ᶠ b in 𝓝 a, ∀ i j : J, z i < z j →
      (1 - η) * (z j - z i) < w b j - w b i ∧
        w b j - w b i < (1 + η) * (z j - z i) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : z i < z j
    · have hpos := mul_pos hη (sub_pos.mpr h)
      have hc (i : J) : Continuous (fun b => w b i) := by
        cases i with
        | inl c => exact continuous_const
        | inr i => exact continuous_apply i
      have ha' (j : J) : w a j = z j := rfl
      have hU : IsOpen {b | (1 - η) * (z j - z i) < w b j - w b i ∧
          w b j - w b i < (1 + η) * (z j - z i)} :=
        (isOpen_lt continuous_const ((hc j).sub (hc i))).inter
          (isOpen_lt ((hc j).sub (hc i)) continuous_const)
      have hae : a ∈ {b | (1 - η) * (z j - z i) < w b j - w b i ∧
          w b j - w b i < (1 + η) * (z j - z i)} := by
        change (1 - η) * (z j - z i) < w a j - w a i ∧
          w a j - w a i < (1 + η) * (z j - z i)
        rw [ha', ha']
        constructor <;> linarith
      exact Filter.Eventually.mono (hU.mem_nhds hae) fun _ hv _ => hv
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, hδ, ?_⟩
  intro b hb
  have hnb : b ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    exact fun i => by simpa [Real.dist_eq] using hb i
  have hs : ∀ i j, z i ≤ z j → (1 - η) * (z j - z i) ≤ w b j - w b i ∧
      w b j - w b i ≤ (1 + η) * (z j - z i) := by
    intro i j h
    rcases h.lt_or_eq with h | h
    · exact ⟨(hδsub hnb i j h).1.le, (hδsub hnb i j h).2.le⟩
    · rw [hzi h]
      simp
  have hw (i : J) : w b i ∈ Icc (0 : ℝ) 1 := by
    have hL := (hs (.inl false) i (hz i).1).1
    have hR := (hs i (.inl true) (hz i).2).1
    change (1 - η) * (z i - 0) ≤ w b i - 0 at hL
    change (1 - η) * (1 - z i) ≤ 1 - w b i at hR
    have hnon : 0 ≤ 1 - η := by linarith
    exact ⟨by linarith [mul_nonneg hnon (sub_nonneg.mpr (hz i).1)],
      by linarith [mul_nonneg hnon (sub_nonneg.mpr (hz i).2)]⟩
  let x (i : J) : Icc (0 : ℝ) 1 := ⟨z i, hz i⟩
  let y (i : J) : Icc (0 : ℝ) 1 := ⟨w b i, hw i⟩
  obtain ⟨σ, hσ, hbound⟩ := exists_timeChange_of_finite_secant_bounds
    x y (.inl false) (.inl true) rfl rfl rfl rfl (by linarith : 0 < 1 - η)
    (by linarith : 1 - η ≤ 1 + η) hs
  have hnode (i : J) : realTimeChange σ (z i) = w b i :=
    (realTimeChange_apply σ (x i)).trans (congrArg Subtype.val (hσ i))
  refine ⟨realTimeChange σ, σ, hnode (.inl false), hnode (.inl true),
    fun i => hnode (.inr i), realTimeChange_apply σ, ?_⟩
  intro t
  have h := hbound (x (.inl false)) t (show 0 ≤ (t : ℝ) from t.2.1)
  have hzero : (σ (x (.inl false)) : ℝ) = 0 := congrArg Subtype.val (hσ (.inl false))
  rw [hzero] at h
  change (1 - η) * ((t : ℝ) - 0) ≤ (σ t : ℝ) - 0 ∧
    (σ t : ℝ) - 0 ≤ (1 + η) * ((t : ℝ) - 0) at h
  have hmul := mul_le_mul_of_nonneg_left t.2.2 hη.le
  have he : η ≤ ε := min_le_left _ _
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

end MinimalFactorizationTrajectories.Proofs.Theorem11.Sweep
