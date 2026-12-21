/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Proofs.Corollary12.PartI.StatMeasurable
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak convergence on a countable discrete space

On a countable discrete space, convergence of singleton probabilities implies weak convergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

noncomputable section

lemma sum_measure_singleton_eq_measure {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) (s : Finset Y) : ∑ y ∈ s, ν ({(y : Y)} : Set Y) = ν s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← measure_union]
      · congr 1
        ext x
        simp
      · rw [Set.disjoint_left]
        intro x hx hxs
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ha hxs
      · exact s.countable_toSet.measurableSet

lemma measure_eq_tsum_singleton {Y : Type*} [MeasurableSpace Y] [Countable Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) (F : Set Y) (hF : MeasurableSet F) :
    ν F = ∑' y : F, ν ({(y : Y)} : Set Y) := by
  conv_lhs => rw [← Measure.sum_smul_dirac ν]
  rw [Measure.sum_apply _ hF]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [tsum_subtype F (fun y => ν ({(y : Y)} : Set Y))]
  congr 1 with y
  by_cases hy : y ∈ F <;> simp [hy]

lemma tendsto_of_forall_singleton_discrete {Y ι : Type*} [Countable Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y]
    {L : Filter ι} [L.IsCountablyGenerated] [L.NeBot] {μs : ι → ProbabilityMeasure Y}
    {μ : ProbabilityMeasure Y}
    (h : ∀ y : Y, Tendsto (fun n => (μs n : Measure Y) {y}) L
      (𝓝 ((μ : Measure Y) {y}))) :
    Tendsto μs L (𝓝 μ) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G _
  have hGmeas : MeasurableSet G := (isOpen_discrete G).measurableSet
  have hμG : (μ : Measure Y) G = ⨆ s : Finset G,
      ∑ y ∈ s, (μ : Measure Y) ({(y : Y)} : Set Y) := by
    rw [measure_eq_tsum_singleton (μ : Measure Y) G hGmeas, ENNReal.tsum_eq_iSup_sum]
  rw [hμG]
  apply iSup_le
  intro s
  let emb : G ↪ Y := Function.Embedding.subtype _
  let sY : Finset Y := s.map emb
  have hsum_eq : ∑ y ∈ s, (μ : Measure Y) ({(y : Y)} : Set Y) =
      ∑ y ∈ sY, (μ : Measure Y) ({y} : Set Y) := by
    dsimp [sY, emb]
    rw [Finset.sum_map]
    rfl
  have hsum_tendsto : Tendsto
      (fun n => ∑ y ∈ sY, (μs n : Measure Y) ({y} : Set Y)) L
      (𝓝 (∑ y ∈ sY, (μ : Measure Y) ({y} : Set Y))) :=
    tendsto_finsetSum sY (fun y _ => h y)
  rw [hsum_eq, ← hsum_tendsto.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  have hcoesub : (sY : Set Y) ⊆ G := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
    exact z.2
  calc ∑ y ∈ sY, (μs n : Measure Y) ({y} : Set Y)
      = (μs n : Measure Y) sY := (sum_measure_singleton_eq_measure (μs n) sY)
    _ ≤ (μs n : Measure Y) G := measure_mono hcoesub

end

end MinimalFactorizationTrajectories.Proofs.Corollary12.PartI

