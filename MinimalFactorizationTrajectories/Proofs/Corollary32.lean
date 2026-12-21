/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Trajectories
public import MinimalFactorizationTrajectories.Laws
public import MinimalFactorizationTrajectories.Duality
public import BGW.Spine.ShapeExplorationLimit
public import BGW.Tree.VertexFinite
public import Mathlib.MeasureTheory.Measure.Portmanteau
import MinimalFactorizationTrajectories.Proofs.Lemma26

/-!
# Proof of Corollary 3.2

Helper module of the proof node; the statement is in `MinimalFactorizationTrajectories.Statements`.
-/

@[expose] public section

namespace MinimalFactorizationTrajectories.Proofs.Corollary32

open Filter MeasureTheory ProbabilityTheory Topology
open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories

noncomputable section

/-- The number of vertices of a finite pointed marked shape. -/
noncomputable def pointedPlaneVertexCount {α : Type*} :
    PointedEdgeMarkedPlaneTree α → ℕ :=
  Quotient.lift (fun x => x.1.size) (by
    intro x y h
    obtain ⟨f, _, _⟩ := h
    have hcard := Fintype.card_congr f
    simpa using hcard)

/-- Vertex count is continuous on finite pointed shapes. -/
theorem continuous_pointedPlaneVertexCount {α : Type*} [TopologicalSpace α] :
    Continuous (pointedPlaneVertexCount (α := α)) := by
  apply continuous_quot_lift (r := pointedPlaneRepSetoid α)
  apply continuous_sigma_iff.mpr
  intro t
  exact (continuous_const : Continuous (fun _ : (Fin (t.size - 1) → α) => t.size))

/-- The root degree read from a radius-one pointed ball. -/
noncomputable def pointedPlaneBallDegree {α : Type*} :
    PointedEdgeMarkedPlaneTree α → ℕ :=
  Quotient.lift (fun x => x.1.size - 1) (by
    intro x y h
    obtain ⟨f, _, _⟩ := h
    have hcard := Fintype.card_congr f
    have hsize : x.1.size = y.1.size := by simpa using hcard
    rw [hsize])

/-- The radius-one root-degree read-off is continuous. -/
theorem continuous_pointedPlaneBallDegree {α : Type*} [TopologicalSpace α] :
    Continuous (pointedPlaneBallDegree (α := α)) := by
  apply continuous_quot_lift (r := pointedPlaneRepSetoid α)
  apply continuous_sigma_iff.mpr
  intro t
  exact (continuous_const : Continuous (fun _ : (Fin (t.size - 1) → α) => t.size - 1))

/-- The degree of the pointed vertex of a pointed non-plane marked tree. -/
noncomputable def pointedRootDegree {α : Type*} : PointedEdgeMarkedTree α → ℕ :=
  fun q => pointedPlaneBallDegree (pointedTruncate 1 q)

/-- Root degree is locally constant, hence continuous, on pointed shape space. -/
theorem continuous_pointedRootDegree {α : Type*} [TopologicalSpace α] :
    Continuous (pointedRootDegree (α := α)) := by
  exact continuous_pointedPlaneBallDegree.comp (continuous_pointedTruncate 1)

/-- Root degree on a plane representative is its ordinary root degree. -/
@[simp] theorem pointedRootDegree_pointedShape {α : Type*} (x : EdgeMarkedTree α) :
    pointedRootDegree (pointedShape x) = degree x.1 := by
  change (truncate 1 x.1).size - 1 = degree x.1
  rw [truncate, PlaneTree.size_node]
  simp only [truncate]
  simp [LocallyFinite.degree]


/-- The graph neighbours of a point, as a finite set. -/
noncomputable def graphNeighbours {n : ℕ} (F : Factorization n) (a : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun b => (factorizationGraph F).Adj a b

@[simp] theorem mem_graphNeighbours {n : ℕ} (F : Factorization n) (a b : Fin n) :
    b ∈ graphNeighbours F a ↔ (factorizationGraph F).Adj a b := by
  classical
  simp [graphNeighbours]

/-- Transposition times at a point are the edge times of its graph neighbours. -/
theorem transpositionTimes_eq_image_edgeTime {n : ℕ} (hn : 1 ≤ n)
    (F : Factorization n) (a : Fin n) :
    transpositionTimes F a =
      (graphNeighbours F a).image (edgeTime F a) := by
  classical
  ext j
  simp only [transpositionTimes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
    mem_graphNeighbours]
  constructor
  · rintro ⟨⟨hj1, hjn⟩, hja⟩
    let b := transposition F j a
    have hadj : (factorizationGraph F).Adj a b :=
      Proofs.Lemma26.adj_of_transposition_apply_ne hn F (q := b) rfl hja
    exact ⟨b, hadj, Proofs.Lemma26.edgeTime_eq_of_transposition_apply_ne hn F hja rfl⟩
  · rintro ⟨b, hadj, rfl⟩
    have ht := Proofs.Lemma26.edgeTime_mem hn F hadj
    refine ⟨⟨ht.1, ht.2.1⟩, ?_⟩
    rw [ht.2.2, Equiv.swap_apply_left]
    exact hadj.ne.symm

/-- The transposition count at the realization root is the root degree of `edgeTree`. -/
@[simp] theorem pointedRootDegree_edgeTree {n : ℕ} (hn : 1 ≤ n)
    (F : Factorization n) (c : ℝ) :
    pointedRootDegree (edgeTree F c) =
      (transpositionTimes F ⟨0, by omega⟩).card := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let N := graphNeighbours F a
  have hcard : (transpositionTimes F a).card = N.card := by
    rw [transpositionTimes_eq_image_edgeTime hn F a]
    apply Finset.card_image_of_injOn
    intro b hb c hc hbc
    have hb' := (mem_graphNeighbours F a b).mp hb
    have hc' := (mem_graphNeighbours F a c).mp hc
    have htb := Proofs.Lemma26.edgeTime_mem hn F hb'
    have htc := Proofs.Lemma26.edgeTime_mem hn F hc'
    have hswap : Equiv.swap a b = Equiv.swap a c := by
      rw [← htb.2.2, ← htc.2.2, hbc]
    have happ := congrArg (fun τ : Equiv.Perm (Fin n) => τ a) hswap
    simpa using happ
  have hdegree : degree (realizationTree F) = N.card := by
    change realizationOffspring F [] = N.card
    have hn0 : 0 < n := by omega
    have hv : vertexAt F [] = some (a, none) := by simp [vertexAt, a, hn0]
    simp only [realizationOffspring, hv]
    change (childList F a none).length = N.card
    rw [childList, Finset.length_sort]
    congr 1
    ext b
    simp [N, mem_graphNeighbours]
  change pointedRootDegree (pointedShape (realization F c)) = (transpositionTimes F a).card
  rw [pointedRootDegree_pointedShape]
  exact hdegree.trans hcard.symm


/-- Conjugation of every transposition by a permutation commuting with the long cycle. -/
noncomputable def conjugateFactorization {n : ℕ} (π : Equiv.Perm (Fin n))
    (hcomm : π * finRotate n = finRotate n * π) (F : Factorization n) : Factorization n :=
  ⟨⟨F.1.1.map (fun τ => π * τ * π⁻¹), by
      simpa only [List.length_map] using F.1.2⟩, by
    constructor
    · intro τ hτ
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hτ
      obtain ⟨x, y, hxy, rfl⟩ := F.2.1 ρ hρ
      refine ⟨π x, π y, π.injective.ne hxy, ?_⟩
      rw [Equiv.mul_swap_eq_swap_mul]
      group
    · have hmap (l : List (Equiv.Perm (Fin n))) :
          (l.map (fun τ => π * τ * π⁻¹)).prod = π * l.prod * π⁻¹ := by
        induction l with
        | nil => simp
        | cons τ l ih => simp only [List.map_cons, List.prod_cons, ih]; group
      rw [← List.map_reverse, hmap, F.2.2, hcomm]
      group⟩

@[simp] theorem transposition_conjugateFactorization {n : ℕ} (π : Equiv.Perm (Fin n))
    (hcomm : π * finRotate n = finRotate n * π) (F : Factorization n) (j : ℕ) :
    transposition (conjugateFactorization π hcomm F) j = π * transposition F j * π⁻¹ := by
  by_cases hj : j = 0
  · subst j
    simp [transposition]
  · simp [transposition, conjugateFactorization, hj]
    generalize F.1.1[j - 1]? = o
    cases o <;> simp

/-- Conjugation is injective on factorizations of the same long cycle. -/
theorem conjugateFactorization_injective {n : ℕ} (π : Equiv.Perm (Fin n))
    (hcomm : π * finRotate n = finRotate n * π) :
    Function.Injective (conjugateFactorization π hcomm) := by
  intro F G hFG
  apply Subtype.ext
  apply Subtype.ext
  have hlist := congrArg (fun H : Factorization n => H.1.1) hFG
  change F.1.1.map (fun τ => π * τ * π⁻¹) = G.1.1.map (fun τ => π * τ * π⁻¹) at hlist
  apply List.map_injective_iff.mpr _ hlist
  intro τ ρ h
  have h' := congrArg (fun σ : Equiv.Perm (Fin n) => π⁻¹ * σ * π) h
  dsimp only at h'
  group at h'
  exact h'

/-- Conjugation by a commuting permutation is an equivalence of factorizations. -/
noncomputable def conjugateFactorizationEquiv {n : ℕ} (π : Equiv.Perm (Fin n))
    (hcomm : π * finRotate n = finRotate n * π) : Factorization n ≃ Factorization n :=
  Equiv.ofBijective _ (conjugateFactorization_injective π hcomm).bijective_of_finite

@[simp] theorem conjugateFactorizationEquiv_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (hcomm : π * finRotate n = finRotate n * π) (F : Factorization n) :
    conjugateFactorizationEquiv π hcomm F = conjugateFactorization π hcomm F := rfl

@[simp] theorem mem_transpositionTimes_conjugateFactorization {n : ℕ} (π : Equiv.Perm (Fin n))
    (hcomm : π * finRotate n = finRotate n * π) (F : Factorization n) (a : Fin n) (j : ℕ) :
    j ∈ transpositionTimes (conjugateFactorization π hcomm F) (π a) ↔
      j ∈ transpositionTimes F a := by
  have ha : π⁻¹ (π a) = a := by
    change π.symm (π a) = a
    exact π.symm_apply_apply a
  simp only [transpositionTimes, Finset.mem_filter, Finset.mem_Icc,
    transposition_conjugateFactorization, Equiv.Perm.mul_apply, ha]
  exact and_congr_right fun _ => π.injective.ne_iff

/-- Conjugation transports the transposition count at `a` to that at `π a`. -/
@[simp] theorem card_transpositionTimes_conjugateFactorization {n : ℕ} (π : Equiv.Perm (Fin n))
    (hcomm : π * finRotate n = finRotate n * π) (F : Factorization n) (a : Fin n) :
    (transpositionTimes (conjugateFactorization π hcomm F) (π a)).card =
      (transpositionTimes F a).card := by
  classical
  apply Finset.card_bij (fun j _ => j)
  · intro j hj
    exact (mem_transpositionTimes_conjugateFactorization π hcomm F a j).mp hj
  · intro j _ k _ hjk
    exact hjk
  · intro j hj
    exact ⟨j, (mem_transpositionTimes_conjugateFactorization π hcomm F a j).mpr hj, rfl⟩

/-- The uniform law gives the same transposition-count atom at points exchanged by a commuting
permutation. -/
theorem uniformLaw_transposition_card_event_eq {n : ℕ} (π : Equiv.Perm (Fin n))
    (hcomm : π * finRotate n = finRotate n * π) {a b : Fin n} (hb : π a = b) (j : ℕ) :
    (uniformLaw n : Measure (Factorization n)) {F | (transpositionTimes F b).card = j} =
      (uniformLaw n : Measure (Factorization n)) {F | (transpositionTimes F a).card = j} := by
  classical
  let e := conjugateFactorizationEquiv π hcomm
  have hstat (H : Factorization n) :
      (transpositionTimes (e H) b).card = (transpositionTimes H a).card := by
    rw [← hb]
    exact card_transpositionTimes_conjugateFactorization π hcomm H a
  have hevent : e '' {F | (transpositionTimes F a).card = j} =
      {F | (transpositionTimes F b).card = j} := by
    ext G
    constructor
    · rintro ⟨H, hH, rfl⟩
      change (transpositionTimes (e H) b).card = j
      rw [hstat]
      exact hH
    · intro hG
      refine ⟨e.symm G, ?_, e.apply_symm_apply G⟩
      change (transpositionTimes (e.symm G) a).card = j
      rw [← hstat]
      change (transpositionTimes G b).card = j at hG
      simpa only [Equiv.apply_symm_apply] using hG
  change ProbabilityTheory.uniformOn Set.univ {F | (transpositionTimes F b).card = j} =
    ProbabilityTheory.uniformOn Set.univ {F | (transpositionTimes F a).card = j}
  rw [ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ, ← hevent,
    Measure.count_injective_image e.injective]

/-- Signed transposition-count atoms do not depend on the signed point. -/
theorem uniformLaw_signedTransposition_card_event_eq {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (i : ℤ) (j : ℕ) :
    (uniformLaw n : Measure (Factorization n)) {F | (signedTranspositionTimes F i).card = j} =
      (uniformLaw n : Measure (Factorization n)) {F | (signedTranspositionTimes F 1).card = j} := by
  let a := signedPoint n i
  let b := signedPoint n 1
  obtain ⟨k, hk⟩ := Proofs.Lemma26.sameCycle_finRotate hn a b
  let π : Equiv.Perm (Fin n) := (finRotate n) ^ k
  have hcomm : π * finRotate n = finRotate n * π := by
    dsimp [π]
    group
  have hπ : π a = b := hk
  change (uniformLaw n : Measure (Factorization n)) {F | (transpositionTimes F a).card = j} =
    (uniformLaw n : Measure (Factorization n)) {F | (transpositionTimes F b).card = j}
  exact (uniformLaw_transposition_card_event_eq π hcomm hπ j).symm

@[simp] theorem signedPoint_one {n : ℕ} [NeZero n] (hn : 1 ≤ n) :
    signedPoint n 1 = ⟨0, by omega⟩ := by
  apply Fin.ext
  simp [signedPoint]


/-- Coercing independent unit-interval marks to real marks is continuous on pointed shapes. -/
theorem continuous_pointedShape_unitIntervalCoe :
    Continuous (fun x : EdgeMarkedTree unitInterval =>
      pointedShape (x.1, fun u => (x.2 u : ℝ))) := by
  apply continuous_pointedShape.comp
  apply Continuous.prodMk continuous_fst
  exact continuous_pi fun u =>
    continuous_subtype_val.comp ((continuous_apply u).comp continuous_snd)

/-- The pointed root-degree law under `kestenShapeLaw` is the library's size-biased Poisson(1)
root law. -/
theorem kestenShapeLaw_map_pointedRootDegree :
    (kestenShapeLaw.map pointedRootDegree : Measure ℕ) =
      (sizeBiased (poissonMeasure 1)
        (by simp [offspringMean_poisson_one])
        (by simp [offspringMean_poisson_one])).toMeasure := by
  let hm0 : offspringMean (poissonMeasure 1) ≠ 0 := by simp [offspringMean_poisson_one]
  let hmfin : offspringMean (poissonMeasure 1) ≠ ⊤ := by simp [offspringMean_poisson_one]
  have htree : poissonOneTreeLaw.toMeasure.map degree =
      (sizeBiased (poissonMeasure 1) hm0 hmfin).toMeasure :=
    treeLaw_map_degree (poissonMeasure 1) hm0 hmfin
  have hfst : (unitIidEdgeMarkedLaw poissonOneTreeLaw).toMeasure.map Prod.fst =
      poissonOneTreeLaw.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (unitIidEdgeMarkedLaw_map_fst poissonOneTreeLaw)
  change Measure.map pointedRootDegree
    (Measure.map (fun x : EdgeMarkedTree unitInterval =>
      pointedShape (x.1, fun u => (x.2 u : ℝ)))
      (unitIidEdgeMarkedLaw poissonOneTreeLaw).toMeasure) = _
  rw [Measure.map_map continuous_pointedRootDegree.measurable
    continuous_pointedShape_unitIntervalCoe.measurable]
  have hfun : pointedRootDegree ∘ (fun x : EdgeMarkedTree unitInterval =>
      pointedShape (x.1, fun u => (x.2 u : ℝ))) = degree ∘ Prod.fst := by
    funext x
    exact pointedRootDegree_pointedShape _
  rw [hfun, ← Measure.map_map continuous_degree.measurable measurable_fst, hfst]
  exact htree


/-- The root-degree atom under the Kesten shape law is the size-biased Poisson atom. -/
@[simp] theorem kestenShapeLaw_rootDegree_atom_toReal (j : ℕ) (hj : 1 ≤ j) :
    (((kestenShapeLaw.map pointedRootDegree : ProbabilityMeasure ℕ) : Measure ℕ) {j}).toReal =
      Real.exp (-1) / (Nat.factorial (j - 1) : ℝ) := by
  rw [kestenShapeLaw_map_pointedRootDegree,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [sizeBiased_apply, poissonMeasure_singleton, offspringMean_poisson_one,
    ENNReal.toReal_mul, Nat.factorial]
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp
  rw [ENNReal.toReal_add (by simp) (by simp)]
  simp


/-- Mapping an `edgeTree` to its root degree gives the signed transposition count at `1`. -/
theorem map_map_pointedRootDegree_edgeTree {n : ℕ} [NeZero n] (hn : 1 ≤ n) (c : ℝ) :
    ((uniformLaw n).map (fun F => edgeTree F c)).map pointedRootDegree =
      (uniformLaw n).map (fun F => (signedTranspositionTimes F 1).card) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map pointedRootDegree
    (Measure.map (fun F => edgeTree F c) (uniformLaw n : Measure (Factorization n))) =
    Measure.map (fun F => (signedTranspositionTimes F 1).card)
      (uniformLaw n : Measure (Factorization n))
  rw [Measure.map_map continuous_pointedRootDegree.measurable (measurable_of_countable _)]
  have hfun : pointedRootDegree ∘ (fun F : Factorization n => edgeTree F c) =
      (fun F => (signedTranspositionTimes F 1).card) := by
    funext F
    rw [Function.comp_apply, signedTranspositionTimes, signedPoint_one hn,
      pointedRootDegree_edgeTree hn]
  rw [hfun]

/-- Proposition 2.4 implies convergence in law of the signed transposition count at `1`. -/
theorem tendsto_signedTranspositionTimes_card_law_one
    (proposition_2_4 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => edgeTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 kestenShapeLaw)) :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
      (signedTranspositionTimes F 1).card) atTop
      (𝓝 (kestenShapeLaw.map pointedRootDegree)) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun m : ℕ => (uniformLaw (m + 1)).map fun F => edgeTree F (1 / (m + 1 : ℝ)))
    kestenShapeLaw proposition_2_4 continuous_pointedRootDegree
  refine h.congr' ?_
  filter_upwards [] with m
  exact map_map_pointedRootDegree_edgeTree (n := m + 1) (by omega) _

/-- Point probabilities of the signed transposition count at `1` converge to the size-biased
Poisson atoms. -/
theorem tendsto_signedTranspositionTimes_card_one
    (proposition_2_4 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => edgeTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 kestenShapeLaw)) (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
      {F | (signedTranspositionTimes F 1).card = j}).toReal) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial (j - 1) : ℝ))) := by
  have hlaw := tendsto_signedTranspositionTimes_card_law_one proposition_2_4
  have hpoint := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hlaw (E := {j}) (by simp)
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hpoint
  rw [kestenShapeLaw_rootDegree_atom_toReal j hj] at hreal
  have hsource (m : ℕ) :
      (((uniformLaw (m + 1)).map (fun F => (signedTranspositionTimes F 1).card) :
        ProbabilityMeasure ℕ) : Measure ℕ) {j} =
        (uniformLaw (m + 1) : Measure (Factorization (m + 1)))
          {F | (signedTranspositionTimes F 1).card = j} := by
    change (Measure.map (fun F => (signedTranspositionTimes F 1).card)
      (uniformLaw (m + 1) : Measure (Factorization (m + 1)))) {j} = _
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton j)]
    rfl
  simpa only [hsource, Function.comp_def] using hreal

/-- **Corollary 3.2** (`cor:marginals_T`), conditional on Proposition 2.4. -/
theorem corollary_3_2_of
    (proposition_2_4 :
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => edgeTree F (1 / (m + 1 : ℝ)))
        atTop (𝓝 kestenShapeLaw)) (i : ℤ) (j : ℕ) (_hj : 1 ≤ j) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | (signedTranspositionTimes F i).card = j}).toReal) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial (j - 1) : ℝ))) := by
  have hone := tendsto_signedTranspositionTimes_card_one proposition_2_4 j _hj
  refine hone.congr' ?_
  filter_upwards [] with m
  exact congrArg ENNReal.toReal
    (uniformLaw_signedTransposition_card_event_eq (n := m + 1) (by omega) i j).symm

end

end MinimalFactorizationTrajectories.Proofs.Corollary32
