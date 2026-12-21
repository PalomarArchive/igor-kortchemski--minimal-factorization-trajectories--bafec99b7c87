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
import MinimalFactorizationTrajectories.Proofs.Theorem11
import MinimalFactorizationTrajectories.Proofs.Corollary12
import MinimalFactorizationTrajectories.Proofs.Theorem13
import MinimalFactorizationTrajectories.Proofs.Proposition21
import MinimalFactorizationTrajectories.Proofs.Proposition22
import MinimalFactorizationTrajectories.Proofs.Proposition23
import MinimalFactorizationTrajectories.Proofs.Proposition24
import MinimalFactorizationTrajectories.Proofs.Lemma26
import MinimalFactorizationTrajectories.Proofs.Lemma28
import MinimalFactorizationTrajectories.Proofs.Corollary29
import MinimalFactorizationTrajectories.Proofs.Lemma210
import MinimalFactorizationTrajectories.Proofs.Theorem212
import MinimalFactorizationTrajectories.Proofs.Corollary31
import MinimalFactorizationTrajectories.Proofs.Corollary32
import MinimalFactorizationTrajectories.Proofs.Lemma41
import MinimalFactorizationTrajectories.Proofs.Theorem42

/-!
# The numbered results of [FerayKortchemski2019]

V. Féray and I. Kortchemski, *Trajectories in random minimal transposition factorizations*,
ALEA Lat. Am. J. Probab. Math. Stat. 16 (2019), 759–785 (arXiv:1810.07586v2). Every numbered
statement except Remark 2.7 and Example 2.5; Conjecture 1.4 is stated as a definition, without
proof.

Asymptotic statements index the size by `m + 1`, `m : ℕ`, so that `n = m + 1 ≥ 1`. Convergence in
distribution is the convergence of laws in Mathlib's topology of weak convergence of probability
measures (`ProbabilityMeasure`); a pushforward `μ.map f` by a function that is not almost
everywhere measurable is a junk value, so the statements also assert the measurability of the
limiting random variables.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open BGW BGW.LocallyFinite BGW.Spine

namespace MinimalFactorizationTrajectories

/-! ### Section 1 -/

/-- **Theorem 1.1** (`thm:cvtraj`). The limiting trajectories `(X_i)_{i ∈ ℤ}`, built on Kesten's
tree with i.i.d. uniform edge labels, are almost surely integer-valued càdlàg step functions on
`[0, 1]` from `X_i(0) = i` to `X_i(1) = i + 1`; for every `A ≥ 1`, the set `𝓘_A` of the indices of
the trajectories entering `[0, 1] × [-A, A]` is almost surely finite, and
`(X^{(n)}_i(⌊n ·⌋))_{i ∈ 𝓘^{(n)}_A}` converges in distribution to `(X_i)_{i ∈ 𝓘_A}` in
`⊎_{I ⊂ ℤ finite} D([0, 1])^I`. -/
theorem theorem_1_1 :
    (∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), ∀ i : ℤ,
      IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (limitTrajectory x i t : ℝ)) ∧
      (∃ s : Finset ℝ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
        (∀ r ∈ s, ¬(t₁ < r ∧ r ≤ t₂)) → limitTrajectory x i t₁ = limitTrajectory x i t₂) ∧
      limitTrajectory x i 0 = i ∧ limitTrajectory x i 1 = i + 1) ∧
    ∀ A : ℝ, 1 ≤ A →
      (∀ᵐ x ∂(kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)), (limitWindowSet x A).Finite) ∧
      AEMeasurable (fun x => limitWindow x A) (kestenMarkedLaw : Measure (EdgeMarkedTree ℝ)) ∧
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => finiteWindow F A) atTop
        (𝓝 (kestenMarkedLaw.map fun x => limitWindow x A)) := by
  exact Proofs.Theorem11.theorem_1_1_of (Proofs.Theorem212.theorem_2_12_of
      (Proofs.Corollary29.corollary_2_9_of Proofs.Lemma26.lemma_2_6 Proofs.Lemma28.lemma_2_8)
      (Proofs.Proposition23.proposition_2_3_of Proofs.Proposition22.proposition_2_2_proof))

/-- **Theorem 1.1** (`thm:cvtraj`) in the paper's existential form: there is a family
`(X_i)_{i ∈ ℤ}` of integer-valued step functions on `[0, 1]` such that, for every `A ≥ 1`, the set
`𝓘_A` of indices of trajectories entering `[0, 1] × [-A, A]` is almost surely finite and
`(X^{(n)}_i(⌊n ·⌋))_{i ∈ 𝓘^{(n)}_A}` converges in distribution to `(X_i)_{i ∈ 𝓘_A}`. -/
theorem theorem_1_1_exists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω) (X : Ω → ℤ → ℝ → ℤ),
      (∀ᵐ ω ∂(P : Measure Ω), ∀ i : ℤ,
        IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => (X ω i t : ℝ)) ∧
        ∃ s : Finset ℝ, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ ≤ t₂ →
          (∀ r ∈ s, ¬(t₁ < r ∧ r ≤ t₂)) → X ω i t₁ = X ω i t₂) ∧
      ∀ A : ℝ, 1 ≤ A →
        let I : Ω → Set ℤ := fun ω => {i | ∃ t ∈ Set.Icc (0 : ℝ) 1, |(X ω i t : ℝ)| ≤ A}
        let W : Ω → WindowSpace := fun ω =>
          ⟨haveI := Classical.dec (I ω).Finite; if h : (I ω).Finite then h.toFinset else ∅,
            fun i => toPath fun t => (X ω i t : ℝ)⟩
        (∀ᵐ ω ∂(P : Measure Ω), (I ω).Finite) ∧ AEMeasurable W (P : Measure Ω) ∧
        Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => finiteWindow F A) atTop
          (𝓝 (P.map W)) := by
  exact Proofs.Theorem11.theorem_1_1_exists_of (Proofs.Theorem212.theorem_2_12_of
      (Proofs.Corollary29.corollary_2_9_of Proofs.Lemma26.lemma_2_6 Proofs.Lemma28.lemma_2_8)
      (Proofs.Proposition23.proposition_2_3_of Proofs.Proposition22.proposition_2_2_proof))

/-- The finite rescaled trajectories `t ↦ X^{(n)}_i(⌊n t⌋)` are càdlàg on `[0, 1]`, so that
`finitePath` is the path itself (used to read Theorem 1.1). -/
theorem isCadlag_finitePathFun (m : ℕ) (F : Factorization (m + 1)) (i : ℤ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => finitePathFun F i t) := by
  exact Proofs.Theorem11.isCadlag_finitePathFun m F i

/-- **Corollary 1.2 (i)** (`corol:main`). For every `k ≥ 1`, the vector
`(#𝕋̃^{(n)}_i, #𝕄̃^{(n)}_i)_{|i| ≤ k}` converges in distribution to a random vector whose
one-dimensional marginals are `1 + Poisson(1)`. -/
theorem corollary_1_2_i (k : ℕ) (_hk : 1 ≤ k) :
    ∃ μ : ProbabilityMeasure (Finset.Icc (-(k : ℤ)) k → ℕ × ℕ),
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F (i : Finset.Icc (-(k : ℤ)) k) =>
          ((signedTranspositionTimes F i).card, (signedMovingTimes F i).card)) atTop (𝓝 μ) ∧
      ∀ i, μ.map (fun v => (v i).1) = sizeBiasedPoissonOne ∧
        μ.map (fun v => (v i).2) = sizeBiasedPoissonOne := by
  exact Proofs.Corollary12.PartI.corollary_1_2_i_of
    (Proofs.Theorem212.theorem_2_12_of
      (Proofs.Corollary29.corollary_2_9_of Proofs.Lemma26.lemma_2_6 Proofs.Lemma28.lemma_2_8)
      (Proofs.Proposition23.proposition_2_3_of Proofs.Proposition22.proposition_2_2_proof))
    Proofs.Theorem13.theorem_1_3_proof
    (Proofs.Corollary32.corollary_3_2_of
      (Proofs.Proposition24.proposition_2_4_of Proofs.Proposition21.proposition_2_1 (Proofs.Proposition23.proposition_2_3_of Proofs.Proposition22.proposition_2_2_proof))) k _hk

/-- **Corollary 1.2 (ii)** (`corol:main`). The probability that `X^{(n)}_1(k) ≥ 1` for every
`0 ≤ k ≤ n - 1` tends to `1 - 1/e`. -/
theorem corollary_1_2_ii :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | ∀ k < m + 1, 1 ≤ trajectory F 1 k}).toReal) atTop
      (𝓝 (1 - Real.exp (-1))) := by
  exact Proofs.Corollary12.PartII.corollary_1_2_ii_of (Proofs.Theorem212.theorem_2_12_of
      (Proofs.Corollary29.corollary_2_9_of Proofs.Lemma26.lemma_2_6 Proofs.Lemma28.lemma_2_8)
      (Proofs.Proposition23.proposition_2_3_of Proofs.Proposition22.proposition_2_2_proof))

/-- **Corollary 1.2 (iii)** (`corol:main`). `(#𝕋̃^{(n)}_1, #𝕄̃^{(n)}_1)` converges in distribution
to a pair of independent `1 + Poisson(1)` random variables. -/
theorem corollary_1_2_iii :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        ((signedTranspositionTimes F 1).card, (signedMovingTimes F 1).card)) atTop
      (𝓝 (sizeBiasedPoissonOne.prod sizeBiasedPoissonOne)) := by
  exact Proofs.Corollary12.corollary_1_2_iii_of (Proofs.Theorem212.theorem_2_12_of
      (Proofs.Corollary29.corollary_2_9_of Proofs.Lemma26.lemma_2_6 Proofs.Lemma28.lemma_2_8)
      (Proofs.Proposition23.proposition_2_3_of Proofs.Proposition22.proposition_2_2_proof))

/-- **Corollary 1.2 (iv)** (`corol:main`). For all `i, j ≥ 1`,
`P(#𝕋̃^{(n)}_1 = i, #𝕋̃^{(n)}_2 = j)` tends to
`e^{-2} ((i+j-2)/(i+j-1)! + (i+j-1)/(i! j!) - (i+j-1)/(i+j)!)`. -/
theorem corollary_1_2_iv (i j : ℕ) (_hi : 1 ≤ i) (_hj : 1 ≤ j) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | (signedTranspositionTimes F 1).card = i ∧
          (signedTranspositionTimes F 2).card = j}).toReal) atTop
      (𝓝 (Real.exp (-2) *
        (((i + j - 2 : ℕ) : ℝ) / (Nat.factorial (i + j - 1) : ℝ) +
          ((i + j - 1 : ℕ) : ℝ) / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ)) -
          ((i + j - 1 : ℕ) : ℝ) / (Nat.factorial (i + j) : ℝ)))) := by
  exact Proofs.Corollary12.corollary_1_2_iv_of (Proofs.Theorem212.theorem_2_12_of
      (Proofs.Corollary29.corollary_2_9_of Proofs.Lemma26.lemma_2_6 Proofs.Lemma28.lemma_2_8)
      (Proofs.Proposition23.proposition_2_3_of Proofs.Proposition22.proposition_2_2_proof)) i j _hi _hj

/-- **Theorem 1.3** (`thm:sym`). For every `k ≥ 1`, the vectors
`(#𝕋_1, #𝕄_1, …, #𝕋_k, #𝕄_k)`, `(#𝕄_n, #𝕋_1, #𝕄_1, #𝕋_2, …, #𝕄_{k-1}, #𝕋_k)` and
`(#𝕄_k, #𝕋_k, …, #𝕄_1, #𝕋_1)` have the same law. The paper's point `i` is `i - 1 : Fin n`, read
modulo `n` when `k > n` (so `𝕄_0 = 𝕄_n`), and the vectors are written as `k` pairs:
`(#𝕋_i, #𝕄_i)_{1 ≤ i ≤ k}`, `(#𝕄_{i-1}, #𝕋_i)_{1 ≤ i ≤ k}` and
`(#𝕄_{k+1-i}, #𝕋_{k+1-i})_{1 ≤ i ≤ k}`. -/
theorem theorem_1_3 (n k : ℕ) (hn : 1 ≤ n) (_hk : 1 ≤ k) :
    let pt : Fin k → Fin n := fun i => ⟨i.val % n, Nat.mod_lt _ hn⟩
    (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
        (movingTimes F (pt i)).card)) =
      (uniformLaw n).map (fun F i => ((movingTimes F ((finRotate n).symm (pt i))).card,
        (transpositionTimes F (pt i)).card)) ∧
    (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
        (movingTimes F (pt i)).card)) =
      (uniformLaw n).map (fun F i => ((movingTimes F (pt (Fin.rev i))).card,
        (transpositionTimes F (pt (Fin.rev i))).card)) := by
  exact Proofs.Theorem13.theorem_1_3_proof n k hn _hk

/-- **Conjecture 1.4** (`conj`), stated without proof: for `n ≥ 2`,
`E[x^{#𝕋_1} y^{#𝕄_1}] = x y ((n - 2 + x + y)/n)^{n-2}`. -/
def Conjecture_1_4 : Prop :=
  ∀ n : ℕ, ∀ hn : 2 ≤ n, ∀ x y : ℝ,
    ∫ F, x ^ (transpositionTimes F ⟨0, by omega⟩).card *
        y ^ (movingTimes F ⟨0, by omega⟩).card
        ∂(uniformLaw n : Measure (Factorization n)) =
      x * y * ((n - 2 + x + y) / n) ^ (n - 2)

/-! ### Section 2 -/

/-- **Proposition 2.1** (`Prop:Local_Cv_BGW`). `(1/n) · Shape(𝒯^e_n)` converges in distribution to
`Shape(𝒯^u_∞)` for the local topology. -/
theorem proposition_2_1 :
    Tendsto (fun m : ℕ => scaledUniformEdgeOrderPoissonShapeLaw m) atTop (𝓝 kestenShapeLaw) := by
  exact Proofs.Proposition21.proposition_2_1

/-- **Proposition 2.2** (`prop:Mos`, Moszkowski). `F ↦ ℰ(F)` is a bijection from `𝔐_n` onto the
pointed non-plane trees with `n` vertices and edge labels `1, …, n - 1`. -/
theorem proposition_2_2 (n : ℕ) (_hn : 1 ≤ n) :
    Set.BijOn (fun F : Factorization n => edgeTree F 1) Set.univ (pointedELabelledTrees n) := by
  exact Proofs.Proposition22.proposition_2_2_proof n _hn

/-- **Proposition 2.3** (`prop:MosRandom`). `ℰ(𝓕_n)` and `Shape(𝒯^e_n)` both follow the uniform
distribution on the pointed non-plane trees with `n` vertices and edge labels `1, …, n - 1`. -/
theorem proposition_2_3 (n : ℕ) (_hn : 1 ≤ n) :
    ((uniformLaw n).map fun F => edgeTree F 1 : Measure (PointedEdgeMarkedTree ℝ)) =
        uniformOn (pointedELabelledTrees n) ∧
      (conditionedShapeLaw n : Measure (PointedEdgeMarkedTree ℝ)) =
        uniformOn (pointedELabelledTrees n) := by
  exact Proofs.Proposition23.proposition_2_3_of proposition_2_2 n _hn

/-- **Proposition 2.4** (`Prop:Local_Without_Vertex_Labels`). `(1/n) · ℰ(𝓕_n)` converges in
distribution to `Shape(𝒯^u_∞)`. -/
theorem proposition_2_4 :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => edgeTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 kestenShapeLaw) := by
  exact Proofs.Proposition24.proposition_2_4_of proposition_2_1 proposition_2_3

/-- **Lemma 2.6** (`lem:Find`). `Find_n(ℰ(F)) = Tree(F)`, computed on the plane representative
`realization F 1` of `ℰ(F)`. -/
theorem lemma_2_6 (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n) :
    pointedEVShape (findLabel n (realization F 1)) (realization F 1) = labelledTree F 1 := by
  exact Proofs.Lemma26.lemma_2_6 n _hn F

/-- **Lemma 2.8** (`lem:OFind`). `OFind_{n-1}(ℰ(F))` is `Tree(F)` with `n` subtracted from every
vertex label. -/
theorem lemma_2_8 (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n) :
    pointedEVShape (ofindLabel (n - 1) (realization F 1)) (realization F 1) =
      pointedEVShape (addressLabel F fun a => (a.val + 1 : ℤ) - n) (realization F 1) := by
  exact Proofs.Lemma28.lemma_2_8 n _hn F

/-- **Corollary 2.9** (`cor:Find`). `Tree(F̃) = Find_{⌊n/2⌋} ∘ OFind_{⌊(n-1)/2⌋}(ℰ(F))`. -/
theorem corollary_2_9 (n : ℕ) (_hn : 1 ≤ n) (F : Factorization n) :
    signedTree F 1 = pointedFindOFind (n / 2) ((n - 1) / 2) (edgeTree F 1) := by
  exact Proofs.Corollary29.corollary_2_9_of lemma_2_6 lemma_2_8 n _hn F

/-- **Lemma 2.10** (`lem:UniqueLabel`). In an infinite locally finite tree with one end, distinct
edge labels, and conditions (I) and (D), every vertex gets a label from exactly one of `Find_∞`
and `OFind_∞`. -/
theorem lemma_2_10 (x : EdgeMarkedTree ℝ) (_hone : OneEnded x.1)
    (_hI : NoInfiniteIncreasingPath x) (_hD : NoInfiniteDecreasingPath x)
    (_hdistinct : GenuineLabelsDistinct x) (u : Address) (_hu : Present x.1 u) :
    ∃! z : ℤ,
      (findLabelInfty x u = some z ∧ ofindLabelInfty x u = none) ∨
        (findLabelInfty x u = none ∧ ofindLabelInfty x u = some z) := by
  exact Proofs.Lemma210.lemma_2_10 x _hone _hI _hD _hdistinct u _hu

/-! Lemma 2.11, in its non-plane and plane cases, is in
`MinimalFactorizationTrajectories.StatementsSupplement`. -/

/-- **Theorem 2.12** (`thm:localTrees`). `(1/n) · Tree(𝓕̃_n)` converges in distribution to
`Shape(Find_∞ ∘ OFind_∞(𝒯^u_∞))` for the local topology on EV-labelled trees. -/
theorem theorem_2_12 :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F => signedTree F (1 / (m + 1 : ℝ)))
      atTop (𝓝 (kestenShapeLaw.map pointedFindOFindInfty)) := by
  exact Proofs.Theorem212.theorem_2_12_of corollary_2_9 proposition_2_3

/-! ### Section 3 -/

/-- **Corollary 3.1** (`corol:JointCvManyStat`). `(1/n)(Ĩ^{(n)}_1, …, Ĩ^{(n)}_{M_n})` converges in
distribution (in `⊎_d ℝ^d`). -/
theorem corollary_3_1 :
    ∃ μ : ProbabilityMeasure VectorSpace,
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map neighbourVector) atTop (𝓝 μ) := by
  exact Proofs.Corollary31.corollary_3_1_of theorem_2_12

/-- Corollary 3.1 without the factor `1/n` (an additional result: the limit of
the scaled vector is degenerate): the vector
`(Ĩ^{(n)}_1, …, Ĩ^{(n)}_{M_n})` of signed labels converges in distribution. -/
theorem corollary_3_1_unscaled :
    ∃ μ : ProbabilityMeasure VectorSpace,
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        (⟨(neighbourVector F).1, fun r => ((m + 1 : ℕ) : ℝ) * (neighbourVector F).2 r⟩ :
          VectorSpace)) atTop (𝓝 μ) := by
  exact Proofs.Corollary31.corollary_3_1_unscaled_of theorem_2_12

/-- **Corollary 3.2** (`cor:marginals_T`). For every `i ∈ ℤ` and `j ≥ 1`,
`P(#𝕋̃^{(n)}_i = j) → e^{-1}/(j-1)!`. -/
theorem corollary_3_2 (i : ℤ) (j : ℕ) (_hj : 1 ≤ j) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | (signedTranspositionTimes F i).card = j}).toReal) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial (j - 1) : ℝ))) := by
  exact Proofs.Corollary32.corollary_3_2_of proposition_2_4 i j _hj

/-! ### Section 4 -/

/-- **Lemma 4.1** (`lemma:minfact`). For every minimal factorization `F` there is a unique minimal
factorization `𝓑(F)` with `ℰ̄^†(F) = ℰ(𝓑(F))`. -/
theorem lemma_4_1 (n : ℕ) (F : Factorization n) : ∃! G : Factorization n,
    IsDualFactorization F G := by
  exact Proofs.Lemma41.lemma_4_1_proof n F

/-- **Theorem 4.2** (`thm:NewBijection`). For every `F` and every point `i` (the paper's `i + 1`):
(i) `#M^F_i = #T^{𝓑(F)}_i`; (ii) `#T^F_i = #M^{𝓑(F)}_{i-1}`, with `i - 1 = n` for `i = 1`.
It is stated for every `G` dual to `F` in the sense of `IsDualFactorization`; by `lemma_4_1` there
is exactly one, `𝓑(F)` (`dualFactorization F`). -/
theorem theorem_4_2 (n : ℕ) (F G : Factorization n) (hG : IsDualFactorization F G) (i : Fin n) :
    (movingTimes F i).card = (transpositionTimes G i).card ∧
      (transpositionTimes F i).card = (movingTimes G ((finRotate n).symm i)).card := by
  exact Proofs.Theorem42.theorem_4_2_proof n F G hG i

end MinimalFactorizationTrajectories
