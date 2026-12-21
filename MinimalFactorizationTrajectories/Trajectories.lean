/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationTrajectories.Basic
public import BGW.Spine.ExplorationAvoidance
public import BGW.Skorokhod.Basic

/-!
# Trajectories as càdlàg paths, and the limiting trajectories

Section 1.2 and Section 2.5 (before the proof of Theorem 1.1) of [FerayKortchemski2019].

* `finitePath F i` is `t ↦ X^{(n)}_i(⌊n t⌋)` on `[0, 1]`, and `finiteWindow F A` is the vector
  `(X^{(n)}_i(⌊n ·⌋))_{i ∈ 𝓘^{(n)}_A}` indexed by the finite set `𝓘^{(n)}_A` of the signed labels
  whose trajectory enters `[0, 1] × [-A, A]`.
* The limit lives on Kesten's tree for the Poisson(1) offspring law with i.i.d. uniform edge
  labels, `kestenMarkedLaw`, a law on raw edge-marked locally finite plane trees. On such a tree
  `x`, `labelledVertex x i` is the vertex that `Find_∞ ∘ OFind_∞` labels `i`, and
  `limitTrajectory x i t` is the label of the vertex reached at time `t` by the `Find` sweep that
  starts at the vertex labelled `i`: the sweep follows, from the current vertex, the adjacent edge
  of smallest label larger than the previous one, and at time `t` it has crossed exactly its edges
  of label at most `t`. This is the paper's `X_i(t) = Σ_k V^{(i)}_k 1{ℓ^{(i)}_k ≤ t < ℓ^{(i)}_{k+1}}`.
  For `i ≤ 0` the paper describes the same path through the reversed `OFind` sweep from `i + 1`;
  the two descriptions agree almost surely (on trees with distinct edge labels whose searches
  terminate), not on every tree of the support.
* Paths are packaged in the Skorokhod space `D([0,1], ℝ)` of the library, with its `J_1` metric;
  a function that is not càdlàg is replaced by the zero path (a junk value; the statements assert
  that the paths involved are càdlàg).
-/

@[expose] public section

open MeasureTheory
open BGW BGW.LocallyFinite BGW.Spine

namespace MinimalFactorizationTrajectories

/-! ### Paths -/

/-- A real function on `[0, 1]` as an element of the Skorokhod space `D([0, 1], ℝ)`, when it is
càdlàg (the zero path otherwise). -/
noncomputable def toPath (f : ℝ → ℝ) : BGW.Skorokhod.D 1 ℝ := by
  classical
  exact if h : IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => f t) then ⟨_, h⟩
    else ⟨fun _ => 0, IsCadlag.const⟩

/-- The space `⊎_{I ⊂ ℤ finite} D([0,1])^I` of finite families of paths indexed by finite sets of
integers: the disjoint union, over the finite index sets, of the product topologies. -/
abbrev WindowSpace : Type := Σ I : Finset ℤ, (I → BGW.Skorokhod.D 1 ℝ)

/-- The Borel σ-algebra of `WindowSpace`. -/
noncomputable instance instMeasurableSpaceWindowSpace : MeasurableSpace WindowSpace := borel _

instance instBorelSpaceWindowSpace : BorelSpace WindowSpace := ⟨rfl⟩

/-! ### Finite trajectories -/

variable {n : ℕ}

/-- The rescaled trajectory `t ↦ X^{(n)}_i(⌊n t⌋)`, `t ∈ [0, 1]`. -/
noncomputable def finitePathFun [NeZero n] (F : Factorization n) (i : ℤ) : ℝ → ℝ :=
  fun t => (trajectory F i ⌊(n : ℝ) * t⌋.toNat : ℝ)

/-- The rescaled trajectory as a path of `D([0, 1], ℝ)`. -/
noncomputable def finitePath [NeZero n] (F : Factorization n) (i : ℤ) : BGW.Skorokhod.D 1 ℝ :=
  toPath (finitePathFun F i)

/-- The set `𝓘^{(n)}_A` of signed labels `i` whose trajectory enters the rectangle
`[0, 1] × [-A, A]`: `|X^{(n)}_i(k)| ≤ A` for some `0 ≤ k ≤ n - 1`. -/
noncomputable def finiteWindowIndex [NeZero n] (F : Factorization n) (A : ℝ) : Finset ℤ := by
  classical
  exact (signedSet n).filter fun i => ∃ k ∈ Finset.range n, |(trajectory F i k : ℝ)| ≤ A

/-- The family `(X^{(n)}_i(⌊n ·⌋))_{i ∈ 𝓘^{(n)}_A}`. -/
noncomputable def finiteWindow [NeZero n] (F : Factorization n) (A : ℝ) : WindowSpace :=
  ⟨finiteWindowIndex F A, fun i => finitePath F i⟩

/-! ### The limiting trajectories -/

/-- Kesten's tree for the Poisson(1) offspring distribution, with i.i.d. uniform edge labels on
`[0, 1]`: the law `𝒯^u_∞` of the paper, on raw plane representatives. -/
noncomputable def kestenMarkedLaw : ProbabilityMeasure (EdgeMarkedTree ℝ) :=
  unitIidRealEdgeMarkedLaw poissonOneTreeLaw

/-- The vertex labelled `i` by `Find_∞ ∘ OFind_∞`: for `i ≥ 1` the `(i-1)`-th iterate of the Find
step from the root, for `i ≤ 0` the `(1-i)`-th iterate of the OFind step. -/
noncomputable def labelledVertex (x : EdgeMarkedTree ℝ) (i : ℤ) : Address :=
  if 1 ≤ i then (findStep x)^[(i - 1).toNat] [] else (ofindStep x)^[(1 - i).toNat] []

/-- An edge from `u` to `z` may be crossed by a Find sweep whose previous edge label is `b`. -/
def SweepEligible (x : EdgeMarkedTree ℝ) (b : Option ℝ) (u z : Address) : Prop :=
  TreeAdjacent x.1 u z ∧ ∀ r, b = some r → r < edgeLabel x u z

/-- The edge from `u` to `z` is the eligible edge of smallest label. -/
def SweepCandidate (x : EdgeMarkedTree ℝ) (b : Option ℝ) (u z : Address) : Prop :=
  SweepEligible x b u z ∧ ∀ y, SweepEligible x b u y → edgeLabel x u z ≤ edgeLabel x u y

/-- One step of the Find sweep, on states (previous edge label, current vertex), allowed only when
the eligible edge of smallest label is unique. -/
def SweepStep (x : EdgeMarkedTree ℝ) (s s' : Option ℝ × Address) : Prop :=
  (∃! z, SweepCandidate x s.1 s.2 z) ∧ SweepCandidate x s.1 s.2 s'.2 ∧
    s'.1 = some (edgeLabel x s.2 s'.2)

/-- The Find sweep started at `v` stands at `w` at time `t`: it reaches `w` crossing only edges of
label at most `t`, and every edge it could cross next from `w` has label larger than `t`. -/
def SweepAt (x : EdgeMarkedTree ℝ) (v : Address) (t : ℝ) (w : Address) : Prop :=
  ∃ b : Option ℝ,
    Relation.ReflTransGen (fun s s' => SweepStep x s s' ∧ edgeLabel x s.2 s'.2 ≤ t) (none, v)
      (b, w) ∧
    Present x.1 w ∧ ∀ z, SweepCandidate x b w z → t < edgeLabel x w z

/-- The limiting trajectory `X_i(t)`: the label given by `Find_∞ ∘ OFind_∞` to the vertex where
the Find sweep from the vertex labelled `i` stands at time `t` (zero when this vertex is not
unique or not labelled, a junk value). -/
noncomputable def limitTrajectory (x : EdgeMarkedTree ℝ) (i : ℤ) (t : ℝ) : ℤ := by
  classical
  exact if h : ∃! w, SweepAt x (labelledVertex x i) t w then
      (findOFindLabelInfty x (Classical.choose h.exists)).getD 0
    else 0

/-- The limiting trajectory as a path of `D([0, 1], ℝ)`. -/
noncomputable def limitPath (x : EdgeMarkedTree ℝ) (i : ℤ) : BGW.Skorokhod.D 1 ℝ :=
  toPath fun t => (limitTrajectory x i t : ℝ)

/-- The set `𝓘_A` of indices `i` whose limiting trajectory enters `[0, 1] × [-A, A]`. -/
def limitWindowSet (x : EdgeMarkedTree ℝ) (A : ℝ) : Set ℤ :=
  {i | ∃ t ∈ Set.Icc (0 : ℝ) 1, |(limitTrajectory x i t : ℝ)| ≤ A}

/-- `𝓘_A` as a finite set when it is finite (empty otherwise, a junk value). -/
noncomputable def limitWindowIndex (x : EdgeMarkedTree ℝ) (A : ℝ) : Finset ℤ := by
  classical
  exact if h : (limitWindowSet x A).Finite then h.toFinset else ∅

/-- The family `(X_i)_{i ∈ 𝓘_A}`. -/
noncomputable def limitWindow (x : EdgeMarkedTree ℝ) (A : ℝ) : WindowSpace :=
  ⟨limitWindowIndex x A, fun i => limitPath x i⟩

/-! ### Section 3: neighbours of `1` -/

/-- The space `⊎_{d ≥ 0} ℝ^d` of finite real vectors of any length (disjoint union topology). -/
abbrev VectorSpace : Type := Σ d : ℕ, Fin d → ℝ

/-- The Borel σ-algebra of `VectorSpace`. -/
noncomputable instance instMeasurableSpaceVectorSpace : MeasurableSpace VectorSpace := borel _

instance instBorelSpaceVectorSpace : BorelSpace VectorSpace := ⟨rfl⟩

/-- The signed labels `Ĩ_1, …, Ĩ_M` of the other endpoints of the transpositions of `𝓕̃^{(n)}`
moving `1`, in chronological order, divided by `n`, as a vector of `⊎_d ℝ^d`. -/
noncomputable def neighbourVector {n : ℕ} [NeZero n] (F : Factorization n) :
    VectorSpace :=
  let times := (signedTranspositionTimes F 1).sort (· ≤ ·)
  ⟨times.length, fun r => (signedLabel (transposition F times[r] (signedPoint n 1)) : ℝ) / n⟩

end MinimalFactorizationTrajectories
