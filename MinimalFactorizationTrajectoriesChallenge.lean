/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.W.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.Real

/-!
# Random minimal transposition factorizations: comparison interface

V. Féray and I. Kortchemski, *Trajectories in random minimal transposition factorizations*,
ALEA Lat. Am. J. Probab. Math. Stat. 16 (2019), 759–785 (arXiv:1810.07586v2).

This file restates, with Mathlib imports only, every definition reached by the compared
declarations of the formalization (`theorem_1_1`, `theorem_1_1_exists`,
`isCadlag_finitePathFun`, `corollary_1_2_i`–`corollary_1_2_iv`, `theorem_1_3`,
`Conjecture_1_4`, `corollary_3_1`, `corollary_3_1_unscaled`, `corollary_3_2`, `lemma_4_1`,
`theorem_4_2` and `horizontal_symmetry`), together with those declarations themselves.

## Interface convention and holes

The frozen development cannot restate its private `BGW.Spine` exploration machinery or the
definitions above it under their original names in a single Mathlib-only file. Accordingly:

* every definition that the compared statements reach and that depends, directly or through
  its type or value, on the private `BGW.Spine.exploration*` or `BGW.Spine.spineStepWeight`
  declarations is restated in the namespace `MinimalFactorizationTrajectories.Interface`
  (`FindReaches`, `OFindReaches`, `findStep`, `ofindStep`, `findLabelInfty`,
  `ofindLabelInfty`, `findOFindLabelInfty`, `spineStepLaw`, `jointLaw`, `treeLaw`,
  `poissonOneTreeLaw`, `kestenMarkedLaw`, `labelledVertex`, `limitTrajectory`, `limitPath`,
  `limitWindowSet`, `limitWindowIndex`, `limitWindow`), and the compared statements themselves
  are restated there as `MinimalFactorizationTrajectories.Interface.theorem_1_1`, etc.;
* `BGW.Spine.FindReaches` and `BGW.Spine.OFindReaches` (and hence the greedy steps) are
  restated with the same bodies as the library's, whose helpers are private, keeping the
  fallback to the starting vertex when no unique reachable endpoint exists; the Solution
  proves each interface definition equal to the library's, through the public
  characterizations `findReaches_iff`, `ofindReaches_iff`, `findStep_eq`, `findStep_eq_self`
  and their OFind analogues, so each compared statement is equivalent to the frozen one;
* definitions not affected by private names keep their original names (the `BGW` library
  names and the `MinimalFactorizationTrajectories` names), so that the Solution can export
  them directly from the development;
* every point `a : Fin n` is the paper's point `a + 1`.

Statement holes are the compared theorem statements (section "Compared statements"), restated with `sorry`.
Construction holes (`X._proof_1`, etc.) are proof obligations inside definitions; they are
declared as theorems with `sorry` and referenced explicitly in the definition bodies so that
the Challenge and Solution elaborate the same kernel terms. `Interface.Conjecture_1_4_eq`
is a comparison anchor that makes the definition body of `Interface.Conjecture_1_4` reachable
for Comparator; it is not a mathematical claim. The metric space structure on `BGW.Skorokhod.D`
is a definition hole in `comparator.json`, pinned by `BGW.Skorokhod.dist_eq_j1Dist`.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.sorry false
set_option warn.classDefReducibility false
open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology BigOperators

/-! ## Combinatorics of minimal transposition factorizations -/

namespace BGW.Combinatorics

/-- Auxiliary finite-type instance generating the shared lawful-equality proof. -/
noncomputable scoped instance orderedTranspositionTreeFintype (k : ℕ) :
    Fintype {f : List.Vector (Equiv.Perm (Fin k)) (k - 1) //
      (∀ τ ∈ f.1, τ.IsSwap) ∧ True} := by
  classical
  infer_instance

namespace NonCrossing

/-- The partition of `{0, …, n - 1}` into cycles of `σ`, including fixed points. -/
noncomputable def cyclePartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ)

/-- Fixed-length transposition words whose reversed product is the target `σ`. -/
abbrev MinimalFactorization {n : ℕ} (σ : Equiv.Perm (Fin n)) : Type :=
  {f : List.Vector (Equiv.Perm (Fin n)) (n - (cyclePartition σ).parts.card) //
    (∀ τ ∈ f.1, τ.IsSwap) ∧ f.1.reverse.prod = σ}

/-- Minimal-factorization words form a finite type. -/
noncomputable scoped instance minimalFactorizationFintype {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : Fintype (MinimalFactorization σ) := by
  classical
  infer_instance

end NonCrossing

end BGW.Combinatorics

/-! ## Locally finite plane trees -/

namespace BGW.LocallyFinite

/-- A vertex address, with positive child indices and `[]` for the root. -/
abbrev Address := List ℕ

/-- A field assigning a finite offspring count to each address. -/
abbrev Offspring := Address → ℕ

/-- Invalid children have zero offspring; the condition propagates to descendants. -/
def Canonical (f : Offspring) : Prop :=
  ∀ (u : Address) (j : ℕ), ¬(1 ≤ j ∧ j ≤ f u) → f (u ++ [j]) = 0

/-- Canonical offspring fields describe possibly infinite, locally finite plane trees. -/
abbrev Tree := {f : Offspring // Canonical f}

/-- The number of children of the root. -/
def degree (T : Tree) : ℕ := T.val []

/-- Re-root at child `j`; an absent child is represented by `leaf`. -/
theorem child._proof_1 : ∀ (T : Tree) (j : ℕ) (u : Address) (k : ℕ),
    ¬(1 ≤ k ∧ k ≤ T.val (j :: u)) →
      T.val (@HAppend.hAppend BGW.LocallyFinite.Address (List ℕ) BGW.LocallyFinite.Address
        (@instHAppendOfAppend BGW.LocallyFinite.Address (@List.instAppend ℕ))
        (j :: u) [k]) = 0 := by sorry

/-- Re-root at child `j`; an absent child is represented by `leaf`. -/
def child (T : Tree) (j : ℕ) : Tree :=
  ⟨fun u => T.val (j :: u), child._proof_1 T j⟩

/-- Membership of an address, including leaves and the root. -/
def Present (T : Tree) : Address → Prop
  | [] => True
  | j :: u => 1 ≤ j ∧ j ≤ degree T ∧ Present (child T j) u

set_option bootstrap.genMatcherCode false in
/-- Keep the offspring count at an address only if every step of the address is a valid child. -/
def pruneRaw (f : Offspring) : Address → ℕ
  | [] => f []
  | j :: u => if 1 ≤ j ∧ j ≤ f [] then pruneRaw (fun v => f (j :: v)) u else 0

/-- `pruneRaw` is canonical. -/
theorem canonical_pruneRaw (f : Offspring) : Canonical (pruneRaw f) := by sorry

/-- The tree obtained from an offspring field by discarding absent-address counts. -/
def prune (f : Offspring) : Tree := ⟨pruneRaw f, canonical_pruneRaw f⟩

/-- Independent potential offspring counts, one for each address. -/
@[nolint unusedArguments]
noncomputable def offspringFieldLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Measure Offspring :=
  Measure.infinitePi (fun _ : Address => μ)

/-- The offspring mean as an extended nonnegative expectation. -/
noncomputable def offspringMean (μ : Measure ℕ) : ℝ≥0∞ :=
  ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ

end BGW.LocallyFinite

/-! ## Skorokhod space -/

namespace BGW.Skorokhod

/-- The Skorokhod space `D([0,T], E)` of càdlàg paths on `[0,T]` (càdlàg: right-continuous with left limits,
Mathlib's `IsCadlag`). -/
structure D (T : ℝ) (E : Type*) [TopologicalSpace E] where
  /-- The underlying path. -/
  toFun : Set.Icc (0 : ℝ) T → E
  /-- The path is càdlàg. -/
  isCadlag' : IsCadlag toFun

/-- Auxiliary injectivity of `D.toFun`. -/
theorem instFunLikeDElemRealIccOfNat._proof_1 : ∀ {T : ℝ} {E : Type*} [inst : TopologicalSpace E]
    (f g : D T E), f.toFun = g.toFun → f = g := by sorry

/-- Evaluation of a càdlàg path as its underlying function. -/
instance instFunLikeDElemRealIccOfNat {T : ℝ} {E : Type*} [TopologicalSpace E] :
    FunLike (D T E) (Set.Icc (0 : ℝ) T) E where
  coe := D.toFun
  coe_injective f g h := instFunLikeDElemRealIccOfNat._proof_1 f g h

/-- Increasing order isomorphisms of the interval `[0,T]`. -/
abbrev TimeChange (T : ℝ) := Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T

/-- The Skorokhod distance `d` of Billingsley (Convergence of Probability Measures, (12.13)): the infimum over
increasing time changes `σ` of `max (sup |σ t - t|) (sup dist (f t) (g (σ t)))`, not the complete metric `d°`; it
induces the J1 topology. -/
noncomputable def j1Dist {T : ℝ} {E : Type*} [PseudoMetricSpace E] (f g : D T E) : ℝ :=
  ⨅ σ : TimeChange T, max (⨆ t, |((σ t : ℝ)) - t|) (⨆ t, dist (f t) (g (σ t)))

/-- Definition hole: the J1 metric space structure on `D T E`, whose distance is `j1Dist`;
its value is not compared, and `dist_eq_j1Dist` pins it down. -/
noncomputable def instMetricSpace : {T : ℝ} → {E : Type*} → [inst : MetricSpace E] →
    MetricSpace (D T E) :=
  fun {T} {E} [inst : MetricSpace E] =>
    { dist := j1Dist, dist_self := by sorry, dist_comm := by sorry, dist_triangle := by sorry,
      eq_of_dist_eq_zero := by sorry }
attribute [instance, instance_reducible] instMetricSpace

/-- The J1 metric has distance exactly `j1Dist`. -/
theorem dist_eq_j1Dist {T : ℝ} {E : Type*} [MetricSpace E] (f g : D T E) :
    dist f g = j1Dist f g := by sorry

end BGW.Skorokhod

/-! ## Marked spines and greedy exploration -/

namespace BGW.Spine

/-- Raw mark coordinates on positive locally finite-tree addresses. -/
abbrev EdgeMarks (α : Type*) := BGW.LocallyFinite.Address → α

/-- A locally finite tree together with raw marks at all addresses. -/
abbrev EdgeMarkedTree (α : Type*) := BGW.LocallyFinite.Tree × EdgeMarks α

/-- Undirected adjacency on present positive-index locally finite addresses. -/
def TreeAdjacent (T : BGW.LocallyFinite.Tree) (u v : BGW.LocallyFinite.Address) : Prop :=
  BGW.LocallyFinite.Present T u ∧ BGW.LocallyFinite.Present T v ∧
    ((u ≠ [] ∧ u.dropLast = v) ∨ (v ≠ [] ∧ v.dropLast = u))

/-- The child-side real label of a genuinely adjacent ordered pair (zero otherwise). -/
noncomputable def edgeLabel (x : EdgeMarkedTree ℝ) (u v : BGW.LocallyFinite.Address) : ℝ :=
  open scoped Classical in
  if TreeAdjacent x.1 u v then
    if u ≠ [] ∧ v = u.dropLast then x.2 u else x.2 v
  else 0

/-- A positive offspring degree and a valid one-based distinguished child. -/
abbrev SpineStep := {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1}

/-- The distinguished one-based address at each depth. -/
def spineAddress (x : ℕ → SpineStep) : ℕ → BGW.LocallyFinite.Address
  | 0 => []
  | n + 1 => spineAddress x n ++ [(x n).1.2]

/-- Overwrite exactly the coordinates on the distinguished spine. -/
def spinalField (x : ℕ → SpineStep) (f : BGW.LocallyFinite.Offspring) :
    BGW.LocallyFinite.Offspring :=
  fun u => if u = spineAddress x u.length then (x u.length).1.1 else f u

/-- Prune the raw field with size-biased spinal coordinates into a canonical tree. -/
def spinalTree (x : ℕ → SpineStep) (f : BGW.LocallyFinite.Offspring) : BGW.LocallyFinite.Tree :=
  BGW.LocallyFinite.prune (spinalField x f)

/-- Auxiliary proof that independent unit-interval coordinates are a probability measure. -/
theorem unitIidEdgeMarkLaw._proof_1 :
    IsProbabilityMeasure (α := EdgeMarks unitInterval)
      (Measure.infinitePi (fun _ : BGW.LocallyFinite.Address =>
        (volume : Measure unitInterval))) := by sorry

/-- Independent unit-interval marks at every raw address. -/
noncomputable def unitIidEdgeMarkLaw : ProbabilityMeasure (EdgeMarks unitInterval) :=
  ⟨Measure.infinitePi (fun _ : BGW.LocallyFinite.Address => (volume : Measure unitInterval)),
    unitIidEdgeMarkLaw._proof_1⟩

/-- Independent unit-interval decoration of a locally finite-tree law. -/
noncomputable def unitIidEdgeMarkedLaw (P : ProbabilityMeasure BGW.LocallyFinite.Tree) :
    ProbabilityMeasure (EdgeMarkedTree unitInterval) :=
  P.prod unitIidEdgeMarkLaw

/-- Pair a locally finite tree law with independent unit real marks. -/
noncomputable def unitIidRealEdgeMarkedLaw (P : ProbabilityMeasure BGW.LocallyFinite.Tree) :
    ProbabilityMeasure (EdgeMarkedTree ℝ) :=
  (unitIidEdgeMarkedLaw P).map (fun x => (x.1, fun u => (x.2 u : ℝ)))

end BGW.Spine

/-! ## Minimal factorizations, trajectories and duality -/

namespace MinimalFactorizationTrajectories

open BGW.Combinatorics BGW.Combinatorics.NonCrossing

/-- The set `𝔐_n` of minimal factorizations of the `n`-cycle `(1, 2, …, n)`. -/
abbrev Factorization (n : ℕ) : Type := MinimalFactorization (finRotate n)

/-- Minimal factorizations form a finite type. -/
noncomputable instance instFintypeFactorization (n : ℕ) : Fintype (Factorization n) :=
  minimalFactorizationFintype (finRotate n)

/-- Every subset of the finite set of factorizations is measurable. -/
instance instMeasurableSpaceFactorization (n : ℕ) : MeasurableSpace (Factorization n) := ⊤

/-- Auxiliary probability-measure proof for the uniform law on factorizations. -/
theorem uniformLaw._proof_1 (n : ℕ) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Factorization n))) := by sorry

/-- The law of a uniform random minimal factorization `𝓕^{(n)}` of `(1, 2, …, n)`. -/
noncomputable def uniformLaw (n : ℕ) : ProbabilityMeasure (Factorization n) :=
  ⟨ProbabilityTheory.uniformOn Set.univ, uniformLaw._proof_1 n⟩

variable {n : ℕ}

/-- The transposition `τ_j` of a factorization (`1` for `j = 0`). -/
def transposition (F : Factorization n) (j : ℕ) : Equiv.Perm (Fin n) :=
  if j = 0 then 1 else F.1.1.getD (j - 1) 1

/-- The partial product `τ_1 τ_2 ⋯ τ_k` in the paper's left-to-right convention. -/
def partialProduct (F : Factorization n) (k : ℕ) : Equiv.Perm (Fin n) :=
  (F.1.1.take k).reverse.prod

/-- The set `T_a` of times at which the transposition contains the point `a`. -/
noncomputable def transpositionTimes (F : Factorization n) (a : Fin n) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (n - 1)).filter fun j => transposition F j a ≠ a

/-- The set `M_a` of times at which the trajectory of `a` moves. -/
noncomputable def movingTimes (F : Factorization n) (a : Fin n) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (n - 1)).filter fun j => partialProduct F (j - 1) a ≠ partialProduct F j a

/-- The integer interval `{-⌊(n-1)/2⌋, …, ⌊n/2⌋}` of signed labels. -/
def signedSet (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)

/-- The signed label `ã` of the paper's point `a + 1`. -/
def signedLabel (a : Fin n) : ℤ :=
  if a.val + 1 ≤ n / 2 then (a.val + 1 : ℤ) else (a.val + 1 : ℤ) - n

/-- Auxiliary proof that `signedPoint n i` is a valid `Fin n`. -/
theorem signedPoint._proof_2 : ∀ (n : ℕ) [NeZero n] (i : ℤ),
    ((i - 1) % (n : ℤ)).toNat < n := by sorry

/-- The point whose paper label is congruent to `i` modulo `n`. -/
def signedPoint (n : ℕ) [NeZero n] (i : ℤ) : Fin n :=
  ⟨((i - 1) % (n : ℤ)).toNat, signedPoint._proof_2 n i⟩

/-- The trajectory `X^{(n)}_i(k) = τ̃_1 ⋯ τ̃_k (i)` of the signed label `i`. Defined for every `i : ℤ` (read
modulo `n`) and `k : ℕ` (the product stops at `τ̃_{n-1}`, so `X(k) = X(n-1)` for `k ≥ n - 1`); the paper uses
`|i| ≤ n/2` and `0 ≤ k ≤ n - 1`. -/
def trajectory [NeZero n] (F : Factorization n) (i : ℤ) (k : ℕ) : ℤ :=
  signedLabel (partialProduct F k (signedPoint n i))

/-- The set `𝕋̃_i` of times of transpositions containing the signed label `i`. -/
noncomputable def signedTranspositionTimes [NeZero n] (F : Factorization n) (i : ℤ) :
    Finset ℕ :=
  transpositionTimes F (signedPoint n i)

/-- The set `𝕄̃_i` of times at which the trajectory of the signed label `i` moves. -/
noncomputable def signedMovingTimes [NeZero n] (F : Factorization n) (i : ℤ) : Finset ℕ :=
  movingTimes F (signedPoint n i)

/-! ### Duality in Section 4 -/

/-- The arc `j : Fin n` (the paper's arc from `j + 1` to `j + 2`, the last one closing the circle) lies on the
side of the chord of `σ = (a b)`, `a < b`, that contains the arcs `a ≤ j < b`. -/
def ArcInside (σ : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∃ a b : Fin n, a < b ∧ σ = Equiv.swap a b ∧ a ≤ j ∧ j < b

/-- The chord of `τ_t` separates the arcs `j` and `k`. -/
def SeparatedBy (F : Factorization n) (t : ℕ) (j k : Fin n) : Prop :=
  Xor (ArcInside (transposition F t) j) (ArcInside (transposition F t) k)

/-- Combinatorial encoding of an edge of `ℰ̄^†(F)`: the arcs `j` and `k` are separated by exactly one chord,
that of `τ_{n-s}` (so their faces are adjacent in the drawing of `F`), and after symmetrization the edge is
labelled `s`. The geometric construction of the paper (faces of the disk cut by the chords) is not formalized. -/
def DualEdge (F : Factorization n) (j k : Fin n) (s : ℕ) : Prop :=
  1 ≤ s ∧ s ≤ n - 1 ∧ SeparatedBy F (n - s) j k ∧
    ∀ t, 1 ≤ t → t ≤ n - 1 → SeparatedBy F t j k → t = n - s

/-- `ℰ(G) = ℰ̄^†(F)` as edge-labelled trees, encoded combinatorially (the vertex of the dual tree in the face
of arc `j` is the point `j`): for each label `s`, the edge of `ℰ̄^†(F)` labelled `s` joins `j` and `k` exactly when
`τ_s(G) = (j k)`. -/
def IsDualFactorization (F G : Factorization n) : Prop :=
  ∀ s, 1 ≤ s → s ≤ n - 1 → ∀ j k : Fin n, j ≠ k →
    (DualEdge F j k s ↔ transposition G s = Equiv.swap j k)

/-! ### Laws -/

/-- Auxiliary probability-measure proof for the Poisson(1) law. -/
theorem sizeBiasedPoissonOne._proof_1 :
    IsProbabilityMeasure (ProbabilityTheory.poissonMeasure 1) := by sorry

/-- The law of `1 + Poisson(1)`. -/
noncomputable def sizeBiasedPoissonOne : ProbabilityMeasure ℕ :=
  ProbabilityMeasure.map ⟨ProbabilityTheory.poissonMeasure 1, sizeBiasedPoissonOne._proof_1⟩
    (fun j : ℕ => j + 1)

/-! ### Paths, finite windows and the space `⊎_d ℝ^d` -/

/-- Auxiliary càdlàg proof for the zero path. -/
theorem toPath._proof_1 : IsCadlag (fun _ : Set.Icc (0 : ℝ) 1 => (0 : ℝ)) := by sorry

/-- A real function on `[0, 1]` as an element of the Skorokhod space (zero path if not càdlàg). -/
noncomputable def toPath (f : ℝ → ℝ) : BGW.Skorokhod.D 1 ℝ := by
  classical
  exact if h : IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => f t) then ⟨fun t => f t, h⟩
    else ⟨fun _ => 0, toPath._proof_1⟩

/-- The space `⊎_{I ⊂ ℤ finite} D([0,1])^I` of finite families of paths. -/
abbrev WindowSpace : Type := Σ I : Finset ℤ, (I → BGW.Skorokhod.D 1 ℝ)

/-- The Borel σ-algebra of `WindowSpace`. -/
noncomputable instance instMeasurableSpaceWindowSpace : MeasurableSpace WindowSpace := borel _

/-- `WindowSpace` carries its Borel σ-algebra. -/
theorem instBorelSpaceWindowSpace : BorelSpace WindowSpace := by sorry
attribute [instance] instBorelSpaceWindowSpace

/-- The rescaled trajectory `t ↦ X^{(n)}_i(⌊n t⌋)`, `t ∈ [0, 1]`. -/
noncomputable def finitePathFun [NeZero n] (F : Factorization n) (i : ℤ) : ℝ → ℝ :=
  fun t => (trajectory F i ⌊(n : ℝ) * t⌋.toNat : ℝ)

/-- The rescaled trajectory as a path of `D([0, 1], ℝ)`. -/
noncomputable def finitePath [NeZero n] (F : Factorization n) (i : ℤ) : BGW.Skorokhod.D 1 ℝ :=
  toPath (finitePathFun F i)

/-- The set `𝓘^{(n)}_A` of signed labels whose trajectory enters `[0, 1] × [-A, A]`. -/
noncomputable def finiteWindowIndex [NeZero n] (F : Factorization n) (A : ℝ) : Finset ℤ := by
  classical
  exact (signedSet n).filter fun i => ∃ k ∈ Finset.range n, |(trajectory F i k : ℝ)| ≤ A

/-- The family `(X^{(n)}_i(⌊n ·⌋))_{i ∈ 𝓘^{(n)}_A}`. -/
noncomputable def finiteWindow [NeZero n] (F : Factorization n) (A : ℝ) : WindowSpace :=
  ⟨finiteWindowIndex F A, fun i => finitePath F i⟩

/-- An edge from `u` to `z` may be crossed by a Find sweep whose previous edge label is `b`. -/
def SweepEligible (x : BGW.Spine.EdgeMarkedTree ℝ) (b : Option ℝ)
    (u z : BGW.LocallyFinite.Address) : Prop :=
  BGW.Spine.TreeAdjacent x.1 u z ∧ ∀ r, b = some r → r < BGW.Spine.edgeLabel x u z

/-- The edge from `u` to `z` is the eligible edge of smallest label. -/
def SweepCandidate (x : BGW.Spine.EdgeMarkedTree ℝ) (b : Option ℝ)
    (u z : BGW.LocallyFinite.Address) : Prop :=
  SweepEligible x b u z ∧ ∀ y, SweepEligible x b u y →
    BGW.Spine.edgeLabel x u z ≤ BGW.Spine.edgeLabel x u y

/-- One step of the Find sweep, on states (previous edge label, current vertex). -/
def SweepStep (x : BGW.Spine.EdgeMarkedTree ℝ)
    (s s' : Option ℝ × BGW.LocallyFinite.Address) : Prop :=
  (∃! z, SweepCandidate x s.1 s.2 z) ∧ SweepCandidate x s.1 s.2 s'.2 ∧
    s'.1 = some (BGW.Spine.edgeLabel x s.2 s'.2)

/-- The continuous-time Find sweep of the paper: started at `v`, it repeatedly crosses the unique eligible
edge of smallest label while that label is at most `t`, and stands at time `t` at the vertex `w` where every
candidate edge has a label larger than `t`. -/
def SweepAt (x : BGW.Spine.EdgeMarkedTree ℝ) (v : BGW.LocallyFinite.Address) (t : ℝ)
    (w : BGW.LocallyFinite.Address) : Prop :=
  ∃ b : Option ℝ,
    Relation.ReflTransGen (fun s s' => SweepStep x s s' ∧ BGW.Spine.edgeLabel x s.2 s'.2 ≤ t)
      (none, v) (b, w) ∧
    BGW.LocallyFinite.Present x.1 w ∧ ∀ z, SweepCandidate x b w z → t < BGW.Spine.edgeLabel x w z

/-- The space `⊎_{d ≥ 0} ℝ^d` of finite real vectors of any length. -/
abbrev VectorSpace : Type := Σ d : ℕ, Fin d → ℝ

/-- The Borel σ-algebra of `VectorSpace`. -/
noncomputable instance instMeasurableSpaceVectorSpace : MeasurableSpace VectorSpace := borel _

/-- `VectorSpace` carries its Borel σ-algebra. -/
theorem instBorelSpaceVectorSpace : BorelSpace VectorSpace := by sorry
attribute [instance] instBorelSpaceVectorSpace

/-- Auxiliary proof for the index bound in `neighbourVector`. -/
theorem neighbourVector._proof_3 : ∀ {n : ℕ} [NeZero n] (F : Factorization n)
    (r : Fin ((signedTranspositionTimes F 1).sort (· ≤ ·)).length),
    (r : ℕ) < ((signedTranspositionTimes F 1).sort (· ≤ ·)).length := by sorry

/-- The signed labels of the other endpoints of the transpositions moving `1`, in chronological order,
divided by `n`. With this scaling the limit in Corollary 3.1 is the zero vector of random length (the signed
labels stay bounded in probability); `corollary_3_1_unscaled` states the informative form. -/
noncomputable def neighbourVector {n : ℕ} [NeZero n] (F : Factorization n) : VectorSpace :=
  let times := (signedTranspositionTimes F 1).sort (· ≤ ·)
  ⟨times.length, fun r =>
    (signedLabel (transposition F (times[r]'(neighbourVector._proof_3 F r)) (signedPoint n 1)) : ℝ) / n⟩

end MinimalFactorizationTrajectories

/-! ## Interface definitions reached by the private exploration machinery -/

namespace MinimalFactorizationTrajectories.Interface

open BGW BGW.LocallyFinite BGW.Spine
open MinimalFactorizationTrajectories

/-- Eligibility by genuine adjacency and the optional preceding-label bound (interface copy of
the private `BGW.Spine.explorationEligible`). -/
def explorationEligible (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (bound : Option ℝ) (v w : Address) : Prop :=
  TreeAdjacent x.1 v w ∧
    ∀ r, bound = some r →
      if increasing then r < edgeLabel x v w else edgeLabel x v w < r

/-- An eligible edge attaining the greedy extremum (interface copy of the private
`BGW.Spine.explorationCandidate`). -/
def explorationCandidate (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (bound : Option ℝ) (v w : Address) : Prop :=
  explorationEligible increasing x bound v w ∧
    ∀ z, explorationEligible increasing x bound v z →
      if increasing then edgeLabel x v w ≤ edgeLabel x v z
        else edgeLabel x v z ≤ edgeLabel x v w

/-- One transition of the relational greedy automaton (interface copy of the private
`BGW.Spine.explorationTransition`). -/
def explorationTransition (increasing : Bool) (x : EdgeMarkedTree ℝ) :
    Option ℝ × Address → Option ℝ × Address → Prop :=
  fun s t => (∃! w, explorationCandidate increasing x s.1 s.2 w) ∧
      explorationCandidate increasing x s.1 s.2 t.2 ∧
    t.1 = some (edgeLabel x s.2 t.2)

/-- Reachability by a finite chain of unique greedy transitions (interface copy of the private
`BGW.Spine.explorationReaches`). -/
def explorationReaches (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (v w : Address) : Prop :=
  ∃ b : Option ℝ,
    Relation.ReflTransGen (explorationTransition increasing x) (none, v) (b, w) ∧
    Present x.1 w ∧
    ∀ z, ¬explorationEligible increasing x b w z

/-- A finite strictly increasing greedy Find chain from `v` ends at `w`. Same body as the library's
`BGW.Spine.FindReaches` (whose helpers are private); the Solution proves the two equal through the library's
public characterization `findReaches_iff`. -/
@[no_expose]
def FindReaches (x : EdgeMarkedTree ℝ) (v w : Address) : Prop :=
  explorationReaches true x v w

/-- A finite strictly decreasing greedy OFind chain from `v` ends at `w`. Same body as the library's
`BGW.Spine.OFindReaches`; the Solution proves the two equal through `ofindReaches_iff`. -/
@[no_expose]
def OFindReaches (x : EdgeMarkedTree ℝ) (v w : Address) : Prop :=
  explorationReaches false x v w

/-- The uniquely determined terminal of a Find chain, with fallback to `v`; restates
`BGW.Spine.findStep`. -/
@[no_expose]
noncomputable def findStep (x : EdgeMarkedTree ℝ) (v : Address) : Address :=
  open scoped Classical in
  if h : ∃! w, FindReaches x v w then Classical.choose h else v

/-- The uniquely determined terminal of an OFind chain, with fallback to `v`; restates
`BGW.Spine.ofindStep`. -/
@[no_expose]
noncomputable def ofindStep (x : EdgeMarkedTree ℝ) (v : Address) : Address :=
  open scoped Classical in
  if h : ∃! w, OFindReaches x v w then Classical.choose h else v

/-- Unbounded forward exploration label; restates `BGW.Spine.findLabelInfty`. -/
noncomputable def findLabelInfty (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  open scoped Classical in
  if h : ∃ i, (findStep x)^[i] [] = u then some (Nat.find h + 1) else none

/-- Unbounded reverse exploration label; restates `BGW.Spine.ofindLabelInfty`. -/
noncomputable def ofindLabelInfty (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  open scoped Classical in
  if h : ∃ i, (ofindStep x)^[i + 1] [] = u then some (-(Nat.find h : ℤ)) else none

/-- Composition of infinite Find and OFind labels, Find taking precedence; restates
`BGW.Spine.findOFindLabelInfty`. -/
noncomputable def findOFindLabelInfty (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  findLabelInfty x u <|> ofindLabelInfty x u

/-- Unnormalized mass of a spinal step; restates the private `BGW.Spine.spineStepWeight`. -/
noncomputable def spineStepWeight (μ : Measure ℕ) : SpineStep → ℝ≥0∞ :=
  fun p => μ {p.1.1}

/-- First normalization side condition for `spineStepLaw`. -/
theorem spineStepLaw._proof_1 (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    (∑' p : SpineStep, spineStepWeight μ p) ≠ 0 := by sorry

/-- Second normalization side condition for `spineStepLaw`. -/
theorem spineStepLaw._proof_2 (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    (∑' p : SpineStep, spineStepWeight μ p) ≠ ⊤ := by sorry

/-- Joint law of a size-biased degree and a uniform valid distinguished child; restates
`BGW.Spine.spineStepLaw`. -/
@[no_expose, nolint unusedArguments]
noncomputable def spineStepLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) : PMF SpineStep :=
  PMF.normalize (spineStepWeight μ) (spineStepLaw._proof_1 μ hm0 hmfin)
    (spineStepLaw._proof_2 μ hm0 hmfin)

/-- Joint law of the constructed tree and its spinal index sequence; restates
`BGW.Spine.jointLaw`. -/
noncomputable def jointLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    Measure (Tree × (ℕ → ℕ)) :=
  ((Measure.infinitePi (fun _ : ℕ => (spineStepLaw μ hm0 hmfin).toMeasure)).prod
    (offspringFieldLaw μ)).map
      (fun z => (spinalTree z.1 z.2, fun n => (z.1 n).1.2))

/-- The tree marginal of the size-biased spinal construction; restates `BGW.Spine.treeLaw`. -/
noncomputable def treeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) : Measure Tree :=
  (jointLaw μ hm0 hmfin).map Prod.fst

/-- First proof obligation of `poissonOneTreeLaw`. -/
theorem poissonOneTreeLaw._proof_1 : offspringMean (poissonMeasure 1) ≠ 0 := by sorry

/-- Second proof obligation of `poissonOneTreeLaw`. -/
theorem poissonOneTreeLaw._proof_2 : offspringMean (poissonMeasure 1) ≠ ⊤ := by sorry

/-- Third proof obligation of `poissonOneTreeLaw`. -/
theorem poissonOneTreeLaw._proof_3 : IsProbabilityMeasure (poissonMeasure 1) := by sorry

/-- Fourth proof obligation of `poissonOneTreeLaw`. -/
theorem poissonOneTreeLaw._proof_4 :
    IsProbabilityMeasure (@treeLaw (poissonMeasure 1) poissonOneTreeLaw._proof_3
      poissonOneTreeLaw._proof_1 poissonOneTreeLaw._proof_2) := by sorry

/-- The Poisson(1) Kesten tree law; restates `BGW.Spine.poissonOneTreeLaw`. -/
noncomputable def poissonOneTreeLaw : ProbabilityMeasure Tree :=
  ⟨@treeLaw (poissonMeasure 1) poissonOneTreeLaw._proof_3 poissonOneTreeLaw._proof_1
      poissonOneTreeLaw._proof_2, poissonOneTreeLaw._proof_4⟩

/-- Kesten's tree with i.i.d. uniform real edge labels; restates
`MinimalFactorizationTrajectories.kestenMarkedLaw`. -/
noncomputable def kestenMarkedLaw : ProbabilityMeasure (EdgeMarkedTree ℝ) :=
  unitIidRealEdgeMarkedLaw poissonOneTreeLaw

/-- The vertex labelled `i` by `Find_∞ ∘ OFind_∞`; restates
`MinimalFactorizationTrajectories.labelledVertex`. -/
noncomputable def labelledVertex (x : EdgeMarkedTree ℝ) (i : ℤ) : Address :=
  if 1 ≤ i then (findStep x)^[(i - 1).toNat] [] else (ofindStep x)^[(1 - i).toNat] []

/-- Existence projection used by `limitTrajectory`. -/
theorem limitTrajectory._proof_1 : ∀ (x : EdgeMarkedTree ℝ) (i : ℤ) (t : ℝ),
    (∃! w, SweepAt x (labelledVertex x i) t w) →
      ∃ w, SweepAt x (labelledVertex x i) t w := by sorry

/-- The limiting trajectory `X_i(t)`; restates
`MinimalFactorizationTrajectories.limitTrajectory`. -/
noncomputable def limitTrajectory (x : EdgeMarkedTree ℝ) (i : ℤ) (t : ℝ) : ℤ := by
  classical
  exact if h : ∃! w, SweepAt x (labelledVertex x i) t w then
      (findOFindLabelInfty x (Classical.choose (limitTrajectory._proof_1 x i t h))).getD 0
    else 0

/-- The limiting trajectory as a path of `D([0, 1], ℝ)`; restates
`MinimalFactorizationTrajectories.limitPath`. -/
noncomputable def limitPath (x : EdgeMarkedTree ℝ) (i : ℤ) : BGW.Skorokhod.D 1 ℝ :=
  toPath fun t => (limitTrajectory x i t : ℝ)

/-- The set `𝓘_A` of indices whose limiting trajectory enters `[0, 1] × [-A, A]`; restates
`MinimalFactorizationTrajectories.limitWindowSet`. -/
def limitWindowSet (x : EdgeMarkedTree ℝ) (A : ℝ) : Set ℤ :=
  {i | ∃ t ∈ Set.Icc (0 : ℝ) 1, |(limitTrajectory x i t : ℝ)| ≤ A}

/-- `𝓘_A` as a finite set (empty when not finite); restates
`MinimalFactorizationTrajectories.limitWindowIndex`. -/
noncomputable def limitWindowIndex (x : EdgeMarkedTree ℝ) (A : ℝ) : Finset ℤ := by
  classical
  exact if h : (limitWindowSet x A).Finite then h.toFinset else ∅

/-- The family `(X_i)_{i ∈ 𝓘_A}`; restates `MinimalFactorizationTrajectories.limitWindow`. -/
noncomputable def limitWindow (x : EdgeMarkedTree ℝ) (A : ℝ) : WindowSpace :=
  ⟨limitWindowIndex x A, fun i => limitPath x i⟩

/-! ## Compared statements -/

/-- **Theorem 1.1** (`thm:cvtraj`), restating
`MinimalFactorizationTrajectories.theorem_1_1`. The limiting trajectories are almost surely
integer-valued càdlàg step functions from `X_i(0) = i` to `X_i(1) = i + 1`, the set `𝓘_A` is
almost surely finite, and the finite windows converge in distribution. The limit is explicit: it is read on
Kesten's tree with Poisson(1) offspring and i.i.d. uniform edge labels (`kestenMarkedLaw`); the boundary values and
the step structure add to the paper's statement, whose existence form is `theorem_1_1_exists`. -/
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
        (𝓝 (kestenMarkedLaw.map fun x => limitWindow x A)) := by sorry

/-- **Theorem 1.1** in the paper's existential form, restating
`MinimalFactorizationTrajectories.theorem_1_1_exists`. -/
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
          (𝓝 (P.map W)) := by sorry

/-- The finite rescaled trajectories are càdlàg, restating
`MinimalFactorizationTrajectories.isCadlag_finitePathFun`. -/
theorem isCadlag_finitePathFun (m : ℕ) (F : Factorization (m + 1)) (i : ℤ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => finitePathFun F i t) := by sorry

/-- **Corollary 1.2 (i)** (`corol:main`), restating
`MinimalFactorizationTrajectories.corollary_1_2_i`. -/
theorem corollary_1_2_i (k : ℕ) (_hk : 1 ≤ k) :
    ∃ μ : ProbabilityMeasure (Finset.Icc (-(k : ℤ)) k → ℕ × ℕ),
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F (i : Finset.Icc (-(k : ℤ)) k) =>
          ((signedTranspositionTimes F i).card, (signedMovingTimes F i).card)) atTop (𝓝 μ) ∧
      ∀ i, μ.map (fun v => (v i).1) = sizeBiasedPoissonOne ∧
        μ.map (fun v => (v i).2) = sizeBiasedPoissonOne := by sorry

/-- **Corollary 1.2 (ii)** (`corol:main`), restating
`MinimalFactorizationTrajectories.corollary_1_2_ii`. -/
theorem corollary_1_2_ii :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | ∀ k < m + 1, 1 ≤ trajectory F 1 k}).toReal) atTop
      (𝓝 (1 - Real.exp (-1))) := by sorry

/-- **Corollary 1.2 (iii)** (`corol:main`), restating
`MinimalFactorizationTrajectories.corollary_1_2_iii`. -/
theorem corollary_1_2_iii :
    Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        ((signedTranspositionTimes F 1).card, (signedMovingTimes F 1).card)) atTop
      (𝓝 (sizeBiasedPoissonOne.prod sizeBiasedPoissonOne)) := by sorry

/-- **Corollary 1.2 (iv)** (`corol:main`), restating
`MinimalFactorizationTrajectories.corollary_1_2_iv`. -/
theorem corollary_1_2_iv (i j : ℕ) (_hi : 1 ≤ i) (_hj : 1 ≤ j) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | (signedTranspositionTimes F 1).card = i ∧
          (signedTranspositionTimes F 2).card = j}).toReal) atTop
      (𝓝 (Real.exp (-2) *
        (((i + j - 2 : ℕ) : ℝ) / (Nat.factorial (i + j - 1) : ℝ) +
          ((i + j - 1 : ℕ) : ℝ) / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ)) -
          ((i + j - 1 : ℕ) : ℝ) / (Nat.factorial (i + j) : ℝ)))) := by sorry

/-- **Theorem 1.3** (`thm:sym`), restating `MinimalFactorizationTrajectories.theorem_1_3`. -/
theorem theorem_1_3 (n k : ℕ) (hn : 1 ≤ n) (_hk : 1 ≤ k) :
    let pt : Fin k → Fin n := fun i => ⟨i.val % n, Nat.mod_lt _ hn⟩
    (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
        (movingTimes F (pt i)).card)) =
      (uniformLaw n).map (fun F i => ((movingTimes F ((finRotate n).symm (pt i))).card,
        (transpositionTimes F (pt i)).card)) ∧
    (uniformLaw n).map (fun F i => ((transpositionTimes F (pt i)).card,
        (movingTimes F (pt i)).card)) =
      (uniformLaw n).map (fun F i => ((movingTimes F (pt (Fin.rev i))).card,
        (transpositionTimes F (pt (Fin.rev i))).card)) := by sorry

/-- Auxiliary bound for the `Fin n` indices in `Conjecture_1_4`. -/
theorem Conjecture_1_4._proof_2 (n : ℕ) (hn : 2 ≤ n) : 0 < n := by sorry

/-- Auxiliary literal proof for `Conjecture_1_4`. -/
theorem Conjecture_1_4._proof_3 : (1 + 1).AtLeastTwo := by sorry

local notation "twoReal[" h "]" =>
  @OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast h)

/-- **Conjecture 1.4** (`conj`), restating
`MinimalFactorizationTrajectories.Conjecture_1_4`: for `n ≥ 2`,
`E[x^{#𝕋_1} y^{#𝕄_1}] = x y ((n - 2 + x + y)/n)^{n-2}`. -/
def Conjecture_1_4 : Prop :=
  ∀ n : ℕ, ∀ hn : 2 ≤ n, ∀ x y : ℝ,
    ∫ F, x ^ (transpositionTimes F ⟨0, Conjecture_1_4._proof_2 n hn⟩).card *
        y ^ (movingTimes F ⟨0, Conjecture_1_4._proof_2 n hn⟩).card
        ∂(uniformLaw n : Measure (Factorization n)) =
      x * y * (((n : ℝ) - twoReal[Conjecture_1_4._proof_3] + x + y) / n) ^ (n - 2)

/-- Comparison anchor making the body of `Interface.Conjecture_1_4` reachable for Comparator. -/
theorem Conjecture_1_4_eq : Conjecture_1_4 = Conjecture_1_4 := by sorry

/-- **Corollary 3.1** (`corol:JointCvManyStat`), restating
`MinimalFactorizationTrajectories.corollary_3_1`. -/
theorem corollary_3_1 :
    ∃ μ : ProbabilityMeasure VectorSpace,
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map neighbourVector) atTop (𝓝 μ) := by sorry

/-- Corollary 3.1 without the factor `1/n`, restating
`MinimalFactorizationTrajectories.corollary_3_1_unscaled`. -/
theorem corollary_3_1_unscaled :
    ∃ μ : ProbabilityMeasure VectorSpace,
      Tendsto (fun m : ℕ => (uniformLaw (m + 1)).map fun F =>
        (⟨(neighbourVector F).1, fun r => ((m + 1 : ℕ) : ℝ) * (neighbourVector F).2 r⟩ :
          VectorSpace)) atTop (𝓝 μ) := by sorry

/-- **Corollary 3.2** (`cor:marginals_T`), restating
`MinimalFactorizationTrajectories.corollary_3_2`. -/
theorem corollary_3_2 (i : ℤ) (j : ℕ) (_hj : 1 ≤ j) :
    Tendsto (fun m : ℕ => ((uniformLaw (m + 1) : Measure (Factorization (m + 1)))
        {F | (signedTranspositionTimes F i).card = j}).toReal) atTop
      (𝓝 (Real.exp (-1) / (Nat.factorial (j - 1) : ℝ))) := by sorry

/-- **Lemma 4.1** (`lemma:minfact`), restating
`MinimalFactorizationTrajectories.lemma_4_1`. -/
theorem lemma_4_1 (n : ℕ) (F : Factorization n) : ∃! G : Factorization n,
    IsDualFactorization F G := by sorry

/-- **Theorem 4.2** (`thm:NewBijection`), restating
`MinimalFactorizationTrajectories.theorem_4_2`. -/
theorem theorem_4_2 (n : ℕ) (F G : Factorization n) (hG : IsDualFactorization F G) (i : Fin n) :
    (movingTimes F i).card = (transpositionTimes G i).card ∧
      (transpositionTimes F i).card = (movingTimes G ((finRotate n).symm i)).card := by sorry

/-- **Equation (`eq:Horizontal_Symmetry`)** of Section 4, restating
`MinimalFactorizationTrajectories.horizontal_symmetry`. -/
theorem horizontal_symmetry {R : Type*} [CommSemiring R]
    (n : ℕ) (hn : 1 ≤ n) (j : Fin n) (x y : R) :
    (∑ F : Factorization n,
      x ^ (transpositionTimes F ⟨0, hn⟩).card * y ^ (movingTimes F j).card) =
    ∑ F : Factorization n,
      x ^ (transpositionTimes F ⟨0, hn⟩).card * y ^ (movingTimes F (Fin.rev j)).card := by sorry

end MinimalFactorizationTrajectories.Interface
