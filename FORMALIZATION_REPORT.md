# Formalization report

Correspondence record of the Lean 4 formalization of V. Féray and I. Kortchemski, *Trajectories in
random minimal transposition factorizations*, ALEA Lat. Am. J. Probab. Math. Stat. 16 (2019),
759–785, [doi:10.30757/ALEA.v16-27](https://doi.org/10.30757/ALEA.v16-27)
([arXiv:1810.07586v2](https://arxiv.org/abs/1810.07586v2), with the same numbering of results).

## Purpose and scope

The paper studies the trajectories of the points of `{1, …, n}` under a uniform random minimal
factorization of the cycle `(1 2 ⋯ n)` into `n - 1` transpositions, and their local limit as
`n → ∞`, through the local convergence of edge- and vertex-labelled trees towards Kesten's tree.

The repository proves every numbered statement of the paper except the remarks and Example 2.5:
Theorems 1.1, 1.3, 2.12 and 4.2; Corollaries 1.2 (i)–(iv), 2.9, 3.1 and 3.2; Propositions 2.1–2.4;
Lemmas 2.6, 2.8, 2.10, 2.11 and 4.1. Conjecture 1.4 is stated, as a `Prop`, without proof. Two
additional results are proved: the identity `eq:Horizontal_Symmetry` of Section 4 (a numbered
display, not a theorem environment) and the unscaled form of Corollary 3.1. The proofs use only the
axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry` outside the Challenge.

### Layout

| Path | Contents |
| --- | --- |
| `MinimalFactorizationTrajectories/Basic.lean`, `Trees.lean`, `Trajectories.lean`, `Laws.lean`, `Duality.lean` | definitions: factorizations, transposition and moving times, trajectories, the trees `ℰ(F)`, `Tree(F)`, `Tree(F̃)`, the limiting trajectories, laws, the dual of Section 4 |
| `MinimalFactorizationTrajectories/Statements.lean` | the numbered results, in the paper's order |
| `MinimalFactorizationTrajectories/StatementsSupplement.lean` | Lemma 2.11 in its two cases, and `horizontal_symmetry` |
| `MinimalFactorizationTrajectories/Proofs/` | the proofs, one folder per result |
| `MinimalFactorizationTrajectoriesChallenge.lean` | Mathlib-only restatement of the compared results and the definitions they reach |
| `MinimalFactorizationTrajectoriesSolution.lean` | the proved declarations matching the Challenge |
| `comparator.json`, `scripts/local_compare.py` | Comparator configuration and local comparison |

The library [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.1.1,
commit `36f785f75a74ebbe35231a7976e0c8d97f70fdc8`, namespace `BGW`) supplies plane and locally
finite trees, Kesten's tree, edge marks, the Find and OFind explorations, pointed shapes and their
local topology, minimal factorizations, and the Skorokhod space.

## Result correspondence

All declarations are in the namespace `MinimalFactorizationTrajectories`; "compared" marks the
results restated in the Challenge and checked by Comparator.

| Paper | Lean | File | Compared |
| --- | --- | --- | --- |
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_exists`, `isCadlag_finitePathFun` | `Statements.lean` | yes |
| Corollary 1.2 (i)–(iv) | `corollary_1_2_i` … `corollary_1_2_iv` | `Statements.lean` | yes |
| Theorem 1.3 | `theorem_1_3` | `Statements.lean` | yes |
| Conjecture 1.4 | `Conjecture_1_4` (a `Prop`, not proved) | `Statements.lean` | yes (its definition) |
| Proposition 2.1 | `proposition_2_1` | `Statements.lean` | no |
| Proposition 2.2 | `proposition_2_2` | `Statements.lean` | no |
| Proposition 2.3 | `proposition_2_3` | `Statements.lean` | no |
| Proposition 2.4 | `proposition_2_4` | `Statements.lean` | no |
| Lemma 2.6 | `lemma_2_6` | `Statements.lean` | no |
| Lemma 2.8 | `lemma_2_8` | `Statements.lean` | no |
| Corollary 2.9 | `corollary_2_9` | `Statements.lean` | no |
| Lemma 2.10 | `lemma_2_10` | `Statements.lean` | no |
| Lemma 2.11 | `lemma_2_11` (non-plane), `lemma_2_11_plane` (plane) | `StatementsSupplement.lean` | no |
| Theorem 2.12 | `theorem_2_12` | `Statements.lean` | no |
| Corollary 3.1 | `corollary_3_1`, `corollary_3_1_unscaled` | `Statements.lean` | yes |
| Corollary 3.2 | `corollary_3_2` | `Statements.lean` | yes |
| Lemma 4.1 | `lemma_4_1` | `Statements.lean` | yes |
| Theorem 4.2 | `theorem_4_2` | `Statements.lean` | yes |
| (4.1) `eq:Horizontal_Symmetry` | `horizontal_symmetry` | `StatementsSupplement.lean` | yes |

Not formalized: Example 2.5 and Remark 2.7.

The Section 2 results are proved but not compared. Restating, with Mathlib imports only, every
definition they reach (pointed shapes, their local topology, the finite explorations, the uniform
edge-ordered trees) would take the Challenge beyond Palomar's limit of 1,000 lines; the compared
set is the paper's Section 1, Section 3 and Section 4 results.

### Statement notes

- **Theorem 1.1** is stated in two forms. `theorem_1_1` gives the limit explicitly: the
  trajectories `X_i` are read on Kesten's tree with Poisson(1) offspring and i.i.d. uniform edge
  labels, and the statement adds that almost surely each `X_i` is an integer-valued càdlàg step
  function from `X_i(0) = i` to `X_i(1) = i + 1`, and that the window map is almost everywhere
  measurable. `theorem_1_1_exists` is the paper's existential form. `isCadlag_finitePathFun`
  records that the finite paths `t ↦ X^{(n)}_i(⌊n t⌋)` are càdlàg, so that they live in the
  Skorokhod space as the theorem requires.
- **Theorem 1.3** is stated for every `k ≥ 1`, with points read modulo `n` when `k > n`.
- **Theorem 4.2** is stated for every factorization `G` dual to `F`; `lemma_4_1` shows there is
  exactly one, `𝓑(F)`.
- **Lemmas 2.6 and 2.8** are stated on a plane representative of `ℰ(F)` (the order of children is
  forgotten by the quotient to non-plane trees).
- **Lemma 2.11.** The paper states it for plane and for non-plane pointed trees. `lemma_2_11` is the
  non-plane case, for the local topology on pointed trees. `lemma_2_11_plane` is the plane case,
  stated through finite balls: every ball of `T_n` eventually has the shape of the ball of `T` and
  the edge labels converge; the conclusion is that the vertex labels of
  `Find_{⌊n/2⌋} ∘ OFind_{⌊(n-1)/2⌋}(T_n)` eventually agree with those of `Find_∞ ∘ OFind_∞(T)` on
  every ball. Since Find and OFind keep the tree and its edge labels, this is the local convergence
  of the EV-labelled trees. The paper uses only the non-plane case (proof of Theorem 2.12).

## Definitions and encoding

- A point `a : Fin n` is the paper's point `a + 1`. A factorization is the list `[τ_1, …, τ_{n-1}]`,
  `τ_1` applied first, of transpositions whose product is the cycle `(1 2 ⋯ n)`.
- Asymptotic statements index the size by `m + 1`, `m : ℕ`.
- Convergence in distribution is convergence in Mathlib's topology of weak convergence of
  probability measures (`ProbabilityMeasure`). A pushforward by a map that is not almost everywhere
  measurable is a junk value, so the statements also assert the measurability they need.
- Paths are elements of the Skorokhod space `D([0,1], ℝ)` with Billingsley's distance `d`, which
  induces the J1 topology; the windows `(X_i)_{i ∈ I}` live in `⊎_{I ⊂ ℤ finite} D([0,1])^I`.
- **The limiting trajectories** `X_i` are defined for every `i ∈ ℤ` through the Find sweep from the
  vertex labelled `i` in `Find_∞ ∘ OFind_∞` of Kesten's tree. For `i ≤ 0` the paper describes the
  same path through the reversed OFind sweep from `i + 1`; the two descriptions agree almost
  surely, and that agreement is not stated separately in Lean. Theorem 1.1 proves convergence to the
  Find-sweep description, which therefore describes the limit.
- **The dual tree of Section 4** is defined combinatorially (`Duality.lean`). The paper draws
  `ℰ(F)` in the disk and takes for `ℰ̄^†(F)` the tree of the faces cut by the chords, two faces being
  adjacent when they share a chord. In Lean, two boundary arcs are joined when exactly one chord
  separates them, and the edge gets that chord's label, reversed as in the paper. The equivalence
  with the geometric construction is not formalized; the argument is short: the chords of `ℰ(F)` do
  not cross and each face contains exactly one boundary arc (Goulden–Yong, as cited in the paper);
  a face is determined by the side of each chord it lies on, these half-disks are convex, so two
  arcs lie in adjacent faces exactly when their sides differ for one chord only, the one the faces
  share. Lemma 4.1 and Theorem 4.2 are proved for the combinatorial definition.

## Notes on the paper's statements

- **Corollary 3.1.** The compared declaration `corollary_3_1` states convergence in distribution
  for the vector of signed labels of the neighbours of `1` divided by `n`, as printed in the
  paper. The compared declaration `corollary_3_1_unscaled` states that the vector without the
  factor `1/n` also converges in distribution. Each declaration states existence of a limiting
  probability measure. The repository proof of the unscaled result supplies the law of the
  signed labels of the root's neighbours in the limiting Poisson(1) Kesten tree as its witness.
  The proof of the scaled result uses the law of the zero vector with length equal to the root
  degree of that tree, which is distributed as `1 + Poisson(1)`. Both witnesses are constructed
  in [`Proofs/Corollary31.lean`](MinimalFactorizationTrajectories/Proofs/Corollary31.lean#L2938).
- No numbered statement needed a correction.

## Verification and assumptions

- Lean `v4.35.0`, Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, random-trees-lean
  v1.1.1, all pinned in `lake-manifest.json`.
- Axioms: `propext`, `Classical.choice` and `Quot.sound` only, for every declaration of
  `Statements.lean` and `StatementsSupplement.lean` (checked with `#print axioms`, and in CI).
- No `sorry`, `admit`, `native_decide` or custom axiom in the library or the Solution.
- Checks, December 2026, all on commit `64d81dc` (later commits change documentation only):
  - a build with warnings as errors of the library and the Solution, the Challenge build and a
    local run of the Comparator tools (`scripts/local_compare.py`: statement comparison, axiom
    check, `leanchecker` and NanoDa replay), in a clean clone with public dependencies: pass;
  - CI (`.github/workflows/lean_action_ci.yml`: build, Challenge, axioms of the 25 theorems):
    pass;
  - the maintainer's full Palomar preflight (`.github/workflows/palomar.yml`, mode `full`, profile
    `palomar-standard-v1`, pipeline commit `3b141ab0924673aa660985e7c1b3ac51442e5663`): pass;
    Comparator accepts the Solution, and the Lean kernel, con-ron and NanoDa accept it. Its only
    warning is that the Challenge exceeds the preferred review surface of 32 KiB and 300 lines.
    This preflight is the submitter's own check, distinct from Palomar's verification of a
    submitted commit.

## Comparator targets and Challenge

`MinimalFactorizationTrajectoriesChallenge.lean` (879 lines) imports only Mathlib modules and
restates the compared statements with every definition they reach. Some definitions of
random-trees-lean that Theorem 1.1 reaches (the Find and OFind reachability relations) rest on
private helpers, which a Challenge cannot name. The Challenge therefore restates them, with the same
bodies, under the namespace `MinimalFactorizationTrajectories.Interface`, together with every
definition above them (exploration labels, the law of Kesten's tree with marks, the limiting
trajectories and windows), and states the compared results there
(`MinimalFactorizationTrajectories.Interface.theorem_1_1`, …). The Solution proves each interface
definition equal to the library's, through the library's public characterizations
(`findReaches_iff` and its relatives), and derives each compared statement from the corresponding
declaration of `Statements.lean`, so each compared statement is equivalent to the one proved.

Deliberate holes of the Challenge, supplied by the Solution: the compared statements; construction
facts used inside definitions (the `X._proof_N` and a few named lemmas, each listed in
`comparator.json`); and one definition hole, the metric space structure of the Skorokhod space
`D 1 ℝ`, whose distance is fixed to `j1Dist` by the additional compared theorem
`BGW.Skorokhod.dist_eq_j1Dist`. `Conjecture_1_4` is compared through the anchor
`Interface.Conjecture_1_4_eq`, which makes its definition body part of the comparison; a test with a
modified exponent in the Solution was rejected by Comparator.

## How the formalization was produced

The formalization was produced with AI assistance under the direction of Igor Kortchemski, a
coauthor of the paper.

- **Statements.** Drafted by a Claude Opus coordinator. Before proof work they had blind read-backs
  of the four central results, statement audits of each section by Claude Sonnet agents, and an
  audit of the ten main declarations by GPT-6.2 Sol. The 23 declarations of `Statements.lean`
  were then approved before proof work, in December 2026, by two independent blind reviewers,
  GPT-6.3 Astra and Gemini 4 Carbon, each approving all 23, while the author was away: these were
  provisional approvals, which the author ratified in December 2026, after the proofs were
  complete. Lemma 2.11 had been rejected by one reviewer because its
  plane case was missing; the author approved its two-case form and `horizontal_symmetry`, both
  proposed by GPT-6.3 Astra, before proof work on them (`StatementsSupplement.lean`).
- **Proofs.** Written by DeepSeek V4.1 Flash and Kimi K3.1 Pro (through Open Math OS) and, where
  a first attempt did not finish, by GPT-6.2 Sol; each result was proved against its fixed
  statement, the larger ones conditionally on their predecessors' statements. Every substantial
  proof was re-audited by a Claude Sonnet agent, a model family other than its author's; several of
  these re-audits read the central files in full and the helper files by search only.
- **Interface.** The Challenge and Solution were written by DeepSeek V4.1 Flash and reviewed against
  the paper by a Claude Sonnet agent.

Agent audits are not human peer review, and no human line-by-line review of the proofs is claimed.

## Unresolved coverage or correspondence obligations

- The agreement of the Find and OFind descriptions of `X_i` for `i ≤ 0`, and the equivalence of the
  combinatorial and geometric dual trees of Section 4, are explained above but not formalized.
- Conjecture 1.4 is open; the repository states it only.
