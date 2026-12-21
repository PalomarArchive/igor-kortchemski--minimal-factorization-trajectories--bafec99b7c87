# Trajectories in random minimal transposition factorizations

[![CI](https://github.com/igor-kortchemski/minimal-factorization-trajectories/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/minimal-factorization-trajectories/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

December 2026: on commit `64d81dc`, the maintainer's full Palomar preflight (mode `full`, profile
`palomar-standard-v1`, pipeline `3b141ab`) passed: Comparator accepts the Solution against the
Challenge, and the Lean kernel, con-ron and NanoDa accept it. CI passed on that commit, and a local
run of the Comparator tools passed in a clean clone with public dependencies. Later commits change
documentation only. This preflight is the submitter's own check, distinct from Palomar's
verification of a submitted commit. The CI badge above shows the build of the current `main`.

Lean 4 formalization of *Trajectories in random minimal transposition factorizations* by Valentin
Féray and Igor Kortchemski ([arXiv:1810.07586v2](https://arxiv.org/abs/1810.07586v2)), published
in *ALEA Lat. Am. J. Probab. Math. Stat.* 16 (2019), 759–785,
[doi:10.30757/ALEA.v16-27](https://doi.org/10.30757/ALEA.v16-27), with the same numbering.
**Every numbered statement of the paper except Example 2.5 and Remark 2.7 is formalized: Theorems 1.1, 1.3, 2.12
and 4.2, Corollaries 1.2 (i)–(iv), 2.9, 3.1 and 3.2, Propositions 2.1–2.4 and Lemmas 2.6, 2.8,
2.10, 2.11 and 4.1 are proved, and Conjecture 1.4 is stated. The proofs use only the axioms
`propext`, `Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenge.**
Links: [statements](MinimalFactorizationTrajectories/Statements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

A minimal factorization of the cycle $(1\,2\,\cdots\,n)$ is a sequence of $n-1$ transpositions
$(\tau_1,\dots,\tau_{n-1})$ whose product is that cycle. The trajectory of a point is its position
after $\tau_1,\dots,\tau_k$ have been applied, $0\le k\le n-1$. For a uniform minimal
factorization, the paper finds the local limit of these trajectories, read on Kesten's tree with
Poisson(1) offspring and i.i.d. uniform edge labels, and deduces the limiting statistics of the
times when a point is involved. Below, $\mathbb T_i$ is the set of times $k$ such that $\tau_k$
contains $i$, and $\mathbb M_i$ the set of times at which the trajectory of $i$ moves; the tilde
variants $X^{(n)}_i$, $\tilde{\mathbb T}_i$, $\tilde{\mathbb M}_i$ index the points by signed
labels $i\in\mathbb Z$, read modulo $n$.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1`](MinimalFactorizationTrajectories/Statements.lean#L59), [`theorem_1_1_exists`](MinimalFactorizationTrajectories/Statements.lean#L78) | the trajectories $(X^{(n)}_i(\lfloor nt\rfloor))_i$ entering $[0,1]\times[-A,A]$ converge in distribution, in the Skorokhod topology, to explicit integer-valued step functions $(X_i)$ with $X_i(0)=i$ and $X_i(1)=i+1$ |
| Corollary 1.2 | [`corollary_1_2_i`](MinimalFactorizationTrajectories/Statements.lean#L105) … [`corollary_1_2_iv`](MinimalFactorizationTrajectories/Statements.lean#L142) | (i) the numbers $\#\tilde{\mathbb T}_i,\#\tilde{\mathbb M}_i$, $\lvert i\rvert\le k$, converge jointly, with $1+\mathrm{Poisson}(1)$ marginals; (ii) $P(X^{(n)}_1(k)\ge1\ \forall k)\to1-1/e$; (iii) $(\#\tilde{\mathbb T}_1,\#\tilde{\mathbb M}_1)$ converges to two independent $1+\mathrm{Poisson}(1)$; (iv) the joint law of $(\#\tilde{\mathbb T}_1,\#\tilde{\mathbb T}_2)$ in the limit |
| Theorem 1.3 | [`theorem_1_3`](MinimalFactorizationTrajectories/Statements.lean#L160) | for every $n$ and $k\ge1$, $(\#\mathbb T_i,\#\mathbb M_i)_{i\le k}$ and two shifted or reversed vectors have the same law |
| Conjecture 1.4 | [`Conjecture_1_4`](MinimalFactorizationTrajectories/Statements.lean#L174) | stated, not proved: $E[x^{\#\mathbb T_1}y^{\#\mathbb M_1}]=xy\left(\frac{n-2+x+y}{n}\right)^{n-2}$ |
| Theorem 2.12 | [`theorem_2_12`](MinimalFactorizationTrajectories/Statements.lean#L245) | the EV-labelled tree $\mathrm{Tree}(\tilde F_n)$ converges locally to the labelled Kesten tree |
| Corollaries 3.1, 3.2 | [`corollary_3_1`](MinimalFactorizationTrajectories/Statements.lean#L254), [`corollary_3_2`](MinimalFactorizationTrajectories/Statements.lean#L271) | the signed labels of the neighbours of $1$ converge in distribution; $P(\#\tilde{\mathbb T}_i=j)\to e^{-1}/(j-1)!$ |
| Lemma 4.1, Theorem 4.2 | [`lemma_4_1`](MinimalFactorizationTrajectories/Statements.lean#L281), [`theorem_4_2`](MinimalFactorizationTrajectories/Statements.lean#L289) | the Goulden–Yong dual $\mathcal B(F)$ exists and is unique, and $\#M^F_i=\#T^{\mathcal B(F)}_i$, $\#T^F_i=\#M^{\mathcal B(F)}_{i-1}$ |
| (4.1) | [`horizontal_symmetry`](MinimalFactorizationTrajectories/StatementsSupplement.lean#L71) | $\sum_F x^{\#T^F_1}y^{\#M^F_j}=\sum_F x^{\#T^F_1}y^{\#M^F_{n+1-j}}$ |

The other numbered results of Section 2 (Propositions 2.1–2.4, Lemmas 2.6, 2.8, 2.10, 2.11 and
Corollary 2.9) are in the same files; the [correspondence record](FORMALIZATION_REPORT.md) maps
every statement to Lean and explains the encodings. Two points are worth knowing. Corollary 3.1 is
proved as printed, but its limit is degenerate (the signed labels stay bounded, so divided by $n$
they tend to $0$); `corollary_3_1_unscaled` proves the informative form without the factor $1/n$.
The dual tree of Section 4 is defined combinatorially, through the chords separating boundary arcs,
rather than as a planar drawing. Example 2.5 and Remark 2.7 are not formalized.

## Where to start

- [MinimalFactorizationTrajectoriesChallenge.lean](MinimalFactorizationTrajectoriesChallenge.lean):
  the results of Sections 1, 3 and 4 with every definition they reach, importing only Mathlib.
  Its `sorry`s are deliberate holes, filled by
  [MinimalFactorizationTrajectoriesSolution.lean](MinimalFactorizationTrajectoriesSolution.lean):
  the statements, construction facts used inside definitions, and the J1 metric instance of the
  Skorokhod space, which a compared theorem fixes by its distance.
- [Statements.lean](MinimalFactorizationTrajectories/Statements.lean) and
  [StatementsSupplement.lean](MinimalFactorizationTrajectories/StatementsSupplement.lean): all
  results, in the paper's order, with the project's definitions
  ([Basic](MinimalFactorizationTrajectories/Basic.lean),
  [Trees](MinimalFactorizationTrajectories/Trees.lean),
  [Trajectories](MinimalFactorizationTrajectories/Trajectories.lean),
  [Laws](MinimalFactorizationTrajectories/Laws.lean),
  [Duality](MinimalFactorizationTrajectories/Duality.lean)).
- [Proofs/](MinimalFactorizationTrajectories/Proofs): one module or folder per result.
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.1.1, a Lake
  dependency): plane and locally finite trees, Kesten's tree, edge marks, the Find and OFind
  explorations and their local topology, minimal factorizations, the Skorokhod space.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and random-trees-lean `v1.1.1` (commit `36f785f75a74ebbe35231a7976e0c8d97f70fdc8`); all
dependencies are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/minimal-factorization-trajectories.git
cd minimal-factorization-trajectories
lake exe cache get
lake build --wfail MinimalFactorizationTrajectories MinimalFactorizationTrajectoriesSolution
```

Do not run `lake update`. To print the axioms of the main results (each should list only
`propext`, `Classical.choice` and `Quot.sound`):

```bash
{ echo 'import MinimalFactorizationTrajectories'
  printf '#print axioms MinimalFactorizationTrajectories.%s\n' theorem_1_1 corollary_1_2_i \
    corollary_1_2_ii corollary_1_2_iii corollary_1_2_iv theorem_1_3 theorem_2_12 \
    corollary_3_2 theorem_4_2; } > ../axioms.lean
lake env lean ../axioms.lean
```

To compare the Challenge with the Solution, run `python3 -I scripts/local_compare.py ../compare-out`
from the clone. The output folder (a relative path is taken from the current directory) must lie
outside the checkout and be new or empty. The script builds the Challenge and the Solution,
exports both with the toolchain's `leanexport`, checks that the declarations of
[comparator.json](comparator.json) match and use only the permitted axioms, replays the Solution
in `leanchecker` and NanoDa, and writes logs and `result.json` there. It runs without the Linux
sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the build above, elaborates the
Challenge and checks the axioms of the 25 theorems of `Statements.lean` and
`StatementsSupplement.lean`; it does not run Comparator.
To browse the code, open the cloned folder in VS Code with the Lean 4 extension.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, a
coauthor of the paper: Claude Code with Claude Opus 5.5 as coordinator, proofs written by
DeepSeek V4.1 Flash and Kimi K3.1 Pro (through Open Math OS) and GPT-6.2 Sol, and audits by
Claude Sonnet 5.5. The statements were read back blind and audited by agents, then approved before
proof work: the 23 declarations of `Statements.lean` by two independent reviewers, GPT-6.3 Astra
and Gemini 4 Carbon, while the author was away, approvals the author later ratified; the three
declarations of `StatementsSupplement.lean` by the author. They were then fixed, and every proof
was checked against them; substantial proofs were re-audited by a reviewer from a model family
other than their author's. The Lean kernel checks the proofs; no human line-by-line review of the
proofs is claimed. Details are in the
[correspondence record](FORMALIZATION_REPORT.md#how-the-formalization-was-produced).

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper,
which is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the
paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used.
Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/minimal-factorization-trajectories/issues) or a
pull request, keeping the pinned versions and the statements unchanged.
