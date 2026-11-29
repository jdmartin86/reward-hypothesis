# Lean Formalization of the Markov Reward Theorem

This directory contains a Lean 4 / Mathlib formalization of the Markov Reward Theorem (Theorem 4.1) from [Settling the Reward Hypothesis](https://arxiv.org/abs/2212.10420) (Bowling et al., 2023).

## What is formalized

All definitions and proofs live in [`RewHyp.lean`](RewHyp.lean):

| Lean name | Paper | Status |
|---|---|---|
| `A1_Completeness` … `A4_Continuity`, `vNMAxioms` | vNM rationality axioms | definitions |
| `A5_TemporalγIndifference`, `SatisfiesAxioms` | Temporal γ-Indifference axiom | definitions |
| `vNM_Theorem` | Theorem 3.1 (von Neumann–Morgenstern) | **assumed** (`sorry`) |
| `u_mix` | utility is linear over mixtures | proved |
| `distributional_subadditive_utility` | lifts `u(t·h) = r(t) + γ(t)u(h)` from histories to distributions | proved |
| `Markov_Reward_Theorem` | Theorem 4.1 (Markov Reward Theorem) | proved, given `vNM_Theorem` |

The Markov Reward Theorem states that a preference relation over distributions of histories satisfies the vNM axioms and Temporal γ-Indifference if and only if there exist a utility `u`, a reward `r`, and a transition-dependent discount `γ` such that `u` represents the preference, `u` is an expectation over histories, `u(ε) = 0`, and `u(t·h) = r(t) + γ(t)·u(h)`.

The classical vNM representation theorem is taken as given. It is the only `sorry` in the project.

## Differences from the paper

For the most part, the Lean proof follows the natural-language proof in the paper. The main difference is that it generalizes the paper's argument with the lemma `distributional_subadditive_utility`. The theorem's condition gives the additive substructure `u(t·h) = r(t) + γ(t)·u(h)` only for single histories `h`. The lemma lifts it to every distribution over histories: if `u` is an expected utility, then `u(t·P) = r(t) + γ(t)·u(P)` for every `P`. The argument goes as follows:
1. Expand `u(t·P)` as an expectation over histories.
2. `t·P` gives mass only to histories that start with `t`, and gives `t :: h` the same probability that `P` gives `h`. So the sum can be reindexed over `h` with weights `P(h)`.
3. Apply the single-history identity to each term, then split the sum into two parts.
4. The probabilities sum to one, so the first part is `r(t)`. The second part is `γ(t)·u(P)`.

The reverse direction of the theorem needs this lemma: Temporal γ-Indifference must be shown for arbitrary distributions `P` and `Q`, not just for single histories.

## Build and Run

### 1. Install Lean

Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager:

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

elan reads `lean-toolchain` and installs the right Lean version (currently `v4.34.1`) on first use. See the [Lean install guide](https://lean-lang.org/install/) for other platforms and editor setup.

### 2. Fetch Mathlib

From this `lean/` directory, download the prebuilt Mathlib binaries. Without this step Mathlib gets compiled from source, which takes hours.

```
cd lean
lake exe cache get
```

### 3. Build and check the proofs

```
lake build
```

A successful build means Lean has checked every proof. Expect one `declaration uses 'sorry'` warning, from `vNM_Theorem`, plus some style-linter warnings.

### 4. (Optional) Inspect the axioms

To see what the main theorem depends on, create a file such as `Axioms.lean`:

```lean
import RewHyp
#print axioms Markov_Reward_Theorem
```

and run:

```
lake env lean Axioms.lean
```

The output lists `sorryAx` (from the assumed vNM theorem) alongside Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

### Working interactively

Open the `lean/` folder (not the repository root) in VS Code with the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) to step through the proofs and see the goal state at each tactic.
