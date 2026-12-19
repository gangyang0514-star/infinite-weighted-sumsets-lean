# Infinite weighted sumsets in finite colourings and dense sets

Lean 4 formalisation of selected results from the manuscript. The numbering follows the Bulletin of the London Mathematical Society draft. The finite-colouring theorem and the density-one-third counterexample have complete proofs. The positive-density results in their full generality still require an ergodic-theoretic input.

## Results and independent checks

| Result | Lean declaration | Scope | AXLE |
| --- | --- | --- | --- |
| Theorem 1.1 | [`BLMS.theorem_1_1`](Colour.lean#L3127) | Complete | [Verify proof](https://axle.axiommath.ai/verify_proof#r=426fb5b1-e28b-47ef-9113-618ea6e67ba9) |
| Theorem 1.3, counterexample at 1/3 | [`BLMS.Endpoint.sharp_example`](Density.lean#L4381) | Complete | [Verify proof](https://axle.axiommath.ai/verify_proof#r=6a3a9bec-0b61-41b4-9687-4b501044fbbd) |
| Full Banach logarithmic density | [`BLMS.full_density`](Density.lean#L5110) | Complete special case | [Verify proof](https://axle.axiommath.ai/verify_proof#r=1d72cc8d-a434-4ffa-aae8-d79c262c2f71) |
| Finite sum-free bound | [`BLMS.egm_unconditional`](Density.lean#L3653) | Complete auxiliary theorem | [Verify proof](https://axle.axiommath.ai/verify_proof#r=48a2fa4f-9b6c-4d75-899d-8022da7efe6e) |
| Theorem 1.2 | [`BLMS.theorem_1_2_of_joining`](Density.lean#L6928) | Assumes `JoiningHyp` | [Check statement and proof](https://axle.axiommath.ai/verify_proof#r=5e13e502-6be1-41c7-b00a-285740c6cd1c) |
| Theorem 1.3, positive direction | [`BLMS.theorem_1_3_of_joining`](Density.lean#L6960) | Assumes `JoiningHyp` | [Check statement and proof](https://axle.axiommath.ai/verify_proof#r=5e13e502-6be1-41c7-b00a-285740c6cd1c) |
| Theorem 1.3, uniform square case | [`BLMS.theorem_1_3_uniform_of_joining`](Density.lean#L6973) | Assumes `JoiningHyp` | [Check statement and proof](https://axle.axiommath.ai/verify_proof#r=5e13e502-6be1-41c7-b00a-285740c6cd1c) |

The positive integers are represented by natural numbers with a positivity condition. The logarithmic windows use integer endpoints, all positive starting points, and integer ratios tending to infinity.

## What the proofs establish

For Theorem 1.1, given a finite colouring and a positive integer $q$, a single infinite set $B$ and a single colour work for at least $\eta N$ multiples $m$ of $2q$ up to $N$, for every sufficiently large $N$. The set and the colour can depend on $N$. Both orders and the diagonal are included. The proof uses ultrafilter factorisation and adapts the earlier Lean development of the finite-colouring case.

The example at density $1/3$ uses separated intervals with modulus $3k^2$ in the $k$th block. This is a variant of the construction in the manuscript. The proof establishes the ordinary logarithmic limit as well as the Banach logarithmic limit and rules out every integral translate for every pair of positive coefficients.

For density one, every prescribed nonnegative shift and every fixed bound $L$ admit one infinite set on which all pairs of coefficients from $1$ through $L$ work, including equal summands.

## Remaining proof obligation

[`BLMS.JoiningHyp`](Density.lean#L6732) is an explicit premise. It asks for an invariant joining of powers of the symbolic shift with prescribed marginals and almost-sure [`ReturnData`](Density.lean#L6031) for the resulting arrays. The latter include a comparison of return averages and a positive lower bound. Constructing a joining with these return properties is the unresolved part of the argument for Proposition 2.1.

The proof derives the common infinite set from the return data, establishes the row distributions and their periodicity, averages over shifts and dilations, and passes to an invariant law. It then proves the bounds for the prescribed multiples and coprime pairs. The [stronger shift statements](Density.lean#L6907) give whole residue classes. The constants in the square case are chosen before the set.

## Reproducing the checks

The two Lean files each import only Mathlib. The project pins Lean and Mathlib to v4.37.0. With Elan installed, run the following commands from the repository root.

```sh
lake update
lake exe cache get
lake build
```

For a direct check of the declarations, run the following after building.

```sh
lake env lean --stdin <<'LEAN'
import Colour
import Density
#print axioms BLMS.theorem_1_1
#print axioms BLMS.Endpoint.sharp_example
#print axioms BLMS.full_density
#print axioms BLMS.theorem_1_2_of_joining
#print axioms BLMS.theorem_1_3_of_joining
#print axioms BLMS.theorem_1_3_uniform_of_joining
#check BLMS.JoiningHyp
#print BLMS.JoiningHyp
LEAN
```

The AXLE checks for [Colour.lean](https://axle.axiommath.ai/check#r=e4f8e646-976f-4cb8-9f13-bd515ab11055) and [Density.lean](https://axle.axiommath.ai/check#r=1335a572-2334-4c5f-a9d1-be6cefb8a22f) append axiom queries to the source. Their outputs list only `propext`, `Classical.choice` and `Quot.sound` for the main declarations. A hypothesis in a theorem's type does not appear in that list. The source files contain no proof placeholders or project-specific axioms.

The verification links for individual results use the relevant source sections with their dependencies. In AXLE's verification form the target statement has an empty proof slot. The candidate pane contains the proof.

## Reading the density proof

- [Coefficient estimates](Density.lean#L181) cover pairs and triples. [Coprime reduction](Density.lean#L595) preserves the order of magnitude of the rectangular count.
- The [arithmetic removal argument](Density.lean#L1272) uses triangle removal. The [finite sum-free theorem](Density.lean#L3653) follows from a density argument for arithmetic progressions and a compactness argument for sum-free sets.
- The [symbolic measure](Density.lean#L5038) and the [finite approximation by ergodic measures](Density.lean#L5365) follow from Banach logarithmic density.
- [Simultaneous realisation](Density.lean#L6057) and [averaging](Density.lean#L6305) give the reductions used in the last section.

The argument for sum-free sets draws on S. Eberhard, *Følner sequences and sum-free sets*, Bull. Lond. Math. Soc. 46 (2014). The finite statement is due to S. Eberhard, B. Green and F. Manners, *Sets of integers with no large sum-free subset*, Ann. of Math. 180 (2014), 621–652.

The Lean development and this guide were prepared with AI assistance. The verification records concern the formal statements shown above. They do not certify every argument in the manuscript.
