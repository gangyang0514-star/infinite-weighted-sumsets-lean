# Infinite weighted sumsets in finite colourings and dense sets

Lean 4 formalisation of selected results from the manuscript. The numbering follows the Bulletin of the London Mathematical Society draft. The finite-colouring theorem and the density-one-third counterexample have complete proofs. The positive-density results in their full generality still require an ergodic-theoretic input.

## Results and AXLE checks

| Result | Lean declaration | Scope | AXLE |
| --- | --- | --- | --- |
| Theorem 1.1 | [`BLMS.theorem_1_1`](Colour.lean#L3127) | Complete | [Verify proof](https://axle.axiommath.ai/verify_proof#r=426fb5b1-e28b-47ef-9113-618ea6e67ba9) |
| Theorem 1.3, counterexample at 1/3 | [`BLMS.Endpoint.sharp_example`](Density.lean#L4381) | Complete | [Verify proof](https://axle.axiommath.ai/verify_proof#r=6a3a9bec-0b61-41b4-9687-4b501044fbbd) |
| Full Banach logarithmic density | [`BLMS.full_density`](Density.lean#L5110) | Complete special case | [Verify proof](https://axle.axiommath.ai/verify_proof#r=1d72cc8d-a434-4ffa-aae8-d79c262c2f71) |
| Finite sum-free bound | [`BLMS.egm_unconditional`](Density.lean#L3653) | Complete auxiliary theorem | [Verify proof](https://axle.axiommath.ai/verify_proof#r=48a2fa4f-9b6c-4d75-899d-8022da7efe6e) |
| Theorem 1.2 | [`BLMS.theorem_1_2_of_joining`](Density.lean#L6928) | Assumes `JoiningHyp` | [Check statement and proof](https://axle.axiommath.ai/verify_proof#r=5e13e502-6be1-41c7-b00a-285740c6cd1c) |
| Theorem 1.3, positive direction | [`BLMS.theorem_1_3_of_joining`](Density.lean#L6960) | Assumes `JoiningHyp` | [Check statement and proof](https://axle.axiommath.ai/verify_proof#r=5e13e502-6be1-41c7-b00a-285740c6cd1c) |
| Theorem 1.3, uniform square case | [`BLMS.theorem_1_3_uniform_of_joining`](Density.lean#L6973) | Assumes `JoiningHyp` | [Check statement and proof](https://axle.axiommath.ai/verify_proof#r=5e13e502-6be1-41c7-b00a-285740c6cd1c) |
| Theorem 1.2, both thresholds | [`theorem_1_2_unique_shifts`](Density.lean#L9936) | Under [`UniqueOrbits`](Density.lean#L9885) | [Check](https://axle.axiommath.ai/check#r=c58d0efe-a4f5-439e-80e8-73e414c78b85) |
| Theorem 1.3, positive direction | [`theorem_1_3_unique_shifts`](Density.lean#L9943) | Under [`UniqueOrbits`](Density.lean#L9885) | [Check](https://axle.axiommath.ai/check#r=c58d0efe-a4f5-439e-80e8-73e414c78b85) |
| Theorem 1.3, uniform square case | [`theorem_1_3_uniform_unique_shifts`](Density.lean#L9949) | Under [`UniqueOrbits`](Density.lean#L9885) | [Check](https://axle.axiommath.ai/check#r=c58d0efe-a4f5-439e-80e8-73e414c78b85) |
| Dependence of the infinite set on the bound | [`fixed_set_obstruction`](Density.lean#L12764) | Complete | [Verify proof](https://axle.axiommath.ai/verify_proof#r=4d4c9aa9-b22e-4fcd-8256-a6a97474252f) |
| Existence of Banach logarithmic density for every set | [`hasDensity_banachLogDensity`](Density.lean#L8681) | Complete | [Verify proof](https://axle.axiommath.ai/verify_proof#r=0dc0019f-16ab-4f6b-abcd-063743487664) |

The positive integers are represented by natural numbers with a positivity condition. The logarithmic windows use integer endpoints, all positive starting points, and integer ratios tending to infinity.

## What the proofs establish

For Theorem 1.1, given a finite colouring and a positive integer $q$, a single infinite set $B$ and a single colour work for at least $\eta N$ multiples $m$ of $2q$ up to $N$, for every sufficiently large $N$. The set and the colour can depend on $N$. Both orders and the diagonal are included. The proof uses ultrafilter factorisation and adapts the earlier Lean development of the finite-colouring case.

The example at density $1/3$ uses separated intervals with modulus $3k^2$ in the $k$th block. This is a variant of the construction in the manuscript. The proof establishes the ordinary logarithmic limit as well as the Banach logarithmic limit and rules out every integral translate for every pair of positive coefficients.

For density one, every prescribed nonnegative shift and every fixed bound $L$ admit one infinite set on which all pairs of coefficients from $1$ through $L$ work, including equal summands.

The same fixed-set obstruction holds even if the winning colour depends on the multiplier. See [`variable_colour`](Density.lean#L12735).

## Scope of the density argument

The general positive-density assertions of Theorems 1.2 and 1.3 remain conditional. The proofs with the suffix `_of_joining` use [`JoiningHyp`](Density.lean#L6732). The full distribution statement for arbitrary finite colourings and arbitrary weights in Proposition 2.1 is also open in this project. Theorem 1.1 has an independent proof.

The new proof [`density_results_of_unique`](Density.lean#L9956) gives both density conclusions, with the shift statements, whenever each of the indicated two-parameter orbit closures of the original symbolic sequence has a unique invariant probability. The hypotheses are displayed in [`UniqueOrbits`](Density.lean#L9885). The proof constructs the joining, establishes the comparison and gives the recurrence bound in this setting. It does not require `JoiningHyp`. Applying this argument directly to an arbitrary set would require a uniqueness assertion that fails for general symbolic systems.

## Proof of the dynamical estimates

| Step | Lean declaration | AXLE |
| --- | --- | --- |
| Joining with prescribed marginals and simultaneous shift invariance | [`basic_joining`](Density.lean#L7385) | [Verify proof](https://axle.axiommath.ai/verify_proof#r=f8c89418-1590-4f89-aadf-4deef1474863) |
| One sequence of intervals for every positive modulus | [`symbolic_generic_multiples`](Density.lean#L7681) | [Check](https://axle.axiommath.ai/check#r=c58d0efe-a4f5-439e-80e8-73e414c78b85) |
| Return to a product set for different powers | [`product_recurrence`](Density.lean#L8036) | [Verify proof](https://axle.axiommath.ai/verify_proof#r=a3a9089f-493c-437c-885c-f71fc44c5a21) |
| Return for measurable product weights | [`weighted_product_recurrence`](Density.lean#L8098) | [Check](https://axle.axiommath.ai/check#r=c58d0efe-a4f5-439e-80e8-73e414c78b85) |
| Equal ratios and extraction of return data | [`group_ratios`](Density.lean#L8256), [`returns_of_tests`](Density.lean#L8484) | [Check](https://axle.axiommath.ai/check#r=c58d0efe-a4f5-439e-80e8-73e414c78b85) |
| Change of variables under unique ergodicity | [`change_variables`](Density.lean#L8905), [`observed_sub_corr`](Density.lean#L9551) | [Verify change of variables](https://axle.axiommath.ai/verify_proof#r=e1d6a782-f174-4b22-aecc-f7acb48e526e) |
| Replacement of translated indicators with seminorm-null differences | [`replace_observed`](Density.lean#L12412) | [Check](https://axle.axiommath.ai/check#r=1dbf855d-a8e9-41bf-8316-241c5f7b0a50) |
| Generic scalar weights of zero seminorm | [`anchor_null_Ioc`](Density.lean#L11509) | [Verify proof](https://axle.axiommath.ai/verify_proof#r=5699a05d-770d-44d4-8aeb-32b28b0475ab) |
| Continuous approximation with controlled marginals | [`BLMS.Approx`](Density.lean#L11581) | [Verify proof](https://axle.axiommath.ai/verify_proof#r=0e2a982d-cd45-4699-9bb9-c54e327d6486) |
| Estimate at the distinguished point and product comparison | [`anchor_of_zero`](Density.lean#L12226), [`product_of_generic_factor`](Density.lean#L12559) | [Check](https://axle.axiommath.ai/check#r=255e4095-f210-41e1-8396-4e7b59f02b70) |

## Remaining proof obligation

The construction [`basic_joining`](Density.lean#L7385) supplies the required one-coordinate distributions. These and invariance alone do not justify the return comparisons. For the general proof, [`joining_of_models`](Density.lean#L8524) reduces the problem to constructing a joining for which [`HasModels`](Density.lean#L8517) holds simultaneously for all relevant scales. The finite tests involve at most $L^2$ distinct off-diagonal powers. A [`ProductModel`](Density.lean#L8439) describes the comparison with a positive product correlation. Its recurrence bound is proved in Lean.

The manuscript uses a continuous model of the Host–Kra factor and relatively independent conditional measures over a joining of its powers. The missing step is to construct that model and the compatible joint law for every required ergodic component. One must establish the orbit and disintegration identities and the zero-seminorm properties, including those on the system restricted to a clock cell. The estimates in this repository use these properties explicitly as premises. In particular, the seminorm bounds do not construct the factor.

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
#print axioms BLMS.density_results_of_unique
#print axioms BLMS.Approx.product_of_generic_factor
#print axioms BLMS.fixed_set_obstruction
#print BLMS.UniqueOrbits
#check BLMS.Joining.joining_of_models
#check BLMS.JoiningHyp
#print BLMS.JoiningHyp
LEAN
```

The AXLE checks for [Colour.lean](https://axle.axiommath.ai/check#r=e4f8e646-976f-4cb8-9f13-bd515ab11055) and [Density.lean](https://axle.axiommath.ai/check#r=255e4095-f210-41e1-8396-4e7b59f02b70) append axiom queries to the source. The [earlier density check](https://axle.axiommath.ai/check#r=1335a572-2334-4c5f-a9d1-be6cefb8a22f) covers the conditional declarations above. The outputs list only `propext`, `Classical.choice` and `Quot.sound` for the main declarations. A hypothesis in a theorem's type does not appear in that list. The source files contain no proof placeholders or project-specific axioms.

AXLE `check` compiles source and reports diagnostics. `verify_proof` also compares the Lean statement to a supplied target. The separate statement comparison for `anchor_of_zero` timed out. That declaration passed the full-file compilation and axiom check. The verification links for individual results use the relevant source sections with their dependencies. In AXLE's verification form the target statement has an empty proof slot. The candidate pane contains the proof.

## Reading the density proof

- [Coefficient estimates](Density.lean#L181) cover pairs and triples. [Coprime reduction](Density.lean#L595) preserves the order of magnitude of the rectangular count.
- The [arithmetic removal argument](Density.lean#L1272) uses triangle removal. The [finite sum-free theorem](Density.lean#L3653) follows from a density argument for arithmetic progressions and a compactness argument for sum-free sets.
- The [symbolic measure](Density.lean#L5038) and the [finite approximation by ergodic measures](Density.lean#L5365) follow from Banach logarithmic density.
- [Simultaneous realisation](Density.lean#L6057) and [averaging](Density.lean#L6305) give the reductions used in the last section.

The argument for sum-free sets draws on S. Eberhard, *Følner sequences and sum-free sets*, Bull. Lond. Math. Soc. 46 (2014). The finite statement is due to S. Eberhard, B. Green and F. Manners, *Sets of integers with no large sum-free subset*, Ann. of Math. 180 (2014), 621–652.

The Lean development and this guide were prepared with AI assistance. The verification records concern the formal statements shown above. They do not certify every argument in the manuscript.
