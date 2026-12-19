# Infinite weighted sumsets in finite colourings and dense sets

Lean 4 companion to the Bulletin of the London Mathematical Society manuscript. Theorem 1.1 and the counterexample at density $1/3$ have unconditional proofs. The two positive-density theorems and Proposition 2.1 in full generality remain conditional on two results about nilsystems.

[AXLE check of Density.lean](https://axle.axiommath.ai/check#r=4d027a79-cdbc-4dfd-a810-565e9b221c51) · [AXLE check of Colour.lean](https://axle.axiommath.ai/check#r=e4f8e646-976f-4cb8-9f13-bd515ab11055)

[Joint AXLE compilation](https://axle.axiommath.ai/check#r=d2da3daf-6728-4e8b-b78f-c65dea2ad7e4) checks both files in the same Lean environment. The [expanded statement check](https://axle.axiommath.ai/check#r=f389af9e-2f5b-4fa2-bae6-6c812c560b0f) applies the proved implication directly to the formulas for the multipliers, shifts and coprime pairs.

## Results

| Manuscript | Lean proof | Scope |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1`](Colour.lean#L3127) · [AXLE](https://axle.axiommath.ai/verify_proof#r=426fb5b1-e28b-47ef-9113-618ea6e67ba9) | Unconditional |
| Theorem 1.2 and positive direction of Theorem 1.3 | [`density_results_of_nilrotations`](Density.lean#L17267) | Both nilsystem inputs |
| Theorem 1.3, uniform square bound | [`square_of_nilrotations`](Density.lean#L17279) | Both nilsystem inputs |
| Theorem 1.3, sharpness at $1/3$ | [`sharp_example`](Density.lean#L4381) · [AXLE](https://axle.axiommath.ai/verify_proof#r=6a3a9bec-0b61-41b4-9687-4b501044fbbd) | Unconditional |
| Proposition 2.1, finite colours | [`prop_2_1_colour_of_structure`](Density.lean#L16516) | Characteristic factor |
| Proposition 2.1, binary colours and shifts | [`prop_2_1_density_of_structure`](Density.lean#L16524) | Characteristic factor |
| Dependence of the infinite set on the bound | [`fixed_set_obstruction`](Density.lean#L12764) | Unconditional |
| Existence of Banach logarithmic density | [`hasDensity_banachLogDensity`](Density.lean#L8681) | Unconditional |
| Comparison of logarithmic densities | [`upper_log_le`](Density.lean#L17418), [`strict_log_example`](Density.lean#L17474) | Unconditional |
| Density one | [`full_density`](Density.lean#L5110) | Unconditional special case |
| Finite sum-free estimate | [`egm_unconditional`](Density.lean#L3653) | Unconditional |

## What remains to be proved

Both inputs below are propositions defined in the source. Neither is asserted as an axiom. The names in the theorem types are essential when interpreting a successful compiler check.

1. [`HostKraInverse`](Density.lean#L17204) asks that each bounded observable of nonzero seminorm of order $k+2$ have nonzero integral over the inverse image of a Borel set in a nilsystem factor. The factor may depend on the observable.
2. [`NilOrbitTheorem`](Density.lean#L17217) asks for convergence of continuous averages on the specified products of nilrotations over translated squares, uniformly in the two starting positions.

The mathematical references are B. Host and B. Kra, *Nonconventional ergodic averages and nilmanifolds*, Annals of Mathematics 161 (2005), 397–488, especially the structure theorem in §10 and the orbit theorem in Appendix B. The statements used here are consequences of those results tailored to the present application. The dependencies are visible in [`factor_of_nilrotations`](Density.lean#L17252) and [`density_results_of_nilrotations`](Density.lean#L17267).

## Proof from the two inputs

1. [`nil_distal`](Density.lean#L17070) ([AXLE](https://axle.axiommath.ai/verify_proof#r=7eeef3ad-2a65-4b41-8225-2d1883573f1e)) proves distality using the lower central series. [`surjective_of_distal`](Density.lean#L16569) treats the enveloping semigroup. [`unique_of_uniform`](Density.lean#L17166) deduces unique ergodicity on the orbit closure from the uniform averages.
2. [`countable_tests`](Density.lean#L16854) uses separability of $L^2$ to select countably many tests. [`product_limit`](Density.lean#L16825) passes from the finite products to their countable product. [`factor_of_detection`](Density.lean#L16947) uses the zero integral of the centred indicator over each inverse image to obtain [`Characteristic`](Density.lean#L14854).
3. [`graph_generic`](Density.lean#L14403) lifts the distinguished orbit to the graph of a measurable factor. [`clock_generic`](Density.lean#L14539) treats the multiples. [`clock_factor`](Density.lean#L14993) proves that all clock sets are measurable on the factor modulo null sets. [`seminorm_null_transfer`](Density.lean#L13264) transfers the null seminorm to the cyclic component.
4. [`factor_orbit`](Density.lean#L14079) provides the simultaneous law on the factor. [`kernelJoin_cylinder`](Density.lean#L13453), [`fiber_iterate_ae`](Density.lean#L13609) and [`kernel_marginal`](Density.lean#L13658) give the joint distribution by conditional independence and establish its covariance and marginals.
5. [`anchor_push`](Density.lean#L13749) and [`conditional_comparison`](Density.lean#L14879) express the observed average using this joint law. [`models_at_speed`](Density.lean#L15062) and [`models_of_factor`](Density.lean#L16457) yield the comparison and recurrence for all required speeds. The intermediate statement [`FactorTheorem`](Density.lean#L16503) suffices for both [`models_of_structure`](Density.lean#L16507) and [`joining_of_structure`](Density.lean#L16513).
6. [`proposition_2_1_colour`](Density.lean#L16438) handles arbitrary real row weights and attains the expected sum. [`proposition_2_1_density`](Density.lean#L15604) handles the nonnegative normalized weights and gives at least $\rho Q/4$ residue classes with weight at least $\rho/2$. The probability law is chosen before the row bound and weights.

## What the proofs establish

For Theorem 1.1, given a finite colouring and a positive integer $q$, a single infinite set $B$ and a single colour work for at least $\eta N$ multiples $m$ of $2q$ up to $N$, for every sufficiently large $N$. The set and the colour can depend on $N$. Both orders and the diagonal are included. The proof uses ultrafilter factorisation and adapts the earlier Lean development of the finite-colouring case.

The example at density $1/3$ uses separated intervals with modulus $3k^2$ in the $k$th block. This is a variant of the construction in the manuscript. The proof establishes the ordinary logarithmic limit as well as the Banach logarithmic limit and rules out every integral translate for every pair of positive coefficients.

For density one, every prescribed nonnegative shift and every fixed bound $L$ admit one infinite set on which all pairs of coefficients from $1$ through $L$ work, including equal summands.

The same fixed-set obstruction holds even if the winning colour depends on the multiplier. See [`variable_colour`](Density.lean#L12735).

The positive integers are represented by natural numbers with a positivity condition. The logarithmic windows use integer endpoints, all positive starting points, and integer ratios tending to infinity.

The separate proof [`density_results_of_unique`](Density.lean#L9956) gives both density conclusions, with the shift statements, whenever each of the indicated two-parameter orbit closures of the original symbolic sequence has a unique invariant probability. The hypotheses are displayed in [`UniqueOrbits`](Density.lean#L9885). The proof constructs the joining, establishes the comparison and gives the recurrence bound in this setting. It does not require `JoiningHyp`. Applying this argument directly to an arbitrary set would require a uniqueness assertion that fails for general symbolic systems.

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
#print BLMS.FactorTheorem
#print BLMS.Joining.FactorInput
#print BLMS.Joining.Characteristic
#print axioms BLMS.Joining.clock_factor
#print axioms BLMS.Joining.models_of_factor
#print axioms BLMS.joining_of_structure
#print axioms BLMS.prop_2_1_colour_of_structure
#print axioms BLMS.prop_2_1_density_of_structure
#print axioms BLMS.theorem_1_2_from_structure
#print axioms BLMS.theorem_1_3_from_structure
#print axioms BLMS.theorem_1_3_uniform_from_structure
#print axioms BLMS.Endpoint.sharp_example
#print axioms BLMS.fixed_set_obstruction
#print axioms BLMS.full_density
#print axioms BLMS.structure_of_detection
#print axioms BLMS.FactorOrbit.product_limit
#print axioms BLMS.Joining.factor_of_detection
#print BLMS.HostKraInverse
#print BLMS.NilOrbitTheorem
#print BLMS.Nilrotation
#print axioms BLMS.FactorOrbit.nil_distal
#print axioms BLMS.ContinuousComparison.unique_of_uniform
#print axioms BLMS.factor_of_nilrotations
#print axioms BLMS.density_results_of_nilrotations
#print axioms BLMS.square_of_nilrotations
#check BLMS.density_results_of_nilrotations
#check BLMS.square_of_nilrotations

#print axioms BLMS.upper_log_le
#print axioms BLMS.strict_log_example
LEAN
```

The AXLE compilation records append inspection commands to the source. The main results use only `propext`, `Classical.choice` and `Quot.sound` as axioms. The extra mathematical assumptions appear in the theorem types. Neither source file contains proof placeholders or project-specific axioms. The separate AXLE `verify_proof` comparison for the new density theorems did not pass. With an extracted statement it reported a definition mismatch for the seminorm or the inverse theorem. With the full context the request timed out. The expanded statement check above uses Lean type checking in the same module and retains both explicit hypotheses.

## Reading the density proof

- [Coefficient estimates](Density.lean#L181) cover pairs and triples. [Coprime reduction](Density.lean#L595) preserves the order of magnitude of the rectangular count.
- The [arithmetic removal argument](Density.lean#L1272) uses triangle removal. The [finite sum-free theorem](Density.lean#L3653) follows from a density argument for arithmetic progressions and a compactness argument for sum-free sets.
- The [symbolic measure](Density.lean#L5038) and the [finite approximation by ergodic measures](Density.lean#L5365) follow from Banach logarithmic density.
- [Simultaneous realisation](Density.lean#L6057) and [averaging](Density.lean#L6305) give the reductions used in the last section.

The argument for sum-free sets draws on S. Eberhard, *Følner sequences and sum-free sets*, Bull. Lond. Math. Soc. 46 (2014). The finite statement is due to S. Eberhard, B. Green and F. Manners, *Sets of integers with no large sum-free subset*, Ann. of Math. 180 (2014), 621–652.

The Lean development and this guide were prepared with AI assistance. The verification records concern the formal statements shown above. They do not certify every argument in the manuscript.
