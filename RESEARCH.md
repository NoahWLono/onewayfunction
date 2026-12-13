# Persistent research record

## Objective and status

The goal is an unconditional proof for conventional classical one-way functions. As of the first checkpoint this is unresolved. A valid completion needs a uniform efficient evaluator, negligible average inversion success against every uniform probabilistic polynomial-time algorithm, checked definitions compatible with the standard model, and independent scrutiny. A relative result, an efficient algorithm only at each separate length, or an assumption of average-case hardness is insufficient.

The repository can be rebuilt offline with the pinned Lean toolchain. In the original workspace use `source /workspace/env.sh` to enter the project and put that toolchain on PATH. The delivered ZIP is self-contained apart from Lean and optional LaTeX tools. No persistent shell or external service is needed to read or verify it.

## Checkpoint 1 — 12 December 2026

1. Defined `OneWay f := Poly f ∧ Secure f`. Proved an exact tagging translation to the any-length convention. Established a structural work bound and executable enumeration covering every certified attacker and tape exponent.
2. Tested local hardness on adjacent XOR differences. The optimal success formula matches a concrete decoder for every n and q. Joint parity cancellation proves the upper bound without independence assumptions on the attackers. Suffix XOR defeats the unrestricted candidate.
3. Built the computable diagonal map by choosing a mask with small aggregate attack score. Its inversion hardness and failure of forward efficiency are both proved. Even a non-negligibly accurate polynomial evaluator is ruled out.
4. Allowed forward queries. Resampling at one hidden input gives the bound (q+2)/2^n on average over tables. Telescoping and compactness give one global oracle per countable strategy list. Adding exhaustive inverters to the list forces all polynomial candidates out. This last obstruction uses the uncharged internal work allowed in the oracle model.
5. Derived the finite-range criterion. The same threshold schedule works at all horizons with horizon-dependent self-inverting programs. No fixed finite list of efficient involutions can do that. One fixed index bound with general efficient candidates would be equivalent to existence.
6. Checked necessary conditions and a conditional generator reduction. See the PDF and the Lean audit. No claims of priority for these results.

## Live research questions

* The issue at `Windows.bounded_iff` is a uniform bound for a family of efficient public evaluators. The existing construction by table interpolation is excluded by `Windows.involutions_escape`. Any next attempt should give a new mechanism for controlling description length. Bounding evaluation time separately at each length is inadequate.
* A possible different approach is to construct a single universal evaluation problem using a public clocked interpreter and reductions from arbitrary efficient candidates. First specify its input distribution and length maps. Check that the reduction preserves negligible probabilities at every sufficiently large length. Universality by itself would still leave an average-case lower bound.
* For oracle arguments separate the query bound from the computation budget. A list allowing free exhaustive searches can never supply the required efficient witness. A meaningful transfer must control the internal work and the effects of publishing the evaluator.
* For the model comparison, prove an explicit simulation of ordinary polynomial-time machines in the algebra or translate theorems to an independently formalized standard definition. The algebra already includes the building blocks for bounded iteration, but the simulation proof has not been done.
* The Liu–Pass equivalence is another independent direction. The missing step is an unconditional inverse-polynomial lower bound on the error of all efficient heuristics, with a common degree and an eventual threshold for each heuristic. Do not infer it from undecidability or worst-case hardness.

## Verification rules for subsequent work

Retain the distinction between conditional and unconditional statements. Recheck the quantifier order, random tape distribution, treatment of collisions and all length changes. Run `./verify.sh`, then rebuild the PDF and test the ZIP in a clean directory. Append a dated entry with new theorem names, actual hypotheses, any disproof of an approach and the precise remaining obstruction.

## Checkpoint 2 — 12 December 2026

Status remains open. The proposed universal evaluation direction is now implemented. The main reduction is in `OWF/Scalar.lean`. All OWF module imports are local or from the bundled Lean libraries. The original artifacts are preserved separately in the workspace.

1. Compiled every `Poly` derivation into one clocked stack interpreter, proving polynomial bounds on both steps and encoded state length. The interpreter evaluates arbitrary codes totally. It simulates every certified program with a sufficiently large polynomial budget. The compiler measures encoded size directly because pairing with a long left field can double its size.
2. Constructed the explicit `Univ.universal` using disjoint polynomial-offset slices for program and input-length pairs. `Univ.reduce` proves an exact success transfer over consecutive polynomial windows. The target is in `Poly` unconditionally.
3. Proved `Amp.amplify`, the weak-to-strong direct-product theorem. `Amp.any_iff_half` equates any-length OWF existence with eventual success at most half on the fixed candidate for every efficient attack and tape budget. The quantification permits the threshold length to depend on each attack.
4. Proved `Univ.divergence_iff`. The one remaining arithmetic conjecture is that for every fixed B, all sufficiently large n have `Univ.threshold n > B`. This is equivalent to the original question in this model. The threshold is the first c ≤ n winning on strictly over half the trials, or n+1. Its value at 0 is 0 and at 1 is 2, calculated with #eval. The small values have no bearing on the conjecture. Each simulator gets (n+2)^c bits of state, steps and tape, plus an outer polynomial enumeration and verifier. The index c is not a literal total runtime exponent.
5. `Univ.local_menu` handles all polynomially many local decoders even if a selector can see the full challenge. `Univ.eventually_above_two` uses only the long input header and the fixed-list bound. `Univ.finite_clock_control` shows that every finite collection of initial clocks can be beaten by a padded identity with a perfect efficient inverse. No induction to arbitrary c follows.

### Live proof attempts

* The first unsolved regime of this counting approach is c ≥ 3, where the unary header need no longer hide the request. A lower bound from padding alone is uninformative. Program simulations with global reads and arbitrary verified search are the difficulty. In particular one cannot use a local query lower bound once an inverter can inspect every field.
* A second approach is to characterize exactly what non-divergence implies for simultaneous efficient inversion across many functions and lengths. Non-divergence supplies a single fixed clock succeeding frequently at infinitely many lengths. Do not silently replace infinitely many by all sufficiently large lengths. Reductions to a contradiction must preserve that distinction.
* Another independent direction is to verify two-way simulation with a conventional machine model, starting with clocked binary-tape machines. The compiler here simulates the project algebra, and does not prove completeness for standard Turing machines.
* To audit, run `./verify.sh`. The paper now has thirteen pages. The universal construction, direct product, scalar reduction and controls are on pages 8–12. The source archive contains their complete proofs. The absolute-path helper /workspace/package-check.sh belongs only to the original workspace and creates and tests a new ZIP from source.

## Checkpoint 3 — 12 December 2026

**Open.** This checkpoint resolves the two-way machine simulation question and the simultaneous inversion question from checkpoint 2. The central lower bound is still missing. Read pages 13–17 of the updated paper for the additional mathematics. The project now has 95 library modules. The audit reports 2,019 theorem declarations including generated names.

### Machine comparison

1. The target is now `OWF.TM.ExistsOWF` in `OWF/TapeSecurity.lean`. The machine has a finite instruction list and only statically named tapes. It uses a strict polynomial clock. The experiment supplies independent uniform fair bits and accepts preimages of arbitrary length. `TM.computes_iff` proves equivalence of binary function classes by a finite configuration simulation one way and a compiler via clean stack programs the other way. This is a new formalization in the project. It makes no appeal to equivalence with an external Lean library.
2. `TM.attack_iff` proves exact equivalence for attacks on encoded requests. `variableSecure_iff` also allows the coin allowance to depend efficiently on the public inputs, with exact normalization. `TM.universal_iff` uses the tagged universal candidate, and `TM.divergence_iff` transfers the integer criterion. `TM.separation` gives a fixed binary language in NP outside P conditional on the target.

### Consequences of failure

1. `TM.common_bands_iff` says nonexistence is equivalent to near-perfect simultaneous inversion for each finite family, with error below t^(-d) on every length in infinitely many intervals [m,m^q]. The inverters are fixed before choosing the interval starts. They can depend on d, q and the family. Quantifier order is essential.
2. `Univ.prefix_peaks_iff` reduces the question to eventual superpolynomial growth of H(n) = max_{t ≤ n} (t+2)^(threshold t). The flexible reduction can infer its available tape length from the tape itself and try every useful shorter prefix. This avoids requiring a single fixed exponent to cover all ratios of lengths. `Univ.regularity` compares the threshold budgets at m and n with a fixed power when (m+2)^p ≤ n.
3. `Univ.Control.counterexample` verifies the failure of an attempted deduction of divergence just from unboundedness, regularity, the sentinel bound and eventual exclusion of clocks 0–2. A computable numerical sequence has all four properties and still equals three arbitrarily late. It does not arise from the actual inversion experiments.

### Finite rows

1. `Keys.weak_packed` removes a nonuniform choice of public key. If for each attacker, tape budget and sufficiently large length some key with 2^|key| ≤ m^c gives failure at least m^(-w), sampling the key using a self-delimiting header yields a single efficient weakly hard map with exponent w+2c+1. A common c,w and a uniform efficient family are essential.
2. `Keys.rows_iff` uses the executable `Keys.hasHardRow b n`. Only pairs i,m ≤ n with keys a = joinB (unary i) (codeAt m) satisfying 2^|a| ≤ n² are tested. The forward evaluation on x uses VM.eval at budget n, program i and the first m bits of x. Inversion programs receive the key. For each fixed b, one must show that at all sufficiently large n there is a pair for which all verified searches with c ≤ b achieve success at most 1/2. The pair can depend on b and n. No such estimate has been proved in general.
3. `Keys.small_prefix_perfect` shows exhaustive inversion eventually works uniformly whenever 2^m ≤ n^d, for each fixed d. `Keys.window_iff` gives an equivalent criterion for every fixed d with the restrictions n^d < 2^m and (m+2)^d ≤ n. The first inequality follows by including the exhaustive search among the clocks to defeat. The second follows by polynomial padding of the interpreter budget.

### Next proof attempts

* Focus on the actual lower bound in `OWF/KeyWindow.lean`. The short input regime cannot work. A promising test for proposed diagonal constructions is whether the row program itself can compute the chosen forward map at budget n with key length at most 2 log₂ n, even when an inverter may spend (n+2)^b per trial. Simply simulating all candidate inverters inside the forward program exceeds this budget. The attacker can also use the full public key.
* Explore the standard connection between inversion and finding efficient witnesses under samplable distributions. In particular, with an efficiently evaluable map and a public hash of a random preimage, near-perfect inversion of all such augmented maps may force approximate sampling from the preimage distribution. A quantitative proof must account for hash collisions, estimating fiber sizes, polynomial random tapes, and the common-length quantifiers. It must then derive an unconditional obstruction to such sampling to yield existence.
* Test for a conditional collapse involving deterministic or randomized time hierarchies, tracking the index and polynomial expense of the reductions. The bands give no uniform bound on the time exponent across families. A contradiction using a time hierarchy cannot simply assume such a bound.
* Reproduction is unchanged. In the original workspace run `source /workspace/env.sh` and then `./verify.sh`. Checkpoints 1 and 2 are preserved under /workspace/results. The package script performs a fresh build and verifies the extracted ZIP independently. Preserve the latest successful package before replacing the current artifacts.
