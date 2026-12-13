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
