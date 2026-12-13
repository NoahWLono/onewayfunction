# One-way functions and the uniformity gap

Research checkpoint 3, 12 December 2026. **The unconditional existence problem is open.** This library formalizes partial results in Lean for finite-control multitape Turing machines with uniform fair random tapes. It proves equivalence to a bounded function algebra. No theorem asserts `OWF.ExistsOWF` without a hypothesis. Read the eighteen-page paper in `paper/report.pdf`.

## Principal results

`OWF.Univ.divergence_iff` reduces the existence question in this model to the divergence of a specified computable sequence. `OWF.Univ.threshold n` tries the simulator exponents 0 through n. It returns the first exponent yielding strictly more than half of all successful trials or n+1 if there is none. Both `OWF.Univ.universal` and `OWF.Univ.threshold` are executable definitions with no axiom dependencies. Exhaustive evaluation is impractical outside tiny examples.

The equivalence is proved. Divergence is open. `OWF.Univ.eventually_above_two` uses the encoding of inputs. See `OWF.Univ.finite_clock_control` for an easy function defeating any prescribed finite initial set of those tests.

### Machine semantics and new criteria

* `OWF.TM.computes_iff` proves equivalence in both directions for binary word functions. `OWF.TM.divergence_iff` uses program-independent finite tape-machine semantics, uniform fair tapes and arbitrary preimage lengths. The open proposition is `OWF.TM.ExistsOWF`.
* `OWF.TM.common_bands_iff` characterizes nonexistence via simultaneous inversion throughout arbitrarily late intervals. `OWF.Univ.prefix_peaks_iff` states that existence is equivalent to the maximum of (t+2) raised to threshold(t) for t ≤ n eventually growing faster than every polynomial in n.
* `OWF.Keys.hasHardRow b n` tests whether there is an eligible short key at length n whose verified attacks at every exponent up to b have success at most one half. The search for a key need not be efficient. `OWF.Keys.rows_iff` requires this finite test to be true at every sufficiently large length for each fixed cutoff. `OWF.Keys.window_iff` restricts the input prefix length m further, to n^d < 2^m and (m+2)^d ≤ n for any fixed d. These conditions are open.

## Reproduction

Install Lean 4.19.0 with its bundled Lake, or run via elan with the supplied `lean-toolchain`. The project has no external Lean dependencies. From this directory run

```sh
./verify.sh
```

Equivalently run `lake build` and `lake env lean Audit.lean`. The audit prints definitions and axiom lists and checks all theorem declarations from the OWF modules, including private and generated theorem declarations, against a three-axiom allowlist. The script additionally checks the sources for placeholder and bypass tokens. The recorded output is in `verify.log`. The audit checks the dependencies of theorems. It cannot determine whether definitions match the intended informal problem.

To regenerate the PDF with a TeX Live installation including Latin Modern, TikZ, microtype and latexmk, run

```sh
cd paper
latexmk -pdf -halt-on-error report.tex
```

## Reading order

All names below are in namespace OWF. The entry point `OWF.lean` imports the complete library.

| Modules in OWF/ | Role |
|---|---|
| Basic, Counting, Asymptotic | Bit-string enumeration, counting and elementary growth estimates |
| Poly, Growth, Security, Tag | Function algebra, structural work bounds, exact inversion experiment, alternative preimage convention |
| Difference, Fourier, Probes, Local, Sharp, Threshold | Permutation, exact local inversion optimum, matching decoder and cutoff |
| Enumeration, Mask, Diagonal, Agreement, Boundary | Executable enumeration and mask selection, security without efficient evaluation |
| Resample, Tree, OracleBound, Simultaneous, Compact, Oracle, Exclusion | Random tables, adaptive access, simultaneous choice, global oracle and efficiency obstruction |
| Windows | Finite ranges, exact bounded-program criterion and obstruction for involutions |
| Generator, Collision, Separation | Conditional construction, image-size consequences and explicit prefix decision separation |
| Codec, UArith, UEnum, UMachine, UTrace, ULoop, UCompiler, UEval | Unary counters and code enumeration, bounded stack machine and compiler simulation |
| UProduct, USlice, USearch, UTransport, UCount, Universal | Explicit universal candidate, inversion reduction and length coverage |
| ULocalReads, ULocalCount, ULocal, ShortList | Lower bound for local attacks on the universal candidate and polynomial lists of such attacks |
| WBlocks, WProduct, WAttack, WRepeat, WDecay, WHard, WAvoid, WSliceCount, WUnion, Amplify | Direct-product amplification of weak one-wayness |
| PrefixTape, Scalar, FirstClocks, Padding | Bounded search, integer criterion and control experiment |
| Tape, TapeBounds, TapeCodec, TapeSim | Finite machine tables, bounded tape growth, configuration coding and simulation in the algebra |
| Stacks, StackMoves, StackReorder, StackPairs, StackUnary, StackCompare, StackSlice | Stack programs and costs for string primitives |
| StackCost, StackPrim, StackProduct, StackLoop, StackTape, TapeEquiv | Compiler into clean stack computations, machine code and two-way class equivalence |
| CoinPrefix, TapeDecision, TapeSecurity | Challenge-dependent tape allowances, decision classes and machine-based cryptographic experiments |
| Bands, Peaks, Regularity, PeakControl | Simultaneous inversion, cumulative criterion, inequality between lengths and numerical counterexample |
| KeyDefs, KeyAttack, KeyCount, KeyPacking | Turning a hard short public key into a single efficient function |
| KeyIndex, KeyRows, KeySolver, KeyCriterion, KeySmall, KeyWindow | Fixed interpreter family, simultaneous searches, finite row criterion and exhaustive-search exclusion |

## Limits

* The concrete machine model is defined and verified within this project. No comparison to another library or to nonuniform circuits is asserted. The randomness convention is a uniformly sampled finite tape. The machine can adaptively decide which bits to use.
* `hardMap` is computable and secure in the model. Its self-inverse property makes `Poly hardMap` impossible. Exhaustive evaluation is impractical even at modest lengths.
* `Oracle.oracle_boundary` quantifies over lists of attacks before choosing the oracle. Its witness is provably outside the polynomial algebra.
* `Windows.bounded_iff` is an equivalence. Only the version without a uniform bound on code indices has been established unconditionally.

See `RESEARCH.md` for the resumable state and `LITERATURE.md` for the external sources. No code from the external Lean projects is required.
