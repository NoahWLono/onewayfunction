# One-way functions and the uniformity gap

Research checkpoint 2, 12 December 2026. **The unconditional existence problem is open.** This library formalizes partial results in a specified function algebra. No theorem asserts `OWF.ExistsOWF` without a hypothesis. Read the thirteen-page paper in `paper/report.pdf`.

## Main checkpoint result

`OWF.Univ.divergence_iff` reduces the existence question in this model to the divergence of a specified computable sequence. `OWF.Univ.threshold n` tries the simulator exponents 0 through n. It returns the first exponent yielding strictly more than half of all successful trials or n+1 if there is none. Both `OWF.Univ.universal` and `OWF.Univ.threshold` are executable definitions with no axiom dependencies. Exhaustive evaluation is impractical outside tiny examples.

The equivalence is proved. Divergence is open. `OWF.Univ.eventually_above_two` uses the encoding of inputs. See `OWF.Univ.finite_clock_control` for an easy function defeating any prescribed finite initial set of those tests.

## Reproduction

Install Lean 4.19.0 with its bundled Lake, or run via elan with the supplied `lean-toolchain`. The project has no external Lean dependencies. From this directory run

```sh
./verify.sh
```

Equivalently run `lake build` and `lake env lean Audit.lean`. The audit prints definitions and axiom lists and checks all theorem declarations from the OWF modules, including private and generated theorem declarations, against a three-axiom allowlist. The script additionally checks the sources for placeholder and bypass tokens. The recorded output is in `verify.log`. This is an audit of the dependencies of theorems, not a validation of the model against another formalism.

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

## Limits

* `Poly.work_bound` certifies polynomial structural charge. There is no checked comparison here with an external Turing-machine model.
* `hardMap` is computable and secure in the model. Its self-inverse property makes `Poly hardMap` impossible. Exhaustive evaluation is impractical even at modest lengths.
* `Oracle.oracle_boundary` quantifies over lists of attacks before choosing the oracle. Its witness is provably outside the polynomial algebra.
* `Windows.bounded_iff` is an equivalence. Only the version without a uniform bound on code indices has been established unconditionally.

See `RESEARCH.md` for the resumable state and `LITERATURE.md` for the external sources. No code from the external Lean projects is required.
