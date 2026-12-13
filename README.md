# One-way functions and the uniformity gap

Research checkpoint, 12 December 2026. **The unconditional existence problem is open.** This library formalizes partial results in a specified function algebra. No theorem asserts `OWF.ExistsOWF` without a hypothesis. Read the eight-page paper in `paper/report.pdf`.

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

## Limits

* `Poly.work_bound` certifies polynomial structural charge. There is no checked comparison here with an external Turing-machine model.
* `hardMap` is computable and secure in the model. Its self-inverse property makes `Poly hardMap` impossible. Exhaustive evaluation is impractical even at modest lengths.
* `Oracle.oracle_boundary` quantifies over lists of attacks before choosing the oracle. Its witness is provably outside the polynomial algebra.
* `Windows.bounded_iff` is an equivalence. Only the version without a uniform bound on code indices has been established unconditionally.

See `RESEARCH.md` for the resumable state and `LITERATURE.md` for the external sources. No code from the external Lean projects is required.
