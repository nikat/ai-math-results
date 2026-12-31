# Verification scope

Run `make replay` with Lean 4.37.1. Lake builds both `MSSC` and `MSSCRates`. The latter uses Mathlib at the revision in [lakefile.toml](lakefile.toml). [ProjectAudit](lean/ProjectAudit.lean) rejects project axioms and checks that all imported project theorems use at most `propext`, `Classical.choice` and `Quot.sound`. The test uses the module that defines each declaration, so it includes private theorems. Run `make verify` for both Lean and Python checks.

The machine in [Machine.lean](lean/MSSC/Machine.lean) has finitely many instructions in a list. Execution is deterministic, missing instructions halt, indirect addresses are truncated to natural numbers and division follows Lean's integer division. The inputs and output have separate initial address ranges. One program and two constants must work for every input. Time charges the square of the running maximum width per instruction. Space charges that width times the high-water mark in cells, including input and output.

- `MSSC.referenceConvolution` is unconditional for arbitrary signed tables. The reference scans all masks for every output. A two-bit test checks the four values 1, −5, −4 and −10.
- `MSSC.certified_eq_reference` establishes equality of the recovered output with the reference given legal occurrences, coverage of winners, zero residual sums and accurate tag flags. Cells are logical witnesses. Their presence in the specification imposes no requirement to materialize them.
- `MSSC.Mask.mixed_row_recovered` treats binary shifts as linear maps. It proves a reindexing, subtraction of moving contributions and exact division by the kernel multiplicity. Generating the moving contributions efficiently is a separate obligation.
- `MSSC.Tensor.allPowersWithCap` constructs exact decompositions from a supplied positive block and all shorter remainders. It does not find a block meeting a target budget.
- `MSSC.Profile.diskChecked` and `budgetChecked` verify the padded triangle and budget in integer bit counts. The Python checker separately tests the log dimension bounds against the padded lengths. Given the external input `MSSC.Profile.RankInput` and a direct one-copy plan, `MSSC.Profile.uniformBlock` proves a single block suffices at all powers. The rank input is an explicit hypothesis.
- `MSSC.absorb` converts two binary exponent caps plus a bounded loss into exact integer inequalities for 2.79823 and 2.588. The integer power comparisons use kernel reduction.
- `MSSC.main_of_backend` proves `MSSC.MixedBackend → MSSC.MainClaim`. Both endpoints are definitions of propositions. No proof of either endpoint is supplied. The masks and tensor lemmas are independent components, outside the dependency graph of the implication.

## Signed inputs and seven time and space bounds

[PackTargets](lean/MSSC/PackTargets.lean) defines the exact rational bases, the list of seven designs and the proposition `MSSC.Edition2.Claim`. Each design has its own finite program, constant and exponent, fixed before the dimension, bit width and tables are supplied. It must halt in the RAM model, write the full convolution and satisfy both cost inequalities with the same polynomial factor.

The [main theorem](lean/MSSC/ProfileTapeClaim.lean) is `MSSC.Edition2.signed_bounds`. The corollaries `first_bound` and `seventh_bound` select the fastest and the smallest-space designs in the list. The proof uses neither a rank estimate from outside the project nor an assumed counting program.

| Part of the proof | Entry point |
| --- | --- |
| Exact integral rectangle formulas, including coefficient extraction | [PackIntegral](lean/MSSC/PackIntegral.lean) |
| Walsh frequency groups and scaling | [PackWalshPlan](lean/MSSC/PackWalshPlan.lean) |
| Uniform rate estimates and choice of a fixed kernel | [ProfileRateRoom](lean/MSSC/ProfileRateRoom.lean) and [PackFixedKernel](lean/MSSC/PackFixedKernel.lean) |
| Deterministic selection and correction for one order | [PackSingle](lean/MSSC/PackSingle.lean) and [PackDispatchUniformRun](lean/MSSC/PackDispatchUniformRun.lean) |
| Complete list of orders and loop over sorted profiles | [PackDispatchOneWorker](lean/MSSC/PackDispatchOneWorker.lean) and [ProfileTapeBank](lean/MSSC/ProfileTapeBank.lean) |
| Bit refinement and full cost from signed inputs | [PackTapeResult](lean/MSSC/PackTapeResult.lean) and [ProfileTapeMiddle](lean/MSSC/ProfileTapeMiddle.lean) |

The rational [profile checker](scripts/check_rates.py) uses only Python's standard library. It recomputes all seven pairs using outward bounds for logarithms. The Lean proofs use integer and real inequalities independently of this script.

## First edition

The Lean formalization of [MSSC v1](papers/mixed-blocks/v1/README.md) is partial. Run commands from this directory. The formal and numerical checks have separate scopes.

[Audit.lean](lean/Audit.lean) prints the first edition's major statements and their axiom dependencies. [Smoke.lean](lean/Smoke.lean) runs the signed examples.

### What the filter implementation proves

- [Filter](lean/MSSC/Filter.lean) and [Primes](lean/MSSC/Primes.lean) prove the signed no-false-negative lemma, the short-arc implication, the collision bound and supply of primes. For nonzero residual of magnitude below $2^B$ and $p>0$, the computed list has $Bp$ distinct primes in $[p,64(Bp)^2]$. Uniform prime selection followed by a uniform multiplier retains that residual with probability at most $6/p$. The proof uses cleared integer inequalities.
- [Select](lean/MSSC/Select.lean) uses each distinct prime and multiplier pair once in a deterministic scan. The common product of all moduli occurs only in the proof. The weighted minimum, tolerance of a constant score offset and safe rejection criterion are proved. A list of surviving nonzero events loses a factor of at least $2^{\sum b_i}$ in total weight for moduli parameters $p_i=8\cdot2^{b_i}$.
- [Greedy](lean/MSSC/Greedy.lean) proves this shrinkage from actual observed counts on a list of genuine occurrences. A group rejected by the first moment is retried with all its original candidates. At most half the groups stay open after each round. `MSSC.Greedy.complete` proves there are no unresolved groups after the prescribed rounds. `MSSC.Greedy.convolution` applies to any legal complete cover, including repeated occurrences. `MSSC.Greedy.compute_correct` instantiates a cover by enumeration and proves equality to the independent reference on every bounded signed input.
- [Pipeline](lean/MSSC/Pipeline.lean) handles cells crossing several output indices, builds flags causally and proves `MSSC.Mixed.certificate_iff`. Thus the existence of logical certificates is equivalent to correctness of the output, for bounded inputs. [Smoke](lean/Smoke.lean) tests the two-bit example and a one-bit signed instance using generated primes and adaptive coordinates.

### Boundary of the RAM proof

[Records](lean/MSSC/Records.lean) packs three values per output from the verified list algorithm. `MSSC.RAM.filtered_output` proves correctness for those records and the [19-instruction suffix](lean/MSSC/OutputLoop.lean). From a prepared state at width $w$, the loop halts for the first time after $18\cdot2^n+1$ instructions, charging $(18\cdot2^n+1)w^2$ additional time without changing the high-water mark or width. The packed state is constructed by a Lean function. Its preparation is **outside** that RAM charge.

- `MSSC.RAM.direct_iff_backend` removes flag and cell witnesses from the implementation statement without changing any cost constants.
- `MSSC.Schedule.scheduleCaps` combines phase bounds with sublinear losses. The file proves the required limit properties for fixed multiples of $(\lfloor\sqrt n\rfloor+1)(\lfloor\log_2 n\rfloor+1)$ and $\lfloor n/\lfloor\log_2(n+2)\rfloor\rfloor+1$, with Lean's natural-number convention at zero.
- `MSSC.RAM.backend_of_producer` links a program meeting `MSSC.RAM.Producer` to the verified loop, charges the suffix, converts counts to bit costs and concludes `MSSC.MixedBackend`. The premise demands one program starting at the actual input state. It must reach the loop entry with the required records and registers, polynomial word width, a subexponential phase-count overhead and proven per-phase bounds. This premise remains open.
- `MSSC.Tensor.apply_profile` connects a supplied rank hypothesis to exact list contraction and bounds the number of transformed products. Its expansion is unsuitable as a fast evaluator by itself. Fast application of the linear maps, the complete row corrections, the mixed cover, the external integer rank estimate and the numerical phase bounds remain outside the program proof.

### Finite checks

- `make quick` runs [check_mixed.py](scripts/check_mixed.py). Its first profile supplies the numerical certificate for the proposed bounds.
- `make check` includes [check_constants.py](scripts/check_constants.py) and [check_power_decomposition.py](scripts/check_power_decomposition.py). The latter tests congruence systems, tensor coefficients, signed contractions and numerical budgets for the large formats. These examples cover small powers. No finite large-format decomposition meeting the proposed time bound has been exhibited.
