# Min-sum subset convolution

[MSSC v1](papers/mixed-blocks/v1/README.md) studies deterministic algorithms for exact min-sum subset convolution on signed binary inputs. Lean verifies a filter that enumerates occurrences and a RAM program for the final output loop. The proposed uniform time and space bounds depend on an efficient record producer, which remains open in Lean.

[Verification scope](VERIFICATION.md)

OpenAI ChatGPT and Codex did most of the research and formalization under the direction of Nikita Miropolskiy.

## Formal development

Run `make replay` with Lean 4.37.1. The project uses the standard library only. [Machine.lean](lean/MSSC/Machine.lean) defines the finite program model, the end-to-end proposition `MSSC.MainClaim`, the remaining obligation `MSSC.MixedBackend` and the proved implication `MSSC.main_of_backend`. [Greedy.lean](lean/MSSC/Greedy.lean) constructs the coordinate choices from the observed counts, closes all cells and gives a correct algorithm for signed inputs. It enumerates the candidates. [Producer.lean](lean/MSSC/Producer.lean) proves that preparing the three last-round values per output within the phase budgets would suffice for the fast claim. The proof of efficient preparation is still open.

| Checked result | Source |
| --- | --- |
| Generated prime list and filter collision bound | [Primes](lean/MSSC/Primes.lean) · [Filter](lean/MSSC/Filter.lean) |
| Deterministic weighted selection and closure | [Select](lean/MSSC/Select.lean) · [Cells](lean/MSSC/Cells.lean) |
| Projection to original outputs and automatic certificates | [Pipeline](lean/MSSC/Pipeline.lean) |
| Tensor evaluation and transposes for integral lists | [Apply](lean/MSSC/Apply.lean) |
| Whole-table output program, packing and interface | [Decoder](lean/MSSC/Decoder.lean) · [Output loop](lean/MSSC/OutputLoop.lean) · [Records](lean/MSSC/Records.lean) |
| Phase budgets and bit costs | [Schedule](lean/MSSC/Schedule.lean) · [Bridge](lean/MSSC/Bridge.lean) |
| Signed prefix minima with ties | [Digits](lean/MSSC/Digits.lean) |
| Cell certificates give the entire convolution | [Convolution](lean/MSSC/Convolution.lean) |
| Executable reference and uniqueness | [Reference](lean/MSSC/Reference.lean) |
| Mask translations and exact stationary multiplicities | [Rows](lean/MSSC/Rows.lean) |
| Rank identities for all powers from a supplied block | [Powers](lean/MSSC/Powers.lean) |
| Padded disk inequality and conditional fixed block | [Profile](lean/MSSC/Profile.lean) |
| Integer conversion to the time and space bases | [Cost](lean/MSSC/Cost.lean) |

## Numerical checks

Run `make quick` to check the mixed profile with rational arithmetic. Run `make check` to include the smaller profile and finite tests of the tensor construction. The scripts use Python 3.10 or newer and its standard library. Run `make verify` for both the Lean and Python checks.
