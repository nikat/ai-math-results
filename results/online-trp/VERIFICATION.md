# Verification of the online traveling repairperson bound

## Statement

[OnlineTRP.online_competitive](lean/OnlineTRP.lean) proves the bound 3,376,866 / 1,000,000 for the specified deterministic rule. Inputs are finite sets of distinguishable labels, with positive weights and nonnegative release dates. The label type is fixed and may be infinite. Data on unused labels can be extended arbitrarily subject to those sign conditions. The theorem allows pseudometrics, which include all metrics.

## Model and proof

| Module | Role |
| --- | --- |
| [Routes](lean/OnlineTRP/Routes.lean) | Server assignments and appointment times. A finite family contains a minimizer of every nondecreasing separable objective. Classical choice on masked data fixes ties. |
| [Cut](lean/OnlineTRP/Cut.lean) | The least maximum of the score is attained among finitely many knots. |
| [Execution](lean/OnlineTRP/Execution.lean) | Active requests, phase transition, offline comparison and feasible concatenation through the depot. |
| [Online](lean/OnlineTRP/Online.lean) and [Prefix](lean/OnlineTRP/Prefix.lean) | Identical released data imply identical plans at departure and identical executed prefixes at the checkpoint. All marks are witnessed visits. |
| [Phase](lean/OnlineTRP/Phase.lean) and [Accounting](lean/OnlineTRP/Accounting.lean) | Pointwise credit inequalities, followed by the weighted sum in absolute time units. |
| [Average](lean/OnlineTRP/Average.lean) | A finite probability law with two cumulative moments guarantees a nonnegative score. |
| [Discretize](lean/OnlineTRP/Discretize.lean) and [Normalize](lean/OnlineTRP/Normalize.lean) | Exact matching at finitely many thresholds, including the debt breakpoints. |
| [Initial](lean/OnlineTRP/Initial.lean), [Extend](lean/OnlineTRP/Extend.lean) and [Numerical](lean/OnlineTRP/Numerical.lean) | The two exponential pieces, logarithmic extensions and all rational bounds, proving the distributional premise. |
| [Competitive](lean/OnlineTRP/Competitive.lean) | The rising clock forces finite completion. The assignment cost is bounded against every feasible comparator. |

The travel model represents motion by appointments with the metric time inequalities. The common prefix may be retraced on an unfinished edge. Later stops return directly from marked locations. Positions inside edges are implicit. The main theorem bounds the mark cost unconditionally and also bounds the first post-release service time for any visit record containing the executed appointments. This includes earlier incidental service. There is no efficiency claim or executable routing implementation.

## Reproduction

The toolchain and the Lake manifest pin Lean and Mathlib. Run `lake exe cache get` once, then `make check` to build the Lean library and run the independent rational checks. The root module prints the axioms of the main theorem and the cutoff-law theorem.

The [generator](scripts/generate.py) uses decimal arithmetic to propose rational witnesses. Lean validates each bound on real functions. The [independent check](scripts/check_slopes.py) uses fractions and the odd-power series for the logarithm to verify the paper's printed numbers. Run `make quick` for those checks or `make replay` to regenerate the Lean certificate in a temporary directory and compare it byte for byte. Neither Python computation is an assumption of the proof.
