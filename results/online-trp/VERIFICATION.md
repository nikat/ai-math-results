# Verification of the online traveling repairperson bound

## Statement

[OnlineTRP.online_competitive](lean/OnlineTRP.lean) proves the bound 33,768,656 / 10,000,000 for the specified deterministic rule. Inputs are finite sets of distinguishable labels, with positive weights and nonnegative release dates. The label type is fixed and may be infinite. Data on unused labels can be extended arbitrarily subject to those sign conditions. The theorem allows pseudometrics, which include all metrics.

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
| [Initial](lean/OnlineTRP/Initial.lean), [Extend](lean/OnlineTRP/Extend.lean), [Polynomial](lean/OnlineTRP/Polynomial.lean) and [Numerical](lean/OnlineTRP/Numerical.lean) | Exponential, logarithmic and polynomial moments with exact bounds for the finite-law construction. |
| [Competitive](lean/OnlineTRP/Competitive.lean) | The rising clock forces finite completion. The assignment cost is bounded against every feasible comparator. |

The travel model represents motion by appointments with the metric time inequalities. The common prefix may be retraced on an unfinished edge. Later stops return directly from marked locations. Positions inside edges are implicit. The main theorem bounds the mark cost unconditionally and also bounds the first post-release service time for any visit record containing the executed appointments. This includes earlier incidental service. There is no efficiency claim or executable routing implementation.

## Phase variables

All Lean terms in the phase calculation use absolute time units. At a positive phase start $H$, the two thresholds `mB` and `bB` are $BHm(d)$ and $H(1+B(m(d)-1))$ with normalized $d$. The objective subtracts the two capped values of $Bc$ and adds the first time minimum. This is exactly equation (3) multiplied by $H$. The cases $Bd\le B-1-V$ and $Bd\ge B-1-V$ use the two moment bounds separately. The finite law needs the second bound only for $z\ge s$.

## How the polynomial enters the theorem

The [initial interval](lean/OnlineTRP/Initial.lean) supplies the atom at 1/2 and two exponential pieces that meet at $s$. The generated [endpoint bounds](lean/OnlineTRP/Numerical.lean) extend the curve from $c_0$ to $z_0=1-2V/B$ with slope $B$ for the first moment. The proof splits this logarithm at $q=0.788$ to retain the two bounds used for fresh requests. At $z_0$ the debt threshold is exactly the location of the initial atom and its debt is zero.

On the final interval [Polynomial](lean/OnlineTRP/Polynomial.lean) defines the **increments** of the unnormalized moments. At the join $w=1-z$ equals $d=1-z_0$, so both increments vanish. For the quadratic $\Phi(w)=p+rw+tw^2$, the primitives $M$ and $N$ have derivatives $\Phi(w)$ and $(1-w)\Phi(w)$, respectively. Thus $B(N(d)-N(w))$ represents the increment of $L$. The lemma `Tail.L_eq` identifies it with the corrected quartic $BQ(z)$ in equation (11).

| Declaration in `OnlineTRP.Certificate` | Guarantee |
| --- | --- |
| `Tail.steps` | For every $z_0\le x<y\le1$, $\Delta F>0$ and $2x\Delta F<\Delta L\le2y\Delta F$. The proof expands at $y$ and factors out positive powers of $y-x$. |
| `Tail.debt_bound` | The true diagonal debt plus the increment of $L$ is at most $B(z-z_0)$ at every real $z$ in the interval. The bound uses the first exponential at $X(z)$ and `Real.exp_bound'` with $n=5$ and $0\le x\le1/40$. |
| `appendCurve`, `polynomial` | Both increments vanish at $z_0$. The global step property follows by [gluing the inequalities](lean/OnlineTRP/Discretize.lean). The first score constraint follows from $\Delta L\le B(z-z_0)$ and monotonicity of $F$. The debt bound preserves the second constraint. Earlier values, including $F(q)$ and $L(q)$, are unchanged. |
| `Tail.mass` | The certified starting mass 0.96892613987 plus the polynomial increment exceeds 1.00000000041. |
| [`laws_of_good`](lean/OnlineTRP/Normalize.lean) | Given a curve at 1 and a lower mass bound of at least 1, match both moments at $Z\cup\{1,q\}$ and the debt thresholds $X(Z\cup\{1\})$. Values below 1/2 vanish. Division by total mass preserves all three affine inequalities because their constant terms have the required signs. |
| `hasCutLaws` | Applies `laws_of_good` to `polynomial good2` using `Tail.mass`. [`metric_competitive`](lean/OnlineTRP/Competitive.lean) supplies this result to the phase proof. The root theorem then includes causality, execution and the bound for first visits. |

## Reproduction

The toolchain and Lake manifest pin Lean 4.37.1 and Mathlib. Run `lake exe cache get` once for prebuilt dependencies. From this topic directory run the following commands.

| Command | What it checks |
| --- | --- |
| `make quick` | [Exact fractions](scripts/check_polynomial.py) verify the printed bounds, the inequality at $q$, the quartic identity coefficient by coefficient, positivity and total mass. The logarithm check uses a separate odd-power series. |
| `make check` | Run the rational check, build the library and inspect the [compiled proof dependencies](scripts/check_route.lean). The same script checks the axiom lists, the unsplit logarithm bound in the paper, the printed coefficient ranges, the breakpoint and the slack inequality. |
| `make replay` | Run the [generator](scripts/generate.py) in a temporary directory and compare `Numerical.lean` byte for byte. Decimal arithmetic only proposes the initial rational witnesses. |
| `make compare` | Run the new rational check and the [unchanged check of Table 1 in v1](scripts/check_slopes.py). The eight slopes have no role in the current Lean proof. |

For an additional check, `make audit` exports the two theorem proofs with their dependencies to a temporary file. It runs the Lean kernel and the separate Lean4Lean checker on this same export. This optional target uses the `leanexport`, `leanchecker` and `lean4lean` binaries from the toolchain. Using the export avoids reading compiled modules with a checker built for a different Lean version. To replay the whole imported environment from scratch, run `lake env leanchecker --fresh OnlineTRP`.

The Python programs are independent checks. Lean establishes the interval assertions and proves the theorem without assuming that a search or a separate numerical computation succeeded. The [v1 manuscript](papers/phase-cutoffs/v1/README.md) links to the first-edition proof. The second edition uses the polynomial construction described above.
