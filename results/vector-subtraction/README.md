# Vector subtraction games

[Papers](papers/README.md) · [Formal verification](VERIFICATION.md)

## Sharp periodicity in T(2, 4m+1)

[Second edition](papers/sharp-periodicity/v2/README.md) · [First edition](papers/sharp-periodicity/v1/README.md)

For $m\ge1$, put $L=2m+1$ and $b=4m+1$. From a position $(x,y)$ in the nonnegative quadrant, subtract $(2,b)$, $(b,2)$ or $(b+2,b+2)$, staying in the quadrant. Let $G$ be the Sprague–Grundy function. Write

$$
p=4b+2,\quad r=b(b+1)+4,\quad q=p+r,\quad s=b-2,\quad W=r-p=(b-1)s.
$$

| Equality | Exact domain of the uniform assertion |
|---|---|
| $G(x+p,y+r)=G(x,y)$ for all $y-x\ge E$ | $E\ge2$ |
| $G(x+q,y+q)=G(x,y)$ for all $x\ge X_0$ and $0\le y-x\le D$ | $X_0\ge\tau(D)$ |

Every nonnegative integer cap $D$ is allowed. We have $\tau(0)=0$. For $D>0$, let $ks<D\le(k+1)s$. If $k=0$, set $n=a=0$. Otherwise write $k=n(b-1)+a$ with $1\le a\le b-1$. Then

$$
\tau(D)=np+2a+(b+2)c(a),\qquad
c(a)=\begin{cases}
0 & a=0,\\
1 & 1\le a<L-1,\\
2 & L-1\le a\le b-1.
\end{cases}
$$

Thus $\tau(D+W)=\tau(D)+p$ for $D>0$. At $D=W+1$, the exact threshold is $p$, a whole period earlier than the bound $p+q$ in the $a=2$ case of [Chakrawar’s Conjecture 3](https://hexagonmath.org/pdf/2611.01142v1). The result concerns these two shifts. It leaves the shortest vectors open.

For $b=5$, $q=56$ and $W=12$. The diagonal threshold jumps from 0 to 9 at $D=4$, reaches 22 at $D=13$ and rises to 31 at $D=16$.

## Check and use the proof

Use the pinned [Lean 4.19.0](lean-toolchain) and Python 3.10 or later. There are no Lake package dependencies. From this directory run

```sh
make check
make replay
```

The first command builds the proof and runs examples, negative controls, counts, two exhaustive checks of contractions and direct computations in physical coordinates. The second command verifies the transitive proof dependencies in a fresh kernel environment over Init and Std. Python supplies no premises to Lean. See [VERIFICATION.md](VERIFICATION.md) for the exact scope.

```lean
import GrundyPeriodicity
open Grundy

example (G : Nat → Nat → Nat) (hG : IsSG 5 G) (x₀ : Nat) :
    (∀ x y, x₀ ≤ x → x ≤ y → y ≤ x+16 → G (x+56) (y+56) = G x y) ↔ 31 ≤ x₀ :=
  diagonal_thresholds 1 (by decide) G hG 16 x₀
```

| Declaration in the Grundy namespace | Meaning |
|---|---|
| `diagonal_thresholds`, `diagonalStart`, `diagonalStart_period` | The exact threshold for every band, its formula and its law under an increase by $W$ |
| `periodicity_nat`, `sharpness_nat`, `thresholds` | The two periods on the original band, four explicit failures and the two threshold equivalences |
| `periodicity`, `sharpness`, `conjecture3_a2` | Corresponding results for the integer recursion, including the conjectured bounds |
| `sg_isSG`, `sg_unique` | The recursion satisfies the game specification and determines the unique function |
| `two_edges` | Two tests on a finite square imply both global comparisons in move coordinates |
| `contraction`, `insertion`, `gap_six_all` | The inverse gap rules and their sharpness at every stated odd size, via `import GrundyInsertion` |

## Proof map

1. [Game.lean](Game.lean) and [NatGame.lean](NatGame.lean) connect the recursion to the mex characterization on legal moves. [Coordinates.lean](Coordinates.lean) represents a point as $(X,Y)+i(2,b)+j(b,2)$ with $0\le X,Y<b$.
2. [Global.lean](Global.lean) proves two boundary tests suffice. At equal translated index sums it takes the diagonal comparison first. [Bands.lean](Bands.lean) finds the exact threshold on each step of the first period and carries successes and failures to all widths.
3. [Geometry.lean](Geometry.lean), [Cuts.lean](Cuts.lean) and [Insertion.lean](Insertion.lean) show that any free interval of length nine contracts by two on odd boards $L\ge43$. Inversion allows insertion in length seven at $L\ge41$. [GrundyInsertion.lean](GrundyInsertion.lean) proves the counterexample family for shorter gaps.
4. [Transfer.lean](Transfer.lean) and [Sharpness.lean](Sharpness.lean) use the gap rules to propagate both positive tests and all failures. [WindowBase.lean](WindowBase.lean) and [Base.lean](Base.lean) discharge the finite inputs over 21 boards.
5. [GrundyPeriodicity.lean](GrundyPeriodicity.lean) states the unconditional results. [Example.lean](Example.lean) gives examples inside and beyond the finite base.

The earlier three-strip theorem `reduceD` remains available in [Reduction.lean](Reduction.lean) for the first edition. Replay rejects any dependence on it in the second edition's proof.
