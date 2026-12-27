# Vector subtraction games

[Papers](papers/README.md) · [Formal verification](VERIFICATION.md)

## Sharp periodicity in T(2, 4m+1)

For every integer $m\ge 1$, write $b=4m+1$. A move in the nonnegative quadrant subtracts $(2,b)$, $(b,2)$ or $(b+2,b+2)$. Let $G$ be its Sprague–Grundy function and put

$$
p=4b+2,\qquad r=b(b+1)+4,\qquad q=p+r.
$$

| Identity | Domain |
|---|---|
| $G(x+p,y+r)=G(x,y)$ | $y\ge x+2$ |
| $G(x+q,y+q)=G(x,y)$ | $x\ge p$ and $0\le y-x<r-p+2$ |

This proves the $a=2$ case of Conjecture 3 in [Chakrawar, Hexagon 2611.01142v1](https://hexagonmath.org/pdf/2611.01142v1). The second identity there starts at $p+q$. Here it already starts at $p$.

Both lower bounds are necessary for these shifts, with the width of the second band fixed. For $z=(b+2)(2m+1)+b-1$, the first shift changes the value at $(z,z+1)$ from 1 to 3. The second changes the value at $(p-1,r)$ from 2 to 3. We make no claim about the shortest shift vectors.

## Check the proof

Use the version in [lean-toolchain](lean-toolchain), Lean 4.19.0. Lake has no external package dependencies. The following commands run from the topic directory.

```sh
lake build
make check
make replay
```

The build generates and checks all finite witnesses locally. There is no download of tables. The second command also runs the usage examples, five negative controls and a count of the test domain. The last command independently replays the entire proof closure over Init and Std in a separate process. The [verification guide](VERIFICATION.md) describes the trust boundary, cost and scope. Python 3 is used only for the independent counts. To see them without building Lean, run `make quick`.

## Use the result

```lean
import GrundyPeriodicity
open Grundy

example (G : Nat → Nat → Nat) (hG : IsSG 101 G) (x y : Nat) (h : x+2 ≤ y) :
    G (x+406) (y+10306) = G x y :=
  (periodicity_nat 25 (by decide) G hG).1 x y h
```

| Declaration in the Grundy namespace | Meaning |
|---|---|
| `periodicity_nat` | Both shifts for every function satisfying the mex characterization on natural coordinates |
| `periodicity` | The corresponding identities for the explicit recursion on integer coordinates |
| `conjecture3_a2` | Consequence with the original bound $p+q$ |
| `sharpness_nat`, `sharpness` | Four boundary values in the two formulations |
| `thresholds` | Necessary and sufficient lower bounds for these shifts |
| `sg_isSG`, `sg_unique` | The explicit recursion satisfies the game specification and determines the unique function |
| `insertion`, `gap_six` | Insertion lemma and failure at gap six, available via `import GrundyInsertion` |

The main statements are in [GrundyPeriodicity.lean](GrundyPeriodicity.lean). [Example.lean](Example.lean) demonstrates the first size and a case beyond the finite window base.

## Proof map

1. Set $L=2m+1$ and express each position as $(X,Y)+i(2,b)+j(b,2)$ with $0\le X,Y<b$. In these coordinates each move decreases one or both indices by one. [Coordinates.lean](Coordinates.lean) proves coverage and bounds. [Game.lean](Game.lean) and [NatGame.lean](NatGame.lean) link the recursion to the mex property on legal moves.
2. In [Boxes.lean](Boxes.lean) the finite window has $-10\le i,j<\max(6L,4L+10)$. The shifts in index coordinates are $(2L,2)$ and $(2L+2,2L+2)$. [WindowBase.lean](WindowBase.lean) establishes both identities there, and the sharpness witnesses, for $m=1,\ldots,24$.
3. To enlarge a board by two, record the marks $L-\lfloor X/2\rfloor$, $L-\lfloor Y/2\rfloor$ and the residues of the two indices modulo $L$, using zero for negative indices. Inserting in an interval of length seven with no interior mark preserves the value. [Insertion.lean](Insertion.lean) proves the induction on size and on the rank of a position. [Base.lean](Base.lean) verifies the starting step $49\to51$.
4. [Transport.lean](Transport.lean) and [Transfer.lean](Transfer.lean) remove two slots from a longer free interval so both positions of each comparison fit the same insertion. Five intervals of length eleven with disjoint integer interiors suffice for four marks. [Sharpness.lean](Sharpness.lean) transports the four witnesses.
5. [Reduction.lean](Reduction.lean) proves the specialization of Chakrawar's Theorem 12 to $a=D=2$ and $X_0=p$ for the explicit recursion. [Global.lean](Global.lean) proves its three hypotheses. [Core.lean](Core.lean) assembles the mathematical implications. The main module supplies the checked bases.

The reduction and natural-coordinate interface can be compared with the author's [ThreeReduceD.lean](https://github.com/ChakrawarShubham/leaper-subtraction-games-lean/blob/8288c79f97f5d23dcd1bed6519f38bd6ecc74734/lean/src/ThreeReduceD.lean) and [ThreeDefs.lean](https://github.com/ChakrawarShubham/leaper-subtraction-games-lean/blob/8288c79f97f5d23dcd1bed6519f38bd6ecc74734/lean/src/ThreeDefs.lean). The proof is self-contained over the Lean distribution.
