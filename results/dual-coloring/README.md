# Dual Coloring

Can a simple graph on $n$ vertices be colored with at most $n-k$ colors? We give a classical randomized algorithm for all $0\le k\le n$.

[Papers and editions](papers/square-zero-substitution/README.md) · [Verification scope](VERIFICATION.md)

## Constructing a coloring

[DualColoring.Direct.constructive](DualColoring/DirectTheorem.lean) proves that one trial returns failure or a proper coloring using at most $n-k$ colors. The result is a finite list of vertex and color pairs. Its keys permute the given vertices. Every no-instance returns failure, and the probability of failure on a yes-instance is strictly below $1/128$.

With $\ell=1+\lfloor\log_2(k+1)\rfloor$, the program uses at most $k(8+3\ell)$ independent fair bits. Its graph and table work, including reconstruction and verification, is at most

$$
30000(n+1)^3 + 10^{13}(k+1)^7\ell^3 2^k .
$$

[Direct.execute](DualColoring/DirectTheorem.lean) accepts an input graph and a Boolean tape. [Examples](Examples.lean) runs the program on concrete graphs and checks the output and budget. The [verification scope](VERIFICATION.md) describes the charges for the ranked multiplier, coding, graph passes and scalar arithmetic. The theorem concerns these charges. The earlier decision theorem below concerns a machine with bounded words.

## Bounded-word decision theorem

[DualColoring.Uniform.Bounded.word_ram_trial](DualColoring/BoundedStandard.lean) proves a uniform classical randomized $O^*(2^k)$ bound on a word RAM. A fixed preliminary program computes the sampling width from $n$. A fixed decision program starts from the dimensions, the adjacency matrix and $n^2$ independent uniform samples. Lean proves that for one constant $D$ the total step budget including the random bits is at most

$$
(n+2)^D 2^k,
\qquad
\text{with at most } k+D(\lfloor\log_2(n+2)\rfloor+1)+3 \text{ bits per word}.
$$

The bound covers addresses, scalar memory and intermediate arithmetic. Every no-instance is rejected. On a yes-instance the rejection probability is strictly below $1/128$. The implementation uses a finite word-addressed heap and computes the binary logarithm by repeatedly dividing a word by two.

[Verification scope](VERIFICATION.md) describes the word instructions, the random-tape convention, the control stack and the transition count. The [first theorem](DualColoring/MachineTheorem.lean) uses exact natural arithmetic. See the [edition history](papers/square-zero-substitution/README.md) for the manuscripts.

## Why the exponent is $k$

Take the complement after degree deletion. Give the largest vertex of each clique a free role. Each other vertex contributes a square-zero linear form. In characteristic two, selecting a vertex cancels its previous root factor. The coefficient of degree equal to the required saving detects a partition. Different partitions have distinct tag supports.

The constructive algorithm puts edge weights in the input table. [Direct coordinate changes](DualColoring/DirectChange.lean) send the local generators to the required linear forms times their root factors. The [pivot identity](DualColoring/DirectPivot.lean) follows from a monic polynomial with known roots. A [power sum](DualColoring/PowerScore.lean) for each numbered edge allows all weights to share the same few samples. During [recovery](DualColoring/DirectSelect.lean), one mask bit at a time determines the selected clique. The algorithm keeps every coefficient of the current product.

## Reproduction

Use Lean 4.37.1 and Python 3.10 or newer with assertions enabled. The proof uses the Lean standard library. ChatGPT and Codex did most of the research, formalization, experiments and writing under the direction of Nikita Miropolskiy.

```sh
make lean
make check
make replay
```

The [word-machine tests](DualColoring/BoundedExamples.lean) exercise overflow, nested allocation and mask order on small words. The [v1 machine examples](DualColoring/MachineExamples.lean) check exact first halting times for small programs. The full existence proof does not require extracting its witness. The [numeric trials](Examples.lean) also exercise the compact and recursive arithmetic implementations, which avoid building the largest field tables.

## Earlier Python solvers

The [minimal solver](scripts/minimal.py) and the [solver with a matching kernel](scripts/local_bases.py) both read the original graph, starting with `n m k` followed by $m$ zero-based edges. The 5-cycle needs three colors, so the following example with $k=2$ should return `YES` with high probability.

```sh
python3 scripts/minimal.py <<'INPUT'
5 5 2
0 1
1 2
2 3
3 4
4 0
INPUT
```

Run `make core` for the four checks. The `make check` target also builds the Lean project and runs the local-basis and root tests. Use `make lifted` for the larger comparison with the [lifted substitution](scripts/lifted_bases.py). See [verification scope](VERIFICATION.md).
