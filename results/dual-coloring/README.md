# Dual Coloring

Can a simple graph on $n$ vertices be colored with at most $n-k$ colors? We give a classical randomized algorithm for all $0\le k\le n$.

[Papers and editions](papers/README.md) · [Verification scope](VERIFICATION.md)

## Main result

[DualColoring.Uniform.Bounded.word_ram_trial](DualColoring/BoundedStandard.lean) proves a uniform classical randomized $O^*(2^k)$ bound on a word RAM. A fixed preliminary program computes the sampling width from $n$. A fixed decision program starts from the dimensions, the adjacency matrix and $n^2$ independent uniform samples. Lean proves that for one constant $D$ the total step budget including the random bits is at most

$$
(n+2)^D 2^k,
\qquad
\text{with at most } k+D(\lfloor\log_2(n+2)\rfloor+1)+3 \text{ bits per word}.
$$

The bound covers addresses, scalar memory and intermediate arithmetic. Every no-instance is rejected. On a yes-instance the rejection probability is strictly below $1/128$. The implementation uses a finite word-addressed heap and computes the binary logarithm by repeatedly dividing a word by two.

[Verification scope](VERIFICATION.md) describes the word instructions, the random-tape convention, the control stack and the transition count. The [v1 theorem](DualColoring/MachineTheorem.lean) on exact natural arithmetic and the v1 paper remain unchanged.

## Why the exponent is $k$

Take the complement after degree deletion. Give the largest vertex of each clique a free role. Each other vertex contributes a square-zero linear form. In characteristic two, selecting a vertex cancels its previous root factor. The coefficient of degree equal to the required saving detects a partition. Different partitions have distinct tag supports.

A local change of coordinates places earlier neighbors on distinct generators. Applying the simultaneous substitution to a single table handles all clique choices. The [language](DualColoring/BoundedBase.lean) permits a polynomial number of dense passes. Each dense pass has a polynomial body, and earlier tables are reused by handle.

## Reproduction

Use Lean 4.26.0 and Python 3.10 or newer with assertions enabled. The proof uses the Lean standard library. ChatGPT and Codex did most of the research, formalization, experiments and writing under the direction of Nikita Miropolskiy.

```sh
make lean
make check
make replay
```

The [word-machine tests](DualColoring/BoundedExamples.lean) exercise overflow, nested allocation and mask order on small words. The [v1 machine examples](DualColoring/MachineExamples.lean) check exact first halting times for small programs. The full existence proof does not require extracting its witness. The [numeric trials](Examples.lean) also exercise the compact and recursive arithmetic implementations, which avoid building the largest field tables.

## Running the reference solver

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

Run `make core` for the four checks. The `make check` target also builds the Lean project and runs the direct and historical root tests. Use `make lifted` for the larger comparison with the [lifted substitution](scripts/lifted_bases.py). See [verification scope](VERIFICATION.md).
