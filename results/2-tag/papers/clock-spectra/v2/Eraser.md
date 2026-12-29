# Deciding all three-letter XOR clocks with an eraser

28 December 2026. ChatGPT and Codex did most of the research work.

**Theorem.** Suppose $P_E=\varepsilon$ and $P_A,P_B$ are arbitrary finite words over $A,B,E$. The algorithm [eraser.py](eraser.py) determines the complete set of input-independent XOR masks of uniformly bounded initial words. There is no restriction on either production length or on the initial word. Additional empty productions are allowed.

We use the definitions in [ClockSpectra.md](ClockSpectra.md). On input $x$ the next word concatenates the productions at positions $x,x+2,\ldots$ counted from zero. The output is $x\oplus (|w|\bmod 2)$. Boundedness is uniform over time and inputs for each fixed initial word. A mask is the sequence of output flips, required to be identical for all inputs. Write $\delta=10^\infty$ and $\omega=1^\infty$. The eraser realizes $\delta$, so class I is absent and the first bit is free.

| Class | Full masks | Suffixes after dropping the first bit | Tables with both rule lengths at most 3 |
|---|---|---|---:|
| II | $a0^\infty$ | $0^\infty$ | 1062 |
| III | $ab0^\infty$ | $b0^\infty$ | 256 |
| IV | $ab^\infty$ | $b^\infty$ | 156 |
| V | $abc0^\infty$ | $bc0^\infty$ | 70 |
| VI | $abc^\infty$ | $bc^\infty$ | 52 |
| VII | $a(bc)^\infty$ | $(bc)^\infty$ | 4 |

The bits $a,b,c$ are independent. The last column counts labelled tables with a designated eraser. The 40 choices for each remaining rule include the empty word. The upper bounds below concern infinite streams. Shortest initial words are treated in [Costs.md](Costs.md).

## 1. The two production blocks

Let $R=g_{P_A}$ and $T=g_{P_B}$ act in order of application. The action of a word is the product of its letter actions. A preceding subword changes the local input bit for the next subword by its length parity. Each subword can therefore be driven by an arbitrary sequence of local inputs. A bounded word contains only individually bounded letters, and a letter reaching an unbounded letter is unbounded.

A suffix is realized exactly when some concatenation of production blocks is bounded and translates every input by that suffix. In one direction take a first section. Conversely replace each block index by two copies of the corresponding letter, so both sections give the same product. Concatenation adds the masks and taking sections drops bits. The empty product is allowed.

In a product of production blocks a token denotes the whole block, even when its action is trivial. The section of a token on input $x$ consists of the indices in stripe $x$ of its production, omitting $E$. Use the root flip of each token to update the local input for the next token. A profile records for each production its length parity and its two ordered stripes after dropping $E$. In a coupled pair both tokens are nonempty. Their number bounds physical length from below and the maximum production length times their number bounds it from above. Thus all tables with one profile agree on boundedness of these products and their actions.

First use the expectation pruning of [Recognition.md, Section 2](Recognition.md). It deletes all letters reaching a component of Perron root greater than two or a path between distinct components of root two. The eraser survives. If at most one other letter remains, use the single-letter test in [Triangular.md, Sections 2–3](Triangular.md). For strictly subcritical tables use [Recognition.md, Section 3](Recognition.md) and its 32 coupled checks. The one-copy character calculation is also given in [Triangular.md, Section 3.2](Triangular.md). When all production lengths are even the answer is II since every successor has even length and $E$ is available.

The remaining incidence matrix on $A,B$ is critical. A triangular pair, including disconnected letters, is fully treated in [Triangular.md](Triangular.md). We now handle all mutually dependent pairs.

## 2. A finite reduction for arbitrary eraser placements

Write the productive incidence matrix by rows as
$$
N=\begin{pmatrix}i&j\\ k&l\end{pmatrix}.
$$
Here $j,k>0$. A positive eigenvector of eigenvalue two implies $i,l\le1$ and $jk=(2-i)(2-l)$. This gives the five rows below up to exchange. For counts $s,t$ there are exactly $2(s+t+1)\binom{s+t}{s}$ profiles of a single production. Concatenate the two ordered stripes, choose a cut and choose a parity. Realize any choice by padding the shorter stripe with erasers on the right, interleaving and appending one final eraser if needed. The enumeration retains both orientations within a symmetric matrix.

| $(i,j,k,l)$ | Profiles | II | III | IV | V | VI | VII |
|---|---:|---:|---:|---:|---:|---:|---:|
| $(1,1,1,1)$ | 144 | 112 | 12 | 4 | 8 | 8 | 0 |
| $(1,1,2,0)$ | 72 | 60 | 10 | 2 | 0 | 0 | 0 |
| $(1,2,1,0)$ | 96 | 84 | 12 | 0 | 0 | 0 | 0 |
| $(0,1,4,0)$ | 40 | 32 | 2 | 0 | 4 | 0 | 2 |
| $(0,2,2,0)$ | 36 | 21 | 4 | 1 | 8 | 0 | 2 |
| Total | 388 | 309 | 40 | 7 | 20 | 8 | 4 |

## 3. Finite certificates for the coupled pairs

The proof uses exhaustive finite checks. The code and [check output](eraser_checks.txt) are part of this edition. Write $R=(L,U)_r$ for a token of flip $r$ with sections $L,U$. Write $1$ for the empty product in these formulas.

**Upper bound.** Compute the permutations of four-bit strings induced by $R,T$ recursively, using their sections at one lower depth. Starting from the identity, close under right multiplication by the two permutations. The group is finite and this closure has no cutoff. Keep the masks giving XOR permutations in the group. Repeatedly discard a mask if neither continuation of its last three bits by one more bit belongs to the set. Such a mask cannot start a translated product because every section is another product. In 247 profiles only zero survives, proving II. In the positive cases the surviving set agrees with a row of the suffix column above truncated to four bits. In each such row a prefix of three bits determines the fourth. Sliding the window therefore forces the entire suffix into that row.

**Lower bound.** Close pairs of a formal product and its prescribed residual mask under both inputs, checking the first flip on every pair. A finite closed set proves both translation and a uniform bound. Use the products
$$
R,\ T,\ RR,\ RT,\ TR,\ TT,\ RRTRRRTRT.
$$
In 79 profiles the certified masks span the upper bound. The last product matters for two profiles. [Costs.md](Costs.md) proves sharpness. In the code the limits on a proposed certificate can only cause the check to fail. Every positive decision requires a completed closure, and an unmatched profile stops the verification.

**Constant tails.** In ten further profiles the upper bound is $\{0,\omega\}$. For one of the two bits $c$, both generators send every eventually-$c$ input to an eventually-$c$ output. To verify this, close the set of all formal sections of the two generators. From each state follow the constant input $c$, require a repeated state and check that **every** output on the resulting cycle equals $c$. This test includes compound states reached by arbitrary prefixes. Products preserve the same set of inputs, so $\omega$ is impossible.

**Affine obstruction.** In eight profiles each token has one section $R$ and one $T$, and their first flips differ. Use the flip $v$ to name the current state. For constants $\eta,\theta$ the state update and output have the form
$$
v'=x+\eta v+\theta,\qquad y=x+v
$$
over $\mathbb F_2$. For two inputs to the same initial state the output difference is the input difference multiplied in formal series by
$$
\frac{1+(\eta+1)D}{1+\eta D},
$$
where $D$ is delay. This follows by subtracting the two recursions with initial state difference zero. The multiplier is $1+D$ or its inverse. A product with $n>0$ factors has the $n$th power as multiplier, which differs from one since $(1+D)^n$ has degree $n$. Every XOR translation must preserve differences. These profiles give II.

## 4. Explicit growth in the last 44 profiles

In this section growth refers to the number of formal production tokens. It rules out every nonempty bounded product by strong connectivity. The eraser alone leaves exactly II. The case names agree with the proof routes in the code. A token's active input selects its nonempty section when the other is empty. Swapping both input labels throughout corresponds to conjugation by bitwise complement.

**Double pair, 12 profiles.** Up to exchanging tokens, $R$ has flip zero and one active section $TT$. The token $T$ has flip one and its sections together contain exactly two $R$ tokens and nothing else. Thus $R\to TT\to RR$. Both blocks have zero flip and arbitrary powers repeat the doubling.

**Four copies, 10 profiles.** The token $R$ has a single active section $T$ and the sections of $T$ together contain four $R$ tokens. If their flips are $0,1$, select $RR\to TT\to R^4$. If their flips are $1,0$ in the matched profiles, the four copies occupy a single stripe. Select $RR\to T\to R^4$. In either case all intermediate blocks have zero flip and a power of the starting block is reachable from a single token.

**Identical pairs, four profiles.** Both tokens have flip one and their active sections are the same pair $C=RT$ or $TR$. Their active inputs are opposite. Choose the input activating both entries of $C$. Then $C\to CC$ with zero flip on $C$.

**Mixed pairs, four profiles.** Both tokens have flip one and their active inputs are opposite. Their active sections are $C=RT$ or $TR$ for $R$, and $J=RR$ for $T$. Choose the input activating both entries of $C$. It gives $C\to CJ$ or $JC$, and $J\to C$. Both blocks have zero flip. The number of blocks grows by the Fibonacci recurrence.

**Alternating powers, two profiles.** Up to complement,
$$
R=(T,R)_1,\qquad T=(RR,1)_1.
$$
Two consecutive zeros give
$$
R^{2m+j}\longrightarrow (TR)^m T^j\longrightarrow R^{3m+2j},\qquad j\in\{0,1\}.
$$
Every positive exponent increases.

**Two blocks, eight profiles.** The token $R$ has flip zero with active section $RTT$ or $TTR$. The token $T$ has flip one with active section $R$. On the input activating $R$, the zero-flip blocks $R,TT$ follow $R\to R(TT)$ or $(TT)R$ and $TT\to R$. This again gives Fibonacci growth.

**Three-bit growth, four profiles.** Start with
$$
R=(RT,T)_0,\qquad T=(1,R)_1.
$$
For a token word $w$ and a three-bit input $p$, let $F(w,p)$ be the resulting section word and the three output bits, in chronological order. Direct calculation gives
$$
F(R,011)=(RRT,000).
$$
Start the sequence $(v_0,p_0)=(RT,000)$ and iterate $F$. The first twelve words are all nonempty and pair 12 equals pair 5, namely $(RTTR,110)$. The exact list is checked in [check_eraser.py](check_eraser.py). Applying the input block $011$ repeatedly to $R$ gives the section $R v_0\cdots v_{n-1}$ after $n$ blocks. Indeed the output of the initial $R$ becomes the input to $v_0$ and so on. This gives unbounded growth.

Complementation and inversion give the other three profiles. For inversion replace each token by its inverse, reverse the order in each section, and exchange its two sections exactly when the root flip is one. Formally, the section of the inverse at the output prefix is the reversed list of inverses of the original section at the input prefix. This follows by undoing each factor in reverse order. Since the prefix map is bijective, all attainable token counts are preserved. These transformations give exactly the four tuples tested in the code.

The counts $247+79+10+8+44=388$ exhaust the enumeration. This completes the recognition argument with a finite computational part.

## 5. What became of the 56 earlier cases

The previous [interval survey](survey.txt) used a four-bit group upper bound and searched initial words only through length six. Its 56 unresolved labelled tables give 28 pairs under exchange of $A,B$. The new procedure resolves them as follows.

| Argument | II | III |
|---|---:|---:|
| Affine obstruction | 16 | 0 |
| Constant tails | 16 | 0 |
| Alternating powers | 4 | 0 |
| Triangular, one copying lower letter of even length | 8 | 0 |
| Triangular, odd terminal lower rule | 0 | 8 |
| Nine-token pulse | 0 | 4 |
| Total | 44 | 12 |

The [ledger](resolved.txt) lists both rules, all former candidates, the new class, and a product for the suffix $\delta$ wherever available. The designation of $E$ is fixed. A dash indicates that no such product exists. The earlier search remains unchanged for comparison.

Run the scripts specified in the [edition README](README.md) to reproduce these checks. The paper uses finite Python checks. The Lean proof verifies the classification independently. The subsequent [full decision theorem](Complete.md) includes arbitrary nonerasing tables as well.
