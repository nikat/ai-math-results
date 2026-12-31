# Deciding all three-letter XOR clocks with an eraser

30 December 2026. ChatGPT and Codex did most of the research work.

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

## 4. Two growth tests for the remaining 44 profiles

The same two tests apply to token words here and to physical words in [the irreducible case](irr_proof.md). Write $F(w,p)=(R(w,p),O(w,p))$ for the residual word and complete output on a finite input $p$, in chronological order. If $F(u,p)=(u',q)$ and $F(v,q)=(v',r)$, then
$$
                 F(uv,p)=(u'v',r).
$$
For physical words this follows from the parity passed across the cut at every sweep. For token words, apply each token's root flip to the local bit and concatenate its ordered sections. Expansion into physical productions commutes with this operation by Section 1. Repeating the input block means iterating $w\mapsto R(w,p)$.

**Counting copies.** Suppose $w\ne\varepsilon$ and
$$
R(w,p)=w^m,\qquad F(ww,p)=(w^n,p),\qquad m\ge2,\quad n\ge3.
$$
A pair returns the entire input $p$ to its right. Splitting off pairs on the left gives
$$
 R(w^{2k+j},p)=w^{nk+mj}\qquad (j=0,1).
$$
The count increases by at least $k+j$ from any positive start. The last unpaired copy can output any bits.

**Following a tail.** Suppose $F(w,p)=(wv_0,p_0)$. Put $(v_{i+1},p_{i+1})=F(v_i,p_i)$. If all $v_i$ are nonempty, the residual after $r$ blocks $p$ is
$$
                        w v_0 v_1\cdots v_{r-1}.
$$
This follows by induction from the concatenation identity. Each existing factor produces the next one and passes exactly its output to the following factor. A finite certificate is a repeated pair before the first empty word. Both the word and the incoming bits must agree in full.

**Application to token words.** Use $A,B$ for the indices of $R,T$ from Section 1. An unbounded token word has unbounded physical expansion because both productions are nonempty. If either productive letter were bounded, mutual dependence would bound both and all their products. Thus growth leaves only products of erasing indices and the class is II.

For $x=0,1$ put $\bar x=1-x$. The following fourteen triples cover 40 profiles by counting copies with $m=2$. An entry with several choices of $w$ means to try each choice.

| Block $w$ | Input $p$ | $n$ | Profiles |
|---|---|---:|---:|
| $A$ | $xx$ | 3 | 2 |
| $AA$ | $xx$ | 4 | 22 |
| $AB,BA$ | $x$ | 4 | 4 |
| $A,AB,BA$ | $xxx\bar x$ | 4 | 12 |

For the 38 profiles with $n=4$ even one copy returns $p$. The two $n=3$ profiles send $s$ copies to $\lceil3s/2\rceil$ copies, including the odd case.

The last four profiles all admit $w=A$, $v_0=B$ and $p=xy\bar y$. The table gives the first repeat of the full pair, numbering the first pair zero. Write $i$ for the repeat time and $j$ for its first occurrence.

| $p$ | $p_0$ | $i$ | $j$ | $(v_j,p_j)$ |
|---|---|---:|---:|---|
| $001$ | $011$ | 12 | 5 | $(AABAB,000)$ |
| $010$ | $001$ | 8 | 1 | $(BA,100)$ |
| $101$ | $110$ | 8 | 1 | $(BA,011)$ |
| $110$ | $100$ | 12 | 5 | $(AABAB,111)$ |

[The growth checker](check_growth.py) verifies each identity on the actual ordered profiles, including commutation with physical expansion. [The profile checker](check_eraser.py) verifies the disjoint allocation $247+79+10+8+40+4=388$ in the order of the tests in [eraser.py](eraser.py). The finite search succeeds on every profile. Its bounds are used only to find witnesses.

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
