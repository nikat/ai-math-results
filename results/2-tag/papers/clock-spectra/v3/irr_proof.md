# Critical irreducible three-letter tables

30 December 2026. ChatGPT and Codex did most of the research work.

Use the bounded XOR convention of [ClockSpectra.md](ClockSpectra.md). Assume the incidence matrix $M$ is irreducible and has Perron root two. The rows count the letters in $P_A,P_B,P_C$. We write $A,B,C$ also as indices for the tokens $h_i=g_{P_i}$ whenever a product of full production blocks is under consideration. Thus $AB$ as a token product represents the physical word $P_A P_B$. All three productions are nonempty.

## 1. The finite list

Sort the positive right eigenvector $w$ in increasing order. If all coordinates coincide, every rule has length two. Any letter gives the pulse and every successor has even length, so this is II.

Otherwise the first edge out of the minimum-weight set consumes the entire budget of its row, since the target weighs more than the minimum. Its target has twice the minimum weight. With three distinct weights, either the maximum is twice the minimum or the middle is twice the minimum. In the former case the middle row cannot contain its own index, since the remaining budget would also equal the middle weight. It must spend three minimum units, giving weights proportional to $(2,3,4)$. In the latter case the middle row must reach the largest weight, which is either three or four minimum units. This gives exactly the five unequal triples below, including ties.

For each triple choose each incidence row $z$ from $z\cdot w=2w_i$, keep strong connectivity, and permute the letters of each production in all distinct orders. The script [irr_classify.py](irr_classify.py) retains one representative up to interchanging tied weights. It also tests all six renamings. The counts exclude equal weights.

| Weights | Tables | I | II | III | IV | V | VI | VII |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1,1,2 | 82 | 62 | 4 | 13 | 0 | 3 | 0 | 0 |
| 1,2,2 | 51 | 45 | 2 | 3 | 0 | 0 | 0 | 1 |
| 1,2,3 | 46 | 44 | 2 | 0 | 0 | 0 | 0 | 0 |
| 1,2,4 | 50 | 49 | 0 | 0 | 0 | 1 | 0 | 0 |
| 2,3,4 | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0 |

Reversing all productions preserves the spectrum. Indeed the stripes of a reversed physical word are the reversed stripes with the two choices interchanged precisely for even length. Thus the two successor subtrees are reversed copies in some order. This preserves boundedness and the assertion of a common mask on the entire tree.

## 2. The first flip and odd relations

An identity product is a positive product of tokens acting identically on streams. Its length here counts tokens. Every nonzero spectrum contains the pulse $\delta=10^\infty$ by the first-bit clearing operation in [ClockSpectra.md, Section 2](ClockSpectra.md). Both sections of a pulse word are identity products. If the initial length is $2k+1$ their token lengths are $k+1,k$. Thus a common divisor greater than one for the lengths of all identity products forces I.

More precisely, the greatest common divisor of the lengths of all **bounded** identity products must be one, and this is sufficient. Take all lengths zero to have gcd zero. If the gcd is one, finitely many lengths have an integer combination equal to one. Separating positive and negative terms gives concatenations of bounded identities of consecutive lengths. Interleave their token indices as the two stripes, putting the longer sequence first. The resulting word realizes the pulse.

## 3. Finite exclusions and growth

**Parity, 82 representatives.** Use the parity obstruction of [Recognition.md, Section 2](Recognition.md). If $\mathbf1$ is a binary linear combination of $M^j\mathbf1$ for $j=1,2,3$, every translating initial word has even length.

**Growth, 88 representatives.** Use the full-tail test of [Eraser, Section 4](Eraser.md) on physical words. Search for a letter or production $w$ and an input block $p$ of length at most seven. On obtaining $F(w,p)=(wv_0,p_0)$, keep iterating $F$ on the full pairs $(v_i,p_i)$. A repeated pair with all intermediate words nonempty proves unbounded growth on repeating $p$. The search also tries the reversed rules. The 88 certificates use 12 reversals and a total of 685 pairs before repetition, with at most 28 per certificate and words of length at most 47. An unbounded word contains an unbounded letter. Strong connectivity propagates this to every letter, forcing I.

**Counting copies, eight representatives.** Take $P_A=B$, $w=P_B=AC$ or $CA$, and let $x$ be the position of $C$ in $w$, counted from zero. Use the other test in [Eraser, Section 4](Eraser.md). The first bit $x$ sends $s$ copies of $w$ to $s$ copies of $P_C$.

| $P_C$ | Full input $p$ | Final number of copies of $w$ | $(m,n)$ |
|---|---|---|---|
| $ABAB$ | $x1$ | $2s$ | $(2,4)$ |
| $BABA$ | $x0$ | $2s$ | $(2,4)$ |
| $A^6$ | $x00$ | $\lceil3s/2\rceil$ | $(2,3)$ |
| $BBB$ | $x0$ | $\lceil3s/2\rceil$ | $(2,3)$ |

For the alternating words, select the $B$ stripe. In the third row one zero gives $B^{3s}$, which the fourth row already has. The final zero selects $\lceil3s/2\rceil$ copies of $B$. For $s=2$ all intermediate lengths before a bit is read are even, so the output is $p$. This proves the copy identities and again gives I by connectivity.

[The growth checker](check_growth.py) verifies that these eight reach this test after the earlier exclusions, including under all six renamings. The 88 and eight sets are disjoint. The same script closes both children of every reachable one-letter starting word in each of the next thirteen tables. Each such closure of the three starting words has 7 to 33 elements, so all words are bounded there.

**Signed prefix orbits, 13 representatives.** For a token action $g$ and an input prefix $p$ let $e_g(p)$ be the next flip. For a finite set $S$ of prefixes put $D_g(S)=\sum_{p\in S}e_g(p)$ modulo two. The output prefixes $gS$ remain distinct because actions are invertible and preserve length. In order of application,
$$
 D_{gh}(S)=D_g(S)+D_h(gS).
$$
Start at $(S_0,0)$. Each of the three tokens sends
$$
              (S,c)\longmapsto (gS,c+1+D_g(S)).
$$
After $k$ tokens with product $h$ the bit is $k+D_h(S_0)$ modulo two. An odd identity must reach $(S_0,1)$. Thus any finite closed list containing the start but missing that pair proves I. All these tests use at most five bits including the next flip.

The following starts suffice. A question mark ranges independently over both bits. Commas join sets of prefixes, and inputs are written in chronological order.

| Initial patterns | Representatives | States per orbit |
|---|---:|---:|
| `0` | 7 | 2 |
| `0?0` | 1 | 8 |
| `0?00` | 1 | 16 |
| `?, ??0?` | 2 | 16 |
| `?10, ?01, ??0?` | 2 | 64 |

[The classifier](irr_classify.py) tries these patterns and three more for short tables, `?0`, $\varepsilon$ together with `?0`, and `??0?`. It assigns the initial color zero and propagates colors by the displayed rule, abandoning a trial if a conflict occurs or the search would exceed 64 sets. Only a completed orbit certifies an exclusion. The 13 representatives use 198 colored sets in total. Seven auxiliary short tables use another 110 sets. [The checker](check_growth.py) verifies every transition directly on five-bit inputs and compares the resulting exclusions with a separate permutation test. The signed-orbit argument suffices for the proof.

## 4. Deterministic section counts, ten representatives

The following rules are listed up to simultaneous reversal. Let $v$ be the count column of a token word and put $N=M^{\mathsf T}$. The sum of the two section count columns is $Nv$.

| Rules | Primitive stationary count column, transposed |
|---|---|
| $BB,C,AAC$ | $(1,1,1)$ |
| $B,CC,AAB$ | $(1,1,1)$ |
| $B,CC,ACA$ | $(2,1,2)$ |
| $B,ACA,AAAA$ | $(4,2,1)$ |
| $B,C,AAAABB$ or $B,C,ABAABA$ or $B,C,BAAAAB$ | $(2,2,1)$ |

In the first two rows, every nonflipping token has the same count vector in its two sections. The flipping tokens have a common difference between the counts in their zero and one sections. Any identity word has even total number of flipping tokens, and their local input bits alternate. Thus the two section count vectors coincide and equal $Nv/2$. The same calculation applies to each subsequent identity section.

In the last three rows, every section of any product factors over the units $AA,B,C$. Their own sections again factor over those units. Among the three units only one type flips, and the other two have equal counts in both sections. For example, in the last row the two sections of $C$ are each $AAB$ or $BAA$. These counts agree irrespective of order. Hence from the first sections onward the count transition of an identity is again deterministic, $v\mapsto Nv/2$.

Here is a direct integer argument. Let $s$ be the indicated stationary column and let $t=2-\operatorname{tr}N\in\{1,2\}$. Each column of $N^2+tN+2I$ is a multiple of $s$, by substitution. For any integer row $f$ with $fs=0$, put $a=fv$ and $b=fNv$. On a step with equal section counts the next pair is
$$
 (a',b')=(b,-tb-2a)/2 .
$$
The positive definite integral form
$$
 Q(a,b)=2a^2+tab+b^2
$$
satisfies $2Q(a',b')=Q(a,b)$. Thus $Q$ can be halved indefinitely in the integers and vanishes. Taking all such $f$ shows that the counts are proportional to $s$. If this starts only at the first sections, their sum $Nv$ is proportional to $s$, hence so is $v$, since $\det N=4$. As $s$ is primitive, every identity length is divisible by its coordinate sum, greater than one. This gives I.

## 5. One equal statistic, eight representatives

Here the two identity sections have counts $x,y$ with $x+y=Nv$ and $x-y$ in the line spanned by $u$ below. To see the latter, subtract the two stripe counts of each production. The total difference is a signed sum of those differences with coordinate sum zero. Equivalently, for any row $f$ annihilating $u$, the stripe difference measured by $f$ vanishes on even productions and is constant on odd ones. The odd contributions alternate in sign and cancel.

The following checks are direct substitutions, again up to reversal. Here $s$ is the primitive stationary column, $u$ spans $U$, and $Ns=2s$.

| Rules | $s^{\mathsf T}$ | $u^{\mathsf T}$ | $\det[s,u,Nu]$ |
|---|---|---|---:|
| $B,BC,CAA$ | $(1,1,1)$ | $(0,-1,1)$ | 5 |
| $B,AC,BAAB$ | $(2,2,1)$ | $(1,0,-1)$ | 1 |
| $B,C,BAAC$ | $(1,1,1)$ | $(0,-1,1)$ | 3 |
| $C,AC,BBA$ | $(1,1,1)$ | $(1,0,-1)$ | −4 |

Take $f$ to be the cross product of $s$ and $u$, written as a row. Set $F=fv$, $G=fNv$. We have $G=2fx$. For $t=2-\operatorname{tr}N$ the columns of $N^2+tN+I$ are again multiples of $s$, as direct multiplication shows. Thus
$$
 G_0+G_1=fN^2v=-tG-F .
$$
By the [divisibility lemma](TraceOdd.md) both $F$ and $G$ vanish. The last column of the table says $fNu\ne0$. Therefore the common kernel of $f,fN$ is precisely the line of $s$. This again forces I. The label `count lattice` in the recorded calculation denotes these eight cases.

## 6. Upper and lower certificates, 27 representatives

Close the finite group generated by the three production permutations on four bits. Retain the masks that occur as XOR translations. Repeatedly remove masks with no one-bit extension whose last four bits are again retained. Every suffix of a realizable mask must survive because every section is a product of productions. In the cases with only the zero and all-one suffix candidates, the code can also exclude the latter if a bit $c$ has the following property. Every production sends an eventually-$c$ input to an eventually-$c$ output. To check it, close the physical state set under both inputs, starting at all three productions. From **all** resulting states iterate constant $c$ through at least the size of the set and check that all remaining states have even length. This proves the property on arbitrary finite prefixes followed by that tail.

The remaining four-bit suffix sets are the four-bit projections of the spaces in [ClockSpectra.md](ClockSpectra.md) after dropping the first bit. In each set three initial bits determine the fourth, so imposing these windows at every shift determines membership on the whole stream. The code requires an exact match with one such row. It then tests physical words through length five, accepting only completed finite closures of pairs of a word and the requested remaining mask. When the resulting masks span the whole upper bound, this proves equality. Search limits alone make no exclusion. The checks use standard Python with assertions enabled.

## 7. A positive word for $AB,C,BAAB$

These rules and their simultaneous reversal give **class II**. In the recorded calculation these are the two entries labelled `two lifts`. The [earlier argument](LiftHistory.md) is optional.

**Upper bound.** Consider two three-bit inputs $(x,y,z)$ and $(1+x,v,w)$ in chronological order. Each token preserves their opposite first bits and the bit
$$
                           x+yv+z+w .
$$
Indeed the three token actions on a single input are
$$
\begin{array}{c|ccc}
 & x'& y'& z'\\ \hline
A & x   & y+x & z+(1+x)y\\
B & x+1 & y   & z+1+x\\
C & x   & y+1 & z+1+x+y .
\end{array}
$$
For $A$, the change in $yv$ is $(1+x)y+xv$, precisely the change in $z+w$. For $B$, both $x$ and $z+w$ change by one. For $C$ the two changes in $yv$ and $z+w$ are both $1+y+v$. All equations are modulo two.

Take the inputs $000,110$. Under any common XOR mask, the two middle bits remain opposite and the two last bits remain equal. The invariant therefore forbids a flip of the first bit. This applies to the translation after every nonempty history, since it is a token product. Only the pulse and zero remain.

**Positive identity.** For a token word $u$, expand every token once by the table. Read the even and odd positions of that expansion as the two new token words, starting at position zero. The root flip is the parity of the number of $B$ tokens. The five rotations of $CBABA$ have zero flip and both children again among these rotations, so they are bounded identities. The expansion of $CBABA$ contains every physical letter. The factor and concatenation properties therefore give boundedness of all words.

Here is a second identity, written on three consecutive lines.

~~~text
ABCCCCCCBABBBBBBBBBCCCCCCBABBBBBBBBBCCCCCCBABBBBBBBB
CCCBAACCCACCCAACCBABCCBABCCBCCCCBBBBABBBBBBBBBCCCCCC
BABBBBBCBCCBBABABBBBACCCACCCCCBCCBCCBBACAABABABAABCB
~~~

It has 156 tokens, with counts $(24,72,60)$. Check three levels by the following rule. At a vertex, check zero flip and form the two children. Reduce each child by reading it from right to left into an initially empty word. Prepend the next token and delete the first five whenever they are a rotation of $CBABA$. Deleting a factor acting identically preserves the entire action.

| Level | Lengths after deletion, from left to right |
|---|---|
| 0 | 156 |
| 1 | 0, 105 |
| 2 | 0, 0, 25, 25 |
| 3 | Eight zeros |

All internal flips are zero. The empty words at the leaves prove the identity on every input stream by induction. The [checker](check_counts.py) reads the word directly from this section. It also obtains empty leaves when all deletions are postponed until level three.

Interleave this word with $(CBABA)^{31}$, beginning with the longer word. Its stripes have 156 and 155 tokens, so the resulting physical word of length **311** realizes the pulse. This gives class II. We make no minimality claim for this witness.
