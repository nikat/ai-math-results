# Critical irreducible three-letter tables

28 December 2026. ChatGPT and Codex did most of the research work.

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

**Growth, 88 representatives.** These tests are on physical words. Let $F(w,p)$ be the residual physical word and the output bits after a finite input $p$, in chronological order. Find a nonempty $w$ and a block $p$ with $F(w,p)=(wv_0,p_0)$ and $v_0$ nonempty. Starting at $(v_0,p_0)$ iterate $F$ on the successive pairs. If a pair repeats before a word vanishes, then on repeating the original input block $p$, the residual word after $n$ blocks is $wv_0\cdots v_{n-1}$. This follows by processing the initial $w$ and passing its output to the next factor, and so on. Every suffix factor stays nonempty, so the lengths diverge. At least one letter of $w$ is unbounded and irreducibility propagates this to all letters.

The finite search takes $w$ among the letters and the productions, and $p$ among blocks through length seven. It accepts a certificate only upon seeing a repeated pair in the stated nonempty orbit. It also tries the reversed rules.

**Pair growth, six representatives.** Here $P_A=B$, $P_B=AC$ or $CA$, and $P_C$ is $ABAB, BABA$ or $A^6$. Start with $m$ copies of $P_B$ and select the $C$ stripe. For $ABAB$ or $BABA$ select the $B$ stripe next and get $2m$ copies of $P_B$. For $A^6$ the first sweep gives $A^{6m}$, the second $B^{3m}$, and the third gives $\lceil 3m/2\rceil$ copies of $P_B$ by input zero. Both iterations grow without bound.

**Even relations, 15 representatives.** On five input bits, lift each production permutation by an extra binary coordinate equal to one. A product that fixes all inputs but has last coordinate one would witness an odd identity at this depth. Its absence rules out odd identity products on streams. For efficiency the script verifies this absence by a short subgroup calculation.

Order the internal vertices of the five-level binary tree by depth and then by the integer encoded by their low-bit-first prefix. For a nonidentity automorphism record the first vertex whose two children it swaps. Two automorphisms with the same first swap multiply to one whose first swap is strictly later, or to the identity. Store at most one lifted element $f_i$ per first swap $i$. Reduce any new element by right multiplication with the element of the same first swap until it either supplies a new pivot or its underlying permutation becomes the identity. A remaining parity one in the latter case makes the exclusion fail.

On inserting pivots, queue all squares and all products $f_i f_j$ with $i<j$ involving each new pivot. This terminates since there are only 31 vertices and reduction always moves forward. On success, in the subgroup generated by the pivots, the subgroup generated by pivots later than $i$ contains $f_i^2$ and $f_i f_j f_i$ for $j>i$, by reduction. For the second inclusion the first reduction of $f_i f_j$ multiplies by $f_i$, and all later reductions use later pivots. Thus $f_i$ normalizes the later subgroup and enlarges it by at most a factor of two. Descending induction puts every element into a product using each pivot at most once in order. A nonempty such product moves children at its earliest pivot. Hence the lifted identity of parity one is absent. The original generators belong to this subgroup by their own reductions.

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

Every matrix in the table is primitive and has determinant four, as directly checked from its entries. Primitivity also follows by finding a loop or cycles of lengths two and three in each strongly connected graph. The powers of $N/2$ therefore converge to the stationary projection. A convergent integral sequence is eventually constant, and invertibility forces its initial value to be stationary. When this argument starts at the first sections, their sum $Nv$ is stationary, so $v$ is stationary as well. All identity lengths are multiples of the sum of the corresponding primitive stationary column, greater than one. These cases give I.

## 5. A count-lattice obstruction, eight representatives

Let $L$ be the subgroup of $\mathbb Z^3$ generated by count columns of identity products. Let $U$ be the rational span of the three individual stripe count differences, intersected with the plane of coordinate sum zero. If an identity has two section counts $x,y$, their difference is in $U$. Indeed the difference is a signed sum of the individual stripe differences, and the physical word of an identity has even length. Both sections are identities. Consequently
$$
NL\ \subseteq\ 2L+(L\cap U).
$$
This constraint can detect odd common divisors of the identity lengths that are invisible on any one binary prefix depth.

The following checks are direct substitutions, again up to reversal. Here $s$ is the primitive stationary column, $u$ spans $U$, and $Ns=2s$.

| Rules | $s^{\mathsf T}$ | $u^{\mathsf T}$ | $\det[s,u,Nu]$ |
|---|---|---|---:|
| $B,BC,CAA$ | $(1,1,1)$ | $(0,-1,1)$ | 5 |
| $B,AC,BAAB$ | $(2,2,1)$ | $(1,0,-1)$ | 1 |
| $B,C,BAAC$ | $(1,1,1)$ | $(0,-1,1)$ | 3 |
| $C,AC,BBA$ | $(1,1,1)$ | $(1,0,-1)$ | −4 |

Pass to $\mathbb Z^3/\mathbb Z s$ and denote the image of $L$ by $K$. The quotient is free of rank two. In each case $\det N=2$, so the induced map has determinant one. If $K$ has rank two, this map induces an automorphism of $K$. The displayed inclusion modulo $2K$ would then cover a two-dimensional space by the image of a rank-at-most-one group, impossible. If $K$ has rank one, its rational line is invariant and its eigenvalue is an integer unit, since the ambient map is integral and unimodular. The same inclusion forces the line to be the image of $U$. This is impossible by the last column of the table. Hence $K=0$. The counts of every identity are integer multiples of $s$, giving I by Section 2.

## 6. Upper and lower certificates, 27 representatives

Close the finite group generated by the three production permutations on four bits. Retain the masks that occur as XOR translations. Repeatedly remove masks with no one-bit extension whose last four bits are again retained. Every suffix of a realizable mask must survive because every section is a product of productions. In the cases with only the zero and all-one suffix candidates, the code can also exclude the latter if a bit $c$ has the following property. Every production sends an eventually-$c$ input to an eventually-$c$ output. To check it, close the physical state set under both inputs, starting at all three productions. From **all** resulting states iterate constant $c$ through at least the size of the set and check that all remaining states have even length. This proves the property on arbitrary finite prefixes followed by that tail.

The remaining four-bit suffix sets are the four-bit projections of the spaces in [ClockSpectra.md](ClockSpectra.md) after dropping the first bit. In each set three initial bits determine the fourth, so imposing these windows at every shift determines membership on the whole stream. The code requires an exact match with one such row. It then tests physical words through length five, accepting only completed finite closures of pairs of a word and the requested remaining mask. When the resulting masks span the whole upper bound, this proves equality. Search limits alone make no exclusion. The checks use standard Python with assertions enabled.

## 7. Two lifts for the pair $AB,C,BAAB$

These rules and their simultaneous reversal give **class II**. The four-bit production group has exactly the translation masks $0,8$, with earliest bit least significant. The second one has no continuation, so only the first bit of a full mask can be nonzero. We prove the pulse exists by constructing identity lengths of gcd one. The [free-word check](irr_lift_check.py) verifies the prefix computation, the first lift, the auxiliary centers and the charges of the doubled word. Section 7.3 supplies the existence proof for the second lift.

### 7.1. Signed words and the first relations

The token recursions, with flip as subscript, are
$$
A=(A,B)_0,\qquad B=(C,1)_1,\qquad C=(BA,AB)_0 .
$$
The five rotations of $CBABA$ have zero flip and both sections among those rotations. They are bounded identities. Each token therefore occurs in a bounded word, so all positive products are bounded. We have $C=(BA)^{-2}$. A signed word in $A,B$ giving the identity yields a positive identity by replacing $A^{-1}$ by $CBAB$ and $B^{-1}$ by $ABAC$. Modulo five its resulting length equals the sum of its two signed exponents. It suffices to find a signed relation for which this sum is nonzero modulo five.

Work in the free group $F$ on $A,B$, substituting $C=(BA)^{-2}$ in the section recursion. A true relation means a free word with identity stream action. Keep the same product convention throughout. Write $\operatorname{Ad}_g t=g t g^{-1}$ and $[g,t]=(\operatorname{Ad}_g t)t^{-1}$. Put
$$
D=BA,\qquad K=D^2,\qquad R=[B,K],\qquad J=K^{-1}B^{-1}D^{-1},
\qquad W=K B^{-2}K,\qquad V=\operatorname{Ad}_B W .
$$
Both $V,W$ fix the root. Their section pairs as free words are
$$
W=(1,\operatorname{Ad}_{B^{-1}D^{-1}}R),\qquad V=(\operatorname{Ad}_J R,1).
$$
They act on disjoint halves of the tree. Thus $[V,\operatorname{Ad}_h W]$ is a true relation whenever $h$ fixes the root, including $h=1$.

For $f\in F$ let $e(f)=(a(f),b(f))$ be its exponent vector. Define a signed area $c$ by $c=0$ on single signed letters and
$$
c(fg)=c(f)+c(g)+\det(e(f),e(g)).
$$
Bilinearity gives associativity and canceling inverse letters leaves $c$ unchanged. In particular $c(\operatorname{Ad}_h f)=c(f)+2\det(e(h),e(f))$, and $c([h,f])=2\det(e(h),e(f))$. Consequently $c$ is additive on zero-exponent words and invariant there under conjugation. We have $e(V)=e(W)=(4,2)$ and $e(R)=0$, $c(R)=-4$.

### 7.2. Lifting relators

Let $L$ be the free substitution $L(A)=A$, $L(B)=B^{-1}AB$. Both images fix the root and their zero sections are $A$ and $B$, respectively. Hence $L(u)|_0=u$ for all $u$. Put $V_0=\operatorname{Ad}_{L(J^{-1})}V$. This word has sections $(R,1)$ and zero flip. Thus for any decomposition
$$
t=\prod_j \operatorname{Ad}_{u_j} R^{\epsilon_j},\qquad \epsilon_j\in\{-1,1\},
$$
a word with sections $(t,1)$ and zero flip is
$$
\widehat t=\prod_j \operatorname{Ad}_{L(u_j)} V_0^{\epsilon_j}.
$$
This need not be independent of the decomposition. Whenever $t$ is a true relation, so is the constructed lift. Its exponent vector equals $(4,2)\sum_j\epsilon_j$, and $c(t)=-4\sum_j\epsilon_j$.

For the first lift take $t=[V,W]$. Write $K_i=\operatorname{Ad}_{B^i}K$. Its decomposition uses four factors as follows.

| $j$ | $u_j$ | $\epsilon_j$ | $a(L(u_j))$ |
|---|---|---:|---:|
| 1 | $1$ | $1$ | 0 |
| 2 | $K_0 B^{-2}$ | $1$ | 2 |
| 3 | $K_0 K_{-2} B^{-2}$ | $-1$ | 6 |
| 4 | $K_0 K_{-2} K_{-1} B^{-4}$ | $-1$ | 8 |

Indeed $VW=K_1 K_{-1} K_{-2} K_{-4} B^{-4}$ and $WV=K_0 K_{-2} K_{-1} K_{-3} B^{-4}$. Change one factor at a time from the former to the latter, using $K_{i+1} K_i^{-1}=\operatorname{Ad}_{B^i}R$. This gives the stated product for $(VW)(WV)^{-1}$.

Set $g=\widehat t$. This true relation has zero exponent vector. The signed areas intrinsic to the factors $V_0^{\epsilon_j}$ cancel. All $b(L(u_j))$ vanish, and the determinant cross terms between factors vanish because their exponent vectors are parallel. Hence
$$
c(g)=4(0+2-6-8)=-48.
$$

### 7.3. Preparing the second lift

Let $N$ be the normal closure in $F$ of all $[V,\operatorname{Ad}_h W]$ with $h$ fixing the root. All elements of $N$ are true relations, and they have zero exponent vector and zero signed area since the two commutator entries have the same exponent vector.

Consider the auxiliary quotient $Q=F/(N\langle\!\langle R\rangle\!\rangle)$, where the double brackets mean normal closure. No assertion that $R$ is a true relation is used. In this quotient $K$ is central, since $B,D$ generate $F$ and $R=[B,K]$. Also $V=W=K^2 B^{-2}$. In particular all conjugates of $B^2$ commute in $Q$. Indeed the defining relations of $N$ imply that $B^2$ commutes with $\operatorname{Ad}_h B^2$ for $h$ fixing the root. For arbitrary $h$ we may replace $h$ by $hB$ to fix the root if necessary, and this does not change $\operatorname{Ad}_h B^2$. Conjugating proves the claim for any two conjugates.

To index these conjugates, use the auxiliary left action of $F$ on the integers with $B(n)=-n$ and $D(n)=1-n$. This left action composes rightmost map first. Its kernel is the normal closure of $B^2$ and $K$. Indeed modulo these squares any reduced word in $B,D$ alternates, giving a nonzero translation at positive even length and a reflection at odd length. The stabilizer of zero is generated by this kernel and $B$. Its elements therefore centralize $B^2$ in $Q$. This proves that $\operatorname{Ad}_u B^2$ in $Q$ depends only on the integer $u(0)$. Denote it by $Z_{u(0)}$. Conjugation by $f$ sends $Z_n$ to $Z_{f(n)}$.

In the auxiliary action $A=B^{-1}D$ translates by $-1$. Thus $L(A)$ translates by $-1$, $L(B)$ by $1$, and $L(D)$ by zero. In particular $L(J^{-1})$ translates by $1$, and the four conjugators $L(u_j)L(J^{-1})$ send zero to $1,-1,-1,-3$. Since $V=K^2 B^{-2}$ in $Q$, collecting the four commuting contributions gives
$$
g=Z_{-3} Z_1^{-1}\quad\text{in }Q.
$$
The word $H=A^2B$ acts on the integer line by $n\mapsto-2-n$, exchanging $-3,1$. It follows that $g\,\operatorname{Ad}_H g$ is trivial in $Q$. This word is a true relation with zero exponent vector and area $-96$.

By the definition of $Q$ there exists $n\in N$ such that $t'=n^{-1}g\,\operatorname{Ad}_H g$ belongs to the normal closure of $R$. The correction preserves the true relation, its zero exponent vector and its area. Write $t'$ as a finite product of conjugates of $R^{\pm1}$. Its area forces the signed sum of the powers to be $24$. Section 7.2 now gives a true relation $\widehat{t'}$ with exponent vector $(96,48)$. On passage to positive tokens its length is congruent to $144\equiv4\pmod5$. Together with $CBABA$ this gives gcd one. Section 2 proves the pulse exists.

This argument proves existence without minimizing the pulse. It covers the final two representatives and completes the critical irreducible classification.

**Scope of the calculation.** Run the script with standard Python and assertions enabled. Its final block uses the quotient argument above. It divides the doubled area by $c(R)$, checks exact divisibility, multiplies the quotient by $e(V_0)$ and checks coprimality modulo five. It constructs neither the correcting word $n$ nor the second lift.
