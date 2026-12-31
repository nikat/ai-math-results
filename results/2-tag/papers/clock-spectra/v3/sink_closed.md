# Closed critical components on one or two letters

28 December 2026. ChatGPT and Codex did most of the research work.

Use the stream actions in [ClockSpectra.md](ClockSpectra.md), composed in order of application. A production token $h_i=g_{P_i}$ denotes the whole production. A stripe of a word consists of all letters in positions of one parity, counted from zero. Its corresponding section is the product of the tokens indexed by that stripe. Write $g=(u,v)_r$ for root flip $r$ and sections $u,v$, and $\Delta g=(g,g)_0$. The pulse is $\delta=10^\infty$.

Assume three nonerasing rules remain after the expectation pruning in [Recognition.md](Recognition.md). The algorithm in [sink_closed.py](sink_closed.py) covers all tables having a closed critical component on one or two letters, including disconnected tables.

## 1. A closed singleton

Suppose $P_C=CC$. The token $h_C$ has zero flip and both sections equal to itself. It acts identically on streams. Form the projected table by replacing $P_C$ with the empty word. In both tables $g_C$ is the pulse $\delta$. The other letter actions agree by induction on prefix depth. Every bounded word remains bounded under projection, because the omitted $CC$ blocks have even length and their removal does not affect any later stripe choice for the surviving blocks. Thus the projected spectrum $K$ obtained by [eraser.py](eraser.py) is an upper bound.

If $K$ is II, the pulse $C$ gives equality. If $K$ is III and some rule is $P_i=C^m$ with $m$ odd, the bounded word $ii$ realizes $0\delta$ in the original table, again giving equality.

In all other cases **both remaining indices have bounded projected orbits**. To see this, suppose a projected letter among $A,B$ were unbounded. No bounded word could contain it or any letter reaching it, since each subword accepts arbitrary local inputs. On the alphabet consisting of $C$ and at most one other available letter $i$, a nonzero suffix requires $P_i=C^m$ with $m$ odd. Indeed zero copies of $i$ give exactly this test. One copy gives a token with sections itself and the identity, hence identity or an infinite-order binary increment or decrement. Two copies are possible only for $P_i=ii$, as any edge from this critical letter to the original critical $C$ would have been pruned. Its action as a token is trivial. More copies are excluded. The only possible projected answers would therefore have been covered by the preceding paragraph.

For each starting token $A,B$, build the complete reachable graph of projected token words over $A,B$. To step from a word $w$, concatenate its original productions, take one stripe and remove all $C$ indices. Record the number of removed indices as the edge weight. The graph is finite by the boundedness just proved, since both remaining tokens are nonempty. In the original table each old $C$ token produces exactly one $C$ token on either input and has no effect on the surviving tokens. Thus the total number of $C$ tokens is the sum of edge weights. This is unbounded exactly when a reachable directed cycle has positive weight. All weights are nonnegative.

Delete every letter detected as unbounded. The remaining alphabet is closed under productions, since an occurrence of an unbounded letter can be followed by compensating for its preceding prefix. Every remaining letter is now bounded on the original table. Apply the eraser classifier to the projected table restricted to these letters. The masks agree exactly since the actions agree and all words over the retained alphabet are bounded. This finite-graph test has no search cutoff.

## 2. A closed irreducible pair

Suppose there is no closed critical singleton. Let $A,B$ denote the closed critical pair, $C$ the remaining letter and $W=P_C$. There is at most one copy of $C$ in $W$. More than two is supercritical, and two would either reach the critical pair or give a closed critical singleton.

For pair incidence matrix $\left(\begin{smallmatrix}i&j\\k&l\end{smallmatrix}\right)$, irreducibility and criticality give $j,k>0$, $i,l\le1$ and $jk=(2-i)(2-l)$. Up to exchange the two lengths are both two, or the rules are $B,AAAA$, or they are a permutation of $ABB$ in the first row and $A$ in the second row.

### 2.1. Both rules of length two

Each sink letter realizes $\delta$, since each production has length two and all further descendants of a length-two word again have length two. Both sink tokens act trivially. Without $C$ in $W$, the remaining token is just the first flip $|W|\bmod 2$ and is bounded. The answer is III for odd length and II for even length. With one $C$ its sections are itself and the identity, giving no nonzero suffix by the one-copy argument of Section 1. The answer is II.

### 2.2. The pair $P_A=B$, $P_B=AAAA$

The words $B,AAAA,BB$ have descendants among these words and the empty word. The token $h_B$ is trivial and $h_A=\delta$. This already gives III. If $C$ occurs once in $W$, no new suffix is possible by the one-copy calculation in [Triangular.md, Section 3.2](Triangular.md), with $T=h_A$ and $R=h_C$. The extra trivial token $h_B$ has no effect on that action argument.

If $C$ is absent from $W$, its token is bounded and has sections $\delta^{n_0},\delta^{n_1}$ where $n_i$ counts $A$ in stripe $i$ of $W$. Each product has sections that are powers of $\delta$, so the upper bound is V. If both parities vanish, the answer is III. If both are odd the new token translates with second bit one. If they differ, choose $h_C$ or $h_C h_A$ to have root flip one. Its square translates by $0\delta$. Either way any odd count gives V.

### 2.3. The three odd pairs

Suppose $P_B=A$ and $P_A$ is $ABB$, $BAB$ or $BBA$. Both sink letters are bounded. The set
$$
\{\varepsilon,A,B,P_A,P_A A,A P_A,ABBA,AA\}
$$
contains their descendants for the two outside orders $ABB,BBA$. For $BAB$ use $\{\varepsilon,A,B,BAB,AA\}$. In the two-letter subsystem every production is odd. No translating word can have odd length, because the two section lengths would then differ in parity. Shifting a nonzero mask to its first one now excludes every nonzero mask on the sink pair.

If $W$ is odd, all productions are odd, proving I. If $W$ is even with one copy of $C$, again the answer is I. The column of root flips is $(1,1,0)^\mathsf{T}$, and applying the incidence matrix once more gives the all-ones column modulo two. Thus the sum of lengths over the four depth-two histories has the parity of the initial length. For a translation this sum must be even. Shifting again excludes every nonzero mask.

It remains to consider an even $W$ over $A,B$. Every word is bounded because all letters feed the bounded pair after one step. Every suffix translation is trivial by the pair argument. Thus only I and II are possible. The decision rule is

| $P_A$ | Necessary and sufficient for II |
|---|---|
| $ABB$ or $BBA$ | The numbers of $B$ in the two stripes of $W$ agree. |
| $BAB$ | For each $i=0,1$ the numbers of $B$ at positions $i$ and $i+2$ modulo four in $W$ agree. |

A word realizing $\delta$ has two stripe products that act identically, in the sense that each is the identity transformation. One of these identity products has odd token count. Conversely, two identity products of consecutive token counts interleave to give $\delta$. In each of the following cases a fixed positive identity product of length two or four exists. Hence any odd-length identity product suffices. For length two, use repetitions to obtain an even length adjacent to the odd length. For length four, one of the adjacent even lengths is divisible by four.

### 2.4. Proof for $ABB$ and $BBA$

Read the stream as the converging $2$-adic series $n=\sum_{i\ge0}(-2)^i x_i$. This identifies streams bijectively with $2$-adic integers since the first bit is determined by parity and the remaining stream represents $(n-x_0)/(-2)$. The letter actions are
$$
g_A(n)=n-1,\qquad
g_B(n)=
\begin{cases}
n+3 & n\text{ even},\\
n-1 & n\text{ odd}.
\end{cases}
$$
Indeed $g_B^2$ adds two, so both outside orders give $h_A$ equal to addition of one and $h_B$ equal to subtraction of one. Substitution at $n=x_0-2m$ gives the letter sections $(h_i,1)_1$ as required. These sections determine the actions uniquely by induction on input depth.

The token $h_C$ preserves parity and has displacement $-|W|+4n_i$ on inputs of parity $i$, where $n_i$ is the number of $B$ in stripe $i$. Every letter flips the input parity. Any odd-length identity product needs an odd number of $h_C$ since each other token flips parity. The difference between the total displacements on even and odd inputs is a sum of an odd number of terms $\pm 4(n_0-n_1)$. It must vanish. This forces equality of the stripe counts. Conversely, with equal counts the common displacement is even and can be cancelled by an even number of copies of $h_A$ or $h_B$. The product so obtained has odd length. The fixed identity $h_Ah_B$ completes the argument.

### 2.5. Proof for $BAB$

Write $R=h_B=g_A$ and $U=h_A$. The recursions are
$$
R=(U,1)_1,\qquad U=(R^2,U)_1.
$$
They imply $R^2=\Delta U$ and $U^2=R^{-2}$. For the second identity, the sections of $U^2$ are $R^2U,UR^2$. If $U^2=R^{-2}$ holds to depth $n$, both sections equal $U^{-1}$ to that depth, which gives the identity to depth $n+1$. The base depth zero is immediate. Moreover $U$ has infinite order. Otherwise its order would be even by its flip, whereas $U^2=R^{-2}=\Delta(U^{-1})$ has the same order as $U$.

Put $L=RU$. We have
$$
L=(U^2,U^{-2})_0,\qquad U L U^{-1}=L^{-1}.
$$
The second identity follows from $U^2=R^{-2}$. Each element of $H=\langle R,U\rangle$ has the unique normal form $L^d U^k$ with integer $d,k$. Existence follows by $R=L U^{-1}$ and the inversion relation. For uniqueness, a trivial normal form has even $k=2j$ by its first flip, and its sections are $U^{2d-j},U^{-2d-j}$. Both exponents vanish since $U$ has infinite order. This forces $d=j=0$. In particular the exponent $d$ satisfies
$$
d(gh)=d(g)+(-1)^{a(g)}d(h),
$$
where $a(g)$ is the root flip. Every first section of an element of $H$ is a power of $U$. The root-even elements of $H$ are precisely $(U^p,U^q)_0$ with $p\equiv q\pmod4$, by the displayed section formula.

The token $h_C=(F_0,F_1)_0$ has $F_i$ given by stripe $i$ of $W$, substituting $A\mapsto U$, $B\mapsto R$. Put $d_i=d(F_i)$. Consider an odd-length identity product of the three tokens. It has an odd number of $h_C$ factors. In its two sections the $d$ exponents must both be zero. The $R,U$ factors have sections that contribute zero. Each $h_C$ contributes $d_0,d_1$ or $d_1,d_0$ to the two sums, with possibly independent signs according to the preceding section flips. Thus the integer coefficient matrix annihilating $(d_0,d_1)^\mathsf{T}$ is a sum of an odd number of signed permutation matrices of size two. Modulo two it is the identity or the swap, so its determinant is odd. Therefore $d_0=d_1=0$.

The exponent $d_i$ is the alternating sum of the indicators for $B$ down stripe $i$ since $d(R)=1$, $d(U)=0$ and both tokens flip. This gives the claimed congruence-class counts. Conversely when both differences vanish, each stripe has an even number $n_i$ of $B$ and $F_i=U^{|W|/2-2n_i}$. The two exponents agree modulo four, so $h_C$ belongs to $H$. Its inverse is a positive product of $R,U$ by the relation $U^2R^2=1$, and it has even length by its flip. Appending that inverse to $h_C$ gives an odd-length identity. The same relation supplies the required four-token identity. This completes the classification for closed proper critical components.
