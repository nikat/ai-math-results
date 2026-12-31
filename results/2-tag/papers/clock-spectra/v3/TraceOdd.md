# Two mixed critical pairs over a copying letter

31 December 2026. ChatGPT and Codex did most of the research work.

**Theorem.** Suppose $P_C=C$ and $C$ occurs in at least one of $P_A,P_B$. Count $A,B$ in these two productions by rows. For either matrix
$$
 N_1=\begin{pmatrix}1&1\\2&0\end{pmatrix},\qquad
 N_2=\begin{pmatrix}1&2\\1&0\end{pmatrix}
$$
the bounded XOR spectrum is I. The positions and multiplicities of $C$ are arbitrary.

## 1. Counts and a divisibility lemma

An identity is a product of tokens $h_i=g_{P_i}$ acting trivially on streams. Write $n$ for its number of tokens and $s=(k,l)^{\mathsf T}$ for the numbers of $A,B$ tokens. A nonzero spectrum contains the pulse $10^\infty$. Its two sections give identities of consecutive token lengths by [S1, Section 2](ClockSpectra.md). We exclude such a pair.

Put $r=(u,v)=(|P_A|-1,|P_B|-1)$ and $D=N_i^{\mathsf T}$. The physical length of the identity is even. Its two sections are identities with the same token length $t$, since the even and odd positions of the expanded word contribute one token apiece to the respective sections. Thus
$$
  2t=n+rs,\qquad s_0+s_1=Ds,\qquad D^2=D+2I.                 \tag{1}
$$
In each production, the two stripes may be exchanged by preceding factors. All our tests allow this exchange.

**Divisibility lemma.** Suppose integer statistics $F,G$ on identities satisfy
$$
 G=2F_0,\qquad F=pG+q(G_0+G_1)
$$
for fixed integers $p,q$, with subscripts denoting sections. Then both statistics vanish. Indeed if every $F$ is divisible by $2^j$, every $G$ is divisible by $2^{j+1}$, hence so is every $F$. Start at $j=0$.

## 2. The repeated letter lies in opposite stripes

The repeated letter is $A$ in $P_B$ for $N_1$, and $B$ in $P_A$ for $N_2$. Suppose its two occurrences have opposite parities. In the table, the linear form $d$ takes the same value on both sections. Check this one production at a time.

| Case | $d(s)$ | $\lambda$ | $\mu$ |
|---|---|---:|---:|
| $N_1$, $A,B$ in $P_A$ split | $k+l$ | 3 | $2u+v$ |
| $N_1$, $A,B$ in $P_A$ together | $k-l$ | 1 | $2u+v$ |
| $N_2$ | $l$ | 1 | $u+v$ |

Let $L(n,s)=(n+rs,Ds)$, the sum of the two section columns. Put
$$
 F(n,s)=\lambda n-\mu d(s),\qquad G=F\circ L .
$$
Then $G=2F_0$. Also $F\circ L^2=F$, since $D^2-I=D+I$ and $(\lambda r-\mu d)(D+I)=0$ in each row. Hence $F=G_0+G_1$. The lemma gives $\mu\mid\lambda n$ for every identity. As $\mu>\lambda>0$, two consecutive lengths are impossible.

## 3. The repeated letter lies in one stripe

All congruences in this paragraph are modulo two. Equation (1) gives $n\equiv rs$. Applying this to both children, which have equal length, gives
$$
 R(s):=rDs\equiv0.
$$
Write $s_0=(x,y)^{\mathsf T}$. We claim that the common length $t$ is linear modulo two in the parent counts and invariant under $D$.

* For $N_1$, $0\equiv R(s_0)\equiv(u+v)x$, so $t\equiv ux+vy\equiv v(x+y)$. Each $P_B$ contributes zero or two source letters to a stripe. Each $P_A$ contributes one modulo two precisely when its $A,B$ are split. Thus $t\equiv v\sigma k$, where $\sigma$ indicates this split. The first coordinate of $Ds$ is $k+2l$.
* For $N_2$ the count $y$ is even. Now $0\equiv R(s_0)\equiv u(x+y)$ gives $t\equiv0$.

Let $t_0,t_1$ be the common section lengths for the two children. By the invariance just proved, $t_0+t_1\equiv t\pmod2$. Summing their length equations gives
$$
 R(s)=2(t_0+t_1-t)\equiv0\pmod4 .
$$
The same holds for $s_0,s_1$. Subtracting the parent relation from their sum gives
$$
 0\equiv r(D^2-D)s=2rs\pmod4 .
$$
Thus $n$ is even in every case. This proves the theorem.

## 4. The least depth for each table in Section 3

A product fixes $d$ levels if it acts identically on every input of length $d$. Its sections then fix $d-1$ levels for $d>0$. The following gives the **least** depth at which every fixing product has even token length. The columns give the parities of $|P_A|,|P_B|$.

| Matrix | Even, even | Even, odd | Odd, even | Odd, odd |
|---|---:|---:|---:|---:|
| $N_1$ | 3 or 4 | 2 | 5 | 1 |
| $N_2$ | 2 | 5 | 3 or 4 | 1 |

In the first row use 4 when $u+v\equiv0\bmod4$. In the second row use 4 when $u\equiv0\bmod4$. In each remaining ambiguous cell use 3. These answers are independent of the gaps once the repeated letter is in a single stripe.

### Upper bounds

The congruence $n\equiv rs$ needs one level and $R(s)\equiv0\bmod2$ needs two. The formula for $t$ uses three. The congruence modulo four uses four, and subtraction uses five.

* Two odd rows give $r=0$ modulo two. At $N_1$ with $v$ even or $N_2$ with $u,v$ of equal parity we have $n\equiv R(s)$, giving the entries of two.
* At $N_1$ with both rows even, $t\equiv x+y$ follows immediately from the child's length parity. At $N_2$ with the first row odd, $t\equiv vy=0$. In both cases $4\mid R(s)$ now needs just three levels, so four suffice for the final subtraction.
* In the first ambiguous cell $R(s)=(u+v)k+2ul$. In the second $R(s)=(u+2v)k+ul$. When the indicated test for four fails, $R(s)\equiv2n\bmod4$. Three levels suffice.

### Lower bounds through depth four

A single token fixes zero levels, and an even production fixes one. In the two ambiguous cells consider a product of physical length $L$ and put
$$
  S=L+2\sigma k\quad(N_1),\qquad S=L\quad(N_2).
$$
The product fixes two levels if $4\mid S$. Indeed $L$ is then even and the two stripes both have length $L/2$.

* For $N_1$ only $C$ is odd. Each stripe contains $\sigma k$ source letters modulo two, so its expanded length has parity $L/2+\sigma k$.
* For $N_2$ only $B$ is even. Each stripe contains an even number of $B$'s, so its expanded length has parity $L/2$.

Appending one copy of the token $T=C$ increases $S$ by one. Thus an even production gives an odd product fixing two levels after appending an even number of copies.

To fix three levels, start with the even token $A$ for $N_1$ or $B$ for $N_2$. Its two stripes have the same length. The difference of their $S$ values, viewing each stripe as a token word, is
$$
  \pm\bigl(u+2\sigma+(-1)^\sigma v\bigr)\quad(N_1),\qquad
  \pm u\quad(N_2).
$$
Indeed a source letter $A$ adds $u+2\sigma$ or $u$ to the stripe length in computing $S$, and a $B$ adds $v$. For $N_1$ the two contributions have opposite signs exactly when the sources are split. Since $v$ is odd, the expression in parentheses is congruent to $u+v$ modulo four. Thus when the displayed depth is four the two stripe values agree modulo four. Append $2r$ copies of $T$ to give each stripe the same correction $r$ modulo four. This produces an odd product fixing three levels.

### Why the fifth level can be necessary

In both cells of depth 5, write $H$ for the odd source token and $J$ for the even one. The flips of $H$ and its two sections have the form $1,c,c$. Every token product, including every section of one, has the following property.

> Its first flip equals the sum modulo two of the flips of its four second sections.

Indeed sums of flips on any one level add under products because the preceding factor permutes that level. For $N_1$ the three vectors of these sums at depths 0, 1 and 2 are $(1,0,1),(0,0,1),(1,0,1)$ in token order $A,B,C$. For $N_2$ they are $(0,1,1),(1,0,1),(0,1,1)$. Each step multiplies the column by the full incidence matrix modulo two.

At a level already fixed, the next flips add coordinatewise. Number the sites with the earliest bit least significant. The copier $T$ subtracts one. On input $1$ it outputs $0$ and stops. On input $0$ it outputs $1$ and passes the subtraction to the remaining bits. Conjugating by powers of $T$ rotates them cyclically, and the conjugation can use an even number of positive tokens since $T^{16}$ fixes four levels. Rotations of a pair at distance $k$ generate all vectors with even sum on each residue class modulo $k$, for $k=1,2$ on the levels below. Pair any two occupied sites in the class and add the edges joining them.

1. $H^2$ fixes two levels. On each first-bit branch the two next flips have sum one. Indeed the section on that branch is the product of the two sections of $H$ in some order. The two occupied sites thus form an adjacent pair modulo four. This lets even words correct every even vector of four flips.
2. $HT$ fixes the first level and swaps the two children on just one branch. Its four next flips have even sum. Clear them by prepending products from step 1, obtaining an even word $Q$. Its square fixes three levels. In the branch where $Q$ swaps no children, squaring clears the next four flips. In the other branch squaring adds the two pairs of flips and repeats their sum. That sum has just one occupied site, since the branch section has first flip one and its four second flips have odd sum. Thus $Q^2$ gives precisely two sites at distance two modulo eight.
3. Start with $J$. Append $HT$ if needed to make the two section flips equal, then $T^2$ if needed to make both zero. Clear the four next flips by step 1. The eight remaining flips have even sum in each first-bit branch by the displayed property. Step 2 clears them. All corrections have even token length.

This gives an odd product fixing four levels in every such table. The construction needs only the incidence counts and the row parities, so the lower bound still holds when the two copies lie in opposite stripes. It uses no generation test in a finite group.

### Eight short examples

Here are witnesses for the lower bounds, with $P_C=C$ throughout. In each row the displayed word has odd token length and fixes the preceding number of levels.

| Matrix | $P_A$ | $P_B$ | Token word | Levels fixed |
|---|---|---|---|---:|
| $N_1$ | AB | ACAC | A | 3 |
| $N_1$ | AB | ACA | A | 1 |
| $N_1$ | ABC | ACAC | AABCAACCC | 4 |
| $N_1$ | ABC | ACA | A | 0 |
| $N_2$ | ABCB | AC | A | 1 |
| $N_2$ | ABCB | CCACC | AAABCABAB | 4 |
| $N_2$ | ABCBC | AC | AAB | 3 |
| $N_2$ | ABCBC | CCACC | A | 0 |

Check each product by expanding its token word and passing to both stripes recursively. Its flip is zero at every vertex above the indicated depth. [The checker](check_counts.py) also tests that there is an input where the next flip is nonzero. The [optional per-table check](check_trace.py) constructs the correcting words and tests the formula independently on all 24,150 tables through cap nine. The [older prefix calculation](trace_odd.cpp) tests 10,518,528 residue assignments. It is optional. The upper bounds follow directly from (1) and the stripe placements.
