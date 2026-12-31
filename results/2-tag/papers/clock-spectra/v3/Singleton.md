# Nonclosed critical singletons on three letters

28 December 2026. ChatGPT and Codex did most of the research work.

We use the bounded XOR interface of [ClockSpectra.md](ClockSpectra.md) and the procedure [singleton_source.py](singleton_source.py). Production tokens are entire blocks $h_i=g_{P_i}$. Their products act in order of application. A pulse $\delta=10^\infty$ requires two positive token identities of consecutive lengths, allowing an empty identity. Every nonzero spectrum contains a pulse.

## 1. Exhaustion of the incidence types

Assume that expectation pruning has left three letters, all productions are nonempty, and no critical component is closed. Let $A$ be a critical singleton. Its production contains exactly two copies of $A$ and at least one other letter. No other critical component can lie upstream or downstream of $A$, by the pruning condition.

If a letter $B$ can reach $A$, the remaining letter $C$ must be the downstream component, with $P_C=C$. Then $P_A$ uses only $A,C$ and $P_B$ contains $A$ and at most one $B$. We treat zero copies of $B$ in Section 3 and one copy separately in Section 4.

Suppose instead that $A$ has no incoming edges from other letters. If there is a second critical component, it must be another singleton $B$. Both $A$ and $B$ feed the same copying singleton $C$ and neither feeds the other. This is the independent case of Section 3.

Otherwise the incidence matrix $N$ of the lower pair $B,C$ has spectral radius strictly below two. If its determinant is odd the class is I by [sink_odd.md](sink_odd.md). For an irreducible lower pair with even determinant, write its diagonal entries as $u,v\in\{0,1\}$ and its off-diagonal entries as $s,t>0$. The inequality
$$
st<(2-u)(2-v)
$$
rules out $u=v=1$. If $u+v=1$, it forces $st=1$, giving odd determinant. Thus $u=v=0$ and $st=2$, since $st$ is positive, even and below four. Up to renaming the rules are $P_B=C$, $P_C=BB$, which give I by [sink_radix.md](sink_radix.md).

A reducible lower pair has a terminal singleton, say $P_C=C$. The number of copies of $B$ in $P_B$ equals the determinant, so in the remaining even case $P_B=C^k$ with $k\ge1$. This gives the general calculation below.

## 2. A source above two positive shifts

Assume $P_B=C^k$, $P_C=C$ and $P_A$ contains exactly two copies of $A$. Simultaneous bitwise complementation preserves XOR masks and exchanges the two stripe labels at every step. Read the complemented bits least significant first as a 2-adic integer. Then $T=h_C$ adds one and $h_B=T^k$. Write $R=h_A$, $r=|P_A|\bmod 2$ and
$$
M=k\,\#_B(P_A)+\#_C(P_A)>0 .
$$
For input bit $x$, the stripe in $P_A$ begins at physical position $1-x$ counted from zero. Weights on a stripe assign $k$ to each $B$ and one to each $C$. The flip $r$ always uses the physical length of the original production.

In the token expansion replace every lower block $h_B$ by $k$ copies of $T$. This preserves the physical word. If a product has $s$ copies of $R$ and $N$ copies of $T$, the next number of lower tokens after this replacement is at most
$$
N/2+(s+1)/2+sM .
$$
Indeed each run of $T$ contributes at most half its length rounded up. Boundedness is therefore equivalent to a uniform bound on the number of copies of $R$. The following calculations extend [Triangular.md, Section 6](Triangular.md) to the weighted lower alphabet.

### 2.1. Opposite stripes

When the two copies of $A$ lie in opposite stripes, every section keeps one $R$. Let $l_x,u_x$ denote the weights before and after the unique $A$ in stripe $x$. The recursion
$$
R(2n+x)=2\big(R(n+l_x)+u_x\big)+(x\oplus r)
$$
has the unique solution
$$
R(n)=\lambda n+b_0,\qquad
\lambda=\frac{(-1)^r+2(u_1-u_0)}{1+2(l_0-l_1)},\qquad
b_0=-r-2(\lambda l_0+u_0).
$$
The denominator is odd. Substitution verifies both equations, and induction on prefix length proves uniqueness.

Every nonempty identity must include a copy of $R$, since the other two tokens are positive shifts. Its slope is a positive power of the rational number $\lambda$. Thus $\lambda\notin\{1,-1\}$ gives I. For $\lambda=-1$ the intercept is integral. Choose nonnegative $i,j$ with $j-i=-1-b_0$. Then $T^iRT^j$ sends $n$ to $-n-1$, giving the all-ones translation as a suffix. Doubling each token index realizes this suffix with initial bit zero, and the pulse allows either initial bit. Two distinct affine reflections cannot both be XOR translations since their product is a nonzero ordinary shift of infinite order. This proves IV.

For $\lambda=1$ the displacement of $R$ is $-M$. Indeed the two stripe equations imply $l_1+u_1=l_0+u_0+r$. Pass the three displacement arrays $(-M),(k),(1)$ to [Periodic.md](Periodic.md). In particular each of the shifts $k$ and $1$ still costs one token.

### 2.2. Same stripe

Suppose the copies share stripe $z$. In this stripe let $l,j,u$ denote the weights before, between and after the two copies, and let $v$ be the weight of the other stripe. Put
$$
a=2l-z,\qquad b=2u+(z\oplus r),\qquad d=j-a-b,\qquad e=l+u+v .
$$
Temporarily allow signed powers of $T$. For $U=T^aRT^b$ the carry formula $(T^h)|_x=T^{\lfloor(x+h)/2\rfloor}$ gives root flip zero and
$$
U|_0=UT^dU,\qquad U|_1=T^e.
$$
Here the external shifts on the active section are $T^a,T^b$ and their combined contribution on the passive section is $T^{l+u}$. The equations hold on formal products when all $R$ tokens are retained and only adjacent shifts are combined. The initial shift permutes prefixes of every fixed length, so normalization preserves the supremum of source counts. For $d=0$, repeated zero inputs give $U^{2^n}$ at depth $n$. The source is unbounded and the remaining positive shifts allow no nonempty identity. Thus the class is I.

For $d\ne0$, put $q=v_2(d)$, $d_i=d/2^i$, $U_0=U$, $e_0=e$, and define
$$
U_{i+1}=U_iT^{d_i}U_i\quad(0\le i\le q),\qquad
e_{i+1}=2e_i+d_i/2\quad(0\le i<q).
$$
Induction using even $d_i$ for $i<q$ gives root flip zero and sections $U_{i+1},T^{e_i}$ for $U_i$ through $i=q$. For $W=U_{q+1}$ the root flip is one. With $f=(d_q-1)/2+e_q$ its sections are
$$
W|_0=WT^f,\qquad W|_1=T^{f+1}W .
$$
Hence every later section contains one formal $W$ surrounded by shifts. This bounds the original source count by $2^{q+1}$ and proves physical boundedness.

The last equations give $W=T^{-d_q-2e_q}$ by substitution and uniqueness on prefixes. Start a displacement list with the single value $-d_q-2e_q$. For $i=q,q-1,\ldots,0$, replace each entry $c$ in order by the pair $(2c,2e_i)$. This uses the two sections of $U_i$ and produces the displacement array $D$ of $U$. The array of $R$ has entries
$$
D_R(s)=D((s-a)\bmod |D|)-a-b,\qquad 0\le s<|D| .
$$
Its mean is $-M$. In fact means add under composition because the actions permute residues. Averaging the two sections of $R$ gives $\mu(R)=2\mu(R)+M$, since the first-bit changes average to zero and the suffix changes are doubled. Pass $D_R,(k),(1)$ to [Periodic.md](Periodic.md) for the identity-length gcd test and the suffix tests.

## 3. Independent sources and a parent without a self-copy

When $P_A$ uses only $A,C$ with two copies of $A$, at least one $C$, and $P_C=C$, the opposite-stripe formula always gives $\lambda=1$. Indeed $l_1+u_1=l_0+u_0+r$ by the physical stripe lengths. Thus the calculation of Section 2 either detects an unbounded source or gives a bounded source with negative mean and a periodic displacement array. The two-letter subsystem alone has class I. In the bounded case an identity with $s$ copies of $R$ needs $Ms$ copies of $T$ by its mean, and its length is a multiple of $1+M>1$. In the unbounded case only $T$ remains.

For independent critical singletons $A,B$ feeding $C$, apply this calculation separately to each source. If either is unbounded, omitting it leaves at most the two-letter subsystem just considered, giving I. Otherwise use the two displacement arrays together with $(1)$ in [Periodic.md](Periodic.md).

Finally let $P_B$ contain $A$ and no $B$, with $P_A,P_C$ as in the first paragraph of this section. If $A$ is unbounded, $B$ is also unavailable by reachability, giving I. Otherwise every section of $h_B$ is a fixed finite product of bounded tokens $R,T$, so $h_B$ is bounded. Let $H$ be the period of $D_R$. For each $0\le s<2H$, put $x=s\bmod2$, start $n=\lfloor s/2\rfloor$ and scan the stripe of $P_B$ beginning at $1-x$. At a $C$ increase $n$ by one. At an $A$ increase it by $D_R(n\bmod H)$. The parent displacement is
$$
D_B(s)=2n+(x\oplus (|P_B|\bmod 2))-s .
$$
Adding $2H$ to the input increases every intermediate $n$ by $H$, so this is the full periodic array. Use $D_R,D_B,(1)$ in [Periodic.md](Periodic.md).

## 4. An upstream rule with one self-copy

Suppose $P_C=C$, $P_A$ contains two copies of $A$ and $p>0$ copies of $C$, and $P_B$ has one $B$, $f>0$ copies of $A$ and $g\ge0$ copies of $C$. **This always gives I.** For odd $p$ the incidence matrix squared applied to the all-ones column gives the all-ones column modulo two. Assume $p$ even and $A$ bounded.

All integer displacements of $R=h_A$ equal one modulo $p+1$. This follows from $-p$ for a split rule. Otherwise in Section 2 the inactive stripe has $v=(p+2)/2$, giving $d+3e=p+2v=2(p+1)$. The two branches of each normalized stage have means with half-difference $-2^i(d+3e)$ by [Triangular.md, Section 6.4](Triangular.md). Starting from the final constant and working backwards, every entry equals its stage mean modulo $p+1$. Undoing the shifts gives the claim.

Exactly one occurrence of $S=h_B$ survives among its two sections, surrounded by periodic actions. There is a unique input $\xi$ keeping it at every depth, since preceding factors are bijective on the next bit. Elsewhere the displacement is an integer and locally constant, by going down to the first section without $S$. On each compact annulus $v_2(n-\xi)=j$ it has a finite mean $m_j$ for uniform binary input.

Suppose an identity product contains $S$. Choose an input at which its first $S$ receives $\xi$. On sufficiently small annuli about that input all factors receiving nonsingular arguments at the center have constant displacement. Every occurrence receiving $\xi$ there contributes exactly $m_j$ on average, since a binary-tree isometry sends the uniform annulus to the uniform annulus. Total displacement vanishes on each such annulus, so $m_j$ is eventually constant. This justifies the mean
$$
\mu(S)=\sum_{j\ge0}2^{-j-1}m_j
$$
as a limit of integrals outside shrinking cylinders about $\xi$.

For a product with one occurrence of $S$ between periodic maps, this trimmed mean is additive. The omitted cylinder maps to the corresponding cylinder at the singular input and bounded terms have vanishing omitted contribution. For the two sections of $S$ the low bit change has mean zero, tail displacements double and each section has measure one half. The surviving section uses the same trimmed limit one level down. Adding the two section means gives
$$
\mu(S)=\mu(S)-pf+g,
$$
forcing $g=pf$.

Now $|P_B|=1+(p+1)f$. On even input a physical letter adds one. On odd input its displacement is twice its token displacement on the tail minus one. For $A,C$ these are congruent to one modulo $p+1$. The same congruence holds for $S$ off $\xi$ by induction on the number of surviving self-copies along the input, starting on the inactive stripe. Thus any identity containing $S$ has length divisible by $p+1$, by evaluating away from the finitely many singular positions. Identities without $S$ already have this divisibility, which also covers the case where no identity uses $S$.
