# The seven mask spaces of bounded three-letter XOR clocks

28 December 2026

## 1. What is classified

Fix an alphabet and words $P_i$ over it, with erasure allowed. At each sweep the input $x\in\{0,1\}$ selects the letters of the current word $w$ in positions $x,x+2,\ldots$ counted from zero. The next word $F_x(w)$ is the concatenation of their productions. The output bit is $x+|w|$ modulo two.

Write $V(P)$ for the set of binary streams $m$ realized by some initial word with two properties. First, for every input stream the output is the input plus $m$ over $\mathbb F_2$. Second, the block length is uniformly bounded over all times and input histories for this initial word. The empty word is allowed. Two tables are equivalent here if they have the same $V(P)$. This ignores the implementations, their lengths and their behaviour on words that do not act as clocks.

Let $S$ drop the first bit and let $X$ denote the polynomial variable. Put $V_q=\ker q(S)$, with $V_1=\{0\}$.

**Theorem.** On at most three letters there are exactly seven possible sets $V(P)$.

| $q$ | Complete streams in $V_q$ | Size | Minimum alphabet |
|---|---|---:|---:|
| $1$ | $0^\infty$ | 1 | 1 |
| $X$ | $a0^\infty$ | 2 | 1 |
| $X^2$ | $ab0^\infty$ | 4 | 2 |
| $X(X+1)$ | $ab^\infty$ | 4 | 2 |
| $X^3$ | $abc0^\infty$ | 8 | 3 |
| $X^2(X+1)$ | $abc^\infty$ | 8 | 3 |
| $X(X+1)^2$ | $a(bc)^\infty$ | 8 | 3 |

Letters $a,b,c$ in the stream column are independent bits. The theorem is about complete streams starting at time zero. In particular a fixed three-letter table realizes at most eight masks. The union over all such tables consists of sixteen masks.

## 2. Two closure operations and one deletion

Let $g_w$ be the invertible action of the word on streams. Its inverse exists because the flip on each bit depends only on earlier inputs. Use products in order of application. The sweep rule gives $g_{uv}=g_u g_v$. A bounded block stays bounded inside a concatenation of bounded blocks since each accepts arbitrary inputs. Hence $V(P)$ is a vector space. It is closed under $S$ by taking the word $F_0(w)$.

There is a second useful operation. Keep the even-position letters of $w$ and replace each of them by two adjacent copies of itself. Both input parities on the new word have exactly the same successor $F_0(w)$. Its mask is therefore $0\,Sm$. This operation clears just the first bit. Consequently **every nonzero space contains $\delta=10^\infty$**. Shift a nonzero mask up to a one and add the result to its version with the first bit cleared.

In particular, if $U=SV(P)$, then
$$
V(P)=\{a u:a\in\mathbb F_2,\ u\in U\}
$$
whenever $V(P)\ne0$. It remains to bound the recurrences of suffixes.

## 3. The two available characters

For a stream transformation $h$ write $a(h)$ for its first flip and $h|_x$ for the transformation on the remaining bits when the first input is $x$. Put $h_i=g_{P_i}$ and $H=\langle h_i\rangle$. Sections of arbitrary words belong to $H$, and $H$ is closed under sections, since
$$
(hk)|_x=(h|_x)(k|_{x+a(h)}).
$$
Both sections of a translation by $m$ translate by $Sm$.

If $H$ contains a nonzero translation, its additive characters $H\to\mathbb F_2$ have dimension at most $n-1$ for $n$ letters. Indeed the vector of values on the generators determines a character and cannot be all ones. Otherwise $\chi(h|_0)+\chi(h|_1)$ would be a character agreeing with $a$ on each generator, by counting the letters of $P_i$. It vanishes on translations, whereas some shifted translation starts with one.

For the upper bound fix one bounded clock and work over its reachable alphabet. Let $u=Sm$. If $u=0$ there is nothing to prove. If the shifts of $u$ fail to span both initial bits, they obey a common nonzero linear relation between adjacent bits. Thus $u$ is zero, $\delta$, or $1^\infty$. Otherwise translations in $H$ realize all first-bit pairs.

On two bits the action of $h$ has the form
$$
(x,y)\mapsto (x+a,y+b x+c).
$$
Here $a,b$ are characters and the cross term for $c(hk)$ is $a(h)b(k)$. When $b=0$ identically the independent characters are $a,c$. Otherwise they are $a,b$, since $b$ vanishes on translations. Hence full two-bit projection requires three letters, and precisely two independent characters are available. On one letter even $u\ne0$ was impossible.

If $b=0$, for every character $\chi$ the character $\chi(h|_0)+\chi(h|_1)$ is zero, since it vanishes on translations and these distinguish $a,c$. The common section value is again a character. Iteration starting at $a$ proves that every element of $H$ is a translation. Its mask space has dimension two, and $S$ acts linearly on it. Thus $u$ satisfies a monic binary recurrence of degree at most two.

Suppose $b\ne0$. Write the third output bit as $z+e+d x+f y+jxy$. The coefficient $j=b(h|_0)+b(h|_1)$ is a character vanishing on translations, thus either zero or $b$. In the latter case $f+c$ is a character, since the two cross terms $a(h)b(k)$ cancel. On translations this gives the second flip, impossible for a combination of $a,b$. Thus $j=0$ and the character $f$ is zero or $b$.

When $f=0$, the coefficient $d$ is a character vanishing on translations. Write $d=\kappa b$. Now $e+\kappa c$ is a character $\rho a+\sigma b$. On translations and their sections this gives
$$
u_{t+2}=\kappa u_{t+1}+\rho u_t.
$$
The remaining proof excludes the branch $f=b\ne0$ and the primitive quadratic $X^2+X+1$. The details are included to distinguish constraints on the first bits from those on the periodic tail.

## 4. Counting and the branch $f=b\ne0$

Let $M$ count letters in productions, by rows. Every reachable letter has bounded descendants on all inputs. To follow an occurrence choose the global input so that the preceding prefix gives the desired local bit. Its descendants remain a subword. Independent fair input bits give expected counts after $t$ sweeps from a count row $v$ equal to $v(M/2)^t$. Thus the powers of $M/2$ are bounded entrywise. Every irreducible diagonal block of $M$ has Perron root at most two.

Modulo two let $r=M\mathbf1$, $s=Mr$. Their entries are $a(h_i),b(h_i)$. Since $j=0$ we have $Ms=0$. The three columns $\mathbf1,r,s$ are independent by the missing character and independence of $a,b$. Thus $M$ modulo two is nilpotent of index three. Mark the letters with $s_i=1$. The marked count in either parity of $P_i$ equals $f(h_i)$ modulo two, by taking the two sections.

In this branch each marked letter has at least one marked child in each parity. Choose a strongly connected component meeting the marked set with no other marked component downstream. In its diagonal block $N$ the indicator column $z$ of the marked vertices satisfies $Nz\ge 2z$. Multiplying by a positive left Perron vector gives equality. Strong connectivity forces the entire component to be marked, with exactly two marked children per letter.

**Two marked letters.** Call them $A,B$. The chosen component must reach the unmarked $C$, since otherwise all its productions would have length two and hence $s_i=0$ there. Thus $C$ cannot reach a marked letter. It produces zero or two copies of itself by nilpotence and the growth bound. In either case $h_C$ is trivial. A transformation with no first flip and both sections equal to itself is the identity. Since $r_C=0$ and the total marked count of either marked production is even, $s_A=s_B=1$ implies $r_A\ne r_B$ and both marked counts are odd. Hence $A,B$ are in the same component, with one of each in opposite parities.

The two elements $h_A,h_B$ now have distinct first flips $v$ and sections $h_A,h_B$ in some order. Their common update and output are $v'=x+\eta v+\theta$, $y=x+v$ for fixed bits $\eta,\theta$. In formal series with delay $D$, the output difference for two inputs to the same state equals their input difference times
$$
\frac{1+(\eta+1)D}{1+\eta D}.
$$
This is $1+D$ or its inverse. No positive power equals one. The first successor of our word acts by a positive product of these elements and identities. It cannot be a nonzero translation.

**One marked letter.** Call it $A$. There are exactly two copies of $A$ in $P_A$, one in each parity. Choose $r_B=1,r_C=0$ by independence. The number of $B$'s in $P_A$ is odd, so $B$ cannot reach $A$. From $s_B=0$ it follows that $P_B$ has an odd number of $C$'s. Thus neither auxiliary letter reaches $A$. Their matrix is
$$
\begin{pmatrix} i&p\\q&l\end{pmatrix},
\quad i,q,l\ \text{even},\quad p\ \text{odd}.
$$
If $q=0$, then $i,l$ are zero or two. We have $h_C=1$ (group identity), and $h_B$ translates by $\delta$ or $1^\infty$. Indeed its first flip is one. With no $B$'s in $P_B$ both sections are trivial. With two in opposite parities both sections equal $h_B$. With two in the same parity the sections are $h_B^2$ and the identity, so $h_B^2$ is trivial.

If $q>0$, both diagonals vanish by the component bound, and $pq\le4$, so $p=1,q=2$ or $4$. For $q=4$ write $\Delta g$ for zero first flip and two sections equal to $g$. Since $g_i^2=\Delta h_i$, we have $h_C=g_B^4=\Delta(h_B^2)=\Delta^2 h_C$, so again $h_C$ is trivial and $h_B$ translates by $\delta$.

In these cases put $R=h_A$, $T=h_B$. Sections of $R$ have the form $T^{l_z}R T^{v_z}$ with bit exponents. Split a positive product into factors $T^L R T^U$. Without $R$ we get only zero, $\delta$ or $1^\infty$, excluded by full projection of the shifts of $u$. In each factor $z=x+L$, $y=z+r_A+U$, and the next exponents are $\nu L+l_z,\nu U+v_z$ with $\nu=0$ for $\delta$ and $\nu=1$ for $1^\infty$. The difference multiplier is
$$
\frac{1+(\nu+v_0+v_1)D}{1+(\nu+l_0+l_1)D}.
$$
The coefficients differ since $P_A$ contains an odd number of $B$'s. Again no positive power is one.

For the remaining case $P_B=C,P_C=BB$ the fourth output bit must be $w+bz+Jxy+Ly+Ux+V$, by the third-bit formula on sections. Composition makes $J$ a character vanishing on translations, say $J=\tau b$. The cross terms for $L,d,c$ are respectively $b(h)b(k)+a(h)J(k)$, $b(h)b(k)$, and $a(h)b(k)$. Thus $L+d+\tau c$ is a character, forcing $\tau=0$ on translations. Then $L+d$ must be a multiple of $b$. But $h_B=g_C$ acts by $(x+1,y,z+1+x,w)$, giving $L+d=1$ and $b=0$. This excludes the branch.

## 5. Excluding period three

Suppose a nonzero suffix satisfies the primitive quadratic recurrence. It is purely periodic of least period three. Under independent fair inputs the bounded reachable words form a finite Markov chain. In any reachable closed irreducible class every letter occurs somewhere. Otherwise the letters occurring there form a closed alphabet of at most two symbols giving period three, already excluded. A stationary distribution on this class gives a strictly positive expected count row $v$ with $vM=2v$.

When $b=0$, the two-dimensional translation space of $H$ is spanned by shifts of the period-three mask. Shift permutes its three nonzero elements cyclically. Call a letter live if $h_i$ is nontrivial. Each live production has a live letter in each parity, since the two sections are equal and nontrivial. Multiplying the live indicator inequality by $v$ gives exactly one live letter per parity. Thus the shift of each live mask is another live mask. All three distinct live masks must occur. But then every production has length two, contradicting $a\ne0$.

In the other branch we must have $f=j=0$, $d=b$ and $e+c=a+\sigma b$. Each stripe has an even number of marked letters. Also
$$
e(h_i)=c(h_i|_0),\qquad d(h_i)=c(h_i|_0)+c(h_i|_1).
$$

For a reducible matrix all diagonal blocks are nilpotent modulo two. With three singleton components in topological order $A,B,C$, the diagonal entries are even and $M_{AB},M_{BC}$ odd since $M^2\ne0$ modulo two. Stationarity makes the last two diagonal entries zero. Thus $P_B=C^p$ with $p$ odd and $P_C$ empty, violating $e+c=a+\sigma b$ on $h_B$.

With one singleton and one irreducible pair there must be an edge between the components, again since $M^2\ne0$ modulo two. The pair has equal diagonal parities and each diagonal is below two. With diagonal ones both other entries must be one. With zero diagonal the off-diagonal product is positive, even and at most four. Two entries of two would make $M^2=0$ modulo two. If the pair is the sink, its Perron root is strictly below two by the incoming contribution to $vM=2v$. Hence up to exchange $P_B=C,P_C=BB$. On $h_C$ we get $a=b=e=0,c=1$, impossible.

If the pair is the source its Perron root equals two and the sink $C$ erases. With zero diagonal the off-diagonal entries are one and four, in that order. Only $A$ is marked. Both stripes of $P_B$ have even numbers of $A$'s, so $c(h_B)=0$. Only one $B$ and some erasers occur in $P_A$, giving $d(h_A)=0$ instead of one. With all four entries one, both $A,B$ are marked and $r_A\ne r_B$. In each source production the two marked letters occupy the same stripe. The corresponding section has first flip one, and its $c$ value is also one by $d=b$. The other section is trivial. Thus $e=c$ for both generators, forcing $r_A=r_B$.

Finally for irreducible $M$ take positive right weights $w_1\le w_2\le w_3$ with $Mw=2w$. Equal weights give even lengths. Otherwise the first edge out of the minimum weight set must consume its entire production budget in one letter of weight $2w_1$. If $w_1<w_2<w_3=2w_1$ the middle row cannot use its own letter and $2w_2=3w_1$. If $w_2=2w_1<w_3$ the middle row must reach $w_3$, forcing $w_3=3w_1$ or $4w_1$. This gives the following complete check. Enumerate each row $z$ by $z\cdot w=2w_i$, retain strong connectivity, and require $M^2\mathbf1\ne0,M^3\mathbf1=0$ modulo two.

| Weights | Matrices | Connected | Retained | Row multisets up to tied weights |
|---|---:|---:|---:|---|
| 1,1,2 | 144 | 28 | 2 | AB, C, ABC |
| 1,2,2 | 108 | 22 | 4 | B, AAC, AAAA or BB |
| 1,2,3 | 56 | 6 | 0 | |
| 1,2,4 | 72 | 6 | 2 | B, C, AAAAAAAA or AAAABB |
| 2,3,4 | 24 | 2 | 0 | |

In the first representative both $A,B$ are marked and occur in opposite stripes of $P_A$, impossible. In all remaining representatives only $A$ is marked and $P_A=B$, so $d(h_A)=c(h_B)=1$ is required. But $P_B$ must be $ACA$ in the second row and $C$ in the fourth. Both give $c(h_B)=0$. This completes the exclusion.

## 6. From individual recurrences to whole tables

Every suffix belongs to one of the spaces killed by $X^2$, $X(X+1)$, $(X+1)^2$. Their union is not itself a subspace. To avoid an invalid inference from a finite union over a finite field, take the minimal polynomial $p$ of shift on $U=SV(P)$. The space is finite since all its vectors have the recurrences just listed. We have $p=X^i(X+1)^j$ with $i,j\le2$. By coprime decomposition there is a vector of minimal polynomial $p$. Simply add a vector of maximal exponent from each nonzero primary part. Thus $i+j\le2$.

Moreover $U=\ker p(S)$ in the full stream space. A cyclic vector gives the lower dimension bound $\deg p$ and the first $\deg p$ bits determine a solution, giving the upper bound. For nonzero $V(P)$ the independent first bit now gives $V(P)=V_{Xp}$. For one or two letters Section 3 gives the corresponding shorter list. This proves completeness.

## 7. Witnesses

Use an eraser $C\to\varepsilon$ in every nontrivial case below. The basis words in one row can be concatenated independently.

| Polynomial | Other rules | Basis words |
|---|---|---|
| $X$ | none | C |
| $X^2$ | $B\to C$ | C, BB |
| $X(X+1)$ | $A\to AAC$ | C, AAC |
| $X^3$ | $A\to B,\ B\to C$ | C, BB, AAAA |
| $X^2(X+1)$ | $A\to AAC,\ B\to C$ | C, BB, AAC |
| $X(X+1)^2$ | $A\to BBC,\ B\to AA$ | C, AA, BBC |

These give the indicated dimensions by direct sweeps. The three dimension-three spaces are maximal. The dimension-two witnesses already achieve the two-letter maximum. For the zero space use $A\to A$. From a nonempty word repeated zero input eventually leaves one letter forever, while repeated ones empty it. Adding duplicate letters with the same production as an existing letter preserves the spectrum by identifying the copies. Thus every listed case also occurs on exactly three symbols.

The three maximal spaces have eight elements each. Their pairwise intersections have sizes four, two and four, and their triple intersection has size two. The union therefore has size sixteen. This classifies behaviour at the XOR interface. The [decision theorem](Complete.md) takes an arbitrary table to its class. Equivalence under renaming and lower bounds on universal tag systems with other interfaces are separate questions.

The sweep convention follows L. de Ferrière, [A Universal Six-Symbol 2-Tag System with Cycle Detection, Section 2](https://github.com/wraitii/tag-systems/blob/036871664d88f11c25dac57dd04065dcdbe771f2/paper/six-symbol-tag.tex).


ChatGPT and Codex did most of the research work.
