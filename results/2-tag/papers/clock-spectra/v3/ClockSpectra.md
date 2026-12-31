# The seven mask spaces of bounded three-letter XOR clocks

31 December 2026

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

## 2. Sections, stripes and the free first bit

The action $g_w$ is invertible. One can recover successive input bits because each output flip depends only on earlier inputs. Use products in order of application and write $g_x$ for the section of an action $g$ after input $x$ (with $g_w$ reserved for a physical word). For a concatenation the second block receives exactly the first block's output. Thus
$$
g_{uv}=g_u g_v,\qquad (gh)_x=g_x h_{g(x)},\qquad (g_w)_x=g_{F_x(w)}.
$$
Since the output on the left ranges over all histories, descendants of a factor can be followed under arbitrary local inputs. A word is bounded exactly when every letter occurring in it is bounded. The set of bounded letters is closed under the productions. Restrict to this set once for the whole proof, and write $n$ for its size.

Concatenation adds masks and a section shifts a mask. Thus $V=V(P)$ and $U=SV$ are shift-invariant vector spaces. Write $h_i=g_{P_i}$ for a token. Each stripe of a word, the indices of one parity, specifies a token product. Let $\Lambda(u)$ be the set of possible numbers of tokens in products translating by $u$, including the empty product when $u=0$. Then
$$
au\text{ is realized at length }2j+a
\quad\Longleftrightarrow\quad
j,\ j+a\in\Lambda(u).
$$
Both sections must translate by $u$. Conversely interleave the two index words, starting with the longer. Consequently $U$ is exactly the set of token translations, and every $u\in U$ admits $0u\in V$. If $V\ne0$, shift to a leading one and clear it. Adding the two masks gives the pulse $\delta=10^\infty$. Hence $V=\{au:a\in\mathbb F_2,\ u\in U\}$.

In particular $V\ne0$ is equivalent to $\gcd\Lambda(0)=1$, with the singleton $\{0\}$ having gcd zero. The pulse requires consecutive identity lengths. Conversely a finite integer combination giving one separates into two nonnegative sums differing by one, both identity lengths by concatenation. With an eraser we can always pad a product by one token. The minimum length of $au$ then equals $a+2\min\Lambda(u)$.

**A common length.** On any alphabet suppose just one bounded token translates, say by $v$. For each $d\ge0$,
$$
 \text{all masks in }V\text{ cost at most }2d+1
 \quad\Longleftrightarrow\quad d\in\Lambda(u)\text{ for every }u\in U.
$$
If the right side holds, realize $u+v$ at length $d$ and append this token. This realizes $u$ at length $d+1$, giving the bound by interleaving. Conversely $V$ is nonzero, since either $v\ne0$ or the single token is an identity. For each $u$ a program for $1u$ has length $2j+1$ with $j\le d$. Thus $j,j+1\in\Lambda(u)$. Two copies of the fixed token are an identity, so **every** length from $j$ onwards belongs to $\Lambda(u)$.

In particular if $d$ is the first common length, the largest minimum is **exactly** $2d+1$. For $d>0$ choose a suffix missing at $d-1$ and prepend one. At $d=0$ take the pulse. More generally, whenever an identity of length two exists, the lengths $2j+1$ for $1u$ are exactly those for which all integers from $j$ onwards lie in $\Lambda(u)$. If $p,q$ are the least even and odd token lengths for $u$, this gives $\ell(0u)=2\min(p,q)$ and $\ell(1u)=2\max(p,q)-1$.

## 3. The two available characters

If $U=0$ we obtain I or II. Otherwise form the monoid $H$ of all token actions. It is closed under sections because the two stripes of $P_i$ index the sections of $h_i$. On the first two bits write
$$
g(x,y)=(x+a(g), y+c(g)+xb(g)).
$$
For a bit function $e$ on $H$ put $De(g)=e(g_0)+e(g_1)$ and $\partial e(g,h)=e(gh)+e(g)+e(h)$. A function with zero defect is a character. Composition gives
$$
\partial a=\partial b=0,\qquad
\partial c=a\otimes b,\qquad a(g_x)=c(g)+xb(g),\qquad Da=b,
$$
where $(a\otimes b)(g,h)=a(g)b(h)$. A letter is **marked** if $b(h_i)=1$.

The transfer $D$ of a character is a character. Multiplication permutes the two sections of the second factor, leaving their sum unchanged. Every transfer vanishes on translations. When $D\chi=0$ for a character $\chi$, the common value $\chi(g_0)=\chi(g_1)$ is itself a character.

A character of the group generated by the tokens restricts to one of the monoid. This restriction is injective. It suffices to work in the monoid, since all suffixes under study have positive representatives, allowing the empty word.

No character can be one on all $n$ tokens. Such a character would have $D\chi(h_i)=|P_i|\bmod 2=a(h_i)$, so $D\chi=a$. This fails on a translation whose first bit is one, present since $U$ is nonzero and shift invariant. Characters are determined by their values on the tokens, so their dimension is at most $n-1$. Thus $n\ge2$.

If the first pairs of $U$ have rank one, the unique nonzero pair is $10$ or $11$. Shifting gives $u_{j+1}=0$ for all $u,j$ in the first case and $u_{j+1}=u_j$ in the second. These are III and IV. Otherwise all four pairs occur. For $b=0$ the characters $a,c$ are then independent. For $b\ne0$ the characters $a,b$ are independent because $b$ vanishes on translations. Hence $n=3$ and the indicated pair is a basis.

**Vanishing shear.** When $b=0$, $Dc$ vanishes on translations and must be zero. Consequently $c(g_x)=\rho a(g)+\kappa c(g)$ for some fixed bits $\rho,\kappa$.

**Nonzero shear.** Every character vanishing on translations is a multiple of $b$. In particular $Db$ is zero or $b$. In the latter case $D(a+b)=0$ would give a character $(a+b)(g_0)$ reading the second bit on translations. Only the first bit can be read by a combination of $a,b$. Hence $Db=0$ and the common section value $b(g_x)$ is zero or $b(g)$.

Postpone the persistent case $b(g_x)=b(g)\ne0$ (as functions) to Section 5. When all sections have shear zero, the defect of $c$ vanishes on products of sections. Hence $Dc=\kappa b$. The defect of $g\mapsto c(g_0)$ is $a\otimes Dc$, since the second factor is read at $a(g)$ instead of zero. Thus $c(g_0)+\kappa c(g)$ is a character $\rho a+\sigma b$.

The two vanishing-section cases now have the same law, with $\sigma=0$ available when $b=0$. For $y=c(g)+xb(g)$ it reads
$$
(a,b,c)(g_x)=(y,0,\kappa y+\rho a(g)+\sigma b(g)). \tag{1}
$$
On translations and their shifts this gives a single recurrence for the fixed table,
$$
u_{j+2}=\kappa u_{j+1}+\rho u_j\qquad (u\in U,\ j\ge0). \tag{2}
$$

## 4. Four labels for the primitive quadratic

**Maximum principle.** Give each letter a nonnegative integer weight $q_i$ and let $Q$ add these weights on words. Suppose $Q(P_i)\ge2q_i$. Since every occurrence contributes to exactly one child,
$$
Q(F_0(w))+Q(F_1(w))=\sum_{i\text{ in }w} Q(P_i)\ge2Q(w).
$$
For a bounded word of positive weight choose a descendant of maximum weight, allowing the empty input history. Both children attain the same maximum, as do all further descendants. Every inequality for a letter occurring there is an equality. These letters form a closed set because the two children together use all the productions.

**Four-label lemma.** Suppose (1) holds on the tokens with $\kappa=\rho=1$ and a common $\sigma$. The alphabet can have any finite size. If a bounded word contains a letter whose token acts nontrivially on the first two bits, the alphabet must contain all four labels defined below.

For an unmarked token use its first two flips $ac$ as label. Give every mark label $01$. Weights count physical occurrences. The entries in the third column are pairs of flips of the two stripe products.

| Token | Weight | Pairs on the stripes, in either order |
|---|---:|---|
| Unmarked $00$ | 0 | $00,00$ |
| Unmarked $01$ | 2 | $11,11$ |
| Unmarked $11$ | 2 | $10,10$ |
| Unmarked $10$ | 2 | $01,01$ |
| Mark with first flip $a$ | 1 | $(0,a+\sigma),(1,1+a+\sigma)$ |

In each stripe the shear is zero, so marks occur in even number. A nonzero pair costs at least two because a single mark is impossible and weight-zero factors act trivially on both bits. The table gives $Q(P_i)\ge2q_i$.

Pass to the closed set at a positive maximum. For each mark the stripe with first flip zero has weight zero, forcing $a=\sigma$. The other stripe gives $11$. Every nonzero stripe costs exactly two. Once weight-zero factors are removed, one unmarked letter must carry the required pair, or two marks must supply it. The latter have the same first flip $\sigma$. They can therefore give only $01$ among nonzero pairs, which is their common label.

Thus any nonzero label forces the next one in $01\to11\to10\to01$. All three occur. A parent labelled $11$ has a stripe of type $10$ on each side. Each contains exactly one positive letter. Yet this parent has odd production length. This forces label $00$ as well, proving the lemma.

Full projection supplies a bounded word with second mask bit one. Its first stripe product flips the first bit, so at least one of its letters has a positive token weight. Hence (2) cannot have $\kappa=\rho=1$ on three letters.

## 5. Persistent shear

Here $b\ne0$ and $b(g_x)=b(g)$. Weight marks by one and all other letters by zero. Every marked production contains an odd number of marks in each stripe. Starting from a bounded marked letter, the maximum principle gives a closed set containing a mark in which each marked production has one mark per stripe and the others contain none.

On this set write $r_i=a(h_i)$ and $s_i=b(h_i)$ and let $M$ count occurrences in the productions. Over $\mathbb F_2$,
$$
 M\mathbf 1=r,\qquad Mr=s,\qquad Ms=0.
$$
The first equation counts letters, the second uses $Da=b$, and the third follows from $Db=0$. Since $s\ne0$, applying $M^2$ and then $M$ to a linear relation proves independence of $\mathbf 1,r,s$. The closed set therefore has all three letters and their pairs $(r_i,s_i)$ are distinct.

**Lower products.** Products containing no marks have zero shear. Their sections are lower and $c$ adds on them. We show that $c=\nu a$ on this monoid for a fixed bit $\nu$. With two marks the only lower letter $C$ produces just copies of $C$. Hence $0=s_C=r_C^2$ and $c(h_C)=0$, so take $\nu=0$.

For one mark $A$, arrange $r_B=1,r_C=0$ and put $c_C=c(h_C)$ and $d=Dc$. Adding both section defects gives
$$
\partial d(g,h)=\sum_{x=0}^1 a(g_x)b(h_{x+a(g)})=b(g)b(h).
$$
Set $e=d+c_C a$. This has the same defect. Each lower production contains an even number of $B$'s by the formula for $s_i$. Summing $c$ over both stripes of either lower row gives $d(h_i)=r_i c_C$. Thus $b=e=0$ for both lower generators.

The two values $b,e$ on a product are determined by their values on its factors. A factor with both zero can be deleted anywhere. Hence a product $g$ with $k$ marks has $e(g)=e(h_A^k)$. Both sections have the same value, since each marked token contributes exactly one mark to each section and each lower token contributes none. On translations $d=0$, giving $e=c_C a$. A translation starting with $01$ has first flip zero and its section has first flip one. Equality forces $c_C=0$. Now $\nu=c(h_B)$ works. In both cases a lower action translates by $a(\nu a)^\infty$ since its sections multiply the first flip by $\nu$.

Equivalently $b+2e$ adds modulo four. The defect $b(g)b(h)$ is the carry in adding the low bits. This is the encoding in the formal proof. The argument uses persistence of the shear and the exact mark counts. A closed alphabet with zero shear alone need not act by translations. For example, with $B\to C$ and $C\to BB$ both tokens have shear zero, yet the third flip of $h_B$ depends on the first input.

**One affine law.** Put $z=c+\eta a$. For suitable bits $\eta,\theta$ we claim
$$
 z(g_x)=\nu z(g)+\theta b(g) \tag{3}
$$
for every product containing at most one mark. It holds for lower products since $a(g_x)=\nu a(g)$. With one marked generator take $\eta=d(h_A)$. Then $Dz(h_A)=d(h_A)+\eta b(h_A)=0$. Both section values agree, and adding $\nu z(h_A)$ to that common value defines $\theta$. With two marked generators $A,B$ ordered by first flips $0,1$, take $\eta=c(h_A)+c(h_B)$ and $\theta=c(h_A)$. Each marked generator has $z=\theta$, as does either section, since it has exactly one mark and the lower factors have both flips zero.

For the product calculation, $J_x(g)=z(g_x)+\nu z(g)$ satisfies
$$
 J_x(gh)=J_x(g)+J_{x+a(g)}(h)
            +\bigl(a(g_x)+\nu a(g)\bigr)b(h)
$$
by $\partial z=a\otimes b$ and persistence of the shear. If $gh$ has at most one mark, the last term vanishes. Indeed if $h$ has a mark then $g$ is lower. This proves (3) by induction.

**Differences.** Starting at a marked token, every section has exactly one mark. Hence $z$ follows $z'=\nu z+\theta$, independent of the input. The first flip updates by $a'=x+c=x+\eta a+z$. Comparing two runs from the same token, their input, output and first-flip differences $X,Y,s$ obey
$$
Y=X+s,\qquad s'=X+\eta s,\qquad s_0=0.
$$
Let $Z$ delay a binary stream by one position, inserting an initial zero. If $\eta=0$ we have $s=ZX$, so $Y=X+ZX$. If $\eta=1$ we have $s=ZY$, so $X=Y+ZY$. The direction is the same at every mark. Lower tokens preserve differences. Thus with $k$ marks the differences at the two ends of the product are related by $k$ applications of $1+Z$ in the indicated direction. Each application moves the last one of a nonzero finitely supported stream one place later. On a translation both differences can be chosen equal to the pulse. Therefore $k=0$, giving $c=\nu a$ on translations, contrary to full projection.

## 6. A single recurrence for the table

At full projection the remaining possibilities in (2) are $X^2,X(X+1),(X+1)^2$. Each recurrence determines a unique suffix from its first pair. Since all four pairs occur, $U$ is the entire solution space. Adding the free bit gives precisely V, VI or VII. The earlier rank bounds give the other rows and all minimum alphabet lower bounds.

The primitive quadratic is sharp at four letters. Take
$$
E\to\varepsilon,\qquad A\to BB,\qquad B\to CCE,\qquad C\to AAE.
$$
The four tokens have labels $00,01,11,10$ in this order. Each flips by its first coordinate and goes on either input to the token of label $(c,a+c)$. The four tokens therefore give exactly the four solutions of $u_{j+2}=u_j+u_{j+1}$ and their products give no others. The empty product suffices for zero and one token is optimal for every nonzero suffix. The length formula gives $a+2[u\ne0]$ for $au$. In particular $BB$ realizes $(011)^\infty$.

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

## 8. Equality at four letters and the cost of a period-three suffix

The arguments in Sections 3–6 classify all tables on at most three letters. Here we keep just the **primitive section law** and allow any finite alphabet. Before restricting to bounded letters, require that for some fixed bit $\sigma$ and every original token $g=h_i$,
$$
 b(g_x)=0,\qquad c(g_x)=a(g_x)+a(g)+\sigma b(g)\quad(x=0,1). \tag{4}
$$
Only the two sections of each generator need testing. This is an extra hypothesis at four or more letters. It applies to the two families below.

**Proposition.** Under (4), either the spectrum is I or II, or the table has an eraser and the spectrum consists precisely of
$$
 au,\qquad a\in\mathbb F_2,\qquad u_{j+2}=u_j+u_{j+1}\quad(j\ge0).
$$
The last case holds exactly when some bounded word has positive weight in Section 4. Write $d(u)$ for the least token length of such a suffix. The minimum physical length for $au$ is $a+2d(u)$, with $d(00)=0$, $d(10)=d(11)=1$ and
$$
 d(01)=
 \begin{cases}
  1 &\text{if a bounded unmarked token has pair }01,\\
  2 &\text{otherwise}.
 \end{cases}
$$
Here a pair stands for the unique suffix it determines.

**Proof.** A nonzero suffix can be shifted to start with one, so it gives a positive bounded word as in Section 4. Conversely take any such word and pass to a maximum of $Q$. The support below it is closed, all its letters are bounded and all four labels occur there.

First suppose there is no eraser. Increase all zero weights to one, writing $q'_i=\max(1,q_i)$. Then $Q'(P_i)\ge2q'_i$ still holds. If $q_i=0$, the row $P_i$ has positive even length and hence new weight at least two. Starting at the first maximum, pass to a maximum of $Q'$. The original mass stays positive and constant. Every positive letter below the second maximum satisfies
$$
 Q'(P_i)=2q'_i=2q_i=Q(P_i).
$$
Consequently the positive letters there form a nonempty closed set with equality throughout. The equality argument in Section 4 forces a zero-weight letter in this set, a contradiction.

Next, (4) propagates to products. In the section $g_x h_{x+a(g)}$ both factors have shear zero, so their second flips add. Summing the two equations gives (4) for $gh$ by additivity of $a,b$. For an unmarked product both sections have the rotated pair, hence it translates by the solution with its initial pair, by induction on input length. A marked product has input-dependent second flip. Thus only the stated suffixes occur.

Labels $10,11$ on the closed set give single bounded unmarked tokens. Their product supplies $01$ if that pair is unavailable in one token. A nonzero pair needs at least one token, and only an unmarked token can suffice. This proves the token prices. The eraser and the stripe criterion give the exact lengths and both choices of the leading bit. $\square$

**Four-letter normal forms.** Under (4) with a bounded positive word, four letters suffice exactly as follows. Name the letters $E,A,B,C$ by the labels $00,01,11,10$. Then $P_E=\varepsilon$. Split each remaining row into its two ordered stripes **before** deleting all occurrences of $E$. The following table gives the original row parity and the two resulting strings. The order of the two stripes of marked $A$ may be interchanged.

| Letter | Unmarked $A$, parity | Stripes | Marked $A$, parity | Stripes |
|---|---:|---|---:|---|
| $A$ | 0 | $B,B$ | 1 | $B,\varepsilon$ |
| $B$ | 1 | $C,C$ | 1 | $C,C$ |
| $C$ | 1 | $A,A$ | 1 | $AA,AA$ |

Every placement of erasers respecting these data works. The two columns give $d(01)=1$ and $2$, respectively.

**Necessity.** Four distinct labels on four letters give a bijection. The eraser has label $00$, so it must be $E$. All four letters attain equality, and only $A$ can be marked. The weight-two stripes in Section 4 now give the displayed strings. In the marked case each stripe of $C$ gives $h_A^2$ of pair $01$. Its second flip is $c(h_A)+c(h_A)+a(h_A)b(h_A)=a(h_A)$, so $P_A$ is odd and $\sigma=1$.

**Sufficiency.** In the first column the three nonempty tokens cycle $h_A,h_B,h_C$ on either input. In the second column, $h_B,h_C,h_A^2$ cycle on either input. In fact $h_A$ flips the first bit and has sections $h_B$ and the identity, so in the square the two factors read opposite bits. The cycle has successive first flips $0,1,1$ when started at $h_A$ or $h_A^2$. Thus (4) holds with $\sigma=0$ in the first column and $\sigma=1$ in the second. The cycles and the two sections of $h_A$ give finite descendant sets of the actual production blocks, proving boundedness. The proposition applies.

For example, with $P_E=\varepsilon$ and $P_B=CCE$, use $(P_A,P_C)=(BB,AAE)$ or $(B,AAAAE)$. Both tables realize $(011)^\infty$ with the two-letter initial word $BB$. For the different mask $0(011)^\infty$, shortest words are $AA$ and $BBCC$, respectively.

## 9. Three walks test boundedness under a quadratic section law

The next test determines all bounded letters under (1), for arbitrary fixed bits $\kappa,\rho,\sigma$ and any finite alphabet. It gives an algorithm for the two prices in Section 8 and will also apply to the three maximal classes in Section 12.

**Theorem.** Suppose (1) holds on all original tokens, there are $k$ letters and every production has length at most $D\ge1$. Put $N=8k$. A bounded production has no descendant longer than
$$
 D^{\,N2^N+1}.
$$
There is a polynomial time test in the total table size, including the alphabet. It uses graphs of at most $N^3$ vertices. Every unbounded letter admits histories of the form $uv^jw$ on which its residual production has length at least $j$, with $|u|,|w|<N$ and $1\le |v|\le N^3$.

**Decorated letters.** For a physical word $v$ and an input history $w$ let $R(v,w)$ be its residual word. The triple $q=(a,b,c)$ determines the action of a token product on every input history, even if its residual length is unbounded. It sends the first input $x$ to $x+a$, then acts by
$$
 q_x=(y,0,\kappa y+\rho a+\sigma b),\qquad y=c+xb
$$
on the remainder. The multiplication argument of Section 8 works for any coefficients, so induction on the history proves the assertion. The identity is $000$ and composition in order of application is
$$
 (a,b,c)(d,e,f)=(a+d,b+e,c+f+ae).
$$
These formulas define actions on histories for all eight triples.

A state $s=(i,q)$ is one token with the action of its predecessors recorded. Set
$$
 L_s(w)=|R(P_i,q(w))|,\qquad L_s(\varepsilon)=|P_i|.
$$
For each bit $x$ form a list $\Delta_x(s)$. Start with $p=q_x$ and scan stripe $x+a$ of $P_i$ in order. For each letter $j$ append $(j,p)$ to the list and replace $p$ by its product with the triple of $h_j$. Concatenation passes the whole output of a factor to the next one. Therefore
$$
 L_s(xw)=\sum_{r\ \mathrm{in}\ \Delta_x(s)}L_r(w).
$$
This counts occurrences, including repeated states. Each list has length at most $D$.

**Support graph.** Start with $T(\varepsilon)$ and close under the two operations
$$
 T(w)=\{s:L_s(w)>0\},\qquad
 T(xw)=\operatorname{pre}_x(T(w))=\{s:\Delta_x(s)\text{ has an entry in }T(w)\}.
$$
This gives precisely the supports of histories. Use vertices $(S,s)$ for these supports and $s\in S$. For each $T$ and $x$ put $S=\operatorname{pre}_x(T)$. From $(S,s)$ draw an edge labelled $x$ to $(T,r)$ for every occurrence of $r$ in $\Delta_x(s)$ belonging to $T$. Call each of these edges a **split** if there are at least two such occurrences for this $s,x,T$.

The production $P_i$ is unbounded exactly when some vertex $(S,(i,000))$ can reach a directed cycle containing a split. To prove this, fix a history realizing the support of the terminal vertex of any path. Prepend the edge labels in reverse traversal order. At each step the support is the prescribed one, and the value at the parent is at least that at the child. At a split it increases strictly. Repeating a cycle with a split arbitrarily often and prefixing the access path proves unboundedness.

Conversely suppose there is no such reachable cycle. For a history of positive value at $(i,000)$ expand the sum recursively, keeping only positive children. Every path down this finite tree follows graph edges. It can branch at most $N2^N$ times. Otherwise two branching sources on the path would be the same vertex, giving a closed walk with a split and hence a cycle with a split. Each branching has at most $D$ children, so there are at most $D^{N2^N}$ leaves. Each contributes at most $D$, proving the bound. A zero value already satisfies it.

**Three walks.** We can avoid computing supports. Use the graph of just the $N$ decorated letters, with an edge $s\xrightarrow{x}r$ for each occurrence in $\Delta_x(s)$. Write $s\xrightarrow{v}r$ for a walk reading $v$. A terminal vertex has $L_s(\varepsilon)>0$. Set $i_*=(i,000)$. The test for unboundedness is
$$
 i_*\xrightarrow{u}p,\qquad
 p\xrightarrow{v}p,\qquad p\xrightarrow{v}q,\qquad q\xrightarrow{v}q,\qquad
 q\xrightarrow{w}\text{a terminal vertex}.
$$
Require that the two walks from $p$ reading $v$ start at **different occurrences**. They can have the same first destination. Even $p=q$ is allowed.

Indeed, either walk from $p$ contributes to the sum for $L_p(vz)$, so
$$
 L_p(vz)\ge L_p(z)+L_q(z),\qquad L_q(vz)\ge L_q(z).
$$
Thus $L_{i_*}(uv^jw)\ge j$. Conversely, take a reachable cycle through a split in the support graph. Start it at that split, with vertex $(S,p)$, and call its word $b$. Forgetting supports gives an access walk and a loop at $p$. Also $\operatorname{pre}_b(S)=S$. Every member of $S$ therefore has a walk on $b$ ending in $S$. From $p$ take the other occurrence at the split and complete the block inside the prescribed supports. This gives a second walk to some member of $S$.

Continue it by choosing one such $b$-successor for every member of $S$. The successive endpoints eventually cycle. Choose a positive multiple $m$ of their period large enough that the endpoint $q$ after $m$ blocks lies on this cycle. With $v=b^m$ we have all three walks. Since $q\in S$, it has a continuation to a terminal vertex.

To find the walks, try $p,q$, a common first bit and the three first edges, checking the two distinct occurrences. From the resulting triple, seek $(p,q,q)$ by ordinary reachability, taking one edge of the same label in all coordinates. This graph has at most $N^3$ vertices. A shortest connecting path is simple. Counting the first edges gives $|v|\le N^3$. Ordinary shortest paths give $|u|,|w|<N$. All choices and graph constructions take polynomial time. $\square$

The support graph can be exponentially larger even for bounded tables. Take $E\to\varepsilon$, $C\to CC$, $A_1\to EC$, and $A_j\to A_{j-1}A_{j-1}$ for $2\le j\le m$. All triples are $000$. For an input of length $m$, the state $(A_j,000)$ is in the support exactly when the $j$th bit is one. Thus all $2^m$ patterns occur.

**Recovering the answer under (4).** Now specialize to $\kappa=\rho=1$. A single letter $i$ is bounded exactly when its production is, since its two children are $P_i$ and the empty word. With no bounded letter we have I. If some are bounded and all such tokens have triple $000$, each acts as the identity, so all suffixes vanish and one letter gives the pulse. This is II. In both classes the zero mask costs zero. Otherwise Section 8 applies. Test for a bounded token of triple $001$ to distinguish the two prices for $01$.

For example, add $D\to BB$ and $Z\to ZZZZ$ to the second example of Section 8. The price of $01$ falls to one. Replacing $D\to BB$ by $D\to BBZZ$ preserves the triple $001$ but makes $D$ unbounded, so the price stays at two.

[The program](primitive.py) retains only states reached from the $k$ initial states by the two lists, a family closed under the recurrence. For small support graphs it evaluates the support criterion directly. As soon as the number of supports exceeds the number of retained states, it switches to the [walk search](walks.py), which returns the three words and both vertices for each unbounded state. The [comparison](check_walks.py) also uses support graphs. Lean proves both criteria and the cutoff. Its executable test uses the ordinary graph when all terminal values and all list lengths are positive, since then every support is full. In other cases it generates the triples as needed.

## 10. All suffixes of a prescribed period

The local law in Section 8 matters even on four letters. Take
$$
 E\to\varepsilon,\qquad A\to B,\qquad B\to C,\qquad C\to A^8 E.
$$
The sections of $h_A$ include $h_B$, which has nonzero shear. This table has sixteen masks $a(bcd)^\infty$ and the exact cost $a+2b+4c+8d$. Its suffixes include the constant one and the three nonzero solutions of the primitive quadratic.

**Theorem.** Let $d\ge1$. On the alphabet $0,1,\ldots,d$ use the rules
$$
 P_0=\varepsilon,\qquad P_1=d^{\,2^d}0,\qquad
 P_i=(i-1)\quad(2\le i\le d).
$$
Here $d^{\,2^d}$ is a word of $2^d$ copies of the letter $d$. The letter $0$ is the eraser. The spectrum consists of all masks $m$ satisfying $m_{j+d}=m_j$ for $j\ge1$, and
$$
 \ell(m)=\sum_{j=0}^d 2^j m_j.
$$

**Proof.** Let $Y_0=P_1$ and $Y_i=i^{\,2^i}$ for $1\le i<d$. These are $2^i$ copies of token $h_{i+1}$ in each case. On either input $Y_i$ goes to $Y_{i-1}$ with indices modulo $d$. Only $Y_0$ has odd length. Thus $Y_i$ supplies the suffix with a single one at position $i$ in each period, counted from zero. Concatenation and interleaving with the eraser give all the claimed masks at their stated lengths.

For the converse let $e(w)$ count the zeros in a physical word. All productions except $P_0$ have odd length, so
$$
 |F_0(w)|+|F_1(w)|\equiv |w|-e(w)\pmod2.
$$
If $w$ translates, the left side is even. Its first flip is therefore $e(w)\bmod2$. This holds for every descendant as well.

On any token product the number of zeros after $d$ inputs equals the initial number, independently of the inputs. Check this on one factor. The empty factor stays empty and $Y_0$ returns to itself. A singleton $i$ with $1\le i<d$ either dies or reaches $Y_0$ after $i$ steps, then reaches $Y_i$ at time $d$, with no zero. Concatenation passes a history of equal length to every factor, proving the assertion. Every descendant after at least one step is a token product, so the preceding parity test forces period $d$ from that time on.

Finally, let $z_j(w)$ count letters $j$, including $z_0=e$. For $1\le j\le d$ the two children together have exactly $z_j(w)$ letters $j-1$. The only rule contributing $j-1$ is $P_j$, and it contributes one copy. It follows by induction that the total number of zeros over all $2^j$ histories of length $j$ is $z_j(w)$. On a translating word each summand has parity $m_j$. Thus $z_j(w)\ge2^j m_j$ for every $0\le j\le d$, proving optimality. Appending pairs of zeros attains every larger length of the same parity. The parity is fixed by $m_0$. $\square$

Thus each integer from zero to $2^{d+1}-1$ is the minimum of exactly one mask. A shortest word uses precisely $2^j m_j$ letters $j$ for every $j$. One can simply concatenate these constant blocks in increasing order of $j$. The block for $j=0$ supplies the leading pulse when needed, and the block for $j>0$ goes to $Y_{j-1}$ on either input.

The four-letter example is the case $d=3$ with $0,1,2,3$ renamed $E,C,B,A$. The formula gives length six for $(011)^\infty$ and twelve for $0(011)^\infty$. The two examples of Section 8 give the respective pairs of lengths $(2,2)$ and $(2,4)$.

## 11. Prescribing the first levels of the tree

There is a reason the minimum in Section 10 reads the bits as digits. The same table can implement an arbitrary automorphism of the binary tree through depth $d+1$. The prices for its two subtrees determine the price at the root. For a translation the subtrees coincide.

A binary tree action is specified by a flip $f(p)$ at each input history $p$. On the next bit $x$ the output is $x+f(p)$. Through depth $k$ we specify $f(p)$ for $|p|<k$, with no relations among these bits. Let $f_x(p)=f(xp)$.

**Theorem.** For the table of Section 10 every physical word is bounded. For $0\le k\le d+1$ every prescription through depth $k$ is possible. The exact minimum length is given by
$$
 L_0(f)=0,\qquad L_{k+1}(f)=2\max\{L_k(f_0)-a,L_k(f_1)\}+a,
 \qquad a=f(\varepsilon).
$$
A flip function on the entire tree is realized exactly when
$$
 f(pq)=f(p)+f(p0)+f(p1)\qquad(p\ne\varepsilon,\ |q|=d). \tag{5}
$$
Thus through depth $d+1$ each prescription has a unique continuation in this table. All lengths for it are $L_{d+1}(f)+2j$, $j\ge0$. No table on fewer than $d+1$ letters can realize every prescription through that depth.

**Proof.** A single letter either dies, descends to a smaller letter, or enters the cycle of Section 10. The factor property gives boundedness for all words.

**The length recurrence.** On the first $d$ bits, $P_1=Y_0$ acts just like the singleton $0$. Both flip only the first of those bits. Hence within those levels, expanding a stripe has the same effect as deleting each $0$ and lowering each other letter by one. This replacement works in concatenations because each factor passes on the same output prefix.

Suppose $k\le d$ and a word realizes the prescribed first $k+1$ levels. Its length has the form $2j+a$. Lowering its two stripes gives words of lengths at most $j+a,j$ realizing the two prescribed depth-$k$ actions. Therefore
$$
 j+a\ge L_k(f_0),\qquad j\ge L_k(f_1).
$$
Conversely we show inductively that an optimal word for depth $k$ can be chosen on letters strictly below $k$, starting with the empty word at depth zero. Take such words for the two subtrees, raise every letter by one and append erasers to reach lengths $j+a,j$, with $j$ the least integer satisfying both inequalities. Interleave the resulting stripes. This uses only letters at most $k$ and proves the recurrence.

**The continuation.** For any nonempty history $p$, the current word $w$ is a token product. By the parity calculation of Section 10, its eraser count satisfies
$$
 e(w)\equiv |w|+|F_0(w)|+|F_1(w)|=f(p)+f(p0)+f(p1)\pmod2.
$$
After $d$ more bits the word is a concatenation of cycle words $Y_i$ and empty factors, by the single-factor calculation in Section 10. Its parity is exactly that of its eraser count, which has not changed. This gives (5). Equivalently the later flip reads the character $a+b$ of the token product at $p$.

For $d>1$ the right side of (5) uses only shorter histories. For $d=1$ the equations for $q=0,1$ give $f(p0)=f(p1)=f(p)$. Thus (5) gives uniqueness in all cases. Existence follows from the construction at depth $d+1$. The initial flip fixes the length parity, and a pair of erasers adds two without changing the action.

**The alphabet.** For a depth-$k$ automorphism take the $k$ parities
$$
 \lambda_j(f)=\sum_{|p|=j} f(p)\pmod2,\qquad 0\le j<k .
$$
These add under composition, since the earlier factor permutes the histories at each level. All $2^k$ vectors occur among prescriptions, by setting just the flips along the all-zero path. On $s$ letters every word gives a sum of just $s$ generator vectors, with coefficients reduced modulo two. Thus $s\ge k$, even if the words need not be bounded. Taking $k=d+1$ proves optimality. $\square$

For a translating action $f(p)=m_{|p|}$, equation (5) states precisely the periodicity in Section 10. The two subtree prices coincide, so $L_{k+1}(m)=m_0+2L_k(Sm)$. This is the general proof of the cost formula used in Lean. The alphabet bound here concerns **all** prescriptions, including input-dependent ones.

At $d=3$ there are $2^{1+2+4+8}=32\,768$ distinct actions of physical words, of which sixteen are translations. [The finite check](check_periods.py) closes the input permutations under the single letters. It independently checks each price by breadth-first search and reads back the action of the word constructed by the recurrence.

## 12. A direct test and exact prices

On three letters we will recognize V, VI and VII directly and determine the largest minimum on **each** table in those classes. The underlying length argument applies to arbitrary alphabet size. It also gives minimum lengths for all the actions that depend on the input.

### Programming under the local law

Assume (1) on the original tokens and restrict to the bounded letters by Section 9. If none remain, the empty word is the only bounded word. Otherwise put
$$
 T_0=\{000\},\qquad T_1=\{(a_i,b_i,c_i):i\text{ bounded}\},\qquad
 T_{j+1}=T_j T_1,\qquad H=\bigcup_{j\ge0}T_j,
$$
where the triples belong to $h_i$ and use the multiplication of Section 9. The finite monoid $H$ is a group since the triples act by permutations. For any suffix $u$ satisfying (2),
$$
 j\in\Lambda(u)\quad\Longleftrightarrow\quad (u_0,0,u_1)\in T_j. \tag{6}
$$
Indeed the section law propagates to products. An unmarked product translates by the solution beginning with its two flips, and a mark has input-dependent second flip.

**Proposition.** If there is no mark among the bounded tokens, then $T_j=H$ for all $j\ge2$. If there is a mark, then $H$ is the full group of eight triples and $T_j=H$ for all $j\ge4$.

**Proof.** A nonempty bounded alphabet supplies the pulse. If a token is the identity use the two identity lengths zero and one. A nonidentity unmarked token gives a nonzero translation, hence the pulse by Section 2. A mark has an unmarked section with first flip one, again giving a nonzero translation. Therefore no character can be one on every token, since the pulse gives consecutive identity lengths.

Let $Y$ be a nonempty subset of the binary plane on which no linear functional is constantly one. Then $Y+Y$ is the span of $Y$. If $0\in Y$, use a basis selected from $Y$ and pad with zero. Otherwise $Y$ must contain all three nonzero vectors, since any one or two lie on an affine line missing zero.

Without marks take $Y$ to consist of the pairs $(a_i,c_i)$. Their coordinates are additive, so $T_2=H$. With marks take the pairs $(a_i,b_i)$. These too are additive. They span the plane, since a mark contributes a pair with second coordinate one and its odd section supplies the sum $(1,0)$. Hence $T_2$ projects onto the entire plane. Every pair has both lifts in $T_4$.

* Above $(0,0)$ use squares of representatives in $T_2$ above $(0,0)$ and $(1,1)$. The square of $(a,b,c)$ is $(0,0,ab)$.
* Write any nonzero pair as the sum of the other two nonzero pairs. Multiply representatives in both orders. The second flips differ by the determinant of the two pairs, which is one.

In both cases multiplication by any token permutes $H$, so equality persists. $\square$

**All actions.** The action of a physical word is determined by its first flip $e$ and the two triples $x,y$ of its sections on input zero and one. These seven bits are read from the permutation on three-bit inputs. Conversely each triple determines the whole action of the corresponding token product by Section 9. At length $2j+e$ the possible codes are precisely
$$
                  (e,x,y),\qquad x\in T_{j+e},\qquad y\in T_j.
$$
This is the same interleaving as in Section 2 with independent target actions on the two stripes. Hence every action in $\{0,1\}\times H\times H$ is available at every length of the required parity from eight onwards, or from four onwards without marks. The numbers of distinct bounded actions are therefore $2,8,32$ without marks, according to the dimension of the additive group of pairs, and $128$ with a mark. In the last case every automorphism of the binary tree through depth three has a unique continuation in this table.

Take $x=y=(u_0,0,u_1)$ for an XOR mask. Testing $j=0,\ldots,4$ suffices for every minimum, including for general actions. Keep one representative per triple in each power up to $T_5$ and interleave the first matching pair. The largest possible minimum is **nine**, attained in the two examples below. Without marks it is at most **five**, attained by $P_E=\varepsilon,P_B=E,P_C=BB$. Here the triples are $000,100,001$, so the initial bits $111$ require two tokens in the shorter stripe and $BBCCE$ works.

Together with the walk test this gives a polynomial-time compiler when (1) holds. The [implementation](local_actions.py) gives the law, the bounded letters and a shortest word for every possible code. The [comparison](check_actions.py) finds all distances independently from the permutations on three bits, then checks the programs by closing the residual words together with their required actions.

### Which ternary tables have eight masks?

**Criterion.** Use the three original letters. For the desired class take
$$
  (\kappa,\rho)=(0,0),\ (1,0),\ (0,1)
$$
for V, VI, VII respectively. Write $a_i,b_i,c_i$ for the triple of $h_i$. The class is the desired one exactly when the following three conditions hold.

1. Equation (1) holds on both sections of each token for some common $\sigma$.
2. If every $b_i=0$, the three pairs $(a_i,c_i)$ are distinct. Otherwise the three pairs $(a_i,b_i)$ are distinct.
3. Every letter is bounded, as tested by Section 9.

**Necessity.** Each of these classes gives full projection. By Section 3 this requires all three letters to be bounded. Sections 3–6 give (1), and the four initial pairs of the suffix determine both coefficients in (2). The two characters of Section 3 are independent. If their three value pairs took at most two distinct values, the pairs would lie on an affine line over $\mathbb F_2$. A nonzero linear combination would then vanish everywhere or equal one on every token. Both are impossible by Section 3.

**Sufficiency.** Three distinct points in the binary plane span it. By the proposition, $H$ contains all four unmarked triples, so every solution of (2) occurs as a suffix with either leading bit. Equations (1) and (6) exclude every other suffix. This gives the required class.

**Exact maximum for a fixed table.** Once the criterion holds, record just the parities of the marked productions.

| Parities present among marks | Largest of the eight minimum lengths |
|---|---:|
| Neither or both | 5 |
| Odd alone | 7 |
| Even alone | 9 |

There is an unmarked generator. In the presence of a mark the projections must have at least three distinct values, since their pair sums cover the plane. Thus some generator translates. By Section 2 we need only find the first $d$ for which $T_d$ contains the four unmarked triples. The answer is $2d+1$. Appending an unmarked token permutes these four triples, so it suffices to exhibit one omission at $d-1$.

* **Neither or both.** Without marks, $T_2$ contains all four. With marks of both parities, their squares supply both triples above $(0,0)$, and their products in opposite orders supply both above $(1,0)$. Only three tokens are available in $T_1$.
* **Odd alone.** There is one mark, and two unmarked tokens of opposite parities. The square of the mark and the square of either unmarked token give $001$ and $000$. Append either unmarked token to obtain all four triples at length three. At length two an unmarked product with first flip one must use the two unmarked tokens. They commute, so one lift is missing.
* **Even alone.** All four unmarked triples belong to $T_4$ by the proposition. The three projections are $00,01,10$. Every token squares to the identity. Write $z$ for the token over $00$, which is central. A product of three tokens whose projection is $00$ must contain $z$ and two equal tokens. It equals $z$, so the other central triple is missing.

The bound in VII follows once Section 13 shows that every mark there has odd parity.

**Sharpness for V and VI.** Use
$$
  P_E=\varepsilon,\qquad P_B=EC,\qquad
  P_C=E\ \text{for V},\qquad P_C=ECC\ \text{for VI}.
$$
Either child of $P_C$ is empty in the first example and $P_C$ in the second. The children of $P_B$ are empty and $P_C$. Thus all letters are bounded. Direct substitution gives (1) with $\sigma=0$ and the respective coefficients. The triples are $000,010,(1,0,\kappa)$. The unique mark is even and $z=000$. Thus the mask with first three bits $101$ costs nine in both examples.

**Implementation and finite memory.** Equation (1) is tested by scanning the original rows. The first flip is the row parity. The two sums of first flips on its stripes give $c_i$ and $c_i+b_i$. To compute the triples of the two sections, multiply the token triples on the respective stripes. No expanded rows are needed.

For fixed alphabet size the graph test of Section 9 uses only finitely many possible data. Record which productions are empty. In each list $\Delta_x(s)$ retain each distinct entry at most twice. This preserves all supports and splits, and hence both tests. While scanning a row one must still update the prefix action at **every** occurrence. All coefficients, triples, lists and subsets then range over fixed finite sets. The algorithm takes linear time in the total rule length plus one, with constant auxiliary space on three letters.

In particular each of V, VI and VII is a regular language of tables encoded as $P_0\#P_1\#P_2$ on a fixed named alphabet. The same holds when one specifies the eight prices. For a single left-to-right pass, run the finitely many choices of triples and coefficients in parallel, checking the guesses against the rows as they arrive. All subsequent tests depend only on these recorded data. The [implementation](maximal.py) uses several scans. Its [comparison](check_maximal.py) also tests optimal programs by closing their physical descendants and obtaining independent lower bounds from the permutations on three bits.

## 13. All ternary tables with alternating suffixes

**Theorem.** A table has class VII precisely when, up to renaming, it is one of the following three forms. In the first two forms $P_E=\varepsilon$. Split the other productions into stripes before deleting occurrences of $E$. The order of the two resulting stripes of the marked row may be interchanged.

| Form | Parity of $P_A$ | Stripes of $P_A$ | Parity of $P_B$ | Stripes of $P_B$ |
|---|---:|---|---:|---|
| Unmarked | 1 | $B,B$ | 0 | $A,A$ |
| Marked | 1 | $BB,BB$ | 1 | $A,\varepsilon$ |

The sole nonerasing form is
$$
  P_E=AA,\qquad P_A=BEB,\qquad P_B=A. \tag{7}
$$

**Two-step test.** Equivalently, some odd production $P_A$ and some even physical word $v$ satisfy
$$
 F_0(P_A)=F_1(P_A)=v,\qquad F_0(v)=F_1(v)=P_A .
$$
These are equalities of words. To test them, try each of the three productions and take $v=F_0(P_A)$. If $L$ is the largest rule length, it suffices to look for $|v|\le 2L$. In the displayed forms the witnessing $v$ is respectively $P_B$, $P_BP_B$ or $AA$. This gives a linear time test by direct word comparison. The function `cycle` in [maximal.py](maximal.py) checks lengths before expanding either side.

**Proof.** In VII, (1) holds with $\kappa=0,\rho=1$. Equation (2) swaps the two flips. Use the weights of Section 4 again. A nonzero unmarked pair has two nonzero successor pairs. A marked generator has one stripe with first flip one. Thus $Q(P_i)\ge2q_i$ as before.

Choose a bounded word with alternating nonconstant suffix. Every descendant still has this property. Below every descendant all three letters occur, since otherwise that descendant would give a binary table with a nonconstant alternating suffix, contrary to Section 3. The maximum principle therefore forces equality on **all** rows. This argument works for any nonnegative weights satisfying the same inequalities.

Every mark now has $a_i=\sigma$ and active pair $10$. Every stripe with a nonzero pair has exactly two units of weight, with the same alternatives as in Section 4. A stripe with pair $10$ or $11$ must use a single unmarked positive letter of that pair. If there are marks, Section 12 shows that there is exactly one, since all have the same first flip. Call it $B$. Its active stripe requires an unmarked $A$ of pair $10$.

We claim $B$ is odd. Otherwise its two stripes have equal length. The inactive stripe has weight zero and the active stripe contains $A$, so a zero-weight letter $E$ occurs. But each stripe of $P_A$ has pair $01$. Its only possible positive factors are two copies of $B$, whose square has zero second flip when $B$ is even. This is a contradiction. Thus the two unmarked letters have opposite first flips, and the third letter $E$ has pair $00$ or $01$.

Without marks the three distinct pairs are closed under the swap, and therefore include $01$ and $10$. Name these $B,A$. If the remaining pair were $11$, each stripe of its odd row would contain just one letter. Hence $E$ has pair $00$.

If $E$ has pair $00$, then $P_E$ erases. Indeed, if it did not, there would be no eraser. The rule of $E$ uses only $E$ and has positive even length. Count only $E$ with weight one. Equality for this weight would prohibit $E$ in any positive row. Each stripe of $P_A$ would consist of exactly one or exactly two copies of $B$ according as $B$ is unmarked or marked. This contradicts odd length. With $E$ erased, equality yields the two displayed forms.

If $E$ has pair $01$, the token $B$ is marked and there are no zero weights. The two stripes of $P_E$ must be $A,A$ and only one stripe of $P_B$ is nonempty, giving $P_B=A$. Each stripe of $P_A$ is either $E$ or $BB$. Since the row is odd, the longer first stripe must be $BB$ and the other $E$. This is (7).

Conversely, in the two erasing forms $h_A$ and $h_B$ or $h_B^2$ alternate under either section, with respective first flips one and zero. In the marked form the two copies of $h_B$ see opposite inputs. In (7) the two physical blocks $P_BP_B$ and $P_E$ are both $AA$, whose two children are $P_A$. Thus all three forms give the stated two-step test. Conversely, that test makes $P_A$ a bounded program for $(10)^\infty$. The seven-space theorem forces VII. In particular the word $AA$ always realizes $(01)^\infty$ at its minimum length two. $\square$

**Prices.** Without marks in the erasing forms the maximum is five, since the two nonzero basis pairs each cost one token. With a mark they cost one and two tokens, and $11$ costs three by (6). For (7), the triples are $001,100,111$. The unmarked pairs at lengths one and two are respectively $\{01,10\}$ and $\{00,01,11\}$. At length three all four occur, by taking the square of $h_B$ or $h_A$ followed by $h_E$ or $h_A$. Thus the maximum is seven again. The example of Section 10 for $d=2$ attains seven with an eraser. More generally in VII all lengths $2j+a$ with $j\ge3$ are available for the leading bit $a$.

**Count.** Let $L\ge1$ bound the original rule lengths. Put $h=\lfloor(L-1)/2\rfloor$, $e=\lfloor L/2\rfloor$ and
$$
  F_r=\sum_{m=0}^{h}\binom{m+1}{r}\binom{m}{r}.
$$
The exact number of ordered ternary tables in VII is
$$
  6\left(F_1\sum_{n=1}^e n^2+F_2(h+1)^2+[L\ge3]\right).
$$
Indeed $F_r$ counts choices for $P_A$ with $r$ copies of $B$ per stripe. For even $P_B$ of length $2n$ the two copies of $A$ have $n^2$ placements. For odd $P_B$ of length $2n+1$ there are $2n+1$ placements of its only $A$. The names are determined by the roles of the three tokens, so each table has six distinct renamings. At caps three through six this gives $18,66,408,840$.

The sweep convention follows L. de Ferrière, [A Universal Six-Symbol 2-Tag System with Cycle Detection, Section 2](https://github.com/wraitii/tag-systems/blob/036871664d88f11c25dac57dd04065dcdbe771f2/paper/six-symbol-tag.tex).


ChatGPT and Codex did most of the research work.
