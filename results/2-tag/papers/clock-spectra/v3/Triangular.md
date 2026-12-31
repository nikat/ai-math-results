# Triangular critical tables with an eraser

28 December 2026

## 1. Statement and notation

Let $P_E=\varepsilon$. Suppose the two other letters have no directed cycle through both of them, where an edge $i\to j$ records an occurrence of $j$ in $P_i$. Assume each diagonal count is at most two, at least one equals two, and no letter with diagonal count two reaches another such letter. The tests below determine the bounded XOR mask space for **arbitrary production lengths** under these hypotheses.

We use the sweep convention, product order and seven classes of [ClockSpectra.md](ClockSpectra.md). Write $\delta=10^\infty$, $\omega=1^\infty$, and let $0u$ denote a delay of the stream $u$ by one place. Class II has zero suffix space. Classes III and IV have suffix spaces spanned by $\delta$ and $\omega$, respectively. Classes V and VI have suffix spaces spanned by $\{\delta,0\delta\}$ and $\{\delta,\omega\}$, respectively. The first mask bit is always free since $E$ realizes $\delta$.

Order the two letters so $P_Y$ contains no $X$. Write
$$
R=h_X=g_{P_X},\qquad T=h_Y=g_{P_Y},\qquad
r=|P_X|\bmod 2,\qquad M=\#_Y(P_X).
$$
Positions are counted from zero. Stripe $x$ consists of positions congruent to $x$ modulo two. Products act from left to right. We use $\oplus$ for binary addition and ordinary arithmetic for integer counts. A translation and its mask share the same notation when this causes no ambiguity.

### 1.1. Reduction to production blocks

A section of a product of production blocks is again a product of such blocks. The section of $R$ at input $x$ is obtained by replacing the letters of stripe $x$ of $P_X$ with their blocks $R,T$ and dropping $E$. Its first flip is determined by the resulting product. When processing successive factors, the input bit is toggled by the root flip of each preceding factor.

Keep the blocks as formal tokens when counting them, even if two of their stream actions agree. Boundedness of the token count and of physical length are equivalent after empty productions are removed. Every initial letter can be followed as an independent subword by choosing the global bit to compensate for the preceding prefix at each sweep. Thus a letter with unbounded descendants cannot occur in a bounded word, and the same holds for a letter that reaches it. Conversely a finite concatenation of bounded letters remains bounded.

The suffix space consists exactly of translations realized by positive products of the **bounded** production blocks, including the empty product. One direction follows by taking the first section of a clock. For the other, replace each block index by two copies of its letter. Both first sections are then the chosen product. This also gives witnesses for every lower bound below.

### 1.2. Choice of case

If both diagonal counts equal two, the letters are disconnected and Section 2 applies. If exactly one letter is critical and it has no edge to the other, name it $Y$ and use Section 3. Otherwise name the critical letter $X$ and use Sections 4–6. The latter formulas also allow $M=0$.

## 2. A critical sink and disconnected pairs

Suppose $P_Y$ contains two copies of $Y$ and otherwise only erasers. If the copies lie in opposite stripes, each section of $T$ is $T$. The block is bounded and acts by zero for even length and by $\omega$ for odd length.

If the copies share a stripe, the sections are $T^2$ and the identity. Even length permits synchronous doubling on every step by selecting the occupied stripe, so $Y$ is unbounded. For odd length, $T^2$ has root zero and both sections equal to $T^2$. Hence $T^2$ acts trivially and stays a pair of tokens. The block $T$ is bounded and acts by $\delta$.

For two disconnected critical letters apply this test to each. Drop the unbounded letters and span the remaining production masks. This gives II, III, IV or VI according as the nonzero masks present are none, only $\delta$, only $\omega$, or both.

## 3. A subcritical letter above a critical sink

Use the sink test of Section 2. If $Y$ is unbounded and $M>0$, only $E$ remains and the class is II. If $Y$ is unbounded and $M=0$, discard $Y$ and use the formulas below with $T$ trivial.

### 3.1. No copy of $X$ in $P_X$

The block $R$ is bounded. Let $n_x$ count the copies of $Y$ in stripe $x$ of $P_X$. Its two sections are $T^{n_x}$. If $T$ acts trivially the class is III for $r=1$ and II otherwise.

Suppose $T$ is nontrivial. If the two counts have different parities, choose $R$ or $RT$ to obtain root flip one. The two sections of this choice are the identity and $T$ in some order, since both sections of the involution $T$ agree. Squaring gives the translation $0T$. Together with $T$ this yields V for $T=\delta$ and VI for $T=\omega$. For the upper bound, each section of every product is a power of $T$. Thus a translated suffix has one arbitrary bit followed by zero or the mask of $T$.

If the common parity is $c$, then $R$ is the translation with first bit $r$ and tail $cT$. Take the span of these two generator masks. For $T=\delta$ the class is V if $c=1$ and III otherwise. For $T=\omega$ the class is VI if $c\ne r$ and IV otherwise.

### 3.2. One copy of $X$ in $P_X$

The class is always the class of $Y,E$ alone. This is immediate if $X$ is unbounded. Otherwise one section of $R$ has form $T^l R T^u$ and the other is $T^v$. For trivial $T$, the sections are $R$ and the identity. Root flip zero gives the identity. Root flip one gives addition of $1$ or $-1$ on binary streams read least significant bit first. No nonzero power is an involution, so no nonzero suffix is added.

For nontrivial $T$, put $\nu=0$ for $\delta$ and $\nu=1$ for $\omega$. We show that the first two flips of any translating product satisfy $c=\nu a$. Applying this also to every section proves the claim.

On two bits write the output as $(x+a,y+b x+c)$ over $\mathbb F_2$. The functions $a,b$ are additive under composition, and $c(gh)=c(g)+c(h)+a(g)b(h)$. If $b(R)=0$, then $b$ vanishes on both generators. Thus $c+\nu a$ is additive and vanishes on $T$. If it detects $R$, it counts the parity of $R$ tokens. Both sections of a translating word have the same action, so the sum of this character over the two sections vanishes. Each $R$ contributes exactly one $R$ across these sections. Thus the word itself has even $R$ count, as required.

If $b(R)=1$, a translating word has even $R$ count by $b$. For any product $g$ put $f(g)=b(g|_0)$. We have $b(g|_0)+b(g|_1)=b(g)$, again by counting the single $R$. The section formula gives $f(gh)=f(g)+f(h)+a(g)b(h)$, so $f+c+\nu a$ is additive and vanishes on $T$. On a translating word it vanishes by the even $R$ count and $f$ vanishes separately since each section translates. This proves the two-bit relation in both cases.

### 3.3. Boundedness in the one-copy case

For completeness, let $z$ be the stripe of the unique $X$ in $P_X$, with counts $l,u$ as above. If the two copies of $Y$ lie in opposite stripes in $P_Y$, all existing $T$ tokens persist. Each step retaining the single $R$ adds $l+u$ such tokens. Hence $X$ is bounded exactly when $l+u=0$.

If the two copies of $Y$ share a stripe $c$ and the sink is bounded, $T$ has flip one. For a state $T^a R T^b$, the unique input retaining $R$ is $z\oplus(a\bmod 2)$. Each pair of $T$ tokens persists as a pair and a lone token doubles on local input $c$ or dies on the other. Therefore
$$
a'=a+l+(2[z\ne c]-1)(a\bmod 2),\qquad
b'=b+u+(2[z\oplus r=c]-1)(b\bmod 2),
$$
where brackets indicate truth values. Starting at zero, the two counts have fixed parities $l,u$ after one such step. They stay bounded exactly when both of the following hold.

- Either $l=0$, or $l=1$ and $z=c$.
- Either $u=0$, or $u=1$ and $z\oplus r\ne c$.

A step dropping $R$ introduces at most $v$ new lower tokens and leaves a bounded sink trajectory. If $Y$ has been discarded and $M=0$, $X$ is trivially bounded.

## 4. A critical source with a terminal lower rule

From here on $P_X$ contains exactly two copies of $X$. When $P_Y$ consists of erasers only, every token $T$ dies at the next step. The count of such tokens is bounded whenever the count of $R$ is bounded. For even $|P_Y|$ the action of $T$ is trivial. Apply Section 2 to $R$ using the actual positions of the two $X$'s and the actual length of $P_X$. An unbounded $X$ then leaves class II.

For odd $|P_Y|$ we have $T=\delta$, already giving III.

### 4.1. Opposite stripes

Write
$$
R|_x=T^{l_x}R T^{u_x},
$$
where $l_x,u_x$ count the $Y$'s before and after the unique $X$ in stripe $x$. There is always exactly one $R$ in a descendant of $R$, hence boundedness.

For the action of $R$, let $z_t$ be the bit entering its central $R$ at step $t$. For external input $x_t$ and output $y_t$,
$$
z_t=x_t\oplus(l_{z_{t-1}}\bmod 2),\qquad
y_t=z_t\oplus r\oplus(u_{z_{t-1}}\bmod 2)
$$
for $t\ge 1$, with $z_0=x_0$, $y_0=x_0\oplus r$. Thus differences of input streams are multiplied over $\mathbb F_2[[D]]$, with $D$ denoting delay, by
$$
\frac{1+(u_0+u_1)D}{1+(l_0+l_1)D}.
$$
The factor for $T$ is one. For odd $M$ this quotient is $1+D$ or its inverse. No positive power equals one, so the class is III. For even $M$ the two stripe totals have common parity $p$. The action of $R$ is the translation with first bit $r$ followed by the constant $r\oplus p$. The class is VI if $r\ne p$ and III otherwise.

### 4.2. Same stripe

Call the stripe containing the two $X$'s active and write the sections there and on the other stripe as
$$
C=T^l R T^m R T^u,\qquad J=T^v.
$$
Here the counts are before, between and after the two $X$'s, and on the inactive stripe. Put $b=(l+m+u)\bmod 2$, the root flip of $C$.

If $m\not\equiv r\pmod 2$, the two $R$'s in $C$ see opposite inputs. Each successor contains one $C$ and one $J$ in some order. If $m\equiv r\pmod 2$, the two see the same input and give $C^2$ or $J^2$. In this latter case $b=0$ permits synchronous doubling of the number of $C$'s forever, leaving class III. For $b=1$, consecutive copies of $C$ see opposite inputs. Each $C^2$ therefore gives one $C^2$ and one $J^2$ in some order. This proves boundedness in all remaining cases.

Assume boundedness. For even $M$, the two sections have common first flip $v\bmod 2$. The translation with bits $r,v\bmod 2,0,0,\ldots$ solves the recursion for $R$ since two copies of this translation cancel in $C$. Uniqueness follows inductively on the depth of the stream action. Thus the class is V for odd $v$ and III otherwise.

For odd $M$ consider $R T^{1-r} R$. Its first flip is $1-r$ and its section consists of $C,J$ in some order, with total flip one. When $m\not\equiv r\pmod 2$ this repeats forever, giving VI together with $T$. Otherwise the next step gives two identical blocks and every further flip is zero by the pair calculation above. The resulting suffix has second bit one and no later ones, giving V.

For the upper bound, after one step any product consists of $C,J$ tokens. In the opposite-input case each $C$ produces one $C$ and one $J$, while $J$ dies. For each fixed first input the flip is constant from the third bit onward. In the equal-input case every $C$ produces a pair, and every subsequent flip is zero. In the first case the suffix must in fact be constant from its second bit onward for a translation. To see this, let $N$ be the number of $R$ tokens in the original product. Its two sections contain $N$ blocks each, and the numbers $k_0,k_1$ of $C$ blocks satisfy $k_0+k_1=N$. On either first input $i$ the second flip is $k_i+Nv$ modulo two, since $C,J$ have opposite flips. Equality forces $N$ even. Thus the second flip is $k_i$ modulo two, equal to all later flips.

## 5. One lower copy and even lower length

Suppose $P_Y$ contains just one $Y$, at parity $c$, and has even length. Its action $T$ is trivial but its token survives exactly on local input $c$.

### 5.1. Opposite stripes

Use the counts of Section 4.1. A state $T^a R T^b$ on input $x$ has new counts
$$
a'=l_x+a[x=c],\qquad b'=u_x+b[x\oplus r=c],
$$
where brackets denote indicators. Thus $R$ is bounded exactly when $l_c=u_{c\oplus r}=0$. A failed equality allows linear growth under a constant input. Since the action of $R$ is translation by the constant $r$, the class is IV precisely when bounded and $r=1$. Otherwise it is II.

### 5.2. Same stripe

Use $C,J$ from Section 4.2, now with the present $T$. For $r=0$ all $R$'s can double synchronously, giving II. For $r=1$ the two $R$'s in $C$ see opposite inputs. From $C$ onward the state has form $T^a R T^m R T^b$ and
$$
(a+b)'=(a+b)[x=c]+l+u+v+m[x\ne c].
$$
The two outer runs receive $x$ and the middle run receives $x\oplus 1$. Hence boundedness is equivalent to $l+u+v=0$. As an action $R$ has root flip one and sections $R^2$ and the identity, so $R=\delta$. The class is III if bounded and II otherwise.

## 6. One lower copy and odd lower length

Suppose $P_Y$ contains just one $Y$ and has odd length. Identify streams with the $2$-adic integers by reading the least significant bit first. If the copy is at even parity, conjugate all actions by bitwise complement. This interchanges the two section labels for each generator and complements the inputs and outputs of every subsequent section. It preserves XOR masks and token counts. Use the resulting stripe labels throughout this section. The normalized $T$ has root flip one, with sections identity at zero and $T$ at one. Hence $T(n)=n+1$.

A run of $a$ tokens $T$ produces at most $(a+1)/2$ tokens. With $k$ copies of $R$ and $N$ of $T$, the next number of $T$'s is at most
$$
N/2+(k+1)/2+kM.
$$
Consequently boundedness is equivalent to boundedness of the number of $R$'s.

### 6.1. Opposite stripes

Use the counts of Section 4.1 after normalization. The number of $R$'s stays one. The action satisfies
$$
R(2n+x)=2\big(R(n+l_x)+u_x\big)+(x\oplus r).
$$
Substitution and uniqueness on finite prefixes give $R(n)=\lambda n+b$ with
$$
\lambda=\frac{(-1)^r+2(u_1-u_0)}{1+2(l_0-l_1)},\qquad
b=-r-2(\lambda l_0+u_0).
$$
The denominator is odd. A product containing $k$ copies of $R$ has slope $\lambda^k$. A nonidentity XOR translation is an involution. A rational affine involution other than the identity has slope $-1$, requiring $\lambda=-1$. In this case $T^i R T^j$ acts as $n\mapsto -n-1$ for any nonnegative $i,j$ with $j-i=-1-b$. This is $\omega$. Any two distinct affine reflections compose to a nonzero ordinary addition, so they cannot both be XOR translations. The class is IV for $\lambda=-1$ and II otherwise.

### 6.2. Same stripe and the decision rule

Use $C,J$ from Section 4.2 with normalized active stripe $z$. Define integers
$$
A=2l-z,\qquad B=2u+(z\oplus r),\qquad
d=m-A-B,\qquad e=l+u+v.
$$
Then $X$ is bounded exactly when $d\ne 0$. The class is **III exactly when $d$ is odd and $|d+3e|=1$**. All other cases give II.

### 6.3. Normalization and boundedness proof

Temporarily allow signed powers of $T$ for algebraic calculations. Put $U=T^A R T^B$. Its root flip is zero. By the section rule for ordinary addition,
$$
(T^a)|_x=T^{\lfloor(x+a)/2\rfloor},\qquad
U|_0=U T^d U,\qquad U|_1=T^e.
$$
Indeed at input zero the initial power feeds $z$ into the central $R$, and the outer powers of the resulting section are $T^A,T^B$. At input one the central $R$ is inactive.

For counting, keep every $R$ token and combine adjacent powers of $T$ by addition only. This respects all section recursions since the carry rule holds for signed integers. The number of $R$'s in a section of $U$ is the number in the section of $R$ at the prefix transformed by $T^A$. This transformation is a bijection on prefixes of each length. Thus signed normalization preserves the supremum of these counts. If $d=0$, all-zero prefixes give the formal powers $U^{2^t}$ at depth $t$, proving unboundedness.

For $d\ne 0$ let $q$ be the largest integer with $2^q$ dividing $d$, and set $d_i=d/2^i$ for $0\le i\le q$. Define
$$
U_0=U,\qquad e_0=e,\qquad
U_{i+1}=U_i T^{d_i} U_i\quad(0\le i\le q),\qquad
e_{i+1}=2e_i+d_i/2\quad(0\le i<q).
$$
For every $i\le q$, $U_i$ has root zero and sections $U_{i+1},T^{e_i}$ in that order. This follows inductively since $d_i$ is even for $i<q$. The last word $W=U_{q+1}$ has root one. Writing $f=(d_q-1)/2+e_q$, its sections are
$$
W|_0=W T^f,\qquad W|_1=T^{f+1} W.
$$
Even formally there is just one $W$ in every subsequent section, with surrounding powers of $T$. Hence at most $2^{q+1}$ occurrences of $R$ are ever needed. The run bound proves physical boundedness.

### 6.4. Two averages of ordinary displacements

The last recursion has the unique solution $W=T^{-2f-1}=T^{-d_q-2e_q}$ as a stream action, as seen by direct substitution. Working back up shows each $U_i$ and each product of $R,T$ acts as $n\mapsto n+c(n)$, where the integer displacement $c$ depends only on a residue modulo a power of two. Indeed two such sections give another such action, and composition preserves the property.

For such an action $g$, let $\mu(g)$ be its mean displacement over a whole period, and $D(g)$ half the difference between its mean displacements on even and odd inputs. Take a common period divisible by two when needed. Every action permutes residues modulo this period and preserves or swaps the parity classes according to its root flip $a(g)$. Therefore
$$
\mu(gh)=\mu(g)+\mu(h),\qquad
D(gh)=D(g)+(-1)^{a(g)}D(h).
$$
In particular $D(T^j)=0$ and $D(\delta)=1$. From the two sections of $U_i$ we obtain, by downward induction from $W$,
$$
\mu(U_i)=\mu(U_{i+1})+e_i=-d_i-e_i,\qquad
D(U_i)=\mu(U_{i+1})-e_i=-d_i-3e_i=-2^i(d+3e)
$$
for $0\le i\le q$.

Any XOR mask of a product here has finite support. Indeed a periodic displacement of period $2^k$ is the same at inputs zero and $-2^k$. For an XOR mask $s$ their displacements differ by twice the high part $s-(s\bmod 2^k)$, which must therefore vanish. A nonzero suffix would consequently yield $\delta$ by taking sections.

Write a hypothetical product for $\delta$ in terms of $U$ and signed powers of $T$. Its $D$ value forces $|d+3e|=1$ and an odd number of $U$'s. If $q\ge 1$, both first sections are identities written using $U_1$ and powers of $T$. Since $D(U_1)\ne 0$, each must contain an even number of $U_1$'s. Yet each $U$ contributes one $U_1$ across the two sections combined. This contradiction forces $q=0$.

Conversely, if $q=0$ and $|d+3e|=1$, the displacement of $R$ depends only on parity. We have
$$
\mu(R)=-M,\qquad D(R)=(-1)^z(-d-3e)\in\{-1,1\}.
$$
For $M>0$ choose $i=0$ if $D(R)=1$ and $i=1$ otherwise. The positive product $T^i R T^{M-i}$ has mean zero and half-difference one, hence adds one on even inputs and subtracts one on odd inputs. It realizes $\delta$. For $M=0$ the same conditions force $r=1$ and $R$ itself gives $\delta$ by Section 2. Every product has parity-dependent displacement when $q=0$, so the preceding finite-support argument with $k=1$ excludes longer suffixes. This proves the decision rule.

ChatGPT and Codex did most of the research work. The first draft received an independent AI review. The Lean proof covers the classification independently.
