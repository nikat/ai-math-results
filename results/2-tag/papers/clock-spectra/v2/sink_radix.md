# A critical singleton above the pair $B\to C,\ C\to BB$

28 December 2026. ChatGPT and Codex did most of the research work.

**Claim.** Suppose $P_A$ contains exactly two copies of $A$ and a positive number of other letters, with $P_B=C$, $P_C=BB$. For either placement of the two copies the spectrum is I.

Use [ClockSpectra.md](ClockSpectra.md) with products in order of application. It suffices to exclude the pulse $\delta=10^\infty$. Any nonzero mask would give this pulse by shifting to a leading one and adding a copy with its leading bit cleared. A pulse word has odd length and both stripe products of production tokens are the identity on streams. Thus two identity products must have consecutive token lengths, allowing the empty product.

## 1. Interleaved digits

Conjugate all actions by bitwise complement, which preserves XOR masks and exchanges the section labels at every token. Put $\pi=\sqrt 2$ and $D=\mathbb Z[\pi]$. Use the ring $\widehat D=\mathbb Z_2\oplus\pi\mathbb Z_2$ with $\pi^2=2$. A stream represents $\sum_{i\ge0}\pi^i x_i$. The even and odd subsequences give the two $2$-adic coefficients separately, so this expansion is unique. The first bit $x$ is the residue modulo $\pi$ and the tail represents $(n-x)/\pi$. Elements of $D$ with first bit one are units in $\widehat D$ since their norms are odd. In particular $(\pi-1)^{-1}=\pi+1$ already lies in $D$.

Write $T^a$ for addition by $a$. For $a\in D$ let $\bar a$ be its first bit. The section rule is
$$
(T^a)|_x=T^{J_x(a)},\qquad
J_x(a)=\frac{a+x-(x\oplus\bar a)}{\pi}.
$$
The conjugated tokens $h_B,h_C$ are $T^1,T^\pi$. Indeed the first flips the root and has sections $1,h_C$, and the second passes the root and has both sections $h_B$. These recursions determine the actions uniquely on every finite prefix. Let $R=h_A$ and let $r$ be its root flip. Put $N=N_B+\pi N_C$, where $N_B,N_C$ count the lower letters in $P_A$. In particular,
$$
r\equiv N_B+N_C\pmod 2.
$$

## 2. A common obstruction by mean displacement

Suppose that $R$ acts by $n\mapsto n+c(n)$ with $c(n)\in D$ depending on only finitely many initial digits. All products of our tokens then have this property. For such a product $g$ define $\mu(g)\in\mathbb Q(\pi)$ as the mean of the displacements over all residues modulo $\pi^k$, with $k$ large enough to determine the displacement. Enlarging $k$ leaves the mean unchanged. Products permute the residues because they act bijectively on prefixes. Therefore composition adds the means.

For first bit $x$, a displacement $t$ on the tail contributes $\pi t$ to the total displacement, plus the first-bit change $(x\oplus r)-x$. The latter averages to zero. Across its two sections $R$ contains two copies of itself and all lower tokens counted by $N$. Thus
$$
\mu(R)=\frac{\pi}{2}(2\mu(R)+N)
      =-\frac{2+\pi}{2}N
      =-(N_B+N_C)-\pi(N_B/2+N_C).
$$
Here the second equality solves the first linear equation. An identity product with $i,j,k$ tokens $h_A,h_B,h_C$ must have zero mean. Necessarily $j=i(N_B+N_C)$ and $k=i(N_B/2+N_C)$. Its length is
$$
i(1+3N_B/2+2N_C).
$$
The factor is strictly greater than one, so two such lengths cannot be consecutive.

## 3. Opposite stripes

The two sections have form $R|_x=T^{l_x} R T^{u_x}$, where the exponents add $1$ for each $B$ and $\pi$ for each $C$ in the corresponding part of that stripe. We have
$$
R(x+\pi n)=(x\oplus r)+\pi(R(n+l_x)+u_x).
$$
Substitution gives $R(n)=\lambda n+b$ with
$$
\lambda=\frac{(-1)^r+\pi(u_1-u_0)}{1+\pi(l_0-l_1)},\qquad
b=-\frac{r+\pi(\lambda l_0+u_0)}{\pi-1}.
$$
The denominators are units in $\widehat D$, and the solution is unique by induction on prefix depth.

An identity product containing $i>0$ copies of $R$ requires $\lambda^i=1$. Since $\lambda\in\mathbb Q(\sqrt 2)$, only $1,-1$ are possible. If $\lambda=1$, the displacement $b$ belongs to $D$, and Section 2 excludes a pulse. If $\lambda=-1$, the equation for the slope gives
$$
u_1-u_0+l_0-l_1=(r-1)\pi.
$$
Applying the additive map $a+b\pi\mapsto a+b\bmod2$ gives $r$ on the left and $r-1$ on the right. This is impossible. No nonempty product of just the lower tokens is the identity, so these cases exhaust the opposite-stripe argument.

## 4. Same stripe

Let $z$ be the conjugated active stripe. With the same convention for lower counts as before, write
$$
R|_z=T^l R T^m R T^u,\qquad R|_{1-z}=T^v .
$$
Put $s=z\oplus r$ and define
$$
a=\frac{\pi l-z}{\pi-1},\qquad
b=\frac{\pi u+s}{\pi-1},\qquad
d=m-a-b,\qquad e=J_1(a)+v+J_{1-s}(b).
$$
All four quantities lie in $D$. The product $U=T^a R T^b$ has zero root flip. Since $\bar a=z$, $\bar b=s$, $J_0(a)+l=a$ and $J_s(b)+u=b$, its sections are
$$
U|_0=U T^d U,\qquad U|_1=T^e .
$$

If $d=0$, the all-zero prefix of length $t$ gives $U^{2^t}$ formally. In this argument combine adjacent translations by addition and retain every $R$ token. The formal operations preserve the $R$ count under all further sections by the carry rule. Equivalently the section of $T^a R T^b$ at a prefix contains as many $R$ tokens as the section of $R$ at the prefix transformed by $T^a$. This transformation is bijective on each prefix level. Hence $A$ is unbounded and cannot occur in a bounded word. The remaining lower tokens permit only the empty identity product.

For $d\ne0$, set $U_0=U$, $d_0=d$, $e_0=e$. As long as $\bar d_i=0$ put
$$
U_{i+1}=U_i T^{d_i} U_i,\qquad d_{i+1}=d_i/\pi,\qquad
e_{i+1}=2e_i+d_{i+1}.
$$
At each stage $U_i$ passes the first bit and has sections $U_i T^{d_i}U_i,T^{e_i}$. This follows by induction since the two sections of $T^{d_i}$ agree when $\bar d_i=0$. Stop at $q$ when $p=d_q$ has first bit one. The index $q$ is finite since any two successful iterations halve both integer coefficients of a nonzero element of $D$.

Put $W=U_q T^p U_q$ and $f=e_q+J_0(p)$. Then $W$ flips the first bit and
$$
W|_0=W T^f,\qquad W|_1=T^{f+\pi}W .
$$
By the carry rule the solution is $W=T^w$ with $w=-(1+\pi f)/(\pi-1)\in D$. Uniqueness follows by induction on prefix depth. Working back up from $W$, every $U_i$ is an addition by an element of $D$ depending only on finitely many initial digits. More precisely the first $q+1-i$ digits suffice. This property also holds for $R=T^{-a} U T^{-b}$ with $q+1$ digits. Section 2 therefore applies and completes the proof.
