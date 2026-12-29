# Mixed stripes by integer descent

This argument handles the first mixed-stripe obstruction for the two balanced critical pairs above a copier. It uses only the section identities and integer arithmetic. It applies at the original table, with any number and arrangement of copies of the third letter.

Let $P_C=C$. Each source row contains two source letters. In the **crossed** case these are $BB$ in row A and $AA$ in row B. In the **equal** case they are one of each in both rows. Choose the names so that the two source letters occupy opposite stripes in A and the same stripe in B. Write $u=|P_A|-1$ and $v=|P_B|-1$. Both are positive.

Take a token identity of length $m$ with $k,l$ tokens A,B. Its two sections are identities of the same token length $t$. Write their source counts as $(x,y)$ and $(z,w)$. In either incidence type

$$
2t=m+uk+vl,\qquad x+y\equiv k\pmod 2.
$$

The second equation holds because each copy of the split row contributes one source letter to each section. Each copy of the other row contributes either zero or two. It holds even when preceding factors interchange the two stripes.

## An additive statistic

Write $F_L,F_R$ for the values of a statistic $F$ on the two children. We choose integers $a>0,b$ and integers $d,e$ at each vertex so that

$$
F_L+F_R=F,\qquad F_L-F_R=ad+be,\qquad d\equiv l,\quad e\equiv k\pmod 2.
$$

In the crossed case $x+z=2l$, $y=w=k$, and both $x,z$ are even. Put $U=u+2v$ and $V=2u+v$. Take

$$
F=3m-Uk-Vl,\qquad (a,b)=(2U,0),\qquad(d,e)=(l-x,k).
$$

In the equal case $x+z=y+w=k+l$. Take

$$
F=m-vk-ul,\qquad (a,b)=(v+u,v-u),\qquad
(d,e)=(k+l-x-y,y-x).
$$

In each case substitution gives both identities. [MixedWords](MixedWords.lean) and [EqualWords](EqualWords.lean) supply the section counts. [Mixed](Mixed.lean) performs the substitutions.

## Dividing out the common power of two

If $a,b$ are even, then $F_L-F_R$ is even. Its parity is that of $F_L+F_R=F$. This holds for every identity, so the statistic may be divided by two at **all** vertices, as may $a,b$. Repeat until at least one coefficient is odd. The positive integer $a$ decreases at each division.

The reduced statistic satisfies $F\equiv al+bk$ modulo two. In the crossed case $b=0$, so $a$ is odd and $F\equiv l$. Its two children each have second count $k$. Their sum is even, forcing $l$ even on every identity. Applying this to a child shows that $k$ is even too.

In the equal case summing the child parities gives $al+bk\equiv(a+b)(k+l)$, hence $ak+bl\equiv0$. If only one coefficient is odd, one source count is always even. The corresponding counts in the two children sum to $k+l$, so the other count is even as well. If both are odd then $k+l$ is even on every identity. Applying this to the left child and using $x+y\equiv k$ again makes both counts even.

It follows from the length equation that $m$ is even. A pulse would require identities of consecutive lengths. The spectrum is therefore I. The descent is formalized in [MixedArithmetic](MixedArithmetic.lean). This proof does not settle the later normalized recursions reached through repeated same-stripe steps.

ChatGPT and Codex did most of the research work.
