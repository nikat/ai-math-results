# A weight obstruction to period three

**Proposition.** Suppose the suffix masks of a three-letter table project onto both initial bits with rank two. In the nonzero-shear branch with shear zero on all sections of production products, the polynomial $X^2+X+1$ cannot annihilate the suffix space.

**Proof.** Write $h_i=g_{P_i}$ for the production tokens. On two bits a product $g$ acts by $(x,y)\mapsto(x+a,y+c+bx)$. Arithmetic on bits is over $\mathbb F_2$. Both $a,b$ are additive, and $c(gh)=c(g)+c(h)+a(g)b(h)$ in order of application. Call a token marked if $b=1$. The pairs $(a,b)$ distinguish the three tokens. Indeed $a,b,a+b$ are nonzero characters since some translation starts with one and $b$ is nonzero but vanishes on translations. None can be one on all three tokens by the missing-character argument. If two tokens had the same pair, each of the three characters would change value on passing to the remaining token. But if $a$ and $b$ both change, $a+b$ stays fixed.

Assume the primitive recurrence. For $g$ write $e=c(g|_0)$ and $d=c(g|_0)+c(g|_1)$. The third-bit reduction gives $d=\kappa b$ and $e+\kappa c=\rho a+\sigma b$. Evaluation on translations and full projection force $\kappa=\rho=1$. Thus for either stripe $x$ of a token the product of the tokens indexed by that stripe has coefficients
$$
(a',b',c')=(y,0,y+a+\sigma b),\qquad y=c+xb. \tag{1}
$$

**Weights.** Give each letter the integer weight $q_i=1$ if $h_i$ is marked and $q_i=a(h_i)+c(h_i)$ otherwise, adding these last two bits as integers. Let $Q(w)$ sum the weights of the letters of $w$. For an unmarked product, its index word has weight at least the integer sum of its first two flips. Indeed this is automatic at weight at least two. Weight-zero factors act trivially on two bits, and a product of weight one has the two-bit action of its unique positive-weight factor.

Write $ac$ for the pair of flips of an unmarked token. Formula (1) gives the following bounds.

| Parent $ac$ | Pair in each stripe | Minimum weight required in each stripe |
| --- | --- | ---: |
| $00$ | $00$ | 0 |
| $01$ | $11$ | 2 |
| $10$ | $01$ | 1 |
| $11$ | $10$ | 2 |

For the last entry, weight one would require an unmarked token with first flip one and weight one. Its $(a,b)$ would identify it with the parent, which has weight two. For a marked parent the two stripe pairs are $(0,a+\sigma)$ and $(1,1+a+\sigma)$, with combined lower bound two. Summing the two stripe weights therefore gives
$$
Q(P_i)\ge 2q_i \qquad\text{for every letter }i. \tag{2}
$$

**Equality.** Take a bounded witness with a nonzero first suffix pair. The recurrence cycles the three nonzero pairs, so below every descendant all three letters must occur somewhere. Otherwise the absent letter could be omitted, giving a binary realization of a suffix of least period three, contrary to the two-letter bound.

Among the descendants choose $w$ of maximal weight, possible by boundedness. The two children satisfy
$$
Q(F_0(w))+Q(F_1(w))=\sum_{i\text{ in }w} Q(P_i)\ge 2Q(w),
$$
counting occurrences. Both children must attain the maximum, and (2) is an equality for every letter in $w$. Repetition below $w$ gives equality for every letter.

**Contradiction.** An unmarked token $01$ would make (2) strict, so none exists. Consequently a stripe of type $01$ costs at least two. This excludes the parent $10$ and forces $a=\sigma$ for each marked token, since otherwise its two stripes would cost at least two and one.

A parent $11$ would have two stripes of weight exactly two, both of type $10$. After deleting weight-zero factors, such a stripe is either a single token $11$ or two marked tokens. The first has the wrong second flip. The second has first flip $\sigma+\sigma=0$. Thus $11$ is impossible as well. Every token now satisfies $a=\sigma b$, hence so does every product. This excludes a suffix translation starting with one. $\square$

The Lean proof is [`ClockSpectra.Primitive.exclude`](Primitive.lean). [Signature.lean](Signature.lean) proves separation and persistent reachability, and [Rigidity.lean](Rigidity.lean) proves the equality principle. The argument handles arbitrary production lengths without enumerating incidence matrices.

ChatGPT and Codex did most of the research work.
