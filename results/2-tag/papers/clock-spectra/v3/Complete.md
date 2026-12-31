# Recognition of bounded XOR clocks on at most three letters

30 December 2026. ChatGPT and Codex did most of the research work.

**Start here for the decision proof.** Section 1 specifies the input and output. Section 2 reduces clocks to products of production tokens. Section 3 dispatches every table to its proof, with the last arithmetic criterion in Section 4. Section 5 identifies the finite calculations used in these proofs and in the [length theorem](Costs.md).

## 1. The classification theorem

Let $P$ assign a finite word $P_i$ to each letter in a nonempty alphabet of size at most three. Empty productions are allowed. On input bit $x$, select positions $x,x+2,\ldots$ of the current word $w$ counted from zero. Replace the selected letters by their productions and concatenate in order. The output bit is $x\oplus (|w|\bmod 2)$.

A mask $m$ is realized if one finite initial word produces $x\oplus m$ for every input stream $x$ and the word lengths have a common bound over all times and all inputs. The bound may depend on the table and the initial word. Let $V(P)$ be the set of all such masks, including the zero stream realized by the empty word. Two tables are equivalent precisely when their sets $V(P)$ agree.

**Theorem.** There are exactly seven equivalence classes. Given the finite table $P$, one can compute the unique label I–VII of $V(P)$. The algorithm requires no prescribed bound on production lengths or on lengths of realizing words.

| Class | All masks from time zero | $q(S)$ | Number | Minimum alphabet |
|---|---|---|---:|---:|
| I | $0^\infty$ | $1$ | 1 | 1 |
| II | $a0^\infty$ | $S$ | 2 | 1 |
| III | $ab0^\infty$ | $S^2$ | 4 | 2 |
| IV | $ab^\infty$ | $S+S^2$ | 4 | 2 |
| V | $abc0^\infty$ | $S^3$ | 8 | 3 |
| VI | $abc^\infty$ | $S^2+S^3$ | 8 | 3 |
| VII | $a(bc)^\infty$ | $S+S^3$ | 8 | 3 |

Each of $a,b,c$ is an independent bit. With $S$ the left shift over $\mathbb F_2$, the masks in each row are precisely $\ker q(S)$. The minimum is taken among nonempty alphabets. [ClockSpectra.md](ClockSpectra.md) proves the list and its sharpness. The additional assertion here is the decision theorem. [clock_decide.py](clock_decide.py) implements it.

**Membership for a finite description.** Given also a binary prefix $u$ and a nonempty binary period $v$, one can decide whether $m=uv^\infty$ belongs to $V(P)$. For each of the at most eight listed masks $rs^\infty$ in the computed class, compare the first
$$
\max(|u|,|r|)+\operatorname{lcm}(|v|,|s|)
$$
bits. After the longer prefix both streams repeat over the common period, so agreement in one comparison proves membership. No minimality assumption on the supplied prefix or period is needed. Equivalently, `contains(table, prefix, period)` tests the defining recurrence $q(S)m=0$ of the class at indices $0,\ldots,|u|+|v|-1$ since the residual stream $q(S)m$ repeats every $|v|$ bits from index $|u|$ onward.

For an arbitrary stream supplied by bit queries this fails even for $P_A=A$, of class I. Any finite transcript accepting the all-zero stream also accepts a stream with a single one at an unqueried position. A program for a total stream does not suffice either. Its bit at $n$ could indicate whether a given computation has halted within $n$ steps.

The equivalence concerns bounded XOR masks. It does not imply that two equivalent tables simulate each other on arbitrary words or decide the usual halting problem for tag systems.

## 2. Two criteria used in the decision

Write $g_w$ for the automorphism of input streams induced by $w$. A production token $h_i$ means $g_{P_i}$. Multiplication acts in the order written. Each section of a physical word is a product of tokens indexed by one stripe of that word. The local input of a factor can be chosen arbitrarily by compensating for the preceding factors, which act invertibly. Thus an unbounded letter and all its predecessors are unavailable in every bounded word.

The spectrum is linear over the two-element field and closed under the shift. Duplicating each even-position letter and discarding the other stripe clears the first bit while preserving the tail of a mask. Thus every nonzero spectrum contains the pulse $\delta=10^\infty$.

* The spectrum is nonzero precisely when the gcd of the token lengths of bounded identity products is one. Use zero for the gcd if there are no positive lengths. A pulse gives identities of consecutive lengths in its two stripes. Conversely a finite integer combination equal to one splits into two nonnegative combinations of consecutive lengths. Interleave those identity products by their indices to obtain the pulse.
* When the pulse exists the first bit is free. The suffixes are exactly the XOR translations among bounded products of tokens. Necessity follows by taking a section. Doubling every index of a translating product realizes its mask after a zero bit.

In particular a single identity of odd token length need not settle the question. The proof in Section 4 obtains a second length by lifting relations.

## 3. Exhaustion of the tables

Let $M$ be the incidence matrix, with productions indexed by rows. The strongly connected components of its graph with spectral radius two are called critical. A closed component has no outgoing edge to another component.

1. Apply [Recognition.md](Recognition.md) and [recognizer.py](recognizer.py). On independent fair bits, one sweep multiplies the expected count row on the right by $M/2$. Remove letters reaching growth above the threshold or two distinct critical components in series. This preserves the spectrum. The parity obstruction, elementary cases, smaller alphabets and the strictly subcritical case are decided at this stage. A remaining question mark is internal to this first step.
2. When an empty production remains, use [Eraser.md](Eraser.md) and [eraser.py](eraser.py), including the [triangular case](Triangular.md). From here on exactly three letters remain, all rules are nonempty and at least one component is critical.
3. A closed critical component of size one or two is decided in [sink_closed.md](sink_closed.md). Its graph search on projected words is used only after proving the relevant projection bounded.
4. The remaining cases with a critical singleton are decided in [Singleton.md](Singleton.md), including a possible upstream self-copy. Its lower pair arguments are in [sink_odd.md](sink_odd.md) and [sink_radix.md](sink_radix.md). Several cases use [Periodic.md](Periodic.md) to compute a subgroup of integer displacement vectors with a length coordinate.
5. A nonclosed irreducible critical pair must feed the third letter, which can only copy itself. It cannot feed back into the pair and it cannot be critical by Step 1. The five possible incidence blocks are listed below.
6. In the remaining case all three letters form one critical component. [irr_proof.md](irr_proof.md) proves that either every rule has length two or a finite list of 238 representatives up to renaming suffices. [irr_classify.py](irr_classify.py) checks the list. For the exceptional pair, [the count checker](check_counts.py) verifies the invariant of two inputs and a positive identity of 156 tokens. Section 7 gives a pulse program of length 311.

For Step 5 put $P_C=C$. The diagonal entries $u,v$ are zero or one and the positive off-diagonal entries $s,t$ satisfy $st=(2-u)(2-v)$. Thus this list is exhaustive up to exchange of the source letters. Copies of $C$ can occur anywhere, with at least one copy in the two rows together.

| Rows after counting only $A,B$ | Decision | Proof |
|---|---|---|
| $(1,1),(2,0)$ | I | [TraceOdd.md](TraceOdd.md) |
| $(1,2),(1,0)$ | I | [TraceOdd.md](TraceOdd.md) |
| $(0,1),(4,0)$ | Four residue classes and a recursive reduction | [sink_four.md](sink_four.md) |
| $(0,2),(2,0)$ | Stripe test and descent to periodic displacements | [ps_double.md](ps_double.md) |
| $(1,1),(1,1)$ | Stripe test, descent or Section 4 | [ps_equal.md](ps_equal.md) |

All descents have termination arguments in the linked proofs. The fixed finite calculations used in some proofs are independent of the input length. This procedure never relies on failed searches to exclude masks.

## 4. The last arithmetic decision

Suppose $P_C=C$ and each of $P_A,P_B$ contains one $A$ and one $B$ in opposite stripes. Let $p,q$ count the respective copies of $C$, with $p+q>0$ as in Step 5. Use zero-based positions. Write $i,i+a$ for the positions of $A,B$ in $P_A$ and $j,j+b$ for their positions in $P_B$. The signed gaps $a,b$ are odd. Put
$$
D=a+2(j-i),\qquad e=b-a,\qquad K=2(D+p-q)+3e.
$$

* When $p=q$, the tokens are ordinary shifts by $-p,-p,1$ in complemented coordinates. Identity lengths are multiples of $p+1>1$, so the class is I.
* When $p\ne q$ and $p-q$ is even, the class is I.
* When $p-q$ is odd and $e=0$, the class is IV for $K=0$, and I otherwise.
* When $p-q$ is odd and $e\ne0$, the class is **II exactly if**
$$
K=0\quad\text{and}\quad \gcd(p+1,q+1)=1 .
$$
All other tables in this last branch give I.

The first reductions, including the affine case and the exclusion of any suffix beyond zero in the surviving nonaffine case, are in [ps_equal.md, Section 3](ps_equal.md). The proof of the last line uses three steps.

1. [Split.md](Split.md) codes the successive source choices by binary streams. The alternating sum of their Gray code digits at a vertex equals, up to sign, the deviation from balanced source counts at the sibling vertex. Divisibility by every power of two forces $K=0$. It also forces the identity length formula $(q+1)n_A+(p+1)n_B$ whenever a pulse exists. This gives the gcd obstruction.
2. When $K=0$, [sink_inverse.md, Sections 1 and 2](sink_inverse.md) exhibits a positive identity of length $L=p+q+2$ containing all three tokens. In particular every signed product can be converted to a positive one without changing length modulo $L$. With $m=p-q$, the shifted generators become $U=(U,t^\alpha U^{-1}t^\beta)_0$ and $t$ adding one, where $\alpha+\beta=m$ and $k=1-\alpha+\beta=e/2$. The quantity $k$ is nonzero and even. Indeed $D,m$ are odd, so $4$ divides $3e=-2(D+m)$. The preliminary slope condition is automatic since $\lambda+1=-3e/D$.
3. [KModule.md](KModule.md) gives the full signed relation argument. In the basis $h=U t^{-m},t$ it constructs a relation with exponent vector $(d,0)$ for a nonzero integer $d$ dividing $16m\,2^j$ for some $j\ge0$. The key cancellation is the linear dependence on the period $n=|k|/\gcd(k,2m)$ in Section 8 of that note. This removes any need for $n$ and $L$ to be coprime. The earlier special case in [sink_inverse.md, Section 4](sink_inverse.md) and the intermediate bound in [KSupport.md](KSupport.md) are optional. Since $h$ has signed length $q+1$, this gives length $d(q+1)$. If the gcd condition holds, $L$ is odd and coprime to both $q+1$ and $m=L-2(q+1)$. Conversion and Section 2 give the pulse.

For example, $P_A=ACCBC$, $P_B=BCCCCA$, $P_C=C$ has $p=3,q=4,a=3,b=-5,i=0,j=5$. Thus $K=0$ and the gcd is one. This is class II. For $P_A=ABC$, $P_B=ACCCCB$, $P_C=C$ the same calculation gives $K=8$, so this is class I.

This completes the proof of the decision theorem, including the finite calculations in the linked notes.

## 5. Reproduction and scope of the checks

Use Python 3.10 or later with the standard library and assertions enabled. Run `python3 reproduce.py` in this directory to replay the finite parts of the proofs. Add `--all` for the supplementary tests and censuses, including one independent C++17 calculation.

### Finite calculations in the proofs

The reductions in the linked notes make the following lists exhaustive. Each program checks a fixed finite part of a proof, independent of the size of the input table. Additional examples run by the same programs have no role in those reductions.

| Command | Calculation and argument |
|---|---|
| `python3 check_growth.py` | Check both growth tests on 44 eraser profiles and 96 irreducible tables, including the complete repeated pairs and the two copy identities. Compare the signed orbits on 13 irreducible and seven short tables with the permutation test. |
| `python3 check_subcritical.py` | Check the 32 normalized coupled cases in [Recognition, Section 3](Recognition.md). |
| `python3 check_eraser.py` | Cover all 388 critical profiles by the [eraser proof](Eraser.md) and check costs of sums in [Costs, Section 3](Costs.md). |
| `python3 irr_classify.py` | Classify the 238 representatives in [the irreducible case](irr_proof.md), with the final two assigned to Section 7. |
| `python3 check_counts.py` | Check the 18 count arguments, the two-input invariant and the five-token deletions in [Sections 4, 5 and 7](irr_proof.md). |
| `python3 check_length18.py` | Test the 1,023 index words for the six-bit pulse and close all four shortest interleavings in [Costs, Section 2](Costs.md). |
| `python3 survey_eraser.py` | Certify the small-cap maxima in [Costs, Section 5](Costs.md) by first applying the eraser theorem and then minimizing each attainable suffix cost. |

Compare the results with [eraser_checks.txt](eraser_checks.txt), [resolved.txt](resolved.txt) and the `irr_classify.py` section of [verified.txt](verified.txt). The profile count alone would not establish the eraser theorem. The 388 cases comprise 247 four-bit exclusions, 79 positive closures, 10 tail exclusions, 8 affine exclusions and 44 growth exclusions, with the corresponding arguments in [Eraser.md](Eraser.md).

The [structural proof](ClockSpectra.md) needs no incidence enumeration. The five weight triples still enter Step 6 of Section 3 here to compute the class of a given table.

### Examples and regression tests

The optional [two-lift calculation](irr_lift_check.py) reproduces the final section of [verified.txt](verified.txt). The old labels `count lattice` and `two lifts` refer to the cases now proved in [Appendix E](irr_proof.md), Sections 5 and 7. The [old existence argument](LiftHistory.md) explains the printed deductions.

The two trace-one matrices are settled by [the section count proof](TraceOdd.md) for arbitrary gap lengths. When the repeated source lies in one stripe, D1 §4 determines the least depth detecting odd token words. `check_counts.py` checks eight short witnesses by direct sweeps. The optional `python3 check_trace.py` constructs a witness for every one of the 24,150 eligible tables through cap nine and compares the upper bound with signed permutations.

To repeat the earlier group calculations on 10,518,528 residue assignments, compile with assertions enabled and compare with [trproof.txt](trproof.txt).

```sh
c++ -std=c++17 -O3 trace_odd.cpp -o trace_odd
./trace_odd
```

The optional `python3 verify_spectra.py` checks the two-bit weight identities, the original basis words and both period-three examples and all 12,320 eraser placements in the four-letter forms through cap seven. It does not enter the proof of the list.

```sh
python3 clock_decide.py '{"A":"ACCBC","B":"BCCCCA","C":"C"}'
python3 clock_decide.py '{"A":"ABC","B":"ACCCCB","C":"C"}'
python3 check_periodic.py
python3 ps_verify.py
python3 check_inverse.py formal
python3 check_inverse.py regression
python3 check_masks.py
python3 check_complete.py
```

The first two answers are II and I. The next two runs correspond to the first two sections of [verified.txt](verified.txt). The [inverse check](check_inverse.py) tests free-word recursions and signed areas on 192 parameter pairs. Its separate regression compares 6,078 inverse profiles and their reversals against the arithmetic rule used by the classifier. Of these profiles, 560 pass the gcd test while sharing odd factors between the auxiliary period and the initial identity length. The proof for arbitrary parameters is [KModule.md](KModule.md). The mask regression tests the finite-input convention of Section 1. The final command is described under “Direct checks on initial words” below.

### Table censuses

The following censuses count labelled tables, including empty words. Every row includes all shorter lengths.

| Rule cap | Tables | I | II | III | IV | V | VI | VII |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [3](ps_census3.txt) | 64,000 | 53,418 | 8,110 | 1,500 | 468 | 330 | 156 | 18 |
| [4](ps_census4.txt) | 1,771,561 | 1,679,910 | 83,941 | 4,920 | 1,464 | 900 | 360 | 66 |
| [5](ps_census5.txt) | 48,228,544 | 47,422,332 | 751,150 | 29,052 | 18,492 | 4,104 | 3,006 | 408 |
| [6](ps_census6.txt) | 1,305,751,357 | 1,298,544,366 | 7,053,805 | 83,334 | 53,820 | 8,910 | 6,282 | 840 |

```sh
python3 clock_decide.py --census 3 --renamings
python3 clock_decide.py --census 4
python3 ps_fastcensus.py 4
python3 ps_fastcensus.py 5
python3 ps_fastcensus.py 6
```

The first command checks all six renamings of each triple. The direct and grouped counts agree at cap four. The [grouped census](ps_fastcensus.py) assigns multiplicities only to nonerasing tables decided by the initial structural tests. For such tables those tests use incidence counts alone. It evaluates all other rule orders separately. For cap six this gives 1,305,751,357 tables with 1,305,433,468 counted by the early structural route. The censuses test the implementation and record the distribution. The theorem for unbounded rule lengths follows from the reductions and proofs above.

The procedure computes the class label. The existence arguments do not in general compute a shortest realizing word.

### Direct checks on initial words

[check_complete.py](check_complete.py) takes the 3,372 triples at cap three that reach the new nonerasing branches. It checks simultaneous reversal, then tests all 39 nonempty initial words of length at most three for each table. The independent finite closure in [sandwich.py](sandwich.py) completed 25,242 certificates in 131,508 attempts. All certified masks belonged to the predicted spectra. The [recorded output](short_check.txt) shows, per class, the number of tables where the observed masks span the prediction and the number where they do not. Short witnesses miss some masks on 198 tables. Neither a failed closure nor a missing witness is used for any upper bound.
