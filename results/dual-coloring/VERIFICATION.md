# Verification scope

The project contains paper proofs, Lean theorems in several computational models and executable experiments. ChatGPT and Codex did most of the research and implementation.

Use Python 3.10 or newer with assertions enabled, from the topic directory. The scripts need only the standard library.

## Constructive trial with direct substitution

[DualColoring.Direct.constructive](DualColoring/DirectTheorem.lean) quantifies over every [Input](DualColoring/Decision.lean). Its data consist of a symmetric loopless adjacency predicate, a list of distinct natural-number vertex identifiers and $k\le n$ for its length $n$. The [executable trial](DualColoring/DirectTheorem.lean) returns a value and a charge. Its result is either failure or an explicit list whose keys permute the given vertices. Reading colors from this list gives values below $n-k$ and separates every adjacent pair. The soundness and work clauses hold even for tapes outside the sampling experiment.

For a yes-instance, fewer than $2^B/128$ of the $2^B$ Boolean tapes of length $B$ fail. All no-instances fail on every tape. With $\ell=1+\lfloor\log_2(k+1)\rfloor$,

$$
 B\le k(8+3\ell),\qquad
 W\le 30000(n+1)^3+10^{13}(k+1)^7\ell^3\,2^k.
$$

Here $W$ is the charge of the program on the supplied bits. The expression bounds a single run including preprocessing, sampling, reconstruction and verification. The constants are generous envelopes.

### What the program does

1. [Peel and record](DualColoring/DirectFastPeel.lean) removes vertices below the palette bound and logs their remaining neighbors. Write $t$ for the saving still required, $M$ for the number of complement edges and $m$ for the number of their endpoints. The [schedule](DualColoring/DirectFastGraph.lean) handles empty inputs and an empty palette, rejects when there are too few edges, and takes disjoint pairs greedily when $M>(t-1)(2t-3)$. The [greedy proof](DualColoring/DirectGreedy.lean) charges deleted edges to the two endpoints. [Compression](DualColoring/DirectGraph.lean) leaves at most $2M$ vertices and preserves the edge count. The reduced graph uses its inherited order.
2. [Sampling](DualColoring/DirectBits.lean) occurs exactly when the palette and $t$ are positive, $t\le M\le(t-1)(2t-3)$ and $t\le m$. Set $w(d)=1+\lfloor\log_2(128d)\rfloor$ for $d>0$. The exact cost in random bits is $B=t\,w(tM)\le2(t-1)w(t(t-1))$ there, and zero in the deterministic branches. [DirectCoins](DualColoring/DirectCoins.lean) proves that reading successive little-endian blocks sends the list of all Boolean tapes to the grid of independent draws with precisely the same order and multiplicities. The assignment lists occur only in proofs.
3. [DirectFastSample](DualColoring/DirectFastSample.lean) computes all powers by advancing a vector of sample powers. Edge number $p$ receives $\sum_{j=1}^t Y_j^p$. [PowerSplit](DualColoring/PowerSplit.lean) isolates each full-support coefficient in a product of these sums. [PowerScore](DualColoring/PowerScore.lean) identifies its partition and proves the exact probability inequality using the sparse polynomial [finite-grid lemma](DualColoring/PowerGrid.lean). The degree is at most $tM$. The proof constructs the field by [quadratic extensions](DualColoring/Quadratic.lean), with [explicit enumeration](DualColoring/Supply.lean).
4. [DirectCells](DualColoring/DirectCells.lean) tests a mask using only the earlier neighbors. The [coordinate inverse](DualColoring/DirectChange.lean), [monic pivot](DualColoring/DirectPivot.lean) and [replay proof](DualColoring/DirectCompile.lean) handle arbitrary scalar weights in the table, including zero weights. The [forward pass](DualColoring/DirectFastBuild.lean) caches each input, plan and output. The [decoder](DualColoring/DirectFastDecode.lean) tests one bit at a time, reusing the same samples. If the low half has zero top coefficient, the high half is retained by adding the full low arrays to the current arrays.
5. [DirectProgram](DualColoring/DirectProgram.lean) reconstructs singletons and deleted vertices, then checks the colors. Its result agrees with the [mathematical experiment](DualColoring/DirectTrial.lean). [DirectOutput](DualColoring/DirectOutput.lean) proves the permutation of keys, so the default of the total lookup function has no effect on the graph.

### What the work bound means

[Uniform.Work](DualColoring/UniformBase.lean) pairs each value with a natural-number charge. Consecutive calls add their charges. Tests select a single branch. A metered list walk adds four units per element. Dense arrays, saved records and plans pass by handle. The model treats a vertex identifier, an index and an input adjacency test as scalar data or operations. It charges explicitly specified passes, including the cost of coding and array conversion.

- [DirectCoding](DualColoring/DirectCoding.lean) proves that encoding or decoding an element of a field of order $2^b$ costs at most $32b$ by recursively joining or splitting coordinates. [DirectFast](DualColoring/DirectFast.lean) charges each conversion and uses the verified [ranked product](DualColoring/UniformProduct.lean). Its coded array routine charges at most $1080(t+1)^4 2^t$ before conversions. [UniformLazy](DualColoring/UniformLazy.lean) bounds the recursive arithmetic setup and one call together by $64b^3$. Field operations outside the ranked routine are scalar primitives at the same charged scale.
- [DirectFastPlan](DualColoring/DirectFastPlan.lean) defines a common pass price $F2^t$ for mask formation, slicing, additions, record scans and products. It charges the actual saved-plan recursion and all pending changes. [DirectFastBuild](DualColoring/DirectFastBuild.lean) proves that the sum of the earlier-neighbor counts is exactly $M$. The [solver charge](DualColoring/DirectFastDecode.lean) is at most $64(t+1)(M+m+1)F2^t$ before the scalar multiplier. The [rate proof](DualColoring/DirectRate.lean) uses $F\le21000(k+1)^4$ and bounds the complete parameter term, including the initialization and sample powers.
- The [graph schedule](DualColoring/DirectFastGraph.lean) builds the induced adjacency matrix before table operations. Its pass allowance is $4096(n+1)^3$. Degree scans, greedy filtering, bit reading and filling the finite output list have separate charges. [DirectTheorem](DualColoring/DirectTheorem.lean) bounds the graph total and combines it with the algebraic work.

The theorem proves the charge of this executable graph and table algorithm. It gives no compiler certificate, physical entropy model, runtime guarantee for the Lean interpreter or Python, or bound on machine-word widths for this edition. The earlier fixed-program results below remain separate. All mathematical dependencies of the new theorem are proved in this project or Lean's standard library. No external fast-convolution, matching or polynomial identity testing theorem is assumed.

Run `make examples` for the [executable cases](Examples.lean). In particular, a seven-vertex input exercises degree deletion, an isolated complement vertex, three 11-bit samples and recovery. A single nonzero bit gives a coloring, while an all-zero tape gives failure on the same graph. Another trial rejects an odd cycle. The [axiom audit](Audit.lean) includes the earlier machine theorems and the new constructive result.

## Bounded-word theorem

[DualColoring.Uniform.Bounded.word_ram_trial](DualColoring/BoundedStandard.lean) fixes a preliminary program $s$, a decision program $c$ and exponents $e,d,D$ before quantifying over input sizes. The preliminary program computes $b$ from $n$ on an empty heap. The decision program takes $n,k$, a row-major $n$ by $n$ Boolean matrix and a tape of $n^2$ words. For $0\le k\le n$ the combined bound is

$$
T_s(n)+n^2 b+T_c(n,k) \le (n+2)^D 2^k,\qquad
W \le k+D(\lfloor\log_2(n+2)\rfloor+1)+3.
$$

The theorem counts the actual terminal decision bit on the uniform sample space. The bound on the tape length in bits is $2n^2(8+\lfloor\log_2(n+2)\rfloor)$. The input still contains $n^2$ field words. The earlier declaration `standard_word_ram` uses a validation guard. The lemma `on_tapes` proves that the guard has no effect on the sample space.

Here $T_s,T_c$ count transitions on the first-order machine without a logarithm instruction. $W$ bounds the number of bits per physical word, including addresses. The proof takes $D=2+\max\{22,3e+5,3d+5\}$. These are existence bounds. They give no practical exponent or crossover estimate.

### What the machine executes

1. **Arithmetic.** [BoundedALU](DualColoring/BoundedALU.lean) uses unsigned words in $\mathrm{Fin}(2^w)$. A comparison precedes an overflowing sum, product or shift. Products use an unsigned division test and shifts check the count against the width. Saturating the result and then clipping to a word operand preserves the mathematical clipped value. [BoundedCore](DualColoring/BoundedCore.lean) supplies explicit polynomial bounds for exact operations. Array reads may clip an index to the length because the clipped and original out-of-range reads return the same default. This includes mask offsets and table addresses.
2. **Data memory.** [BoundedHeap](DualColoring/BoundedHeap.lean) represents scalar values, pairs and array segments by handles. [BoundedHeapLayout](DualColoring/BoundedHeapLayout.lean) assigns three scalar locations in a four-word stride to each cell. Logical addresses are $w$ bits wide and physical addresses and memory contents are $w+2$ bits wide. [BoundedHeapAccess](DualColoring/BoundedHeapAccess.lean) factors each dispatch into a register plan, one cell query and at most four cell stores. This allows up to three scalar reads and twelve scalar writes in data memory. Reserving a segment only moves a pointer. [BoundedLoop](DualColoring/BoundedLoop.lean) proves that nested computations preserve the surrounding segment and that the writer initializes its cells in reverse order.
3. **Control.** [BoundedControl](DualColoring/BoundedControl.lean) bounds the stack depth by the length $L$ of a fixed program table and gives word indices for the live control labels. [BoundedRegisters](DualColoring/BoundedRegisters.lean) stores the pointer, stack depth, active instruction and saved frames in $2+20(L+1)$ physical words. [BoundedController](DualColoring/BoundedController.lean) adds three words for a mode tag and two arithmetic registers. The controller holds the dispatch state fixed during cap multiplication and repeated division by two. [BoundedTrace](DualColoring/BoundedTrace.lean) proves the invariant at every intermediate step. [BoundedImage](DualColoring/BoundedImage.lean) runs the transition with only the register bank, three auxiliary words and the scalar memory, and proves exact readback after every prefix. All label searches and scans of the bank are bounded by the fixed program size.
4. **Time.** [BoundedSimulation](DualColoring/BoundedSimulation.lean) proves simulation for every program with fitting constants and enough free space. [BoundedBudget](DualColoring/BoundedBudget.lean) discharges those hypotheses for a fixed program. The auxiliary [expanded gate model](DualColoring/BoundedDispatch.lean) establishes a separate gate count. The final theorem directly observes the first-order word image. A dispatch takes at most $r+w+3$ controller transitions for a cap exponent $r$ (zero for ordinary instructions). [BoundedLog](DualColoring/BoundedLog.lean) verifies binary logarithm by a two-word division loop with at most $w+1$ steps. [BoundedHeapMask](DualColoring/BoundedHeapMask.lean) decodes a $t$-bit mask in $t+1$ decoder steps. A time index in Lean observes a run from outside the machine. A terminal state stutters.
5. **Decision and randomness.** [BoundedSampler](DualColoring/BoundedSampler.lean) computes the sample width with $128(n+1)\le 2^b\le (128(n+1))^2$. [BoundedStandard](DualColoring/BoundedStandard.lean) proves that the observed decision bit equals the numeric solver on every matrix and tape of the required sizes with entries at most $(128(n+1))^2$. The [counting specification](DualColoring/DecisionRAM.lean) rejects every no-instance and gives $128(M-H)<M$ on each yes-instance, with $M=2^{bn^2}$ possible tapes and $H$ hits. [BoundedInput](DualColoring/BoundedInput.lean) rejects malformed lists at the mathematical interface. The counting experiment only supplies well-formed tapes.

### Scope and checks

The input is already laid out in scalar memory with a six-cell header and two arrays. The model charges one unit for each supplied random bit and assumes independent uniform bits. Physical entropy generation, executable extraction of the existential solver, compilation to a specific CPU and benchmarks are outside the theorem. Each first-order transition uses a program-dependent constant number of word operations, including unsigned multiplication, quotient, remainder, shifts and bounded register transfers. The displayed budget counts these transitions. The bound on scalar data accesses excludes the fixed register bank and read-only control table.

Run `make lean` to build the project and inspect the axiom reports. Run `make examples` for [executable regressions](DualColoring/BoundedExamples.lean) on the scalar memory plan, expanded steps, first-order controller and word image. The tests use small hand-written programs. The theorem covers the full solver by proof.

## Exact-natural transition machine in v1

The original declaration is [DualColoring.Uniform.Machine.uniform_ram](DualColoring/MachineTheorem.lean). The quantifiers are

$
\exists c,d\quad \forall n\quad \exists b\quad \forall k\le n .
$

The program $c$ and the exponent $d$ precede every input. The field order $q=2^b$ is between $128(n+1)$ and $(128(n+1))^2$. A run starts with the dimensions, an original Boolean matrix and the random words. For every matrix and tape the state reaches a terminal bit matching the numeric solver in at most $(n+2)^d 2^k$ applications of [next](DualColoring/MachineSteps.lean). The acceptance function actually iterates the transition function. Terminal states stutter. The theorem separately requires successful termination, which excludes a timeout as an explanation for a negative answer.

For each simple graph the [counting specification](DualColoring/DecisionRAM.lean) rejects every no-instance on every tape. For a yes-instance there are $H$ hits among $M=q^{n^2}$ complete tapes, with $128(M-H)<M$. A complete tape is sampled as $n^2$ independent uniform $b$-bit words.

### Model

The instruction set uses exact natural numbers with unit-cost addition, truncated subtraction, multiplication, quotient, remainder, comparisons, Boolean operations, floor binary logarithm and a shift of one by a given number of bits. Pairs, stack frames and indexed vectors are manipulated by handles. A vector has a length and indexed reads. A private writer fills consecutive cells in descending address order. The Lean lists denote the contents of segments. The model assumes random access.

The operational semantics evaluate all operands of a conditional. The code clips every polynomial loop to a fixed power of $n+2$ and computes the cap one multiplication at a time. A dense pass clips its dimension at $k$. Decoding a mask takes at most $1+2t$ transitions. This includes the writes of the selected bits. There is no transition for an entire traversal, a complete mask enumeration, an arbitrary Lean function or an external cost annotation.

The exact-natural machine is the scope of the v1 time theorem. The representation of handles in a flat heap, an invariant bounding every intermediate register on a finite-word implementation, and execution time of compiled Lean or Python are outside this v1 result. The earlier logical offset bounds are useful for a bounded-word implementation. They cover selected arrays and counters. In particular the grade restriction bounds iteration counts and does not limit the size of all possible arithmetic results in arbitrary programs.

### How the proof fits together

| Declaration or module | Guarantee |
| --- | --- |
| [MachineCore](DualColoring/MachineCore.lean) | A realizability proof supplies finite first-order syntax valid on the whole family of inputs. A dense pass requires a first-grade body. |
| [MachineField](DualColoring/MachineField.lean) and [MachineGraph](DualColoring/MachineGraph.lean) | Field setup, peeling, neighborhood slots and clique coefficients are expressed using the language. |
| [MachineProduct](DualColoring/MachineProduct.lean), [MachineRows](DualColoring/MachineRows.lean) and [MachineFactor](DualColoring/MachineFactor.lean) | Ranked products, coordinate changes, pending updates and replay use saved arrays and bounded loops. |
| [MachineScan](DualColoring/MachineScan.lean) and [fixed](DualColoring/MachineDecision.lean) | The same program computes the numeric decision on every input. The result is existential and the tests do not extract the witness. |
| [decoding](DualColoring/MachineMask.lean) and [simulate](DualColoring/MachineSteps.lean) | The decoder enumerates masks in coefficient order. Execution reaches the result within the [structural bound](DualColoring/MachineRate.lean), for every register and continuation. |
| [Code.polynomial](DualColoring/MachinePolynomial.lean) | First-grade code has a polynomial bound. Second-grade code permits one factor of $2^k$. |
| [uniform_ram](DualColoring/MachineTheorem.lean) | The same code has the transition bound and the one-sided counting guarantee. |

The [regressions](DualColoring/MachineExamples.lean) check five hand-written programs and inputs in three groups. They test first halting times and answers after padding to the envelope. These examples are independent of the proof.

## Reference implementation

[DualColoring.decision](DualColoring/Decision.lean) takes one input consisting of a simple graph, a duplicate-free vertex list and a natural number $k$ with $k\le n$. Both the field and [Setup](DualColoring/Main.lean) are constructed. The caller supplies no basis, reduction, witness, field or algebra. ChatGPT and Codex developed the proofs.

### Reproduction

Use the pinned Lean 4.37.1 toolchain. Only its standard library is needed. From the topic directory run the following commands.

```sh
lake clean
make lean
make examples
```

The [library root](DualColoring.lean) imports the proof modules. The word program example checks addition, multiplication, operand offsets and metering on all 16 pairs of the four-element field. The [axiom reports](Audit.lean) include the end-to-end decision theorem and the separate results on field construction, coefficient tables and interpolation. The [examples](Examples.lean) execute deterministic trials. They include the empty graph, degree peeling, a zero palette, a complete graph, two disjoint complement edges, a vanishing positive evaluation, the six-vertex replay regression and two evaluations of the seven-vertex cancellation example. The tests use the constructed field and can take some time. Eight further trials check the compact uniform algorithm and its budget. The earlier direct uniform decision algorithm runs at orders zero and one. A separate test compares every entry of both generated tables and the exact loop charge at order one. The recursive algorithm runs on a four-cycle. At $n=1024$ only field arithmetic at order $2^{32}$ is tested. The proofs do not depend on these tests.

### What the reference decision theorem says

Let $W$ be the list that survives degree deletion and $t=|W|-(n-k)$ with natural-number subtraction. The reference algorithm assigns a tag to every pair $u<v$ of residual vertices in a fixed order. Unused tags have no effect. Write $m$ for the length of that list of pairs and $q$ for the order of the generated field. A call to `Input.run` consumes one list of draws. It never enumerates all assignments.

- If the graph has no coloring with at most $n-k$ colors, every draw list is rejected, including lists of the wrong length.
- If such a coloring exists, let $H$ be the number of accepted lists among the $q^m$ complete assignments. Lean proves $128(q^m-H)<q^m$. Thus a trial with independent uniform field draws fails with probability below $1/128$. The sample space in `Input.samples` is a counting specification. The proof reorders names to start with a witness, then proves equality with the fixed-order count for the actual test.
- The sum of the [search budgets](DualColoring/Cost.lean) on the local jobs is bounded by $49nk^4 2^k$ for every tag assignment. For positive $t$ the storage formula is bounded by $n^2+26n2^k$. These are bounds on specified combinatorial quantities. They do not measure the compiled Lean or Python code.

### Constructing the data

1. **Field.** The implementation starts with [two elements](DualColoring/Bits.lean). Given $d$ outside the image of $x\mapsto x^2+x$, it [adjoins](DualColoring/Quadratic.lean) a root $\theta$ of $X^2+X+d$ and uses $d\theta$ as the next parameter. The upper coordinate of $z^2+z$ proves that this parameter works. [The enumeration](DualColoring/Supply.lean) is complete and duplicate-free. Stopping at the first order reaching $b=128(n+1)$ gives $b\le q\le b^2$. The Python implementation uses the next power of two, which can be smaller.
2. **Algebra.** Each [dual number extension](DualColoring/Dual.lean) writes a value as $u+\varepsilon v$ with $\varepsilon^2=0$. [Iteration](DualColoring/Tower.lean) constructs the top coordinate and proves structural induction. The [extension property](DualColoring/Free.lean) evaluates a polynomial at any ordered list of square-zero images. The [table proof](DualColoring/Table.lean) gives a bijection with $2^t$ coefficients, identifies the last entry with the top coordinate and proves equality of multiplication with ranked subset convolution.
3. **Local bases.** [Slot selection](DualColoring/Slots.lean) puts earlier neighbors first and completes them to $t$ distinct vertices. Only the neighbor positions become active. [Interpolation](DualColoring/Interpolation.lean) at their field labels gives coefficients whose values are the generators in order. [The reverse map](DualColoring/Rebase.lean) sends each generator back to its label form. Both compositions are proved to be the identity on all elements. This yields [concreteSetup](DualColoring/Concrete.lean), including rank zero.
4. **Execution.** [Peeling](DualColoring/Peel.lean) computes the surviving graph. The [forward pass](DualColoring/Cache.lean) stores each completed root in an array. Its result agrees for every assignment with the recursive specification. [Trial counting](DualColoring/Trial.lean) uses [permutation invariance](DualColoring/Reindex.lean) to remove the witness from the order of the draws.

### Proof map

| Claim | Main Lean declarations |
| --- | --- |
| Peeling, relabeling, exact gain | [Graph.range_reduction](DualColoring/Graph.lean), [Graph.circuit_reduction](DualColoring/Bridge.lean) |
| Canonical earlier-neighbor cliques | [Graph.choices_complete, choices_length_lt](DualColoring/Choices.lean) |
| Square-zero cancellation and enumeration | [Circuit.invariant, free_root_identity](DualColoring/Circuit.lean), [Circuit.circuit_eq_sum](DualColoring/Partitions.lean) |
| Simultaneous substitution and replay | [Presentation.factorization, update_count](DualColoring/Substitution.lean), [Basis.evaluate_eq](DualColoring/Local.lean) |
| Ranked convolution on arbitrary finite masks | [Convolution.ranked_eq_convolution](DualColoring/Convolution.lean) |
| Distinct tag supports and nonzero products | [Circuit.graph_tags_unique](DualColoring/Tags.lean), [Circuit.vandermonde_ne](DualColoring/Vandermonde.lean) |
| Product of label forms in arbitrary rank | [Projection.full_product](DualColoring/Projection.lean) |
| Top coordinate equals the sparse polynomial on each assignment | [Model.circuit_top](DualColoring/Coordinate.lean), [Sieve.scale_eq_product](DualColoring/Scale.lean), [Setup.test_eq](DualColoring/Main.lean) |
| Nonzero evaluation count and error | [Detection.hits_lower, sparse_miss_bound](DualColoring/Detection.lean), [Sieve.graph_sieve](DualColoring/Sieve.lean) |
| Local search on the reduced instance | [conditional_main](DualColoring/Main.lean), [over_field](DualColoring/Field.lean) |

The Vandermonde identity follows by triangular changes of the generator list using Horner evaluation. The proof does not take the determinant identity as a hypothesis. The explicit summation in `Sieve.graph_sieve` has a separate correctness proof independent of local bases. Enumerating that sum would not give the claimed running time.

### Earlier cost model for the executable algorithm

[Uniform.uniform_ram](DualColoring/UniformDecision.lean) gives the earlier bound on assigned charges. For every $0\le k\le n$ it proves correctness and a time bound for the same executable function, $\,\mathrm{solve}(n,k,A,X)$. The inputs are the dimensions, the row-major Boolean matrix of an arbitrary simple graph, and $n^2$ field words. No size-dependent program, advice string, field table or residual order is an input. The earlier [straight-line construction](DualColoring/WordDecision.lean) serves as a source of specifications. The new algorithm runs numeric loops directly.

For $q=2^b$ with $128(n+1)\le q\le (128(n+1))^2$, use independent uniform $b$-bit words. Every no-instance is rejected on every tape. On a yes-instance let $H$ count the accepted tapes among $M=q^{n^2}$. The theorem gives $128(M-H)<M$. The probability statement uses exact counting and does not assume that tags remain distinct. The algorithm reads just the required tags. The full tape enumeration occurs only in the specification.

The time bound is worst case over matrices and tapes. The [arithmetic estimates](DualColoring/UniformBounds.lean) give both

$
\begin{aligned}
T &\le (2^{35}+4\,201\,336)(n+1)^6 + 3912(n+1)^7 2^k,\\
T &\le 2^{36}(n+1)^7 2^k.
\end{aligned}
$

The first term of the first bound includes the field tables and polynomial setup work. The exponential term comes from the $2^t$ masks for residual target $t\le k$. The constants are conservative charges. They are unsuitable for predicting the wall time of the executable examples.

#### Cost model and scope

[Work](DualColoring/UniformBase.lean) records a result and its charge. Sequencing adds charges. A traversal charges the body on each actual element and includes list construction. Tabulation constructs the mask domain and converts its rows to fresh arrays. The word-array model uses handles for lists and arrays, indexed reads, constant-cost word arithmetic and comparisons, shifts or splits at powers of two, and fresh storage with amortized append. The [address lemmas](DualColoring/UniformAddress.lean) and the [input access proofs](DualColoring/UniformTape.lean) give exact mask indexing and show that the step count, matrix and tape dimensions, field-table offsets and mask offsets fit within

$
w=k+37+7(\lfloor\log_2(n+1)\rfloor+1)
$

bits. These lemmas concern logical offsets and the counter. For $u<v<N\le n$ the triangular index calculation has no underflow, its intermediate values fit, and the indexed word on a full tape is returned unchanged when all words are below $q$. The arbitrary-array cost inequality does not assert that an arbitrary natural number fits in one word. The offset proofs do not give a peak-memory bound for the implementation.

The formal statement bounds the charge of this explicit algorithm. In particular, `tick c x` assigns a price to a block computing $x$. Lean proves the sum of the assigned prices. The type allows any value in a block, so the adequacy of the individual prices under a machine instruction set requires a separate argument. For instance the row update charges $256(t+1)^2$ per mask for its membership tests, deletions, insertions, reads and scalar operations. The transition theorem above proves a separate asymptotic bound from machine execution. It does not claim these numerical block prices match the transition count. The result does not certify Lean's allocator, garbage collection or native execution time.

#### Fixed program for constructing the field

The direct solver calls [SetupMachine.program](DualColoring/UniformSetup.lean) on $n$. This is one finite piece of code in a structured machine for double-buffered tables. Its syntax contains scalar arithmetic, quotient and remainder, indirect table loads and named temporary registers. The machine provides an outer loop with an order test and an inner counted loop with two sequential output writes. The code contains eight seed entries and has no external arithmetic operations or user-specified prices. The final table handles are passed to the search.

The scalar expression tree determines its step count. Arithmetic nodes and indirect reads each cost one step. Literals and register operands are immediate. There is one extra copy per named temporary. The proof of `prices` gives **54** steps per output pair, including the two writes and inner loop control, and **22** fixed steps per extension before the outer-loop charge. The theorem `run_eq` relates the returned tables and cost to the [numeric specification](DualColoring/UniformField.lean) for every $n$. This justifies the allowance of 64 per pair. These prices refer to the earlier implementation. The transition theorem constructs the tables inside its own first-order program.

#### Proof path for the uniform algorithm

| Stage | What Lean checks |
| --- | --- |
| [Field generation](DualColoring/UniformField.lean) | Two four-word tables start the construction. Each extension fills two tables by an indexed loop. The resulting codes agree with the sampling field. Setup costs at most $2^{35}(n+1)^4$. |
| [Matrix](DualColoring/UniformMatrix.lean) and [peeling](DualColoring/UniformPeel.lean) | Reading the upper triangle recovers adjacency. After $n$ synchronous rounds the surviving list agrees with degree deletion. Only the actual order $N$ and target $t=\max(0,N-(n-k))$ are used. |
| [Slots](DualColoring/UniformSlots.lean) and [initialization](DualColoring/UniformCells.lean) | A scan partitions earlier vertices, then the padded slot list gives one candidate block per mask. Pair $u<v$ reads tag $v(v-1)/2+u$. The resulting cell represents the prescribed clique coefficient. |
| [Schedules](DualColoring/UniformSchedule.lean), [inversion](DualColoring/UniformInverse.lean) and [rows](DualColoring/UniformRows.lean) | Numeric labels generate the forward and backward moves. A chain of squarings and multiplications implements scalar inversion, including the zero convention. Its direct charge is $32\log_2 q$. |
| [Ranked product](DualColoring/UniformProduct.lean) and [substitution](DualColoring/UniformFactor.lean) | A dense product costs at most $1080(t+1)^4 2^t$. Elimination and replay of at most $t$ multipliers cost at most $1420(t+1)^6 2^t$. |
| [Vertex computation](DualColoring/UniformRoot.lean) and [scan](DualColoring/UniformScan.lean) | A single pass stores one handle per completed vertex and updates the running product. The bank is indexed by vertex number. The final read gives the top coefficient. |
| [Decision](DualColoring/UniformDecision.lean) | Equality to the reference score transfers the one-sided guarantee to the matrix and word inputs. The bound holds independently of that equality, even for tapes outside the sampling space. |

#### Alternatives to large tables

The direct algorithm is convenient for the cost proof. Already at $n=2$ it constructs two tables of $2^{32}$ words each. The following implementations share the same graph search. Both have pointwise equality proofs for every matrix and tape, so even cancellations on a fixed unlucky tape are preserved.

- [Compact arithmetic](DualColoring/UniformCompact.lean) evaluates the final extension on demand. The setup charge is at most $2^{21}(n+1)^2$. [Uniform.compact_ram](DualColoring/UniformTrial.lean) bounds the charge by $2^{40}(n+1)^7 2^k$.
- [Recursive arithmetic](DualColoring/UniformLazy.lean) retains only two four-word base tables plus descriptors. Setup and one scalar operation together cost at most $64b^3$. [Uniform.recursive_ram](DualColoring/UniformRecursive.lean) gives the coarser overall bound $2^{53}(n+1)^8 2^k$. This avoids all large arithmetic tables. The graph search still uses dense coefficient arrays.

A [refined bound](DualColoring/UniformRefined.lean) avoids using the full table construction allowance when estimating the recursive version. With $p=64b^3$ and $z=n+1$, it gives

$
T_{\mathrm{rec}} \le p+1256z^3+(p+1)\left(2\,097\,704z^6+3576z^7 2^k\right).
$

For the actual field order $q$, the term $2\,097\,704z^6$ can be replaced by $128(q+1)z^4+424z^3$. Both bounds use the same error guarantee.

### Nonuniform word RAM theorem

[Word.word_ram](DualColoring/WordDecision.lean) fixes an arbitrary $n$ and $k\le n$, then proves $\exists P\,\forall G$. The program works on all simple graphs on the ordered vertices $0,\ldots,n-1$. Its two inputs are the original adjacency matrix and $n^2$ random words. It receives no residual graph, slot lists, witness, mask coefficients or preselected residual order. The constants and addresses in the instruction stream can depend on the dimensions.

For $q=2^b$ the field order satisfies $128(n+1)\le q\le(128(n+1))^2$. Each random word is uniform in $[0,q)$. Every no-instance is rejected for every tape, even outside the sampling domain. For a yes-instance, if $H$ tapes are accepted and $M=q^{n^2}$, the formal inequality is $128(M-H)<M$. The [padding proof](DualColoring/DrawsRAM.lean) preserves the fraction of hits when the number of tags depends on the graph. The [word encoding](DualColoring/TapeRAM.lean) transports the entire enumeration of tapes, including multiplicities.

The [machine](DualColoring/WordRAM.lean) reads two relative register offsets or immediate operands and writes one new word. It selects one of two field operation tables of $q^2$ words each. Each instruction has a five-word encoding. The proof checks the operands, every table address and the range of every intermediate field word. The metered evaluator returns the same final bank as the unmetered word evaluator and charges at most 20 operations per instruction. The [end-to-end account](DualColoring/WordDecision.lean) adds an allowance for loading code, tables and input words, and for reading and testing the result.

Both the counted time and the footprint, including the program and operation tables, are bounded by a common budget $T$. Lean proves both inequalities

$$
T \le 2^{33}(n+1)^8 + 832(n+1)^6 2^k,
\qquad T \le 2^{33}(n+1)^8 2^k.
$$

The [word width bound](DualColoring/WordBounds.lean) is $k+34+8(\lfloor\log_2(n+1)\rfloor+1)$ bits. These estimates are conservative worst-case bounds. The large coefficient of the first term pays in particular for the two full operation tables. It is independent of the exponential search. The exact formulas are in [TimeRAM](DualColoring/TimeRAM.lean), [GraphRAM](DualColoring/GraphRAM.lean) and [WordBounds](DualColoring/WordBounds.lean).

#### Proof path

| Step | Formal guarantee |
| --- | --- |
| [RAM](DualColoring/RAM.lean) and [Machine](DualColoring/Machine.lean) | Each scalar register denotes a function of all inputs. Every construction yields a single safe indexed program correct simultaneously on those inputs. |
| [ParallelPeel](DualColoring/ParallelPeel.lean), [PeelRAM](DualColoring/PeelRAM.lean) and [Dispatch](DualColoring/Dispatch.lean) | Synchronous deletion agrees with the ordered peel. One shared pass supplies the compact matrix and all size bits in at most $4(n+1)^4$ arithmetic instructions. All $n+1$ branches are charged. The indicator of the actual residual order selects the output. |
| [SlotMatrix](DualColoring/SlotMatrix.lean), [ReadSlot](DualColoring/ReadSlot.lean) and [CellRAM](DualColoring/CellRAM.lean) | The matrix gives the slot positions. At most one clique contributes to a cell. A gated scalar product fills it. |
| [FastZeta](DualColoring/FastZeta.lean) and [ProductRAM](DualColoring/ProductRAM.lean) | Two forward transforms, rank products and a reverse transform materialize every output of a dense product within $8(t+1)^2 2^t$ scalar instructions. |
| [LinearMoves](DualColoring/LinearMoves.lean), [RowRAM](DualColoring/RowRAM.lean) and [RowSetupRAM](DualColoring/RowSetupRAM.lean) | Both interpolation and evaluation use a fixed schedule. Scalar inversion is realized by polynomial evaluation over the supplied field. |
| [Derivative](DualColoring/Derivative.lean), [UpdateRAM](DualColoring/UpdateRAM.lean) and [SelectRAM](DualColoring/SelectRAM.lean) | A coordinate update uses two slices and one dense product. Earlier values are selected by a charged scan. Identity multipliers pad the schedule. |
| [RootRAM](DualColoring/RootRAM.lean), [ResidualRAM](DualColoring/ResidualRAM.lean) and [DecisionRAM](DualColoring/DecisionRAM.lean) | A forward pass retains all earlier values and yields the deciding top coefficient. The code is fixed across graphs, labels supplied as specified by the construction, and random tapes. |

#### Relation between the two implementations

The straight-line theorem proves the existence of a checked program for each pair of dimensions. Its execution bound covers loading the tables and the code. The generation time for that particular instruction list is still open. The uniform theorem bypasses this compilation step and generates numeric data while running the fixed loops above.

The sharper polynomial factors and the matching kernel and lifted variants are outside the transition theorem. None of these results certifies a physical source of randomness or a practical crossover.

## Minimal theorem

Run `make core` for the partition identity, substitutions, basis changes, peeling and adversarial examples. The following counts are from 2026-12-28.

- [Symbolic graph checks](scripts/test_symbolic.py) compare the partition identity on 2,131,019 labeled graph/subset pairs up to order six. A separate projection implementation verifies all coefficients of the top polynomial for 5,405 graph/target pairs up to order five and two seven-vertex cases.
- [Formal substitution](scripts/test_formal_substitution.py) passes independent indeterminates through the production substitution code in ranks zero through six. Direct expansion gave the same 127 output entries with 3,773 terms.
- [Linear maps](scripts/test_basis_changes.py) check all 20,160 invertible binary matrices of order four and 560 rectangular Vandermonde matrices. The script also checks the field tabulation recurrence for orders 512 and 1024.
- [Graph checks and negative controls](scripts/test_minimal.py) test the degree rule on 235,881 graph/target pairs using recursive coloring. The [minimal solver](scripts/minimal.py) is tested with seed 281226 on every labeled graph of orders zero through five and one representative of each of the 156 isomorphism classes at order six, for every target from zero through the order. There were 7,597 decisions, 2,288 reaching the algebra and no retries. The harness allows five trials on positive instances and fails immediately on any false positive. Separate tests reproduce five incorrect variations and count basis changes and products on two disjoint cliques of equal size through size eight.

The minimal solver shares the direct algebra in [local_bases.py](scripts/local_bases.py) and sizes its field by the input order. It omits matching reductions. The symbolic graph checks use no solver routines. The formal substitution check is an exact polynomial comparison in bounded ranks. None of the finite checks certifies the theorem in arbitrary rank.

## Local bases

- `make quick` compares integer powers at 1,024 and 1,511 and checks monotonicity for the two field-operation envelopes used by the matching-kernel experiments. It also runs the earlier cutoff certificate.
- `make check` includes `make quick`, `make core` and `make examples` (including `make lean`), then runs [direct tests](scripts/test_local_bases.py) and the older root tests. The oracle inserts the vertices into all compatible partitions and computes each surviving star product times a Vandermonde determinant using the closed product formula. It bypasses the basis reductions, the circuit and the ranked convolution. Solver tests exercise the actual kernel. Separate coefficient tests bypass reductions to ensure nontrivial substitutions even on instances a reduction can solve.
- `make lifted` runs the [lifted tests](scripts/test_lifted_bases.py). This includes independent comparisons of univariate products against schoolbook multiplication and a comparison of the two full coefficient tables for each algebra query. This is slower on small examples.
- `make replay` includes all of the above.

The direct run on 2026-12-28 used seed 2812261511. It checked 144 random dense unit substitutions and subset products in dimensions one through eight. All 1,100 labeled simple graphs on zero through five vertices were tested for every target from zero to the order. The 140 additional seeded graphs have orders six through nine. The total was 7,695 decisions including 1,637 reaching the reduced search, and 3,020 separate top-coefficient comparisons. The largest tested local dimension was eight. No retry was needed. The harness permits up to five trials when a positive input returns zero. A positive answer on a negative instance fails immediately.

The lifted run on the same cases reproduced every entry of all 3,020 product tables from the direct circuit and passed the 144 dense substitution checks. The binary additive transform also agreed with 125 schoolbook products through degree 100. These comparisons reuse the same graphs and tags as the direct tests, so they are not extra independent graph samples.

The direct reference implementation uses bit masks, binary extension-field arithmetic and ranked zeta transforms. In the speed variant, `root_product(H, t, y, F, sub=lifted)` uses the lifted substitution in place of the direct one. The reference code prioritizes transparency over wall-clock performance. The operation bounds concern the stated RAM algorithms. Python object costs and random generator quality are outside that accounting. Large instances at the theoretical thresholds were not executed.

The Python solver and the cost of its operations have not been verified in Lean. Finite experiments complement the mathematical proofs.

## Historical checks

- The old root test compares the [root circuit](scripts/test_roots.py) with a separate set-partition oracle on every labeled graph through four vertices and every split of its vertex set, plus 300 seeded graphs on five to nine vertices. For each tested projected gain the oracle checks whether the requested total gain is attainable. It permits extra empty slots. The circuit uses a small test field and at most four independent trials per positive query. This checks algebraic examples and boundary cases, including empty masks. It does not implement the kernel, the cutoff search or the product-reuse optimization.

The seeded run on 2026-12-28 tested 76 exhaustive graphs, 1,099 graph/split combinations and 8,577 exhaustive decisions. The total including seeded cases was 9,101 decisions with 3,487 positives. Six positive evaluations vanished before a retry. All final comparisons passed.
