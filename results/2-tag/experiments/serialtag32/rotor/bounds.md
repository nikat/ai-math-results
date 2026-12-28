# Program and data size in the same bound

This argument uses the pass, ring and stack simulation in the experiment. See the [proof guide](../../../lean/SerialTag32/README.md) for the alternative compiler used in Lean.

## Statement and observation convention

Use a deterministic two-stack source with numbered rows, as in `model.refstep`. Each row is a push, a pop with three destinations, a jump, or a halt. The observable answer is the two final binary stacks, including their lengths. The target has one fixed finite alphabet, one fixed rule table, and a single fixed observation and decoding procedure on the run. It must recover that answer when the source halts. It receives no separate program, input or advice. In SerialTag-32 the observer reads the unique word beginning with L X. Later the queue reaches length one. Silent divergence is preserved.

Let m be an upper bound on the number of rows and n the total initial number of stack bits. Take m at least one. Under these conventions:

1. There is an effective encoding for the fixed 32-letter table using at most $O(m\log_2(m+1)+n)$ initial letters. During a source instruction beginning with s live bits the queue has length $O(m\log_2(m+1)+s)$, including intermediate passes.
2. Every correct encoding into any fixed finite alphabet of size at least two requires $\Omega(m\log_2(m+1)+n)$ initial letters in the worst case as m grows. This holds even with a joint encoder for program and input.

Together these bounds determine the order of worst-case initial length. They give no optimal constant, no lower bound of 32 letters on alphabet size and no such lower bound for a halting-only reduction.

## Upper bound

Use b = max(1, ceiling(log base two of the actual row count)). Encode a row by eight indicator bits and three b-bit addresses. Repeat the sole destination for a jump or push and use the row's own index for HALT. The three addresses for a pop are ordered empty, zero, one. Put w = 8 + 3b.

A useful additional identity for the short register is
$$
(S(a),0,0)\longmapsto (S(a),a,a)
$$
on two successive blank control positions, by the two control words `3eb` and `07f`. The first produces the state with first short block a, second block a run of 1+a ones, and remaining two blocks one. Substitution for a = 0 and a = 1 gives the displayed identity. The usual second word `65d` clears the register instead. Both forms leave the preceding data unchanged over the pair. See `verify.cert`.

### Fetching the row

Allocate w consecutive groups of three blank pairs X, M, R, and keep the b paired program-counter bits in order elsewhere. One cycle of the clock fetches an instruction, then computes the finite slot transition. The clock contains a fixed sequence of operations for every source row. For row r, starting at zero:

1. Scan the b low-to-high counter bits with KEEP. Load the first bit or its complement, then intersect with each remaining literal. This leaves a = [PC = r] in the accumulator. Each duplicated second bit can be passed without changing a.
2. Visit the groups in order. At column i the payload index is (i-r) modulo w. If that fixed payload bit is one, broadcast a into M using the identity above. Leave a blank M for a zero payload bit. There is no input-dependent choice of masks.
3. For each group load X, XOR M into it, erase both pairs, and store the result in R. This uses DROP indices 10, 12, 6, 12 and the usual two writes. The first load ignores the old accumulator.
4. Move each R to X of the next group, clearing R. The final move wraps around the ring. This shifts the coordinate convention by one column and leaves all M and R pairs blank.

Inductively after r rows the X pairs contain the XOR of the first r enabled payloads shifted by r columns. Exactly one row is enabled at a valid address. After the last row the compiler knows the offset and reads the desired instruction directly. The remaining circuit clears these X pairs before the next clock cycle. All writes here use paired positions. No extra parity correction is needed. This is the full compiler in `uniform.Uniform(P).plan()`.

### Counting letters

The lookup area has 6w positions. The unchanged finite stack interface, the b counter bits, a constant number of b-bit multiplexers for branch choice and retention, and all other registers and temporaries require $O(b)$ positions. Even a fresh pair for every gate of this remaining circuit fits in that bound. Rounding up the ring length H to a power of two preserves $H=O(b)$.

The lookup uses a bounded number of monotone scans per row. Passing an intervening position costs a constant number of selections. In step 4, writing the first X after the last R costs at most one extra lap. Thus lookup costs $O(mH)$ selections, not one lap per output bit. Outside lookup the circuit makes $O(b)$ addressed operations, each costing at most $O(H)$ selections. The total is $O(mb+b^2)=O(mb)$.

For the existence bound one may use the 11 fixed distances $2\cdot4^i$ in decreasing order. Every nonzero submask of one distance is that distance itself. A difference of two distances has at least two set bits. Separate packet centres by more than twice the largest distance plus two, leave space at both ends and round K up to a power of two. Each packet has its centre, the required preparation pulses and an active zero-selection guard, except at the test where the next tick is zero. This gives $K=O(mb)$ with a large absolute constant. The tested packing in `stripes.py` also costs at most a constant per command since a row beyond twice the largest unscaled address is always available.

At a canonical boundary with s bits the slot capacity satisfies $C/4<s+2<C$. The initial word has $2(K+H+8C+9)$ letters. At most one resize is needed per instruction. The two data blocks stay of combined length $O(C)$ at all intermediate boundaries, including the two filters. All other short blocks have bounded lengths. The W form has at most 3K clock letters and 2H control letters. A bounded number of passes with productions of length at most four bounds all intervening words by the same order. This proves the stated upper bounds.

One can select the shorter of the compact and uniform encodings at compile time, before seeing stack contents, by comparing K+H. The asymptotic guarantee comes from the uniform alternative. The examples in the README use the compact alternative.

## Lower bound by distinguishable outputs

Fix k at least one, N = 2 to the power k. Consider all functions f from the N k-bit indices to k-bit words. Each function has a program of exactly $5N-4+8k$ rows, constructed by `lower.emit`. Give stack A an arbitrary n-bit initial word u and leave B empty. All stack descriptions below are top first.

Begin by pushing a k-bit zero counter onto A. Its most significant bit is on top. Repeat the following loop:

1. A full binary tree with N leaves pops the k counter bits. Each branch pushes the bit just read onto B, so B holds the counter least significant bit first. The last branch for index i jumps to the word writer for f(i).
2. There is one writer for every nonempty binary word of length at most k. A writer for word wd pushes the final bit d onto A and jumps to the writer for w. The empty writer is the common return to the increment routine. Thus f(i) is prepended to the data on A.
3. Pop the k bits from B, incrementing with a one-bit carry. Push the result bits onto A in that same least-significant-first processing order. The new counter is again most significant bit on top, and B is empty. On overflow discard the k wrapped zeroes and halt. Otherwise repeat.

The tree uses $3(N-1)$ rows, the writers $2N-2$, the increment routine $6k$, the initial and final counter operations $2k$, and HALT one. The tree entry and initial entry are included in those counts. The final A is
$$
f(N-1)\,f(N-2)\cdots f(0)\,u .
$$
These $2^{kN+n}$ answers are pairwise distinct at fixed k and n. Different answers require different initial target words, since a deterministic run with a fixed decoder cannot yield two answers. With alphabet size q and maximum initial length L there are at most $(q^{L+1}-1)/(q-1)$ such words. Hence
$$
L\geq (kN+n)/\log_2 q-1 .
$$
Choose the largest k with $5\cdot 2^k-4+8k\le m$. Then $N=\Theta(m)$ and $k=\Theta(\log m)$. This proves the lower bound. The proof uses neither a fixed program/data split in the target nor limits on the complexity of the encoder.

## Running time at fixed program

A loose additional upper bound is $O_P((s+1)^3)$ ordinary pair deletions per simulated source instruction. During a left-to-right sorting pass each hole that has occupied slots to its left moves left once. The number of occupied predecessors of that hole decreases by one. The mark track behaves independently with zeroes moving left. Both tracks therefore sort within O(C) sweeps, followed by a clean sweep. Growth or shrink adds a bounded number of scans and at most another such sort. Each sweep processes O(C) slots. Each slot uses a clock period with fixed K, and every tick costs $O_P(C)$ deletions. This analysis is for the stated scan order and makes no claim of optimal time.
