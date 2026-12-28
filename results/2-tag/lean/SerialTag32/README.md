# SerialTag32 proof guide

[Compact.upper](CompactTheorem.lean) gives universality, initial length and instruction-local space for a single encoder, `SerialTag32.Compact.input`. It compiles a numbered two-stack program and two arbitrary bit strings to one word of the fixed deletion-two system. There is no supplied time bound, space budget or trajectory. [Compact.optimal](CompactAudit.lean) adds the corresponding worst-case lower bound for exact output.

## Main results

Write M for the number of program rows, n for the combined input length in bits and s for the two stack lengths added at the start of a source instruction. In Lean the program type is `Source.Program (m+1)`, so M = m+1. The integer form of D(M) is M times the floor of log₂(M+1).

| Declaration | Claim |
| --- | --- |
| [Compact.table_ids](CompactAudit.lean) | The production list agrees with all 32 numeric rows in the transcribed [append_ids column](../../experiments/serialtag32/rotor/SerialTag32.tsv). The empty-production letter E has ID 0. |
| [Compact.universal](BurstUniversal.lean) | The single decoder `Codec.decode` reads only the current word. A halting run gives the exact ordered pair of stacks at exactly one raw time and stops strictly later at the singleton E. An infinite source run gives an infinite silent tag run. |
| [Compact.exact_length and Compact.encoder_upper](CompactLength.lean) | The initial length is 2(K + H + 8C + 9). K and H depend only on the program. C is the least power of two strictly greater than n + 2. The length is O(D(M) + n), uniformly over programs. |
| [Compact.working_space](CompactSpace.lean) | At a continuing instruction a positive number of raw steps reaches the next representation. Every intervening word has length O(D(M) + s). This includes the first launch. The terminal case covers reporting, erasure and all subsequent times. |
| [Compact.every_time and Compact.empty_loop](CompactTheorem.lean) | Every time on the raw orbit is covered. A one-row jump to itself on empty stacks has a uniform bound for arbitrarily many deletions. |
| [Compact.optimal](CompactAudit.lean) | For M ≥ 1024 and every n, the worst-case length over programs of at most M rows and inputs of exactly n bits is Θ(D(M) + n). The lower bound is existential in the program and input. |

The proof gives conservative absolute constants. For example, the local space proof allows a factor of two per mask within a short device call and proves restoration at the next interface. These constants do not estimate the size of an optimized instance.

## Relationship to the manuscript

The formalization uses the manuscript's 32 productions, marked eight-bit slots, compact two-stack controller, strict quarter/full thresholds and physical growth and two-filter shrink operations. [EcoTick](EcoTick.lean) defines all 17 modes. [EcoUniversal](EcoUniversal.lean) proves the byte simulation independently of the choice of finite-control compiler. The first compiler available there uses generic synthesis. The quantitative theorems above all use the subsequent bounded-key compiler.

The selection schedule is an alternative implementation of the same byte controller. The manuscript fetches a row using three pairs per column and a rotating XOR scan. [Burst](Burst.lean) proves a shorter conditional broadcast from the hexadecimal words `047` and `670`. The gate preserves the accumulator and writes its OR with the old paired bit, provided they are never both one. [BurstMap](BurstMap.lean) establishes this precondition because the keys are distinct and the matching row sees an all-zero destination. The gate is unsafe as a general unrestricted OR.

The compiler tabulates the whole transition for one address and a constant number of other bits. The key length is 43 + b where b = 1 + floor(log₂ m) with Lean's log₂(0) = 0. [BurstCycle](BurstCycle.lean) proves that the remaining positions are blank at each lookup. Thus the number of keys is at most 2^44 M and [BurstLength](BurstLength.lean) bounds the actual selections by O(Mb + b²). This gives the required uniform order with a very large constant. The Lean proof does not identify this schedule byte-for-byte with a file emitted by the experimental Python compiler. The table check uses a numeric transcription, so changing an external TSV requires a separate comparison.

## Where to audit the simulation

- [EcoEdit](EcoEdit.lean), [EcoSort](EcoSort.lean) and [EcoCheck](EcoCheck.lean) prove the two-stack edit through the first clean size decision. [EcoCanonical](EcoCanonical.lean) identifies a clean stream with the physical codec.
- [EcoGrow](EcoGrow.lean) doubles only at the full threshold. [EcoShrink](EcoShrink.lean) covers the smaller allocation, including the first possible shrink from 8 slots to 4. [EcoFilters](EcoFilters.lean) tracks separate physical bank lengths and both filter requests.
- [LivePass](LivePass.lean) through [LiveLoop](LiveLoop.lean) bound all partial passes, clock travel and the test. [LiveMap](LiveMap.lean), [LiveWire](LiveWire.lean) and [LiveAssembly](LiveAssembly.lean) bound all selection prefixes. [LivePeriod](LivePeriod.lean) lifts the estimate to one physical byte transition.
- [LiveRoute](LiveRoute.lean), [LiveShrink](LiveShrink.lean), [LiveResize](LiveResize.lean) and [LiveFrame](LiveFrame.lean) propagate the two bank bounds within one source instruction. Each bank starts each byte with at most 8C bits, where C is the allocation at the start of this instruction.

## Other results

- [Wide.universal](Universal.lean) takes one program and two arbitrary bit strings. It proves exact reporting at one time, natural termination at the singleton E strictly later, and silent divergence on infinite computations. The executable encoder takes no resource budget. [WideEdit](WideEdit.lean) proves each instruction, [WideScan](WideScan.lean) proves one physical scan, and [WideSimulation](WideSimulation.lean) handles arbitrarily many scans.
- This proof uses the same 32 productions with a different controller and sparse encoding. [Doubled](Doubled.lean) proves that after every nonhalting source instruction the two ring lengths double. The [growth proof](GrowthCost.lean) tracks the sizes after j source steps and derives unbounded lengths for actual tag words on a single self-jump with both stacks empty. This disproves the proposed live bound for this compiler. The compact result above uses a different controller.
- [Space.input_size and Wide.data_bounds](InputLength.lean) give the exact length decomposition and linear input cost at fixed program. The additive constant depends on the program. The truth-table compiler does not give the desired asymptotic bound in the number of rows.
- [Lower.witness](LowerBound.lean) proves that for every alphabet of size q at least two, every encoding with a functional exact-answer relation, every m at least 1024 and every n, some program of at most m rows and input of exactly n bits has initial length L satisfying `m * log2(m+1) + n ≤ 384 * q * L`. Here log2 rounds down. [Printing](Printing.lean) constructs the answer family with a looser row constant than the manuscript, and [Counting](Counting.lean) proves the pigeonhole argument.

## Replay

Run from `results/2-tag/` with Lean 4.37.1.

```sh
lake build SerialTag32
LEAN_NUM_THREADS=2 lake env leanchecker --verbose SerialTag32
```

The [root module](../SerialTag32.lean) prints axiom dependencies. All imports lie within this library or Lean itself.

## What the kernel checks

| Layer | Statements and scope |
| --- | --- |
| Raw semantics | [Table](Table.lean) enumerates the alphabet and productions. [Erasure](Erasure.lean) proves unique observation and the later singleton stop, including all intermediate times. |
| Periodic commands | [Packet](Packet.lean), [Program](Program.lean) and [Loop](Loop.lean) compile the selections into a word and transfer finite or infinite executions to raw deletions. |
| Controller | [Gates](Gates.lean), [VectorMap](VectorMap.lean) and [Synthesis](Synthesis.lean) implement fixed-width maps. The truth-table construction can be exponentially expensive. |
| Memory | [BytePort](BytePort.lean), [Expansion](Expansion.lean) and [Filtering](Filtering.lean) verify exchange, doubling and the two filters. The compact controller supplies the commanded transfers in [EcoFilters](EcoFilters.lean). |
| Byte machines | [Assembly](Assembly.lean), [Transducer](Transducer.lean) and [ByteMachine](ByteMachine.lean) establish the complete cycle for one legal byte transition. [Compiler](Compiler.lean) reduces a program theorem to the explicit local hypothesis `ByteMachine.Simulates`. |
| Source | [Source](Source.lean), [Sorting](Sorting.lean), [Stacks](Stacks.lean) and [Codec](Codec.lean) verify abstract edits, stable compaction, capacity management and readback for canonical frames. |
| Unbounded input example | [SlotMap.exact_map](SlotMap.lean) is unconditional. Each of two arbitrary binary stacks undergoes its own pointwise transformation. A unique exact report precedes natural halting. |
| Fixed-budget evaluator | [Bounded.exact_budget](BudgetTheorem.lean) characterizes reports for arbitrary programs at a fixed budget. Overflow is silent divergence. The existential budget in `Bounded.unbounded_family` may depend on the entire trajectory. |
