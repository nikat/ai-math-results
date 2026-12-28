import SerialTag32.Example
import SerialTag32.Filtering
import SerialTag32.BudgetTheorem
import SerialTag32.SlotMap
import SerialTag32.LowerBound
import SerialTag32.GrowthCost
import SerialTag32.EcoUniversal
import SerialTag32.CompactAudit

/-! The declarations below summarize the verified parts of the construction. -/
#print axioms SerialTag32.tableSpec
#print axioms SerialTag32.Packet.termination
#print axioms SerialTag32.Packet.divergence
#print axioms SerialTag32.Loop.halt
#print axioms SerialTag32.Loop.forever
#print axioms SerialTag32.Control.run_gate
#print axioms SerialTag32.Memory.exchange_step
#print axioms SerialTag32.Capacity.resize
#print axioms SerialTag32.Growth.grow
#print axioms SerialTag32.Growth.recovery
#print axioms SerialTag32.Shrink.shrink_protocol
#print axioms SerialTag32.Example.and_true
#print axioms SerialTag32.Example.and_false
#print axioms SerialTag32.Stacks.simulate
#print axioms SerialTag32.Sorting.both
#print axioms SerialTag32.Codec.correct
#print axioms SerialTag32.Refinement.lift
#print axioms SerialTag32.Paired.replace_spec
#print axioms SerialTag32.FiniteControl.cycle
#print axioms SerialTag32.Bounded.exact_budget
#print axioms SerialTag32.Bounded.unbounded_family
#print axioms SerialTag32.Bounded.diverging
#print axioms SerialTag32.BytePort.eight
#print axioms SerialTag32.Raw.synthesize_spec
#print axioms SerialTag32.Device.byte
#print axioms SerialTag32.Assembly.period
#print axioms SerialTag32.ByteMachine.cycle
#print axioms SerialTag32.ByteMachine.correct
#print axioms SerialTag32.Fifo.step
#print axioms SerialTag32.SlotMap.exact_map
#print axioms SerialTag32.Wide.universal
#print axioms SerialTag32.Space.input_size
#print axioms SerialTag32.Wide.data_bounds
#print axioms SerialTag32.Lower.all_answers
#print axioms SerialTag32.Lower.witness
#print axioms SerialTag32.Wide.physical_growth
#print axioms SerialTag32.Wide.empty_loop
#print axioms SerialTag32.Eco.simulation
#print axioms SerialTag32.Eco.universal
#print axioms SerialTag32.Burst.emit
#print axioms SerialTag32.Compact.universal
#print axioms SerialTag32.Compact.exact_length
#print axioms SerialTag32.Compact.encoder_upper
#print axioms SerialTag32.Compact.working_space
#print axioms SerialTag32.Compact.every_time
#print axioms SerialTag32.Compact.empty_loop
#print axioms SerialTag32.Compact.upper
#print axioms SerialTag32.Compact.table_ids
#print axioms SerialTag32.Compact.optimal
