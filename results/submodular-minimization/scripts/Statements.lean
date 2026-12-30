import ChainRecovery

/- Inspect the quantifiers and their oracle interfaces. -/
#check ChainRecovery.Chain.Maximal
#check ChainRecovery.Chain.Reliable
#check ChainRecovery.Exact
#check ChainRecovery.Ternary
#check ChainRecovery.quarter
#check ChainRecovery.upper_blocks_known
#check ChainRecovery.upper_blocks_explicit
#check ChainRecovery.Hard.finite_lower
#check ChainRecovery.lower_explicit
#check ChainRecovery.lower_blocks_explicit
#check ChainRecovery.expected_lower_blocks
#check ChainRecovery.expected_upper_blocks

#print axioms ChainRecovery.quarter
#print axioms ChainRecovery.upper_blocks_known
#print axioms ChainRecovery.upper_blocks_explicit
#print axioms ChainRecovery.Hard.finite_lower
#print axioms ChainRecovery.lower_explicit
#print axioms ChainRecovery.lower_blocks_explicit
#print axioms ChainRecovery.expected_lower_blocks
#print axioms ChainRecovery.expected_upper_blocks
