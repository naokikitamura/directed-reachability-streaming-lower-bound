import Lean
import Reach285

-- The historical Seed list did not query each of these three helpers separately.
#print axioms Reach285.probe_extend
#print axioms Reach285.shrink_extend
open private Reach285.block_length_le from Reach285.InputSize
#print axioms Reach285.block_length_le
#print axioms solution
example : ¬ AtlasA.Stream.TCS6556 := solution
