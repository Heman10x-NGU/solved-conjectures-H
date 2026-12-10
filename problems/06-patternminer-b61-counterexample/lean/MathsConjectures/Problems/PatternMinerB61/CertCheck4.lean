module

public import Init
public import MathsConjectures.Problems.PatternMinerB61.CertData

@[expose] public section

namespace PatternMinerB61

set_option maxHeartbeats 2000000 in
theorem certChunk4_ok : checkRange dagTree 850 120 = true := by decide +kernel

end PatternMinerB61
