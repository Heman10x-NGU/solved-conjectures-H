module

public import Init
public import MathsConjectures.Problems.PatternMinerB61.CertData

@[expose] public section

namespace PatternMinerB61

set_option maxHeartbeats 2000000 in
theorem certChunk1_ok : checkRange dagTree 260 240 = true := by decide +kernel

end PatternMinerB61
