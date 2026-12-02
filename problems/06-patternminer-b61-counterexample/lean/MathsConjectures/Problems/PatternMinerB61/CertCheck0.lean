import MathsConjectures.Problems.PatternMinerB61.CertData

namespace PatternMinerB61

set_option maxHeartbeats 2000000 in
theorem certChunk0_ok : checkRange dagTree 0 260 = true := by decide +kernel

end PatternMinerB61
