import MathsConjectures.Problems.PatternMinerB61.CertData

namespace PatternMinerB61

set_option maxHeartbeats 2000000 in
theorem certChunk4_ok : checkRange dagTree 850 120 = true := by decide +kernel

end PatternMinerB61
