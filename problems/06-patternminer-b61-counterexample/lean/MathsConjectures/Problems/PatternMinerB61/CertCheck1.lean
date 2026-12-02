import MathsConjectures.Problems.PatternMinerB61.CertData

namespace PatternMinerB61

set_option maxHeartbeats 2000000 in
theorem certChunk1_ok : checkRange dagTree 260 240 = true := by decide +kernel

end PatternMinerB61
