import MathsConjectures.Problems.PatternMinerB61.CertData

namespace PatternMinerB61

set_option maxHeartbeats 2000000 in
theorem certChunk3_ok : checkRange dagTree 700 150 = true := by decide +kernel

end PatternMinerB61
