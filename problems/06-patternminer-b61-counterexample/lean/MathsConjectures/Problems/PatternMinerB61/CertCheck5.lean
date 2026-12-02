import MathsConjectures.Problems.PatternMinerB61.CertData

namespace PatternMinerB61

set_option maxHeartbeats 2000000 in
theorem certChunk5_ok : checkRange dagTree 970 102 = true := by decide +kernel

end PatternMinerB61
