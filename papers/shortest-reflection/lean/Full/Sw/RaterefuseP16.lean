import Sw.Chunks
import Sw.Computed7

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkP16r12 : strip true P16 24 21 27 1 12 6 = true := by decide +kernel

theorem checkP16r6 : strip true P16 24 21 27 1 6 6 = true := by decide +kernel

theorem checkP16r0 : strip true P16 24 21 27 1 0 6 = true := by decide +kernel

theorem checkP16s10 : strip false P16 24 21 27 1 10 5 = true := by decide +kernel

theorem checkP16s5 : strip false P16 24 21 27 1 5 5 = true := by decide +kernel

theorem checkP16s0 : strip false P16 24 21 27 1 0 5 = true := by decide +kernel

theorem refuseP16 : ¬Possible 24 21 27 1 :=
  excluded p16probed (stitched (by decide +kernel)
    (batch checkP16r0 (batch checkP16r6 (batch checkP16r12 (by decide +kernel))))
    (batch checkP16s0 (batch checkP16s5 (batch checkP16s10 (by decide +kernel))))) (by decide +kernel)

end Grid31
