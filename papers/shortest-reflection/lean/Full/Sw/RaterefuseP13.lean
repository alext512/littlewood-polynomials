import Sw.Chunks
import Sw.Computed5

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkP13r12 : strip true P13 4 17 25 1 12 6 = true := by decide +kernel

theorem checkP13r6 : strip true P13 4 17 25 1 6 6 = true := by decide +kernel

theorem checkP13r0 : strip true P13 4 17 25 1 0 6 = true := by decide +kernel

theorem checkP13s5 : strip false P13 4 17 25 1 5 5 = true := by decide +kernel

theorem checkP13s0 : strip false P13 4 17 25 1 0 5 = true := by decide +kernel

theorem refuseP13 : ¬Possible 4 17 25 1 :=
  excluded p13probed (stitched (by decide +kernel)
    (batch checkP13r0 (batch checkP13r6 (batch checkP13r12 (by decide +kernel))))
    (batch checkP13s0 (batch checkP13s5 (by decide +kernel)))) (by decide +kernel)

end Grid31
