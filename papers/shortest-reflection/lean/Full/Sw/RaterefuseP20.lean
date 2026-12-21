import Sw.Chunks
import Sw.Computed9

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkP20r12 : strip true P20 30 26 27 1 12 6 = true := by decide +kernel

theorem checkP20r6 : strip true P20 30 26 27 1 6 6 = true := by decide +kernel

theorem checkP20r0 : strip true P20 30 26 27 1 0 6 = true := by decide +kernel

theorem checkP20s20 : strip false P20 30 26 27 1 20 5 = true := by decide +kernel

theorem checkP20s15 : strip false P20 30 26 27 1 15 5 = true := by decide +kernel

theorem checkP20s10 : strip false P20 30 26 27 1 10 5 = true := by decide +kernel

theorem checkP20s5 : strip false P20 30 26 27 1 5 5 = true := by decide +kernel

theorem checkP20s0 : strip false P20 30 26 27 1 0 5 = true := by decide +kernel

theorem refuseP20 : ¬Possible 30 26 27 1 :=
  excluded p20probed (stitched (by decide +kernel)
    (batch checkP20r0 (batch checkP20r6 (batch checkP20r12 (by decide +kernel))))
    (batch checkP20s0 (batch checkP20s5 (batch checkP20s10 (batch checkP20s15 (batch checkP20s20 (by decide +kernel))))))) (by decide +kernel)

end Grid31
