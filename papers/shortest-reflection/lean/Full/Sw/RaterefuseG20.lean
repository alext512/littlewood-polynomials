import Sw.Chunks
import Sw.Computed9

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkG20r24 : strip true G20 30 26 28 0 24 6 = true := by decide +kernel

theorem checkG20r18 : strip true G20 30 26 28 0 18 6 = true := by decide +kernel

theorem checkG20r12 : strip true G20 30 26 28 0 12 6 = true := by decide +kernel

theorem checkG20r6 : strip true G20 30 26 28 0 6 6 = true := by decide +kernel

theorem checkG20r0 : strip true G20 30 26 28 0 0 6 = true := by decide +kernel

theorem checkG20s20 : strip false G20 30 26 28 0 20 5 = true := by decide +kernel

theorem checkG20s15 : strip false G20 30 26 28 0 15 5 = true := by decide +kernel

theorem checkG20s10 : strip false G20 30 26 28 0 10 5 = true := by decide +kernel

theorem checkG20s5 : strip false G20 30 26 28 0 5 5 = true := by decide +kernel

theorem checkG20s0 : strip false G20 30 26 28 0 0 5 = true := by decide +kernel

theorem refuseG20 : ¬Possible 30 26 28 0 :=
  excluded g20probed (stitched (by decide +kernel)
    (batch checkG20r0 (batch checkG20r6 (batch checkG20r12 (batch checkG20r18 (batch checkG20r24 (by decide +kernel))))))
    (batch checkG20s0 (batch checkG20s5 (batch checkG20s10 (batch checkG20s15 (batch checkG20s20 (by decide +kernel))))))) (by decide +kernel)

end Grid31
