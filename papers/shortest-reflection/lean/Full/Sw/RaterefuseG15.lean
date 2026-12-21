import Sw.Chunks
import Sw.Computed6

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkG15r24 : strip true G15 24 20 27 0 24 6 = true := by decide +kernel

theorem checkG15r18 : strip true G15 24 20 27 0 18 6 = true := by decide +kernel

theorem checkG15r12 : strip true G15 24 20 27 0 12 6 = true := by decide +kernel

theorem checkG15r6 : strip true G15 24 20 27 0 6 6 = true := by decide +kernel

theorem checkG15r0 : strip true G15 24 20 27 0 0 6 = true := by decide +kernel

theorem checkG15s10 : strip false G15 24 20 27 0 10 5 = true := by decide +kernel

theorem checkG15s5 : strip false G15 24 20 27 0 5 5 = true := by decide +kernel

theorem checkG15s0 : strip false G15 24 20 27 0 0 5 = true := by decide +kernel

theorem refuseG15 : ¬Possible 24 20 27 0 :=
  excluded g15probed (stitched (by decide +kernel)
    (batch checkG15r0 (batch checkG15r6 (batch checkG15r12 (batch checkG15r18 (batch checkG15r24 (by decide +kernel))))))
    (batch checkG15s0 (batch checkG15s5 (batch checkG15s10 (by decide +kernel))))) (by decide +kernel)

end Grid31
