import Sw.Chunks
import Sw.Computed7

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkG16r24 : strip true G16 24 21 28 0 24 6 = true := by decide +kernel

theorem checkG16r18 : strip true G16 24 21 28 0 18 6 = true := by decide +kernel

theorem checkG16r12 : strip true G16 24 21 28 0 12 6 = true := by decide +kernel

theorem checkG16r6 : strip true G16 24 21 28 0 6 6 = true := by decide +kernel

theorem checkG16r0 : strip true G16 24 21 28 0 0 6 = true := by decide +kernel

theorem checkG16s10 : strip false G16 24 21 28 0 10 5 = true := by decide +kernel

theorem checkG16s5 : strip false G16 24 21 28 0 5 5 = true := by decide +kernel

theorem checkG16s0 : strip false G16 24 21 28 0 0 5 = true := by decide +kernel

theorem refuseG16 : ¬Possible 24 21 28 0 :=
  excluded g16probed (stitched (by decide +kernel)
    (batch checkG16r0 (batch checkG16r6 (batch checkG16r12 (batch checkG16r18 (batch checkG16r24 (by decide +kernel))))))
    (batch checkG16s0 (batch checkG16s5 (batch checkG16s10 (by decide +kernel))))) (by decide +kernel)

end Grid31
