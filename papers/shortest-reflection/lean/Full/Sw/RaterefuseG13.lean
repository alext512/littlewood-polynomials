import Sw.Chunks
import Sw.Computed5

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkG13r24 : strip true G13 4 17 26 0 24 6 = true := by decide +kernel

theorem checkG13r18 : strip true G13 4 17 26 0 18 6 = true := by decide +kernel

theorem checkG13r12 : strip true G13 4 17 26 0 12 6 = true := by decide +kernel

theorem checkG13r6 : strip true G13 4 17 26 0 6 6 = true := by decide +kernel

theorem checkG13r0 : strip true G13 4 17 26 0 0 6 = true := by decide +kernel

theorem checkG13s5 : strip false G13 4 17 26 0 5 5 = true := by decide +kernel

theorem checkG13s0 : strip false G13 4 17 26 0 0 5 = true := by decide +kernel

theorem refuseG13 : ¬Possible 4 17 26 0 :=
  excluded g13probed (stitched (by decide +kernel)
    (batch checkG13r0 (batch checkG13r6 (batch checkG13r12 (batch checkG13r18 (batch checkG13r24 (by decide +kernel))))))
    (batch checkG13s0 (batch checkG13s5 (by decide +kernel)))) (by decide +kernel)

end Grid31
