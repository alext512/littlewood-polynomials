import Sw.Chunks
import Sw.Computed5
import Sw.Computed6

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkG14r24 : strip true G14 10 18 27 0 24 6 = true := by decide +kernel

theorem checkG14r18 : strip true G14 10 18 27 0 18 6 = true := by decide +kernel

theorem checkG14r12 : strip true G14 10 18 27 0 12 6 = true := by decide +kernel

theorem checkG14r6 : strip true G14 10 18 27 0 6 6 = true := by decide +kernel

theorem checkG14r0 : strip true G14 10 18 27 0 0 6 = true := by decide +kernel

theorem checkG14s5 : strip false G14 10 18 27 0 5 5 = true := by decide +kernel

theorem checkG14s0 : strip false G14 10 18 27 0 0 5 = true := by decide +kernel

theorem refuseG14 : ¬Possible 10 18 27 0 :=
  excluded g14probed (stitched (by decide +kernel)
    (batch checkG14r0 (batch checkG14r6 (batch checkG14r12 (batch checkG14r18 (batch checkG14r24 (by decide +kernel))))))
    (batch checkG14s0 (batch checkG14s5 (by decide +kernel)))) (by decide +kernel)

end Grid31
