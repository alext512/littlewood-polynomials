import Sw.Chunks
import Sw.Computed5
import Sw.Computed6

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkN14r12 : strip true N14 10 18 26 (-1) 12 6 = true := by decide +kernel

theorem checkN14r6 : strip true N14 10 18 26 (-1) 6 6 = true := by decide +kernel

theorem checkN14r0 : strip true N14 10 18 26 (-1) 0 6 = true := by decide +kernel

theorem refuseN14 : ¬Possible 10 18 26 (-1) :=
  excluded n14probed (stitched (by decide +kernel)
    (batch checkN14r0 (batch checkN14r6 (batch checkN14r12 (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

end Grid31
