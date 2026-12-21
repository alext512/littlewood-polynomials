import Sw.Chunks
import Sw.Computed10

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkN21r12 : strip true N21 16 28 30 (-1) 12 6 = true := by decide +kernel

theorem checkN21r6 : strip true N21 16 28 30 (-1) 6 6 = true := by decide +kernel

theorem checkN21r0 : strip true N21 16 28 30 (-1) 0 6 = true := by decide +kernel

theorem refuseN21 : ¬Possible 16 28 30 (-1) :=
  excluded n21probed (stitched (by decide +kernel)
    (batch checkN21r0 (batch checkN21r6 (batch checkN21r12 (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

end Grid31
