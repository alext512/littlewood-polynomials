import Sw.Chunks
import Sw.Computed10

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkN22r12 : strip true N22 2 29 30 (-1) 12 6 = true := by decide +kernel

theorem checkN22r6 : strip true N22 2 29 30 (-1) 6 6 = true := by decide +kernel

theorem checkN22r0 : strip true N22 2 29 30 (-1) 0 6 = true := by decide +kernel

theorem refuseN22 : ¬Possible 2 29 30 (-1) :=
  excluded n22probed (stitched (by decide +kernel)
    (batch checkN22r0 (batch checkN22r6 (batch checkN22r12 (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

end Grid31
