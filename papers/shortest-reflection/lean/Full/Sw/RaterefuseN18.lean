import Sw.Chunks
import Sw.Computed8

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkN18r12 : strip true N18 4 24 28 (-1) 12 6 = true := by decide +kernel

theorem checkN18r6 : strip true N18 4 24 28 (-1) 6 6 = true := by decide +kernel

theorem checkN18r0 : strip true N18 4 24 28 (-1) 0 6 = true := by decide +kernel

theorem refuseN18 : ¬Possible 4 24 28 (-1) :=
  excluded n18probed (stitched (by decide +kernel)
    (batch checkN18r0 (batch checkN18r6 (batch checkN18r12 (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

end Grid31
