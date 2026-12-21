import Sw.Chunks
import Sw.Computed6

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkN15r12 : strip true N15 24 20 26 (-1) 12 6 = true := by decide +kernel

theorem checkN15r6 : strip true N15 24 20 26 (-1) 6 6 = true := by decide +kernel

theorem checkN15r0 : strip true N15 24 20 26 (-1) 0 6 = true := by decide +kernel

theorem refuseN15 : ¬Possible 24 20 26 (-1) :=
  excluded n15probed (stitched (by decide +kernel)
    (batch checkN15r0 (batch checkN15r6 (batch checkN15r12 (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

end Grid31
