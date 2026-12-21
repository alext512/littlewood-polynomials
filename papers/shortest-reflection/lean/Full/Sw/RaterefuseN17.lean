import Sw.Chunks
import Sw.Computed7

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkN17r12 : strip true N17 10 22 30 (-1) 12 6 = true := by decide +kernel

theorem checkN17r6 : strip true N17 10 22 30 (-1) 6 6 = true := by decide +kernel

theorem checkN17r0 : strip true N17 10 22 30 (-1) 0 6 = true := by decide +kernel

theorem refuseN17 : ¬Possible 10 22 30 (-1) :=
  excluded n17probed (stitched (by decide +kernel)
    (batch checkN17r0 (batch checkN17r6 (batch checkN17r12 (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

end Grid31
