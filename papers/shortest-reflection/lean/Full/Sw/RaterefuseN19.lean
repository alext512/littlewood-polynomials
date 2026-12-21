import Sw.Chunks
import Sw.Computed8

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkN19r12 : strip true N19 18 25 30 (-1) 12 6 = true := by decide +kernel

theorem checkN19r6 : strip true N19 18 25 30 (-1) 6 6 = true := by decide +kernel

theorem checkN19r0 : strip true N19 18 25 30 (-1) 0 6 = true := by decide +kernel

theorem refuseN19 : ¬Possible 18 25 30 (-1) :=
  excluded n19probed (stitched (by decide +kernel)
    (batch checkN19r0 (batch checkN19r6 (batch checkN19r12 (by decide +kernel))))
    (by decide +kernel)) (by decide +kernel)

end Grid31
