import Sw.Chunks
import Sw.Computed8

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem checkG18r24 : strip true G18 4 24 29 0 24 6 = true := by decide +kernel

theorem checkG18r18 : strip true G18 4 24 29 0 18 6 = true := by decide +kernel

theorem checkG18r12 : strip true G18 4 24 29 0 12 6 = true := by decide +kernel

theorem checkG18r6 : strip true G18 4 24 29 0 6 6 = true := by decide +kernel

theorem checkG18r0 : strip true G18 4 24 29 0 0 6 = true := by decide +kernel

theorem checkG18s15 : strip false G18 4 24 29 0 15 5 = true := by decide +kernel

theorem checkG18s10 : strip false G18 4 24 29 0 10 5 = true := by decide +kernel

theorem checkG18s5 : strip false G18 4 24 29 0 5 5 = true := by decide +kernel

theorem checkG18s0 : strip false G18 4 24 29 0 0 5 = true := by decide +kernel

theorem refuseG18 : ¬Possible 4 24 29 0 :=
  excluded g18probed (stitched (by decide +kernel)
    (batch checkG18r0 (batch checkG18r6 (batch checkG18r12 (batch checkG18r18 (batch checkG18r24 (by decide +kernel))))))
    (batch checkG18s0 (batch checkG18s5 (batch checkG18s10 (batch checkG18s15 (by decide +kernel)))))) (by decide +kernel)

end Grid31
