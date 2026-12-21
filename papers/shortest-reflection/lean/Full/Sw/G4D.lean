import Sw.G4

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g4d_3072 : Probed G4 3072 3328 :=
  chunk (by decide +kernel) (by decide)

theorem g4d_3328 : Probed G4 3328 3584 :=
  chunk (by decide +kernel) (by decide)

theorem g4d_3584 : Probed G4 3584 3840 :=
  chunk (by decide +kernel) (by decide)

theorem g4d_3840 : Probed G4 3840 4096 :=
  chunk (by decide +kernel) (by decide)

theorem g4d : Probed G4 3072 4096 :=
  (((g4d_3072.join g4d_3328).join g4d_3584).join g4d_3840)

end Grid31
