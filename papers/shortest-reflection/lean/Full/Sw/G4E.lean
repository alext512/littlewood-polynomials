import Sw.G4

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g4e_4096 : Probed G4 4096 4352 :=
  chunk (by decide +kernel) (by decide)

theorem g4e_4352 : Probed G4 4352 4608 :=
  chunk (by decide +kernel) (by decide)

theorem g4e_4608 : Probed G4 4608 4864 :=
  chunk (by decide +kernel) (by decide)

theorem g4e_4864 : Probed G4 4864 5120 :=
  chunk (by decide +kernel) (by decide)

theorem g4e : Probed G4 4096 5120 :=
  (((g4e_4096.join g4e_4352).join g4e_4608).join g4e_4864)

end Grid31
