import Sw.G4

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g4b_1024 : Probed G4 1024 1280 :=
  chunk (by decide +kernel) (by decide)

theorem g4b_1280 : Probed G4 1280 1536 :=
  chunk (by decide +kernel) (by decide)

theorem g4b_1536 : Probed G4 1536 1792 :=
  chunk (by decide +kernel) (by decide)

theorem g4b_1792 : Probed G4 1792 2048 :=
  chunk (by decide +kernel) (by decide)

theorem g4b : Probed G4 1024 2048 :=
  (((g4b_1024.join g4b_1280).join g4b_1536).join g4b_1792)

end Grid31
