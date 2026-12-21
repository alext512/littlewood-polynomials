import Sw.G4

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g4h_7168 : Probed G4 7168 7424 :=
  chunk (by decide +kernel) (by decide)

theorem g4h_7424 : Probed G4 7424 7680 :=
  chunk (by decide +kernel) (by decide)

theorem g4h_7680 : Probed G4 7680 7813 :=
  chunk (by decide +kernel) (by decide)

theorem g4h : Probed G4 7168 7813 :=
  ((g4h_7168.join g4h_7424).join g4h_7680)

end Grid31
