import Sw.G4

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g4f_5120 : Probed G4 5120 5376 :=
  chunk (by decide +kernel) (by decide)

theorem g4f_5376 : Probed G4 5376 5632 :=
  chunk (by decide +kernel) (by decide)

theorem g4f_5632 : Probed G4 5632 5888 :=
  chunk (by decide +kernel) (by decide)

theorem g4f_5888 : Probed G4 5888 6144 :=
  chunk (by decide +kernel) (by decide)

theorem g4f : Probed G4 5120 6144 :=
  (((g4f_5120.join g4f_5376).join g4f_5632).join g4f_5888)

end Grid31
