import Sw.G4

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g4a_0 : Probed G4 0 256 :=
  chunk (by decide +kernel) (by decide)

theorem g4a_256 : Probed G4 256 512 :=
  chunk (by decide +kernel) (by decide)

theorem g4a_512 : Probed G4 512 768 :=
  chunk (by decide +kernel) (by decide)

theorem g4a_768 : Probed G4 768 1024 :=
  chunk (by decide +kernel) (by decide)

theorem g4a : Probed G4 0 1024 :=
  (((g4a_0.join g4a_256).join g4a_512).join g4a_768)

end Grid31
