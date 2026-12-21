import Sw.G4

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g4c_2048 : Probed G4 2048 2304 :=
  chunk (by decide +kernel) (by decide)

theorem g4c_2304 : Probed G4 2304 2560 :=
  chunk (by decide +kernel) (by decide)

theorem g4c_2560 : Probed G4 2560 2816 :=
  chunk (by decide +kernel) (by decide)

theorem g4c_2816 : Probed G4 2816 3072 :=
  chunk (by decide +kernel) (by decide)

theorem g4c : Probed G4 2048 3072 :=
  (((g4c_2048.join g4c_2304).join g4c_2560).join g4c_2816)

end Grid31
