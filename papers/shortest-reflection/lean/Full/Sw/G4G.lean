import Sw.G4

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g4g_6144 : Probed G4 6144 6400 :=
  chunk (by decide +kernel) (by decide)

theorem g4g_6400 : Probed G4 6400 6656 :=
  chunk (by decide +kernel) (by decide)

theorem g4g_6656 : Probed G4 6656 6912 :=
  chunk (by decide +kernel) (by decide)

theorem g4g_6912 : Probed G4 6912 7168 :=
  chunk (by decide +kernel) (by decide)

theorem g4g : Probed G4 6144 7168 :=
  (((g4g_6144.join g4g_6400).join g4g_6656).join g4g_6912)

end Grid31
