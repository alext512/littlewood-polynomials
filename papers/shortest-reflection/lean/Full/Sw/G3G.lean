import Sw.G3

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g3g_6144 : Probed G3 6144 6400 :=
  chunk (by decide +kernel) (by decide)

theorem g3g_6400 : Probed G3 6400 6656 :=
  chunk (by decide +kernel) (by decide)

theorem g3g_6656 : Probed G3 6656 6912 :=
  chunk (by decide +kernel) (by decide)

theorem g3g_6912 : Probed G3 6912 7168 :=
  chunk (by decide +kernel) (by decide)

theorem g3g : Probed G3 6144 7168 :=
  (((g3g_6144.join g3g_6400).join g3g_6656).join g3g_6912)

end Grid31
