import Sw.G3

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g3a_0 : Probed G3 0 256 :=
  chunk (by decide +kernel) (by decide)

theorem g3a_256 : Probed G3 256 512 :=
  chunk (by decide +kernel) (by decide)

theorem g3a_512 : Probed G3 512 768 :=
  chunk (by decide +kernel) (by decide)

theorem g3a_768 : Probed G3 768 1024 :=
  chunk (by decide +kernel) (by decide)

theorem g3a : Probed G3 0 1024 :=
  (((g3a_0.join g3a_256).join g3a_512).join g3a_768)

end Grid31
