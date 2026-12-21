import Sw.G3

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g3d_3072 : Probed G3 3072 3328 :=
  chunk (by decide +kernel) (by decide)

theorem g3d_3328 : Probed G3 3328 3584 :=
  chunk (by decide +kernel) (by decide)

theorem g3d_3584 : Probed G3 3584 3840 :=
  chunk (by decide +kernel) (by decide)

theorem g3d_3840 : Probed G3 3840 4096 :=
  chunk (by decide +kernel) (by decide)

theorem g3d : Probed G3 3072 4096 :=
  (((g3d_3072.join g3d_3328).join g3d_3584).join g3d_3840)

end Grid31
