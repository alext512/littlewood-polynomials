import Sw.G3

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g3h_7168 : Probed G3 7168 7424 :=
  chunk (by decide +kernel) (by decide)

theorem g3h_7424 : Probed G3 7424 7680 :=
  chunk (by decide +kernel) (by decide)

theorem g3h_7680 : Probed G3 7680 7936 :=
  chunk (by decide +kernel) (by decide)

theorem g3h_7936 : Probed G3 7936 8192 :=
  chunk (by decide +kernel) (by decide)

theorem g3h : Probed G3 7168 8192 :=
  (((g3h_7168.join g3h_7424).join g3h_7680).join g3h_7936)

end Grid31
