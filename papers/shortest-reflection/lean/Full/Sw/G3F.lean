import Sw.G3

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g3f_5120 : Probed G3 5120 5376 :=
  chunk (by decide +kernel) (by decide)

theorem g3f_5376 : Probed G3 5376 5632 :=
  chunk (by decide +kernel) (by decide)

theorem g3f_5632 : Probed G3 5632 5888 :=
  chunk (by decide +kernel) (by decide)

theorem g3f_5888 : Probed G3 5888 6144 :=
  chunk (by decide +kernel) (by decide)

theorem g3f : Probed G3 5120 6144 :=
  (((g3f_5120.join g3f_5376).join g3f_5632).join g3f_5888)

end Grid31
