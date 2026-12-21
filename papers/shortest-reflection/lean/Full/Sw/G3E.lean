import Sw.G3

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g3e_4096 : Probed G3 4096 4352 :=
  chunk (by decide +kernel) (by decide)

theorem g3e_4352 : Probed G3 4352 4608 :=
  chunk (by decide +kernel) (by decide)

theorem g3e_4608 : Probed G3 4608 4864 :=
  chunk (by decide +kernel) (by decide)

theorem g3e_4864 : Probed G3 4864 5120 :=
  chunk (by decide +kernel) (by decide)

theorem g3e : Probed G3 4096 5120 :=
  (((g3e_4096.join g3e_4352).join g3e_4608).join g3e_4864)

end Grid31
