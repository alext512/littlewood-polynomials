import Sw.G3

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g3b_1024 : Probed G3 1024 1280 :=
  chunk (by decide +kernel) (by decide)

theorem g3b_1280 : Probed G3 1280 1536 :=
  chunk (by decide +kernel) (by decide)

theorem g3b_1536 : Probed G3 1536 1792 :=
  chunk (by decide +kernel) (by decide)

theorem g3b_1792 : Probed G3 1792 2048 :=
  chunk (by decide +kernel) (by decide)

theorem g3b : Probed G3 1024 2048 :=
  (((g3b_1024.join g3b_1280).join g3b_1536).join g3b_1792)

end Grid31
