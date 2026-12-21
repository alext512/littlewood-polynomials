import Sw.G3

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g3c_2048 : Probed G3 2048 2304 :=
  chunk (by decide +kernel) (by decide)

theorem g3c_2304 : Probed G3 2304 2560 :=
  chunk (by decide +kernel) (by decide)

theorem g3c_2560 : Probed G3 2560 2816 :=
  chunk (by decide +kernel) (by decide)

theorem g3c_2816 : Probed G3 2816 3072 :=
  chunk (by decide +kernel) (by decide)

theorem g3c : Probed G3 2048 3072 :=
  (((g3c_2048.join g3c_2304).join g3c_2560).join g3c_2816)

end Grid31
