import Sw.G5

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g5a_0 : Probed G5 0 300 :=
  chunk (by decide +kernel) (by decide)

theorem g5a_300 : Probed G5 300 600 :=
  chunk (by decide +kernel) (by decide)

theorem g5a_600 : Probed G5 600 900 :=
  chunk (by decide +kernel) (by decide)

theorem g5a_900 : Probed G5 900 1200 :=
  chunk (by decide +kernel) (by decide)

theorem g5a_1200 : Probed G5 1200 1500 :=
  chunk (by decide +kernel) (by decide)

theorem g5a_1500 : Probed G5 1500 1800 :=
  chunk (by decide +kernel) (by decide)

theorem g5a_1800 : Probed G5 1800 2100 :=
  chunk (by decide +kernel) (by decide)

theorem g5a_2100 : Probed G5 2100 2400 :=
  chunk (by decide +kernel) (by decide)

theorem g5a : Probed G5 0 2400 :=
  (((((((g5a_0.join g5a_300).join g5a_600).join g5a_900).join g5a_1200).join g5a_1500).join g5a_1800).join g5a_2100)

end Grid31
