import Sw.G5

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g5b_2400 : Probed G5 2400 2700 :=
  chunk (by decide +kernel) (by decide)

theorem g5b_2700 : Probed G5 2700 3000 :=
  chunk (by decide +kernel) (by decide)

theorem g5b_3000 : Probed G5 3000 3300 :=
  chunk (by decide +kernel) (by decide)

theorem g5b_3300 : Probed G5 3300 3600 :=
  chunk (by decide +kernel) (by decide)

theorem g5b_3600 : Probed G5 3600 3900 :=
  chunk (by decide +kernel) (by decide)

theorem g5b_3900 : Probed G5 3900 4200 :=
  chunk (by decide +kernel) (by decide)

theorem g5b_4200 : Probed G5 4200 4500 :=
  chunk (by decide +kernel) (by decide)

theorem g5b_4500 : Probed G5 4500 4800 :=
  chunk (by decide +kernel) (by decide)

theorem g5b : Probed G5 2400 4800 :=
  (((((((g5b_2400.join g5b_2700).join g5b_3000).join g5b_3300).join g5b_3600).join g5b_3900).join g5b_4200).join g5b_4500)

end Grid31
