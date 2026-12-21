import Sw.G5

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g5c_4800 : Probed G5 4800 5100 :=
  chunk (by decide +kernel) (by decide)

theorem g5c_5100 : Probed G5 5100 5400 :=
  chunk (by decide +kernel) (by decide)

theorem g5c_5400 : Probed G5 5400 5700 :=
  chunk (by decide +kernel) (by decide)

theorem g5c_5700 : Probed G5 5700 6000 :=
  chunk (by decide +kernel) (by decide)

theorem g5c_6000 : Probed G5 6000 6300 :=
  chunk (by decide +kernel) (by decide)

theorem g5c_6300 : Probed G5 6300 6600 :=
  chunk (by decide +kernel) (by decide)

theorem g5c_6600 : Probed G5 6600 6900 :=
  chunk (by decide +kernel) (by decide)

theorem g5c_6900 : Probed G5 6900 7200 :=
  chunk (by decide +kernel) (by decide)

theorem g5c : Probed G5 4800 7200 :=
  (((((((g5c_4800.join g5c_5100).join g5c_5400).join g5c_5700).join g5c_6000).join g5c_6300).join g5c_6600).join g5c_6900)

end Grid31
