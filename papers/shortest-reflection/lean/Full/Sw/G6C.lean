import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6c_16384 : Probed G6 16384 16896 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_16896 : Probed G6 16896 17408 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_17408 : Probed G6 17408 17920 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_17920 : Probed G6 17920 18432 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_18432 : Probed G6 18432 18944 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_18944 : Probed G6 18944 19456 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_19456 : Probed G6 19456 19968 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_19968 : Probed G6 19968 20480 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_20480 : Probed G6 20480 20992 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_20992 : Probed G6 20992 21504 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_21504 : Probed G6 21504 22016 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_22016 : Probed G6 22016 22528 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_22528 : Probed G6 22528 23040 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_23040 : Probed G6 23040 23552 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_23552 : Probed G6 23552 24064 :=
  chunk (by decide +kernel) (by decide)

theorem g6c_24064 : Probed G6 24064 24576 :=
  chunk (by decide +kernel) (by decide)

theorem g6c : Probed G6 16384 24576 :=
  (((((((((((((((g6c_16384.join g6c_16896).join g6c_17408).join g6c_17920).join g6c_18432).join g6c_18944).join g6c_19456).join g6c_19968).join g6c_20480).join g6c_20992).join g6c_21504).join g6c_22016).join g6c_22528).join g6c_23040).join g6c_23552).join g6c_24064)

end Grid31
