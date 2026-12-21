import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6j_73728 : Probed G6 73728 74240 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_74240 : Probed G6 74240 74752 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_74752 : Probed G6 74752 75264 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_75264 : Probed G6 75264 75776 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_75776 : Probed G6 75776 76288 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_76288 : Probed G6 76288 76800 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_76800 : Probed G6 76800 77312 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_77312 : Probed G6 77312 77824 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_77824 : Probed G6 77824 78336 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_78336 : Probed G6 78336 78848 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_78848 : Probed G6 78848 79360 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_79360 : Probed G6 79360 79872 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_79872 : Probed G6 79872 80384 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_80384 : Probed G6 80384 80896 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_80896 : Probed G6 80896 81408 :=
  chunk (by decide +kernel) (by decide)

theorem g6j_81408 : Probed G6 81408 81920 :=
  chunk (by decide +kernel) (by decide)

theorem g6j : Probed G6 73728 81920 :=
  (((((((((((((((g6j_73728.join g6j_74240).join g6j_74752).join g6j_75264).join g6j_75776).join g6j_76288).join g6j_76800).join g6j_77312).join g6j_77824).join g6j_78336).join g6j_78848).join g6j_79360).join g6j_79872).join g6j_80384).join g6j_80896).join g6j_81408)

end Grid31
