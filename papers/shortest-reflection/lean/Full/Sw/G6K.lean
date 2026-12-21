import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6k_81920 : Probed G6 81920 82432 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_82432 : Probed G6 82432 82944 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_82944 : Probed G6 82944 83456 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_83456 : Probed G6 83456 83968 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_83968 : Probed G6 83968 84480 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_84480 : Probed G6 84480 84992 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_84992 : Probed G6 84992 85504 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_85504 : Probed G6 85504 86016 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_86016 : Probed G6 86016 86528 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_86528 : Probed G6 86528 87040 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_87040 : Probed G6 87040 87552 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_87552 : Probed G6 87552 88064 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_88064 : Probed G6 88064 88576 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_88576 : Probed G6 88576 89088 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_89088 : Probed G6 89088 89600 :=
  chunk (by decide +kernel) (by decide)

theorem g6k_89600 : Probed G6 89600 90112 :=
  chunk (by decide +kernel) (by decide)

theorem g6k : Probed G6 81920 90112 :=
  (((((((((((((((g6k_81920.join g6k_82432).join g6k_82944).join g6k_83456).join g6k_83968).join g6k_84480).join g6k_84992).join g6k_85504).join g6k_86016).join g6k_86528).join g6k_87040).join g6k_87552).join g6k_88064).join g6k_88576).join g6k_89088).join g6k_89600)

end Grid31
