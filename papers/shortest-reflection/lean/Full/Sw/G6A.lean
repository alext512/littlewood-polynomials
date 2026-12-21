import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6a_0 : Probed G6 0 512 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_512 : Probed G6 512 1024 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_1024 : Probed G6 1024 1536 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_1536 : Probed G6 1536 2048 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_2048 : Probed G6 2048 2560 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_2560 : Probed G6 2560 3072 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_3072 : Probed G6 3072 3584 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_3584 : Probed G6 3584 4096 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_4096 : Probed G6 4096 4608 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_4608 : Probed G6 4608 5120 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_5120 : Probed G6 5120 5632 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_5632 : Probed G6 5632 6144 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_6144 : Probed G6 6144 6656 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_6656 : Probed G6 6656 7168 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_7168 : Probed G6 7168 7680 :=
  chunk (by decide +kernel) (by decide)

theorem g6a_7680 : Probed G6 7680 8192 :=
  chunk (by decide +kernel) (by decide)

theorem g6a : Probed G6 0 8192 :=
  (((((((((((((((g6a_0.join g6a_512).join g6a_1024).join g6a_1536).join g6a_2048).join g6a_2560).join g6a_3072).join g6a_3584).join g6a_4096).join g6a_4608).join g6a_5120).join g6a_5632).join g6a_6144).join g6a_6656).join g6a_7168).join g6a_7680)

end Grid31
