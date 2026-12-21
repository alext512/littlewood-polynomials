import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6b_8192 : Probed G6 8192 8704 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_8704 : Probed G6 8704 9216 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_9216 : Probed G6 9216 9728 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_9728 : Probed G6 9728 10240 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_10240 : Probed G6 10240 10752 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_10752 : Probed G6 10752 11264 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_11264 : Probed G6 11264 11776 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_11776 : Probed G6 11776 12288 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_12288 : Probed G6 12288 12800 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_12800 : Probed G6 12800 13312 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_13312 : Probed G6 13312 13824 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_13824 : Probed G6 13824 14336 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_14336 : Probed G6 14336 14848 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_14848 : Probed G6 14848 15360 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_15360 : Probed G6 15360 15872 :=
  chunk (by decide +kernel) (by decide)

theorem g6b_15872 : Probed G6 15872 16384 :=
  chunk (by decide +kernel) (by decide)

theorem g6b : Probed G6 8192 16384 :=
  (((((((((((((((g6b_8192.join g6b_8704).join g6b_9216).join g6b_9728).join g6b_10240).join g6b_10752).join g6b_11264).join g6b_11776).join g6b_12288).join g6b_12800).join g6b_13312).join g6b_13824).join g6b_14336).join g6b_14848).join g6b_15360).join g6b_15872)

end Grid31
