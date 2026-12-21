import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6n_106496 : Probed G6 106496 107008 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_107008 : Probed G6 107008 107520 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_107520 : Probed G6 107520 108032 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_108032 : Probed G6 108032 108544 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_108544 : Probed G6 108544 109056 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_109056 : Probed G6 109056 109568 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_109568 : Probed G6 109568 110080 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_110080 : Probed G6 110080 110592 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_110592 : Probed G6 110592 111104 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_111104 : Probed G6 111104 111616 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_111616 : Probed G6 111616 112128 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_112128 : Probed G6 112128 112640 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_112640 : Probed G6 112640 113152 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_113152 : Probed G6 113152 113664 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_113664 : Probed G6 113664 114176 :=
  chunk (by decide +kernel) (by decide)

theorem g6n_114176 : Probed G6 114176 114688 :=
  chunk (by decide +kernel) (by decide)

theorem g6n : Probed G6 106496 114688 :=
  (((((((((((((((g6n_106496.join g6n_107008).join g6n_107520).join g6n_108032).join g6n_108544).join g6n_109056).join g6n_109568).join g6n_110080).join g6n_110592).join g6n_111104).join g6n_111616).join g6n_112128).join g6n_112640).join g6n_113152).join g6n_113664).join g6n_114176)

end Grid31
