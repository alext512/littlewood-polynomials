import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6d_24576 : Probed G6 24576 25088 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_25088 : Probed G6 25088 25600 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_25600 : Probed G6 25600 26112 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_26112 : Probed G6 26112 26624 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_26624 : Probed G6 26624 27136 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_27136 : Probed G6 27136 27648 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_27648 : Probed G6 27648 28160 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_28160 : Probed G6 28160 28672 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_28672 : Probed G6 28672 29184 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_29184 : Probed G6 29184 29696 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_29696 : Probed G6 29696 30208 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_30208 : Probed G6 30208 30720 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_30720 : Probed G6 30720 31232 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_31232 : Probed G6 31232 31744 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_31744 : Probed G6 31744 32256 :=
  chunk (by decide +kernel) (by decide)

theorem g6d_32256 : Probed G6 32256 32768 :=
  chunk (by decide +kernel) (by decide)

theorem g6d : Probed G6 24576 32768 :=
  (((((((((((((((g6d_24576.join g6d_25088).join g6d_25600).join g6d_26112).join g6d_26624).join g6d_27136).join g6d_27648).join g6d_28160).join g6d_28672).join g6d_29184).join g6d_29696).join g6d_30208).join g6d_30720).join g6d_31232).join g6d_31744).join g6d_32256)

end Grid31
