import Sw.G6

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g6o_114688 : Probed G6 114688 115200 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_115200 : Probed G6 115200 115712 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_115712 : Probed G6 115712 116224 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_116224 : Probed G6 116224 116736 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_116736 : Probed G6 116736 117248 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_117248 : Probed G6 117248 117760 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_117760 : Probed G6 117760 118272 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_118272 : Probed G6 118272 118784 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_118784 : Probed G6 118784 119296 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_119296 : Probed G6 119296 119808 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_119808 : Probed G6 119808 120320 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_120320 : Probed G6 120320 120832 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_120832 : Probed G6 120832 121344 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_121344 : Probed G6 121344 121856 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_121856 : Probed G6 121856 122368 :=
  chunk (by decide +kernel) (by decide)

theorem g6o_122368 : Probed G6 122368 122880 :=
  chunk (by decide +kernel) (by decide)

theorem g6o : Probed G6 114688 122880 :=
  (((((((((((((((g6o_114688.join g6o_115200).join g6o_115712).join g6o_116224).join g6o_116736).join g6o_117248).join g6o_117760).join g6o_118272).join g6o_118784).join g6o_119296).join g6o_119808).join g6o_120320).join g6o_120832).join g6o_121344).join g6o_121856).join g6o_122368)

end Grid31
