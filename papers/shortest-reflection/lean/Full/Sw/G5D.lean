import Sw.G5

namespace Grid31
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem g5d_7200 : Probed G5 7200 7203 :=
  chunk (by decide +kernel) (by decide)

theorem g5d : Probed G5 7200 7203 :=
  g5d_7200

end Grid31
