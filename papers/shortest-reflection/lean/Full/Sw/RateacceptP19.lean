import Sw.Ratings
import Sw.Computed8

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptP19 : Possible 18 25 30 1 :=
  suitable [13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,-18,-18,-18,-18,-18,-18,-18,-18,-18,-18,-18,-18,-18] (by decide +kernel) (by decide +kernel)

end Grid31
