import Sw.Ratings
import Sw.Computed5
import Sw.Computed6

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptP14 : Possible 10 18 26 1 :=
  suitable [-5,3,3,9,-11,-11,9,3,3,-5,12,10,-8,8,0,-12,8,-12,-4,-8,14,-8,-4,-12,8,-12,0,8,-8,10,12] (by decide +kernel) (by decide +kernel)

end Grid31
