import Sw.Ratings
import Sw.Computed8

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptN18 : Possible 4 24 27 (-1) :=
  suitable [-23,23,-23,23,4,-20,-20,2,-18,-20,-6,22,0,-12,-16,-14,-8,0,8,14,16,12,0,-22,6,20,18,-2,20,20,-4] (by decide +kernel) (by decide +kernel)

end Grid31
