import Sw.Ratings
import Sw.Computed5

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptN13 : Possible 4 17 25 (-1) :=
  suitable [-11,-1,1,11,-6,10,-12,-4,-16,-8,-14,4,-8,12,16,-8,-14,0,14,8,-16,-12,8,-4,14,8,16,4,12,-10,6] (by decide +kernel) (by decide +kernel)

end Grid31
