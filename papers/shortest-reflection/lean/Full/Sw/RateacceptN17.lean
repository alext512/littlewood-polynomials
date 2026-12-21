import Sw.Ratings
import Sw.Computed7

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptN17 : Possible 10 22 29 (-1) :=
  suitable [-9,-7,-5,-3,-1,1,3,5,7,9,-20,-18,-16,-14,-12,-10,-8,-6,-4,-2,0,2,4,6,8,10,12,14,16,18,20] (by decide +kernel) (by decide +kernel)

end Grid31
