import Sw.Ratings
import Sw.Computed10

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptN21 : Possible 16 28 29 (-1) :=
  suitable [-15,-13,-11,-9,-7,-5,-3,-1,1,3,5,7,9,11,13,15,-14,-12,-10,-8,-6,-4,-2,0,2,4,6,8,10,12,14] (by decide +kernel) (by decide +kernel)

end Grid31
