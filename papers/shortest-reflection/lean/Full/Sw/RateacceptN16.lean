import Sw.Ratings
import Sw.Computed7

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptN16 : Possible 24 21 27 (-1) :=
  suitable [-11,1,-3,11,15,-19,5,-3,-9,21,-3,15,-15,3,-21,9,3,-5,19,-15,-11,3,-1,11,-20,2,18,0,-18,-2,20] (by decide +kernel) (by decide +kernel)

end Grid31
