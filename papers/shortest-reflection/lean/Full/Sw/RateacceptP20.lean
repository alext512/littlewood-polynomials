import Sw.Ratings
import Sw.Computed9

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptP20 : Possible 30 26 26 1 :=
  suitable [-25,-19,25,3,5,5,-15,-3,-23,-7,-3,11,3,11,19,19,11,3,11,-3,-7,-23,-3,-15,5,5,3,25,-19,-25,26] (by decide +kernel) (by decide +kernel)

end Grid31
