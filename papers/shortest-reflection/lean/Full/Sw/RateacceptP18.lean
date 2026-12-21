import Sw.Ratings
import Sw.Computed8

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptP18 : Possible 4 24 28 1 :=
  suitable [-3,7,7,-3,8,-22,0,12,14,6,-12,22,-16,-2,2,-4,-20,16,-20,-4,2,-2,-16,22,-12,6,14,12,0,-22,8] (by decide +kernel) (by decide +kernel)

end Grid31
