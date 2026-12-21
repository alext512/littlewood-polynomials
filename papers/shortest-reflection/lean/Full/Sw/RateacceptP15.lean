import Sw.Ratings
import Sw.Computed6

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptP15 : Possible 24 20 26 1 :=
  suitable [-17,-11,-17,19,3,3,1,17,-15,1,13,7,7,13,1,-15,17,1,3,3,19,-17,-11,-17,-20,2,16,-4,16,2,-20] (by decide +kernel) (by decide +kernel)

end Grid31
