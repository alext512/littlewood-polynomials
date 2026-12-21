import Sw.Ratings
import Sw.Computed7

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptP16 : Possible 24 21 26 1 :=
  suitable [3,-17,19,15,21,-15,1,-1,-7,19,11,-13,-13,11,19,-7,-1,1,-15,21,15,19,-17,3,-20,-8,-16,16,-16,-8,-20] (by decide +kernel) (by decide +kernel)

end Grid31
