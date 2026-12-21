import Sw.Ratings
import Sw.Computed9

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptN20 : Possible 30 26 27 (-1) :=
  suitable [-25,5,21,-15,-17,-23,-9,-13,-11,21,-17,23,-21,-1,-17,17,1,21,-23,17,-21,11,13,9,23,17,15,-21,-5,25,0] (by decide +kernel) (by decide +kernel)

end Grid31
