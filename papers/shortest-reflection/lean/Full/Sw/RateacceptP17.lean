import Sw.Ratings
import Sw.Computed7

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptP17 : Possible 10 22 30 1 :=
  suitable [-21,-21,-21,-21,-21,-21,-21,-21,-21,-21,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10] (by decide +kernel) (by decide +kernel)

end Grid31
