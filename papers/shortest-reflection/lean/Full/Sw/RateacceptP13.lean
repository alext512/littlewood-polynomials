import Sw.Ratings
import Sw.Computed5

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptP13 : Possible 4 17 24 1 :=
  suitable [-3,5,5,-3,-14,-16,14,-8,14,-6,-14,12,16,6,12,-16,2,-8,2,-16,12,6,16,12,-14,-6,14,-8,14,-16,-14] (by decide +kernel) (by decide +kernel)

end Grid31
