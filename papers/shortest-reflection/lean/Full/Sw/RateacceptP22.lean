import Sw.Ratings
import Sw.Computed10

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptP22 : Possible 2 29 30 1 :=
  suitable [29,29,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2] (by decide +kernel) (by decide +kernel)

end Grid31
