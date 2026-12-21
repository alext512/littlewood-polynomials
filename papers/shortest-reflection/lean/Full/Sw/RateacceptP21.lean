import Sw.Ratings
import Sw.Computed10

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptP21 : Possible 16 28 30 1 :=
  suitable [-15,-15,-15,-15,-15,-15,-15,-15,-15,-15,-15,-15,-15,-15,-15,-15,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16] (by decide +kernel) (by decide +kernel)

end Grid31
