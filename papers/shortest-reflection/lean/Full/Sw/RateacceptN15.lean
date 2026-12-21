import Sw.Ratings
import Sw.Computed6

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptN15 : Possible 24 20 25 (-1) :=
  suitable [-19,9,19,-19,-13,13,-9,5,-9,-5,-3,-17,17,3,5,9,-5,9,-13,13,19,-19,-9,19,16,-14,-4,0,4,14,-16] (by decide +kernel) (by decide +kernel)

end Grid31
