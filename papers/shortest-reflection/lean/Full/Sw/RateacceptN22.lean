import Sw.Ratings
import Sw.Computed10

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptN22 : Possible 2 29 29 (-1) :=
  suitable [-1,1,-28,-26,-24,-22,-20,-18,-16,-14,-12,-10,-8,-6,-4,-2,0,2,4,6,8,10,12,14,16,18,20,22,24,26,28] (by decide +kernel) (by decide +kernel)

end Grid31
