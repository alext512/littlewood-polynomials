import Sw.Ratings
import Sw.Computed5
import Sw.Computed6

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptN14 : Possible 10 18 25 (-1) :=
  suitable [-17,-15,5,17,7,-7,-17,-5,15,17,14,16,-12,-6,0,18,2,-8,10,18,0,-18,-10,8,-2,-18,0,6,12,-16,-14] (by decide +kernel) (by decide +kernel)

end Grid31
