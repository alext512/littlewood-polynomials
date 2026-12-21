import Sw.Ratings
import Sw.Computed3

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem acceptG10 : Possible 16 13 23 0 :=
  suitable [3,3,13,7,-3,3,3,-11,7,-3,-7,3,5,-1,-7,-13,-12,-4,-6,6,8,4,-10,-6,8,0,8,8,-8,10,-8] (by decide +kernel) (by decide +kernel)

theorem refuseG10 : ¬Possible 16 13 24 0 :=
  excluded g10probed (by decide +kernel) (by decide +kernel)

theorem acceptN10 : Possible 16 13 21 (-1) :=
  suitable [9,9,-3,5,-7,-9,1,-13,13,-1,9,7,-5,3,-9,-9,-12,-4,-6,10,12,-12,6,0,-6,12,-12,-10,6,4,12] (by decide +kernel) (by decide +kernel)

theorem refuseN10 : ¬Possible 16 13 22 (-1) :=
  excluded n10probed (by decide +kernel) (by decide +kernel)

theorem acceptP10 : Possible 16 13 22 1 :=
  suitable [9,1,5,-1,-7,-11,13,11,11,13,-11,-7,-1,5,1,9,-10,-8,4,-6,10,-4,-12,12,-12,-4,10,-6,4,-8,-10] (by decide +kernel) (by decide +kernel)

theorem refuseP10 : ¬Possible 16 13 23 1 :=
  excluded p10probed (by decide +kernel) (by decide +kernel)

theorem row10 : GridLine 10 :=
  show Ratings 16 13 23 21 22 from
  ⟨Rated (fun _ => acceptG10) (fun _ => refuseG10),
   Rated (fun _ => acceptN10) (fun _ => refuseN10),
   Rated (fun _ => acceptP10) (fun _ => refuseP10)⟩

end Grid31
