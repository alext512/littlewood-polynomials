import Sw.Ratings
import Sw.Computed2

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem refuseG8 : ¬Possible 12 10 22 0 :=
  excluded g8probed (by decide +kernel) (by decide +kernel)

theorem acceptN8 : Possible 12 10 21 (-1) :=
  suitable [-3,-9,3,-5,-7,5,-5,7,5,-3,9,3,0,10,-6,4,-10,8,-2,2,-6,0,6,-2,2,-8,10,-4,6,-10,0] (by decide +kernel) (by decide +kernel)

theorem acceptP8 : Possible 12 10 20 1 :=
  suitable [-9,1,-1,3,3,5,5,3,3,-1,1,-9,-2,2,10,4,-10,0,10,-6,-8,-4,-8,-6,10,0,-10,4,10,2,-2] (by decide +kernel) (by decide +kernel)

theorem refuseP8 : ¬Possible 12 10 21 1 :=
  excluded p8probed (by decide +kernel) (by decide +kernel)

theorem row8 : GridLine 8 :=
  show Ratings 12 10 21 21 20 from
  ⟨Rated (fun _ => (acceptN8).ordinary) (fun _ => refuseG8),
   Rated (fun _ => acceptN8) (fun _ => deny refuseG8),
   Rated (fun _ => acceptP8) (fun _ => refuseP8)⟩

end Grid31
