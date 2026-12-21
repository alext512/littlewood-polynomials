import Sw.Ratings
import Sw.ProbeG6
import Sw.Computed1

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem refuseG6 : ¬Possible 22 8 19 0 :=
  excluded g6probed (by decide +kernel) (by decide +kernel)

theorem acceptN6 : Possible 22 8 17 (-1) :=
  suitable [-7,-3,-1,-7,5,5,7,3,5,1,3,-3,-1,-5,-3,-7,-5,-5,7,1,3,7,-6,-8,6,4,0,-4,-6,8,6] (by decide +kernel) (by decide +kernel)

theorem refuseN6 : ¬Possible 22 8 18 (-1) :=
  excluded n6probed (by decide +kernel) (by decide +kernel)

theorem acceptP6 : Possible 22 8 18 1 :=
  suitable [-7,-5,1,-5,5,1,-5,5,3,7,-1,-1,7,3,5,-5,1,5,-5,1,-5,-7,-6,4,6,0,-6,0,6,4,-6] (by decide +kernel) (by decide +kernel)

theorem row6 : GridLine 6 :=
  show Ratings 22 8 18 17 18 from
  ⟨Rated (fun _ => (acceptP6).ordinary) (fun _ => refuseG6),
   Rated (fun _ => acceptN6) (fun _ => refuseN6),
   Rated (fun _ => acceptP6) (fun _ => deny refuseG6)⟩

end Grid31
