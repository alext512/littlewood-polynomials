import Sw.Ratings
import Sw.ProbeG5
import Sw.Computed1

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem refuseG5 : ¬Possible 8 6 19 0 :=
  excluded g5probed (by decide +kernel) (by decide +kernel)

theorem acceptN5 : Possible 8 6 17 (-1) :=
  suitable [-3,1,3,-3,3,-3,-1,3,-4,4,0,-4,2,-4,2,0,4,-2,2,0,-2,2,-4,0,-2,4,-2,4,0,-4,4] (by decide +kernel) (by decide +kernel)

theorem refuseN5 : ¬Possible 8 6 18 (-1) :=
  excluded n5probed (by decide +kernel) (by decide +kernel)

theorem acceptP5 : Possible 8 6 18 1 :=
  suitable [-5,3,-1,1,1,-1,3,-5,0,4,-4,4,2,-4,-2,0,0,2,2,-4,2,2,0,0,-2,-4,2,4,-4,4,0] (by decide +kernel) (by decide +kernel)

theorem row5 : GridLine 5 :=
  show Ratings 8 6 18 17 18 from
  ⟨Rated (fun _ => (acceptP5).ordinary) (fun _ => refuseG5),
   Rated (fun _ => acceptN5) (fun _ => refuseN5),
   Rated (fun _ => acceptP5) (fun _ => deny refuseG5)⟩

end Grid31
