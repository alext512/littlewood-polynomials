import Sw.Ratings
import Sw.Computed3

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem refuseG9 : ¬Possible 2 12 24 0 :=
  excluded g9probed (by decide +kernel) (by decide +kernel)

theorem acceptN9 : Possible 2 12 23 (-1) :=
  suitable [-1,1,0,-10,8,-4,2,0,4,4,-4,6,8,8,8,-2,0,2,-8,-8,-8,-6,4,-4,-4,0,-2,4,-8,10,0] (by decide +kernel) (by decide +kernel)

theorem acceptP9 : Possible 2 12 22 1 :=
  suitable [-11,-11,-12,8,6,4,-10,6,-4,4,4,2,-10,8,6,-2,2,-2,6,8,-10,2,4,4,-4,6,-10,4,6,8,-12] (by decide +kernel) (by decide +kernel)

theorem refuseP9 : ¬Possible 2 12 23 1 :=
  excluded p9probed (by decide +kernel) (by decide +kernel)

theorem row9 : GridLine 9 :=
  show Ratings 2 12 23 23 22 from
  ⟨Rated (fun _ => (acceptN9).ordinary) (fun _ => refuseG9),
   Rated (fun _ => acceptN9) (fun _ => deny refuseG9),
   Rated (fun _ => acceptP9) (fun _ => refuseP9)⟩

end Grid31
