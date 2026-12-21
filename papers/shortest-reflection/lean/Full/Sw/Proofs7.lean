import Sw.Ratings
import Sw.Computed2

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem refuseG7 : ¬Possible 26 9 23 0 :=
  excluded g7probed (by decide +kernel) (by decide +kernel)

theorem acceptN7 : Possible 26 9 19 (-1) :=
  suitable [-5,3,-5,-9,7,-1,-7,3,-7,7,5,-3,-9,9,3,-5,-7,7,-3,7,1,-7,9,5,-3,5,-8,-8,0,8,8] (by decide +kernel) (by decide +kernel)

theorem refuseN7 : ¬Possible 26 9 20 (-1) :=
  excluded n7probed (by decide +kernel) (by decide +kernel)

theorem acceptP7 : Possible 26 9 22 1 :=
  suitable [-3,-7,-3,3,5,-1,9,-9,-5,3,7,-9,7,7,-9,7,3,-5,-9,9,-1,5,3,-3,-7,-3,-4,4,6,4,-4] (by decide +kernel) (by decide +kernel)

theorem row7 : GridLine 7 :=
  show Ratings 26 9 22 19 22 from
  ⟨Rated (fun _ => (acceptP7).ordinary) (fun _ => refuseG7),
   Rated (fun _ => acceptN7) (fun _ => refuseN7),
   Rated (fun _ => acceptP7) (fun _ => deny refuseG7)⟩

end Grid31
