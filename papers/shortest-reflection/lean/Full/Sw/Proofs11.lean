import Sw.Ratings
import Sw.Computed4

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem refuseG11 : ¬Possible 30 14 23 0 :=
  excluded g11probed (by decide +kernel) (by decide +kernel)

theorem acceptN11 : Possible 30 14 21 (-1) :=
  suitable [-13,-13,13,7,-13,-5,13,-3,-5,-5,-5,9,-13,3,3,-3,-3,13,-9,5,5,5,3,-13,5,13,-7,-13,13,13,0] (by decide +kernel) (by decide +kernel)

theorem refuseN11 : ¬Possible 30 14 22 (-1) :=
  excluded n11probed (by decide +kernel) (by decide +kernel)

theorem acceptP11 : Possible 30 14 22 1 :=
  suitable [-11,5,-7,11,-1,7,-3,-9,-7,1,11,-3,-5,5,3,3,5,-5,-3,11,1,-7,-9,-3,7,-1,11,-7,5,-11,6] (by decide +kernel) (by decide +kernel)

theorem row11 : GridLine 11 :=
  show Ratings 30 14 22 21 22 from
  ⟨Rated (fun _ => (acceptP11).ordinary) (fun _ => refuseG11),
   Rated (fun _ => acceptN11) (fun _ => refuseN11),
   Rated (fun _ => acceptP11) (fun _ => deny refuseG11)⟩

end Grid31
