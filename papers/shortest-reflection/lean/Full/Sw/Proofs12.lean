import Sw.Ratings
import Sw.Computed4

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem refuseG12 : ¬Possible 18 16 25 0 :=
  excluded g12probed (by decide +kernel) (by decide +kernel)

theorem acceptN12 : Possible 18 16 23 (-1) :=
  suitable [-15,-13,9,9,-1,-13,13,-3,-15,15,3,-13,13,1,-9,-9,13,15,-6,10,14,4,10,-2,0,2,-10,-4,-14,-10,6] (by decide +kernel) (by decide +kernel)

theorem refuseN12 : ¬Possible 18 16 24 (-1) :=
  excluded n12probed (by decide +kernel) (by decide +kernel)

theorem acceptP12 : Possible 18 16 24 1 :=
  suitable [-11,-5,15,-11,-5,-9,3,15,-5,-5,15,3,-9,-5,-11,15,-5,-11,0,8,16,-16,-8,12,2,12,-8,-16,16,8,0] (by decide +kernel) (by decide +kernel)

theorem row12 : GridLine 12 :=
  show Ratings 18 16 24 23 24 from
  ⟨Rated (fun _ => (acceptP12).ordinary) (fun _ => refuseG12),
   Rated (fun _ => acceptN12) (fun _ => refuseN12),
   Rated (fun _ => acceptP12) (fun _ => deny refuseG12)⟩

end Grid31
