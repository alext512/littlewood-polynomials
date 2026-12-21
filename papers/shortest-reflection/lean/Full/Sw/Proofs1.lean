import Sw.Ratings
import Sw.Computed1
import Sw.FourRows
import Sw.ProbeG4

namespace Grid31
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem refuseG1 : ¬Possible 14 1 4 0 :=
  excluded g1probed (by decide +kernel) (by decide +kernel)

theorem acceptN1 : Possible 14 1 3 (-1) :=
  suitable [-1,-1,-1,-1,1,1,1,-1,-1,-1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by decide +kernel)

theorem refuseP1 : ¬Possible 14 1 1 1 :=
  excluded p1probed (by decide +kernel) (by decide +kernel)

theorem row1 : GridLine 1 :=
  show Ratings 14 1 3 3 0 from
  ⟨Rated (fun _ => (acceptN1).ordinary) (fun _ => refuseG1),
   Rated (fun _ => acceptN1) (fun _ => deny refuseG1),
   Rated (by intro e; exact (Nat.not_lt_zero _ e).elim) (fun _ => refuseP1)⟩

theorem refuseG2 : ¬Possible 28 2 7 0 :=
  excluded g2probed (by decide +kernel) (by decide +kernel)

theorem acceptN2 : Possible 28 2 5 (-1) :=
  suitable [-1,-1,-1,-1,-1,-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1,-1,-1,1,1,1,1,1,1,2,0,-2] (by decide +kernel) (by decide +kernel)

theorem refuseN2 : ¬Possible 28 2 6 (-1) :=
  excluded n2probed (by decide +kernel) (by decide +kernel)

theorem acceptP2 : Possible 28 2 6 1 :=
  suitable [-1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,1,1,1,1,1,1,-1,1,-1,1,-1,-1,-1,1,-1,-1,0,0,0] (by decide +kernel) (by decide +kernel)

theorem row2 : GridLine 2 :=
  show Ratings 28 2 6 5 6 from
  ⟨Rated (fun _ => (acceptP2).ordinary) (fun _ => refuseG2),
   Rated (fun _ => acceptN2) (fun _ => refuseN2),
   Rated (fun _ => acceptP2) (fun _ => deny refuseG2)⟩

theorem acceptG3 : Possible 20 4 14 0 :=
  suitable [-3,1,-3,1,-3,3,1,3,1,3,3,1,3,-3,-1,1,-3,-3,-1,1,2,-2,2,0,-4,2,0,0,2,-2,-2] (by decide +kernel) (by decide +kernel)

theorem refuseG3 : ¬Possible 20 4 15 0 :=
  g3end

theorem acceptN3 : Possible 20 4 13 (-1) :=
  suitable [-3,-3,-3,-1,-3,-3,-1,-3,3,-1,1,-3,3,1,3,3,1,3,3,3,-4,2,4,-4,4,0,-4,4,-4,-2,4] (by decide +kernel) (by decide +kernel)

theorem refuseN3 : ¬Possible 20 4 14 (-1) :=
  excluded n3probed (by decide +kernel) (by decide +kernel)

theorem acceptP3 : Possible 20 4 12 1 :=
  suitable [-3,-1,-3,3,1,3,-1,-3,1,-1,-1,1,-3,-1,3,1,3,-3,-1,-3,4,4,0,2,-4,-4,-4,2,0,4,4] (by decide +kernel) (by decide +kernel)

theorem refuseP3 : ¬Possible 20 4 13 1 :=
  excluded p3probed (by decide +kernel) (by decide +kernel)

theorem row3 : GridLine 3 :=
  show Ratings 20 4 14 13 12 from
  ⟨Rated (fun _ => acceptG3) (fun _ => refuseG3),
   Rated (fun _ => acceptN3) (fun _ => refuseN3),
   Rated (fun _ => acceptP3) (fun _ => refuseP3)⟩

theorem refuseG4 : ¬Possible 6 5 17 0 :=
  excluded g4probed (by decide +kernel) (by decide +kernel)

theorem acceptN4 : Possible 6 5 15 (-1) :=
  suitable [5,-1,1,-1,1,-5,-4,-4,0,-2,-2,0,-4,2,2,0,4,4,0,-4,-4,0,-2,-2,4,0,2,2,0,4,4] (by decide +kernel) (by decide +kernel)

theorem refuseN4 : ¬Possible 6 5 16 (-1) :=
  excluded n4probed (by decide +kernel) (by decide +kernel)

theorem acceptP4 : Possible 6 5 16 1 :=
  suitable [3,3,-3,-3,3,3,-4,0,4,-2,-2,0,0,2,2,-4,0,0,2,0,0,-4,2,2,0,0,-2,-2,4,0,-4] (by decide +kernel) (by decide +kernel)

theorem row4 : GridLine 4 :=
  show Ratings 6 5 16 15 16 from
  ⟨Rated (fun _ => (acceptP4).ordinary) (fun _ => refuseG4),
   Rated (fun _ => acceptN4) (fun _ => refuseN4),
   Rated (fun _ => acceptP4) (fun _ => deny refuseG4)⟩

end Grid31
