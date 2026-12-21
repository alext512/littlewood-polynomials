import Sw.RaterefuseG20
import Sw.RateacceptN20
import Sw.RateacceptP20
import Sw.RaterefuseP20

namespace Grid31

theorem row20 : GridLine 20 :=
  show Ratings 30 26 27 27 26 from
  ⟨Rated (fun _ => (acceptN20).ordinary) (fun _ => refuseG20),
   Rated (fun _ => acceptN20) (fun _ => deny refuseG20),
   Rated (fun _ => acceptP20) (fun _ => refuseP20)⟩

end Grid31
