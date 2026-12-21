import Sw.RaterefuseG14
import Sw.RateacceptN14
import Sw.RaterefuseN14
import Sw.RateacceptP14

namespace Grid31

theorem row14 : GridLine 14 :=
  show Ratings 10 18 26 25 26 from
  ⟨Rated (fun _ => (acceptP14).ordinary) (fun _ => refuseG14),
   Rated (fun _ => acceptN14) (fun _ => refuseN14),
   Rated (fun _ => acceptP14) (fun _ => deny refuseG14)⟩

end Grid31
