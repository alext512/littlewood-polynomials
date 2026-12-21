import Sw.RaterefuseG15
import Sw.RateacceptN15
import Sw.RaterefuseN15
import Sw.RateacceptP15

namespace Grid31

theorem row15 : GridLine 15 :=
  show Ratings 24 20 26 25 26 from
  ⟨Rated (fun _ => (acceptP15).ordinary) (fun _ => refuseG15),
   Rated (fun _ => acceptN15) (fun _ => refuseN15),
   Rated (fun _ => acceptP15) (fun _ => deny refuseG15)⟩

end Grid31
