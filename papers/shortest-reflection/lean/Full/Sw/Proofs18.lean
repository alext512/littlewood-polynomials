import Sw.RaterefuseG18
import Sw.RateacceptN18
import Sw.RaterefuseN18
import Sw.RateacceptP18

namespace Grid31

theorem row18 : GridLine 18 :=
  show Ratings 4 24 28 27 28 from
  ⟨Rated (fun _ => (acceptP18).ordinary) (fun _ => refuseG18),
   Rated (fun _ => acceptN18) (fun _ => refuseN18),
   Rated (fun _ => acceptP18) (fun _ => deny refuseG18)⟩

end Grid31
