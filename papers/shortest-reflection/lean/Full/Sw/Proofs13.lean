import Sw.RaterefuseG13
import Sw.RateacceptN13
import Sw.RateacceptP13
import Sw.RaterefuseP13

namespace Grid31

theorem row13 : GridLine 13 :=
  show Ratings 4 17 25 25 24 from
  ⟨Rated (fun _ => (acceptN13).ordinary) (fun _ => refuseG13),
   Rated (fun _ => acceptN13) (fun _ => deny refuseG13),
   Rated (fun _ => acceptP13) (fun _ => refuseP13)⟩

end Grid31
