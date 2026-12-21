import Sw.RaterefuseG16
import Sw.RateacceptN16
import Sw.RateacceptP16
import Sw.RaterefuseP16

namespace Grid31

theorem row16 : GridLine 16 :=
  show Ratings 24 21 27 27 26 from
  ⟨Rated (fun _ => (acceptN16).ordinary) (fun _ => refuseG16),
   Rated (fun _ => acceptN16) (fun _ => deny refuseG16),
   Rated (fun _ => acceptP16) (fun _ => refuseP16)⟩

end Grid31
