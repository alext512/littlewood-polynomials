import Sw.RateacceptN21
import Sw.RaterefuseN21
import Sw.RateacceptP21

namespace Grid31

theorem row21 : GridLine 21 :=
  show Ratings 16 28 30 29 30 from
  ⟨Rated (fun _ => (acceptP21).ordinary) (by intro e; exact (Nat.lt_irrefl _ e).elim),
   Rated (fun _ => acceptN21) (fun _ => refuseN21),
   Rated (fun _ => acceptP21) (by intro e; exact (Nat.lt_irrefl _ e).elim)⟩

end Grid31
