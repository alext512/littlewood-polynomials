import Sw.RateacceptN19
import Sw.RaterefuseN19
import Sw.RateacceptP19

namespace Grid31

theorem row19 : GridLine 19 :=
  show Ratings 18 25 30 29 30 from
  ⟨Rated (fun _ => (acceptP19).ordinary) (by intro e; exact (Nat.lt_irrefl _ e).elim),
   Rated (fun _ => acceptN19) (fun _ => refuseN19),
   Rated (fun _ => acceptP19) (by intro e; exact (Nat.lt_irrefl _ e).elim)⟩

end Grid31
