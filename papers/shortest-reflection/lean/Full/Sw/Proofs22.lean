import Sw.RateacceptN22
import Sw.RaterefuseN22
import Sw.RateacceptP22

namespace Grid31

theorem row22 : GridLine 22 :=
  show Ratings 2 29 30 29 30 from
  ⟨Rated (fun _ => (acceptP22).ordinary) (by intro e; exact (Nat.lt_irrefl _ e).elim),
   Rated (fun _ => acceptN22) (fun _ => refuseN22),
   Rated (fun _ => acceptP22) (by intro e; exact (Nat.lt_irrefl _ e).elim)⟩

end Grid31
