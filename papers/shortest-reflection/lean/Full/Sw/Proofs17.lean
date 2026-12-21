import Sw.RateacceptN17
import Sw.RaterefuseN17
import Sw.RateacceptP17

namespace Grid31

theorem row17 : GridLine 17 :=
  show Ratings 10 22 30 29 30 from
  ⟨Rated (fun _ => (acceptP17).ordinary) (by intro e; exact (Nat.lt_irrefl _ e).elim),
   Rated (fun _ => acceptN17) (fun _ => refuseN17),
   Rated (fun _ => acceptP17) (by intro e; exact (Nat.lt_irrefl _ e).elim)⟩

end Grid31
