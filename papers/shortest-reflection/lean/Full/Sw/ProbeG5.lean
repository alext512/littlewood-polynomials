import Sw.G5A
import Sw.G5B
import Sw.G5C
import Sw.G5D

namespace Grid31

theorem g5probed : Probed G5 0 (Limit G5) := by
  rw [show Limit G5 = 7203 by decide +kernel]
  exact (((g5a.join g5b).join g5c).join g5d)

end Grid31
