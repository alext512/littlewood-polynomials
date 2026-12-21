import Sw.G3A
import Sw.G3B
import Sw.G3C
import Sw.G3D
import Sw.G3E
import Sw.G3F
import Sw.G3G
import Sw.G3H

namespace Grid31

theorem g3probed : Probed G3 0 (Limit G3) := by
  rw [show Limit G3 = 8192 by decide +kernel]
  exact (((((((g3a.join g3b).join g3c).join g3d).join g3e).join g3f).join g3g).join g3h)

end Grid31
