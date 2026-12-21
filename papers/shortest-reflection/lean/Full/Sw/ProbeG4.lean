import Sw.G4A
import Sw.G4B
import Sw.G4C
import Sw.G4D
import Sw.G4E
import Sw.G4F
import Sw.G4G
import Sw.G4H

namespace Grid31

theorem g4probed : Probed G4 0 (Limit G4) := by
  rw [show Limit G4 = 7813 by decide +kernel]
  exact (((((((g4a.join g4b).join g4c).join g4d).join g4e).join g4f).join g4g).join g4h)

end Grid31
