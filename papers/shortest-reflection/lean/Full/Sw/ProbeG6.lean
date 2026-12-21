import Sw.G6A
import Sw.G6B
import Sw.G6C
import Sw.G6D
import Sw.G6E
import Sw.G6F
import Sw.G6G
import Sw.G6H
import Sw.G6I
import Sw.G6J
import Sw.G6K
import Sw.G6L
import Sw.G6M
import Sw.G6N
import Sw.G6O
import Sw.G6P

namespace Grid31

theorem g6probed : Probed G6 0 (Limit G6) := by
  rw [show Limit G6 = 131072 by decide +kernel]
  exact (((((((((((((((g6a.join g6b).join g6c).join g6d).join g6e).join g6f).join g6g).join g6h).join g6i).join g6j).join g6k).join g6l).join g6m).join g6n).join g6o).join g6p)

end Grid31
