import Obstruction.Search

namespace Obstruction

namespace Search

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem computed :
    one.length = 1564 ∧ two.length = 44 ∧ three = [B,A,Ac,Bc] ∧ four = [] := by
  decide +kernel

theorem third_length : three.length = 4 := by rw [computed.2.2.1]; rfl

end Search

end Obstruction
