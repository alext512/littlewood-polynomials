import Sw.Proofs1
import Sw.Proofs5
import Sw.Proofs6
import Sw.Proofs7
import Sw.Proofs8
import Sw.Proofs9
import Sw.Proofs10
import Sw.Proofs11
import Sw.Proofs12
import Sw.Proofs13
import Sw.Proofs14
import Sw.Proofs15
import Sw.Proofs16
import Sw.Proofs17
import Sw.Proofs18
import Sw.Proofs19
import Sw.Proofs20
import Sw.Proofs21
import Sw.Proofs22

namespace Grid31

theorem table {h : ℕ} (p : 0 < h) (le : h ≤ 22) : GridLine h := by
  have t : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 ∨ h = 12 ∨ h = 13 ∨ h = 14 ∨ h = 15 ∨ h = 16 ∨ h = 17 ∨ h = 18 ∨ h = 19 ∨ h = 20 ∨ h = 21 ∨ h = 22 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22

end Grid31
