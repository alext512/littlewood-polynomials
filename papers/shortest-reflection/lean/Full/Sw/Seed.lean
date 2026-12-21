import Sw.Lift

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d n k b : ℕ} {P Q F G H : ℤ[X]}

def Parity (n : ℕ) (Q : ℤ[X]) := C (2:ℤ) ∣ Q-layer n 1

def Compatible (n d : ℕ) (Q : ℤ[X]) :=
  ∃ Z, phi d ∣ Q-layer n 1-C (2:ℤ)*Z

theorem prescribe (h : phi d ∣ Q - P*(G+C (2:ℤ)*F)) (hd : 0 < d) :
    ∃ Z, Z.natDegree < d.totient ∧ phi d ∣ Q - P*(G+C (2:ℤ)*Z) := by
  obtain ⟨Z,hz,ok⟩ := reduce_one F hd
  refine ⟨Z,hz,?_⟩
  convert dvd_add h (dvd_mul_of_dvd_right ok (P*C (2:ℤ))) using 1
  ring

theorem Parity.raise (h : Parity n (P*F)) (G : ℤ[X]) :
    Parity n (P*(F+C (2:ℤ)*G)) := by
  obtain ⟨U,r⟩ := h
  refine ⟨U+P*G,?_⟩
  rw [mul_add (C (2:ℤ)),←r]
  ring

theorem odd_polynomial (hd : 0 < d) (pm : P.Monic) (fit : P.natDegree+d ≤ n)
    (div : reduce 2 P ∣ reduce 2 (layer n 1))
    (odd : Odd b) (pay : Pays d P b)
    (main : LocalDiv d P Q) (target : Compatible n d Q) :
    ∃ W, P.natDegree+W.natDegree < n ∧ Parity n (P*W) ∧ phi d ∣ Q-P*W := by
  let G := layer n 1 /ₘ P
  have g : Parity n (P*G) := fix_parity pm div
  obtain ⟨_,h⟩ := LocalDiv.correct odd pay main g target
  obtain ⟨Z,len,z⟩ := prescribe h hd
  refine ⟨G+C (2:ℤ)*Z,?_,g.raise Z,z⟩
  have a : G.natDegree = (layer n 1).natDegree-P.natDegree := natDegree_divByMonic _ pm
  have l := natDegree_add_le G (C (2:ℤ)*Z)
  have w := natDegree_mul_le (p:=C (2:ℤ)) (q:=Z)
  rw [natDegree_C] at w
  have u := Nat.totient_le d
  have f := layer_width (by omega : 0 < n)
  omega

end
end Shortest.Frequency
