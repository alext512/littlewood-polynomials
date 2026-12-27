import LocalXII.IntegerTarget
import LocalXII.CanonicalE
import LocalXII.ScanB

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

variable {a q u : ℕ} {δ : ℝ}

def index (P : ℤ[X]) (s : ℕ) :=
  if s = 0 then 0 else Direct.multiplicity P s

theorem index_eq (hp : P.Monic) : index P = LocalXII.spectrum P := by
  funext s
  rcases s.eq_zero_or_pos with e|e
  · simp [index,e,LocalXII.spectrum,Arithmetic.raised]
  · rw [index,if_neg e.ne',Direct.multiplicity_eq hp e]

def inverse (a q : ℕ) := (q-1) / (q-a) + 1

theorem inverse_eq (pos : 0 < δ) (h : Full.Form a q u δ) :
    inverse a q = ⌈δ⁻¹⌉₊ := by
  have pq : (0:ℝ) < q := by exact_mod_cast h.pos
  have ha := (div_eq_iff pq.ne').mp h.frac
  have rel : (q:ℝ)-a = δ*q := by rw [ha]; ring
  have aa : a < q := by exact_mod_cast sub_pos.mp (rel.symm ▸ mul_pos pos pq : (0:ℝ) < (q:ℝ)-a)
  have pd : 0 < q-a := Nat.sub_pos_of_lt aa
  have eq : δ⁻¹ = (q:ℝ)/↑(q-a) := by
    rw [Nat.cast_sub aa.le,rel]
    field_simp
  have pp : (0:ℝ) < ↑(q-a) := by exact_mod_cast pd
  apply eq_of_forall_ge_iff
  intro t
  rw [inverse,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul pd,Nat.ceil_le,eq,div_le_iff₀ pp]
  have pc := h.pos
  rw [show q-1 < t*(q-a) ↔ q ≤ t*(q-a) by omega]
  exact_mod_cast Iff.rfl

def widthTest (d j w a q : ℕ) :=
  N d + 1 ≤ w ∧ 10*d^2 ≤ w ∧
  1000*d^3*(J d j (2*w)+10)*q + w*a ≤ w*q

def span (d a q : ℕ) :=
  let t := Nat.log 2 (8 * supportBase d ^ 80 * inverse a q ^ 2)+1
  2 ^ (insert t ((range t).filter fun j =>
    widthTest d (firstPrime d) (2^j) a q)).min' ⟨_,mem_insert_self ..⟩

theorem span_eq (d : ℕ) (pos : 0 < δ) (h : Full.Form a q u δ) :
    span d a q = Direct.width d δ := by
  have eq (w : ℕ) : widthTest d (firstPrime d) w a q = WidthTest d (firstPrime d) w δ :=
    propext (Direct.width_ok h _ _ _).symm
  simp only [span,Direct.width,Direct.logWidth,Direct.room,inverse_eq pos h,eq]

theorem halfSpan (d : ℕ) : span d 1 2 = Direct.width d (1/2) :=
  span_eq (u:=1) d (by norm_num) ⟨by decide,by decide,by decide,by norm_num⟩

end Reader

end
end LocalXII
