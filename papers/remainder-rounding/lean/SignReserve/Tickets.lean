import SignReserve.Placement
import SignReserve.Coefficients

namespace SignReserve
open Finset Polynomial

abbrev copies (d q _n : ℕ) := C0 d q

abbrev Ticket (d r q n : ℕ) := Slot d r q n × Fin (2*copies d q n)

/-- Exactly one label per physical copy, ordered independently of the targets. -/
def tickets (d r q n : ℕ) : List (Ticket d r q n) :=
  (List.finRange (depth d q n+1) ×ˢ
    ((none :: (List.finRange r).map some) ×ˢ List.finRange (width d q n))) ×ˢ
      List.finRange (2*copies d q n)

theorem tickets_all (d r q n : ℕ) : (tickets d r q n).toFinset = univ := by
  ext i
  obtain ⟨⟨u,a,k⟩,b⟩ := i
  cases a <;> simp [tickets]

theorem tickets_once (d r q n : ℕ) : (tickets d r q n).Nodup := by
  have hn : (none :: (List.finRange r).map some).Nodup := by
    exact List.nodup_cons.mpr ⟨by simp,(List.nodup_finRange r).map (Option.some_injective _)⟩
  exact ((List.nodup_finRange _).product (hn.product (List.nodup_finRange _))).product
    (List.nodup_finRange _)

variable {d n q r : ℕ}

theorem tickets_cost (s : Scale d r q n) : d*(tickets d r q n).length ≤ J d q n := by
  rw [← List.toFinset_card_of_nodup (tickets_once d r q n),tickets_all,card_univ,
    Fintype.card_prod,Fintype.card_fin]
  simp only [Slot,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
  calc
    _ = 2*d*C0 d q*((r+1)*width d q n)*(1+depth d q n) := by unfold copies; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ s.capacity.1)
      (Nat.add_le_add_left s.deep _)

/-- Enough room even for a second kernel rounding on every window. -/
theorem Scale.buffer (s : Scale d r q n) :
    bound d (width d q n)+loss d (width d q n) ≤ C0 d q := by
  have high : 2*(d+2)*W d + slack d ≤ N d := by
    calc
      _ ≤ (4*(d+1))*W d + slack d :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ = 20*(d+1)^3 := by unfold W slack; ring
      _ ≤ _ := Nat.mul_le_mul (by decide : 20 ≤ 32)
        (Nat.pow_le_pow_right (Nat.succ_pos d) (by decide : 3 ≤ 6))
  have a := Nat.mul_le_mul_left (2*(d+2)) s.short.le
  have b := Nat.mul_le_mul_left q high
  have c := Nat.le_mul_of_pos_left (slack d) s.prime.pos
  rw [mul_left_comm (2*(d+2)) q] at a
  rw [mul_add q] at b
  unfold bound loss C0 M
  nlinarith only [a,b,c,show 0 ≤ d^2 by omega,show 0 ≤ d by omega]

def ticketSite (d q : ℕ) (A : Fin r → Fin n) (i : Ticket d r q n) := site d q A i.1

def ticketBits (c : Slot d r q n → ℤ) (i : Ticket d r q n) :=
  digit (copies d q n) (c i.1) i.2

def prepare (w : ℕ → ℤ) (d q : ℕ) (B : Finset ℕ) (A : Fin r → Fin n) :=
  install w d n B (ticketSite d q A) (tickets d r q n)

def emit (T : Layout (Ticket d r q n)) (c : Slot d r q n → ℤ) :=
  T.sign (ticketBits c)

theorem ticket_sum (V : ℕ → ZV r) (A : Fin r → Fin n) (c : Slot d r q n → ℤ)
    (cap : ∀ i, |c i| ≤ (copies d q n : ℤ)) :
    ∑ i ∈ (tickets d r q n).toFinset, ticketBits c i • V (ticketSite d q A i) =
      (2:ℤ) • ∑ t, c t • V (site d q A t) := by
  rw [tickets_all,Fintype.sum_prod_type,Finset.smul_sum]
  apply sum_congr rfl
  intro t _
  simp only [ticketBits,ticketSite,← Finset.sum_smul,digit_total _ _ (cap t),mul_smul]

end SignReserve
