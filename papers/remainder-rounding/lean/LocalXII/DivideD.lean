import LocalXII.TicketQ
import LocalXII.ColumnCut
import LocalXII.Closest

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
variable {P H L G T : ℤ[X]} {A B E : ℝ[X]} {n d D m' r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {bad : Option ℂ}

open Cost
def solveTicket (P G : ℤ[X]) (a : ℕ) : ℤ[X] :=
  let Z := mult P G
  pack P.natDegree fun i =>
    if h : i < P.natDegree then (Z.updateCol ⟨i,h⟩ (Cost.vec P a)).det / Z.det else 0

theorem solveTicket_eq {U : ℤ[X]} {a : ℕ} (hp : P.Monic) (ha : 0 < a)
    (deg : U.natDegree < P.natDegree) (d : P ∣ (a:ℤ[X]) - U * G) :
    solveTicket P G a = U := by
  ext i
  simp only [solveTicket,Compression.site]
  by_cases hi : i < P.natDegree
  · rw [if_pos hi,dif_pos hi,cramer_solution hp deg d]
    exact Int.mul_ediv_cancel_left _ (nonsingular hp d ha)
  · rw [if_neg hi,coeff_eq_zero_of_natDegree_lt (deg.trans_le (not_lt.mp hi))]

def ticketOf (s D : ℕ) (g : ℕ → ℕ) :=
  solveTicket (cyclotomic s ℤ) (generator g D s) (fee g D s)

theorem ticketOf_spec (hs : s ∈ Icc 1 D) (g : ℕ → ℕ) :
    ticket s D g (ticketOf s D g) := by
  obtain ⟨U,h⟩ := tickets hs g
  have sm : U.natDegree < (cyclotomic s ℤ).natDegree := by rw [natDegree_cyclotomic]; exact h.1
  unfold ticketOf
  rw [solveTicket_eq (cyclotomic.monic _ _) (fee_pos (mem_Icc.mp hs).1 _ _) sm h.2]
  exact h

def target (s D : ℕ) (g : ℕ → ℕ) (A : ℝ[X]) (bad : Option ℂ) :=
  pick s.totient (aim s D g A) (bad.map fun z : ℂ => z/(2*fee g D s))

theorem target_spec (hs : s ∈ Icc 1 D) (g : ℕ → ℕ) (A : ℝ[X]) (bad : Option ℂ) :
    Rounding s D g A bad (target s D g A bad) (ticketOf s D g) := by
  obtain ⟨hu,e,f⟩ := pick_spec (show (aim s D g A).natDegree < s.totient from
    rem_degree (mem_Icc.mp hs).1 _) (bad.map fun z : ℂ => z/(2*fee g D s))
  rw [radius_map] at e
  exact ⟨ticketOf_spec hs _,hu,e,f⟩

end Direct

end
end LocalXII
