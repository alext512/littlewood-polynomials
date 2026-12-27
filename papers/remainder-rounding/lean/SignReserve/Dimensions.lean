import SignReserve.Tickets
import SignReserve.Reserve
import SignReserve.Entry
import SignReserve.Box

namespace SignReserve
open Finset Polynomial
noncomputable section

def rhsBits (d n : ℕ) := n+n+entryBits d n

variable {d n q r b : ℕ} {L G : ℤ[X]} {S : Finset ℕ}

theorem long_J (hd : 0 < d) (long : 16*d^2*(J d q n+b+1) ≤ n) : J d q n ≤ n :=
  le_trans (by omega : J d q n ≤ J d q n+b+1)
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*d^2)).trans long)

theorem long_C (hd : 0 < d) (long : 16*d^2*(J d q n+b+1) ≤ n) : C0 d q ≤ n := by
  apply le_trans _ (long_J hd long)
  unfold J J0
  exact le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*d))
    ((Nat.le_mul_of_pos_right _ (by unfold M; omega : 0 < M d q)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+Nat.log 2 n)))

theorem Scale.limits (s : Scale d r q n) (long : 16*d^2*(J d q n+b+1) ≤ n) :
    width d q n ≤ n ∧ loss d (width d q n) ≤ n ∧ bound d (width d q n) ≤ n ∧
      (tickets d r q n).length ≤ n ∧ depth d q n ≤ Nat.log 2 n := by
  have hd := s.dim.trans_le s.size
  have t := (tickets_cost s).trans (long_J hd long)
  have f := (Nat.le_mul_of_pos_left _ hd).trans t
  have c := s.buffer.trans (long_C hd long)
  exact ⟨Nat.div_le_self _ _,by omega,by omega,f,s.deep⟩

theorem rhs_large (d n : ℕ) : entryBits d n ≤ rhsBits d n ∧ n ≤ rhsBits d n := by
  unfold rhsBits
  omega

theorem mass_bound {a : ZV G.natDegree} (g : GcdOf L d G) (h : Signed L d)
    (sub : S ⊆ range n) {f : ℕ → ℝ} (mass : ∑ i ∈ S, |f i| ≤ (n:ℝ))
    (eq : ∑ i ∈ S, f i • realCol (column G) i = toR a) (j : Fin G.natDegree) :
    |a j| ≤ 2^rhsBits d n := by
  have e := congrFun eq.symm j
  rw [sum_apply] at e
  have result : |toR a j| ≤ 2^rhsBits d n := by
    rw [e]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ S, |f i| * (2:ℝ)^entryBits d n := by
        apply sum_le_sum
        intro i hi
        rw [Pi.smul_apply,smul_eq_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (real_bound g h (mem_range.mp (sub hi)).le j) (abs_nonneg _)
      _ ≤ (2:ℝ)^(n+n) * 2^entryBits d n := by
        rw [← Finset.sum_mul]
        have le : (n:ℝ) ≤ 2^(n+n) := by
          exact_mod_cast (show n ≤ 2^(n+n) from le_trans (le_of_lt (show n < 2^n from n.lt_two_pow_self))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        exact mul_le_mul_of_nonneg_right (mass.trans le) (by positivity)
      _ = _ := by rw [← pow_add]; rfl
  unfold toR at result
  exact_mod_cast result

theorem box_bound {a : ZV G.natDegree} (g : GcdOf L d G) (h : Signed L d)
    (sub : S ⊆ range n) (box : Box (column G) S 1 (toR a)) (j : Fin G.natDegree) :
    |a j| ≤ 2^rhsBits d n := by
  obtain ⟨f,cap,eq⟩ := box
  refine mass_bound g h sub ?_ eq j
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) cap).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card sub).trans_eq (card_range n)

theorem light_bound {v : ZV G.natDegree} (g : GcdOf L d G) (h : Signed L d)
    (size : G.natDegree ≤ n) (light : Light (column G) n v) (j : Fin G.natDegree) :
    |v j| ≤ 2^rhsBits d n := by
  obtain ⟨f,cap,eq⟩ := light
  exact mass_bound g h (Finset.Subset.refl _) (cap.trans (by exact_mod_cast size)) eq j

end
end SignReserve
