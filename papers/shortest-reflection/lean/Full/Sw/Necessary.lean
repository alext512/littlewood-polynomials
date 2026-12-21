import Sw.LemmaSix
import Sw.Prescribe

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve Reflection Grid31
set_option exponentiation.threshold 1200000
variable {n h i j s r ρ : ℕ} {f z u : Word} {σ : ℤ} {E : Finset ℕ}

theorem written_input (hp : 0 < h) (lim : h ≤ 23)
    (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (sg : Signs (h*large) f) (o : Vanishes (h*large) (wide_order s ρ) f) :
    ∃ z, Design h s ρ z ∧ Writes (h*large) f z := by
  have b := bounded_product lim
  obtain ⟨z,k⟩ := thirty_one q st l (cap_length b (near_floor lim).1) sg o
  have a := residue_product large_window h
  have v (x : ℕ) (hx : x < 923521) :
      |z x| ≤ (cap h:ℤ) ∧ z x % 2 = (Rays.size (h*large) 923521 x:ℤ)%2 := by
    have j : x%29791 < 29791 := by omega
    have i : x/29791 < 31 := by omega
    have y := piece_cap k sg (D:=scale31) rfl b a j i
    rw [←site_parity a j i, piece,address,Nat.div_add_mod] at y
    exact y
  exact ⟨_,⟨hp,q,st,l,⟨k.balance,k.low,k.final⟩,fun i hi => (v i hi).2,
    fun i hi => (v i hi).1⟩,fun i _ => Profile.site _ _ k i⟩

theorem Writes.primitive (w : Writes n f z) (t : Input 31 29791 s ρ z)
    (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    {ζ : ℂ} (root : IsPrimitiveRoot ζ 923521) :
    ∃ y ∈ Algebra.adjoin ℤ ({ζ}:Set ℂ),
      aeval ζ (poly 923521 (Reflection.weight n 923521 f)) =
      (1-ζ)^(wide_order s ρ + ∑ i ∈ Icc 1 3, (923521/31^i-1)*(31^i).totient)*y := by
  rw [valuation_54]
  have b (j : ℕ) (hj : j < 29791) :
      ∑ i ∈ range 31, Reflection.weight n 923521 f (29791*i+j) = 0 := by
    rw [sum_congr rfl fun i hi => w (29791*i+j) (address_lt hj (mem_range.mp hi)),
        ←mul_sum,t.balance j hj,mul_zero]
  exact (lemma_six q (by omega) l _ b root).mpr ⟨z,t,w⟩

theorem Writes.partner (w : Writes (h*large) f z) (hp : 0 < h)
    (p : Signed (h*large) σ f) : FaceLaw h σ z := by
  intro i hi
  have a := (positive_length hp).2.2
  have l : (h*large-1-i)%923521 < 923521 := Nat.mod_lt _ (by decide)
  have e := p.weights hi l (by unfold Nat.ModEq; omega)
  rw [w _ l,w _ hi,mul_left_comm σ] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (by decide : (31:ℤ) ≠ 0)) e

theorem partner_value (a : 923521 ≤ n) (p : 29791 ∣ n)
    (hj : j < 29791) (hi : i < 31) :
    (n-1-address j i)%923521 = address (29791-1-j) ((n/29791-1-i)%31) := by
  unfold address
  have b := Nat.mod_eq_zero_of_dvd p
  omega

theorem mirror_blocks (hp : 0 < h) :
    FaceLaw h σ z ↔ ∀ j < 29791, ∀ i < 31,
      piece z (29791-1-j) ((h*large/29791-1-i)%31) = σ*piece z j i := by
  have d : 29791 ∣ h*large := by
    have t := residue_product large_window h
    apply Nat.dvd_of_mod_eq_zero
    rw [←Nat.mod_mod_of_dvd _ (by decide : 29791 ∣ 1847042),t,Nat.mul_mod_right]
  have b := (positive_length hp).2.2
  constructor
  · intro p j hj i hi
    rw [piece,piece,←partner_value b d hj hi]
    exact p _ (address_lt hj hi)
  intro p t ht
  have hj : t%29791 < 29791 := by omega
  have hi : t/29791 < 31 := by omega
  have g := p _ hj _ hi
  rw [piece,piece,←partner_value b d hj hi,address,Nat.div_add_mod] at g
  exact g

end
end Shortest.Frequency
