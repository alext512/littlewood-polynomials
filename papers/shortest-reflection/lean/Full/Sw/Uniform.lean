import Sw.Capacity

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

def tiles (m : ℕ) (w : Word) (j : ℕ) : ℤ := w (j/m)

variable {w : Word} {m i j p a c ρ n : ℕ}

theorem tiles_at (w : Word) (hj : j < m) (i : ℕ) :
    tiles m w (m*i+j) = w i := by
  rw [tiles,add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < m),Nat.div_eq_of_lt hj,zero_add]

theorem totals (m u : ℕ) : (∑ i ∈ range m, (i.choose u:ℤ)) = m.choose (u+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.choose_succ_succ, Nat.cast_add,add_comm]

theorem uniform_input (hp : Nat.Prime p) (e : m = p^(a+1))
    (l : ρ < m) (bal : ∑ i ∈ range p, w i = 0)
    (low : ∀ t < c, (p:ℤ) ∣ ∑ i ∈ range p, (i.choose t:ℤ)*w i) :
    Input p m c ρ (tiles m w) := by
  have he (j t : ℕ) (hj : j < m) :
      digit p m (tiles m w) j t = ∑ i ∈ range p, (i.choose t:ℤ)*w i := by
    simp only [digit,tiles_at w hj]
  refine ⟨fun j hj => by simpa only [tiles_at w hj] using bal,fun j hj t ht => ?_,?_⟩
  · rw [he _ _ hj]; exact low _ ht
  · intro u hu
    rw [sum_congr rfl fun j hj => congrArg (·*(j.choose u:ℤ)) (he j c (mem_range.mp hj)),
        ← mul_sum,totals]
    apply dvd_mul_of_dvd_right
    apply Int.ofNat_dvd.mpr
    rw [e,pow_succ']
    apply Rays.one_factor hp ⟨_,rfl⟩ (Nat.succ_pos _)
    rw [←pow_succ',←e]
    omega

theorem uniform_parity (hR : n%1847042 = 29791*c)
    (par : ∀ i < 31, w i%2 = raw c i) :
    ∀ x < 923521, tiles 29791 w x%2 = (Rays.size n 923521 x:ℤ)%2 := by
  intro x hx
  have d : x/29791 < 31 := by omega
  have z := site_parity hR (Nat.mod_lt x (by decide : 0 < 29791)) d
  rw [address,Nat.div_add_mod] at z
  exact (par _ d).trans z.symm

def mainBlock : Word := rot 20 Block14.seed
def mainList := tiles 29791 mainBlock

theorem main_pass : Block14.Pass 20 4 Block14.seed := Block14.decisive.2.2.2.1

theorem main_bound (i : ℕ) : |mainList i| ≤ 4 := by
  exact (main_pass.1.1 ((i/29791+20)%31) (by omega)).1

theorem main_input (l : ρ < 29791) : Input 31 29791 14 ρ mainList := by
  apply uniform_input (by decide) (a:=2) rfl l
  · rw [mainBlock,rot_sum]
    exact main_pass.2
  · exact Low.rotate main_pass.1.2 20 (by decide)

theorem main_parity (hR : n%1847042 = 29791*42) :
    ∀ i < 923521, mainList i%2 = (Rays.size n 923521 i:ℤ)%2 := by
  apply uniform_parity hR
  intro i hi
  change Block14.seed ((i+20)%31)%2 = _
  rw [(main_pass.1.1 _ (by omega)).2]
  unfold raw
  split_ifs <;> omega

end
end Shortest.Frequency
