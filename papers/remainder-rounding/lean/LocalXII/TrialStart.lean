import LocalXII.TwoMoments

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
attribute [local irreducible] Finset.univ Finset.range
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

variable {P : Batch → ℕ} {u v : ℕ}

def start (t i : ℕ) :=
  if i = 0 ∧ t < 2 then t*(height-1)
  else (height-1)*((37*t + 173*i + 7919) % 9823)/9823

theorem limit (t i : ℕ) :
    start t i = height-1 ∨ start t i + 4*171864 < height := by
  unfold start height
  split <;> omega

def seed (t i : ℕ) :=
  if i = 0 ∧ t < 2 then t*9823 else (37*t + 173*i + 7919) % 9823

theorem anchor_start (t i : ℕ) : start t i = (height-1)*seed t i/9823 := by
  unfold start seed
  split
  · rw [← mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 9823),mul_comm]
  · rfl

theorem large_steps {i j : ℕ} (h : i < j) :
    (height-1)*i/9823 + 4*171864 < (height-1)*j/9823 := by
  unfold height
  omega

theorem spaced (_ht : t < 48) (hi : i < t%3+1) (ha : a < t%3+1) (ne : i ≠ a) :
    start t i + 4*171864 < start t a ∨ start t a + 4*171864 < start t i := by
  have key : seed t i ≠ seed t a := by
    unfold seed
    have ia : i < 3 := by omega
    have aa : a < 3 := by omega
    clear hi ha _ht
    split_ifs
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have l : 173*i < 9823 := by omega
      have r : 173*a < 9823 := by omega
      intro e
      have g := Nat.ModEq.add_left_cancel' (37*t)
        (Nat.ModEq.add_right_cancel' 7919 (show (37*t+173*i+7919) ≡
          (37*t+173*a+7919) [MOD 9823] from e))
      exact ne (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 173) (g.eq_of_lt_of_lt l r))
  rw [anchor_start,anchor_start]
  exact (lt_or_gt_of_ne key).imp large_steps large_steps

theorem no_last (p : Layout P) : height-1 ∉ reserve P := by
  intro h
  rw [reserve,mem_image] at h
  obtain ⟨⟨⟨b,i⟩,j⟩,_,e⟩ := h
  let r := P b
  have sm : r ≤ 3906*500000 := p.small b
  have u : aim b.1 ≤ (2:ℤ)*13^30 := by
    unfold aim place
    refine mul_le_mul ?_ ?_ (by positivity) (by decide)
    · exact_mod_cast (show b.1.2.val ≤ 2 by omega)
    · exact pow_le_pow_right₀ (by decide) (by omega)
  have bd : (r:ℤ)*(i.val+1:ℤ) ≤ (3906*500000:ℤ)*11 :=
    mul_le_mul (by exact_mod_cast sm) (by omega) (by positivity) (by positivity)
  have nn : 0 ≤ (r:ℤ)*(i.val+1:ℤ) := by positivity
  change 4*(origin b.1+orient b.1*(r:ℤ)*(i.val+1:ℤ)).toNat+j.val=height-1 at e
  unfold height orient origin at e
  push_cast at e
  split at e <;> simp only [one_mul,neg_mul] at e <;> omega

theorem skipped (S : Finset ℕ) (u j : ℕ) (eq : S.card = u) :
    ∃ r : ℕ, r ≤ u ∧ j + 4*r ∉ S := by
  by_contra! h
  have sub : (range (u+1)).image (fun r => j+4*r) ⊆ S := by
    intro x e
    rw [mem_image] at e
    obtain ⟨v,hv,rfl⟩ := e
    exact h v (Nat.le_of_lt_succ (mem_range.mp hv))
  have inj : Function.Injective fun r : ℕ => j+4*r := by
    intro a b e
    dsimp at e
    omega
  have l := card_le_card sub
  rw [card_image_of_injective _ inj,card_range,eq] at l
  omega

theorem open_site (p : Layout P) (t i : ℕ) :
    ∃ r : ℕ, r ≤ 171864 ∧ start t i + 4*r ∉ reserve P :=
  skipped _ _ _ p.reserved.2

def chosen (p : Layout P) (t i : ℕ) := start t i + 4*Nat.find (open_site p t i)

theorem chosen_spec (p : Layout P) (t i : ℕ) :
    start t i ≤ chosen p t i ∧ chosen p t i ≤ start t i + 4*171864 ∧
    chosen p t i < height ∧ chosen p t i ∉ reserve P ∧
    ∀ r, start t i+4*r < chosen p t i → start t i+4*r ∈ reserve P := by
  have u := Nat.find_spec (open_site p t i)
  unfold chosen
  refine ⟨by omega,by omega,?_,u.2,?_⟩
  · rcases limit t i with e|e
    · have h := Nat.find_min' (open_site p t i) (m:=0)
        ⟨by decide,by simpa [e] using no_last p⟩
      unfold height at e ⊢
      omega
    · omega
  · intro r hr
    by_contra m
    exact Nat.find_min (open_site p t i) (m:=r) (by omega) ⟨by omega,m⟩

end Tracks

end Demo

end
end LocalXII
