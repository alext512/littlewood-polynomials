import LocalXII.Fold
import LocalXII.Row

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

/-- Reflect a function of the index. The extension requires no further calls
to the block algorithm on the right half. -/
def doubled (l : ℕ) (σ : ℤ) (f : ℕ → ℤ) (i : ℕ) :=
  if i < l then f i else σ*f (l+l-1-i)

variable {G L : ℤ[X]} {d l n : ℕ} {σ : ℤ} {f : ℕ → ℤ} {W : ℕ → ℝ} {M : ℝ}

theorem doubled_sym (unit : Bit σ) (f : ℕ → ℤ) (l : ℕ) :
    Sym (l+l) σ (doubled l σ f) := by
  intro i hi
  unfold doubled
  rw [show l+l-1-(l+l-1-i) = i by omega]
  by_cases lt : i < l
  · rw [if_pos lt,if_neg (by omega)]
  · rw [if_neg lt,if_pos (by omega),← mul_assoc,unit.sq,one_mul]

theorem doubled_bits (unit : Bit σ) (bits : ∀ i < l, Bit (f i)) :
    ∀ i < l+l, Bit (doubled l σ f i) := by
  intro i hi
  unfold doubled
  split
  next lt => exact bits _ lt
  exact unit.mul (bits _ (by omega))

theorem Sym.cast (sym : Sym n σ f) : Sym n (σ:ℝ) (castZ f) := by
  intro i hi
  simp only [castZ,sym i hi,Int.cast_mul]

theorem Sym.sub {s : ℝ} {U V : ℕ → ℝ} (a : Sym n s U) (b : Sym n s V) :
    Sym n s (U-V) := by
  exact fun i hi => by rw [Pi.sub_apply,Pi.sub_apply,a i hi,b i hi,mul_sub]

theorem first_half (G : ℤ[X]) (σ : ℤ) (f : ℕ → ℤ) {i : ℕ} (hi : i ≤ l) :
    pref G (castZ (doubled l σ f)) i = pref G (castZ f) i :=
  sum_congr rfl fun j hj => by
    simp only [castZ,doubled,if_pos ((mem_range.mp hj).trans_le hi)]

theorem Bounded.reversed (h : Signed L d) (g : GcdOf L d G) (size : G.natDegree ≤ n)
    {u : Form G} (cap : Bounded G n u) (unit : Bit σ) :
    Bounded G n (u.comp (turn G n σ)) := by
  intro i hi
  have us : |(σ:ℝ)| = 1 := by exact_mod_cast unit.abs
  rw [LinearMap.comp_apply,turn,LinearMap.smul_apply,mirror_vec h g size hi,
    map_smul,smul_eq_mul,abs_mul,us,one_mul]
  exact cap _ (by omega)

theorem tail_balance (h : Signed L d) (g : GcdOf L d G) (size : G.natDegree ≤ l+l)
    (unit : Bit σ) (sym : Sym (l+l) (σ:ℝ) W)
    (total : pref G (castZ (doubled l σ f)) (l+l) = pref G W (l+l))
    (bal : Balance G (l+l) l W f M) :
    Balance G (l+l) (l+l) W (doubled l σ f) M := by
  let e := castZ (doubled l σ f) - W
  have head (u : Form G) (cap : Bounded G (l+l) u) (i : ℕ) (hi : i ≤ l) :
      |u (pref G e i)| ≤ M := by
    unfold e
    rw [pref_sub,first_half _ _ _ hi,← pref_sub]
    exact bal u cap i hi
  intro u cap i hi
  by_cases left : i ≤ l
  · exact head u cap i left
  let b := l+l-i
  have rule := reflected_pref h g size e σ ((doubled_sym unit f l).cast.sub sym)
    b (by unfold b; omega)
  have no : pref G e (l+l) = 0 := by unfold e; rw [pref_sub,total,sub_self]
  rw [no,show l+l-b = i by unfold b; omega] at rule
  have eq : pref G e i = -(turn G (l+l) σ (pref G e b)) := eq_neg_of_add_eq_zero_left rule.symm
  change |u (pref G e i)| ≤ M
  rw [eq,map_neg,abs_neg]
  exact head _ (Bounded.reversed h g size cap unit) b (by unfold b; omega)

end
end LocalXII
