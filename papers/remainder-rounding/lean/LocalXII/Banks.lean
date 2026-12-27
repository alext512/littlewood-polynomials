import LocalXII.PortQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {a i w : ℕ} {σ : ℤ} {t r f z : Vec G}
theorem Port.by_four (h : Port b f) (sz : |x| ≤ 4) (q : Whole 4 x) :
    Port (b+2) (x • f) := by
  obtain ⟨t,p,s,w⟩ := h.2
  refine ⟨?_,4*t,by positivity,?_,fun i => q.mul (w i)⟩
  · intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,pow_add,mul_comm (2^b)]
    exact mul_le_mul (by norm_num; exact sz) (h.1 _) (by positivity) (by positivity)
  rw [pow_add,mul_comm (2^b)]; exact Nat.mul_le_mul_left 4 s

theorem Port.doubled (h : Port b f) : Port (b+2) ((2:ℝ) • f) :=
  h.by_four (by norm_num [abs_le]) ⟨8,by norm_num⟩

theorem Port.half (h : Port b f) : Port (b+2) ((1/2:ℝ) • f) :=
  h.by_four (by norm_num [abs_le]) ⟨2,by norm_num⟩

theorem Port.quarter (h : Port b f) : Port (b+2) ((1/4:ℝ) • f) :=
  h.by_four (by norm_num [abs_le]) ⟨1,by norm_num⟩

theorem Port.unit (h : Port b f) (p : Bit σ) : Port (b+2) ((σ:ℝ) • f) :=
  h.by_four (by rcases p with rfl|rfl <;> norm_num) (integer _ _)

theorem Port.floor (p : Port b f) (c : ℝ) (lo : 0 ≤ c) (hi : c ≤ 1) :
    Port (b+1) (toR (fun i => ⌊f i+c⌋)) := by
  refine ⟨?_,1,by decide,one_le_pow₀ (by decide),fun i => integer 1 _⟩
  intro i
  change |(⌊f i+c⌋:ℝ)| ≤ _
  rw [pow_succ,abs_le]
  have bound : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  obtain ⟨l,r⟩ := abs_le.mp (p.1 i)
  constructor <;> linarith [Int.floor_le (f i+c),Int.lt_floor_add_one (f i+c)]

end Cost

end
end LocalXII
