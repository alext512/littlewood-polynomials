import LocalXII.FullQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {a i w : ℕ} {σ : ℤ} {t r f z : Vec G}
/-- A magnitude exponent and a shared denominator exponent for a cut vector. -/
def Port (b : ℕ) {G : ℤ[X]} (f : Vec G) : Prop :=
  (∀ i, |f i| ≤ 2^b) ∧ ∃ q : ℕ, 0 < q ∧ q ≤ 2^b ∧ ∀ i, Whole q (f i)

theorem port_in (h : SignReserve.Short b f) : Port b f :=
  ⟨h.bound,unpack h⟩

theorem Port.out (h : Port b f) : SignReserve.Short (b+b) f := by
  obtain ⟨_,p,u,w⟩ := h.2
  exact written p u h.1 w

theorem Port.mono (h : Port b f) (le : b ≤ u) : Port u f := by
  obtain ⟨q,p,s,w⟩ := h.2
  exact ⟨fun i => (h.1 i).trans (cheaper le),q,p,
    s.trans (Nat.pow_le_pow_right (by decide) le),w⟩

theorem port_zero (G : ℤ[X]) (b : ℕ) : Port b (0 : Vec G) :=
  ⟨fun i => by simp,1,by decide,one_le_pow₀ (by decide),fun _ => whole_zero _⟩

theorem Port.add (p : Port u f) (q : Port v r) : Port (u+v+1) (f+r) := by
  obtain ⟨a,pa,sa,ha⟩ := p.2
  obtain ⟨b,pb,sb,hb⟩ := q.2
  refine ⟨fun i => cost_add ((p.1 i).trans (cheaper (by omega : u ≤ u+v)))
    ((q.1 i).trans (cheaper (by omega))),a*b,Nat.mul_pos pa pb,?_,
    fun i => ((ha i).offset _).add ((hb i).dilate _)⟩
  rw [pow_succ,pow_add]
  exact (Nat.mul_le_mul sa sb).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem Port.neg (h : Port b f) : Port b (-f) := by
  obtain ⟨q,p,s,z⟩ := h.2
  refine ⟨fun i => by simpa using h.1 i,q,p,s,fun i => ?_⟩
  simpa using (whole_zero q).sub (z i)

theorem Port.sub (p : Port u f) (q : Port v r) : Port (u+v+1) (f-r) := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

end Cost

end
end LocalXII
