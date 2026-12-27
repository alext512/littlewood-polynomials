import LocalXII.Banks

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {a i w : ℕ} {σ : ℤ} {t r f z : Vec G}
theorem mat_port {ι : Type} (S : Finset ι) (seq : ι → ℕ) (weight : ι → ℝ)
    (c : Circle D G) (size : S.card ≤ n)
    (cut : ∀ i ∈ S, seq i ≤ n) (bd : ∀ i ∈ S, |weight i| ≤ 2^b)
    (scale : ∃ q : ℕ, 0 < q ∧ q ≤ 2^b ∧ ∀ i ∈ S, Whole q (weight i)) :
    Port (b+mapBits D n) (∑ i ∈ S, weight i • LocalXII.vec G (seq i)) := by
  obtain ⟨q,p,w,e⟩ := scale
  refine ⟨fun j => ?_,q,p,w.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right _ _)),fun j => ?_⟩
  · rw [Finset.sum_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    have cap (i) (hi : i ∈ S) :
        |(weight i • LocalXII.vec G (seq i)) j| ≤ 2^(b+D*Spec.digits n) := by
      have g := c.column (cut i hi) j.val
      rw [coeff_map] at g
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,pow_add]
      exact mul_le_mul (bd i hi) g (abs_nonneg _) (by positivity)
    apply (sum_le_sum cap).trans
    rw [sum_const,nsmul_eq_mul,mul_comm,mapBits,Nat.succ_mul,← add_assoc,pow_add (2:ℝ) (b + D * Spec.digits n)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (show (S.card:ℝ) ≤ 1 + 2*n by
      have : (S.card:ℝ) ≤ n := by exact_mod_cast size
      linarith).trans (digits_full n)
  rw [Finset.sum_apply]
  refine whole_sum _ _ (fun i hi => ?_)
  rw [Pi.smul_apply,smul_eq_mul]
  have z : Whole 1 (LocalXII.vec G (seq i) j) := integer _ _
  simpa only [Nat.mul_one] using (e i hi).mul z

theorem on_center (c : Circle D G) (cut : a ≤ n) :
    Port (mapBits D n) (center G a) := by
  simpa [center] using mat_port (b:=0) (range a) id (fun _ => 1) c
    (by simpa using cut)
    (fun _ h => (mem_range.mp h).le.trans cut) (fun _ _ => by norm_num)
    ⟨1,by decide,by decide,fun _ _ => ⟨1,by norm_num⟩⟩

theorem Port.action (p : Port b f) (c : Circle D G) (rank : D ≤ n)
    (s : ℕ → ℕ) (short : ∀ i < G.natDegree, s i ≤ n) :
    Port (b+mapBits D n) (LocalXII.action G s f) := by
  obtain ⟨q,pe,u,v⟩ := p.2
  have h : (Finset.univ : Finset (Fin G.natDegree)).card ≤ n := by
    rw [card_univ,Fintype.card_fin]; exact c.size.trans rank
  change Port _ (∑ i : Fin G.natDegree, f i • LocalXII.vec G (s i.val))
  exact mat_port (b:=b) (G:=G) univ (fun i : Fin G.natDegree => s i.val) f c h
    (fun i _ => short _ i.isLt) (fun i _ => p.1 i) ⟨q,pe,u,fun i _ => v i⟩

end Cost

end
end LocalXII
