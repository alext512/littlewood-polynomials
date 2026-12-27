import LocalXII.Span

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

/-- These are exactly the rows in D (3), with the simultaneous upper
bound on the input interval, including sites outside the interval of summation. -/
abbrev Form (G : ℤ[X]) := Vec G →ₗ[ℝ] ℝ
def Bounded (G : ℤ[X]) (n : ℕ) (u : Form G) := ∀ i < n, |u (vec G i)| ≤ 1

def Discrepancy (G : ℤ[X]) (n : ℕ) (W : ℕ → ℝ) (f : ℕ → ℤ) (M : ℝ) :=
  ∀ u : Form G, Bounded G n u → ∀ i j, i ≤ j → j ≤ n →
    |∑ k ∈ Ico i j, u (vec G k)*((f k:ℝ)-W k)| ≤ M

def Balance (G : ℤ[X]) (n l : ℕ) (W : ℕ → ℝ) (f : ℕ → ℤ) (M : ℝ) :=
  ∀ u : Form G, Bounded G n u → ∀ i ≤ l, |u (pref G (castZ f-W) i)| ≤ M

variable {L G : ℤ[X]} {n w l d q b : ℕ} {u : Form G} {x : Vec G} {M δ : ℝ}
    {f p : ℕ → ℤ} {W : ℕ → ℝ} {S : Finset ℕ}

theorem Balance.intervals (bal : Balance G n n W f M) :
    Discrepancy G n W f (M+M) := by
  intro u cap i j lo hi
  have eq : ∑ k ∈ Ico i j, u (vec G k)*((f k:ℝ)-W k) =
      u (pref G (castZ f-W) j) - u (pref G (castZ f-W) i) := by
    rw [show j = i+(j-i) by omega,ico_eq,pref_add,map_add,add_sub_cancel_left,seg,map_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl
  rw [eq]
  exact (abs_sub _ _).trans (add_le_add (bal u cap j hi) (bal u cap i (lo.trans hi)))

theorem Fringe.row (z : Fringe G n b x) (cap : Bounded G n u) :
    |u x| ≤ (G.natDegree:ℝ) := by
  obtain ⟨j,e,h,rfl⟩ := z
  rw [map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have each (i : Fin G.natDegree) (_ : i ∈ univ) : |u (e i • vec G (j i))| ≤ 1 := by
    rw [map_smul,smul_eq_mul,abs_mul]
    exact mul_le_one₀ (h i).2.2.2 (abs_nonneg _) (cap _ (h i).1)
  simpa using sum_le_sum each

theorem Border.row (z : Border G n b x) (cap : Bounded G n u) :
    |u x| ≤ 2*(G.natDegree:ℝ) := by
  obtain ⟨r,t,hr,ht,rfl⟩ := z
  rw [map_add,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hr.row cap) (ht.row cap))

theorem seg_bound (cap : Bounded G n u)
    (signs : ∀ i < l, Bit (f i)) (small : ∀ i < n, |W i| ≤ 1) (ln : l ≤ n)
    (a m : ℕ) (fit : a+m ≤ l) :
    |u (seg G a m (castZ f-W))| ≤ 2*(m:ℝ) := by
  rw [seg,map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have each (i : ℕ) (hi : i ∈ range m) :
      |u (((castZ f-W) (a+i)) • vec G (a+i))| ≤ 2 := by
    have ij : a+i < l := by have := mem_range.mp hi; omega
    rw [map_smul,smul_eq_mul,abs_mul,Pi.sub_apply]
    have hi' : |castZ f (a+i)| = 1 := by unfold castZ; exact_mod_cast (signs _ ij).abs
    refine (mul_le_of_le_one_right (abs_nonneg _) (cap _ (ij.trans_le ln))).trans ?_
    exact (abs_sub _ _).trans ((add_le_add hi'.le (small _ (ij.trans_le ln))).trans (by norm_num))
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm (m:ℝ)] using sum_le_sum each

end
end LocalXII
