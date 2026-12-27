import LocalXII.Smear
import LocalXII.Fringe

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d n b a m : ℕ} {L G : ℤ[X]} {x y : Vec G}

theorem ico_eq {A : Type} [AddCommMonoid A] (f : ℕ → A) (a m : ℕ) :
    ∑ i ∈ Ico a (a+m), f i = ∑ i ∈ range m, f (a+i) := by
  symm
  refine sum_bij (fun i _ => a+i) (fun i hi => ?_) (fun i _ j _ eq => Nat.add_left_cancel eq)
    (fun j hj => ?_) (fun _ _ => rfl)
  · dsimp only
    exact mem_Ico.mpr ⟨by omega,by have := mem_range.mp hi; omega⟩
  · obtain ⟨lo,hi⟩ := mem_Ico.mp hj
    exact ⟨j-a,mem_range.mpr (by omega),by dsimp only; omega⟩

theorem box_sum {ι : Type} [Fintype ι] {V : ℕ → ZV d} {S : Finset ℕ}
    {e : ι → ℝ} {Y : ι → RV d} {u : ℝ} (small : ∀ i, |e i| ≤ 1)
    (boxes : ∀ i, Box V S u (Y i)) :
    Box V S (Fintype.card ι * u) (∑ i, e i • Y i) := by
  choose f hf eq using boxes
  refine ⟨fun j => ∑ i, e i*f i j,fun j hj => ?_,?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have le (i : ι) (_ : i ∈ univ) : |e i * f i j| ≤ u := by
      rw [abs_mul]
      exact (mul_le_mul (small i) (hf i j hj) (abs_nonneg _) zero_le_one).trans (one_mul u).le
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum le
  · simp only [Finset.sum_smul,mul_smul]
    rw [sum_comm]
    simp only [← Finset.smul_sum,eq]

theorem spread (h : Signed L d) (g : GcdOf L d G) (room : 10*d^2 ≤ m)
    (f : Fringe G n b x) (side : b=a ∨ b=a+m) :
    Box (column G) (Ico a (a+m)) ((G.natDegree:ℝ)*unitCost d m) x := by
  obtain ⟨j,e,bound,rfl⟩ := f
  have boxes (i : Fin G.natDegree) :
      Box (column G) (Ico a (a+m)) (unitCost d m) (vec G (j i)) := by
    apply smear h g room
    have v := (bound i).2
    rcases side with rfl | rfl
    · exact Or.inl ⟨v.1,v.2.1⟩
    · exact Or.inr ⟨v.1,v.2.1⟩
  simpa only [Fintype.card_fin] using box_sum (fun i => (bound i).2.2.2) boxes

theorem spread_border (h : Signed L d) (g : GcdOf L d G) (room : 10*d^2 ≤ m)
    (f : Border G n b x) (side : b=a ∨ b=a+m) :
    Box (column G) (Ico a (a+m)) (2*G.natDegree*unitCost d m) x := by
  obtain ⟨z,w,hz,hw,rfl⟩ := f
  exact ((spread h g room hz side).add (spread h g room hw side)).weaken (by exact le_of_eq (by ring))

theorem local_box (h : Signed L d) (g : GcdOf L d G) {c : ℝ}
    (box : Box (column G) (Ico a (a+m)) c (slide G a x)) :
    Box (column G) (range m) c x := by
  obtain ⟨z,cap,eq⟩ := box
  refine ⟨fun i => z (a+i),fun i hi => cap _ (mem_Ico.mpr
    ⟨by omega,by have := mem_range.mp hi; omega⟩),?_⟩
  apply slide_left h g a
  change slide G a (∑ i ∈ range m, z (a+i) • vec G i) = _
  rw [map_sum]
  simp only [map_smul,slide_vec h g]
  rw [ico_eq] at eq
  exact eq

end
end LocalXII
