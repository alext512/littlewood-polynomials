import Sw.Toll
import Sw.Level

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

/-- Divisibility in the integral cyclotomic residue ring, with a polynomial witness. -/
def LocalDiv (d : ℕ) (F G : ℤ[X]) : Prop := ∃ T, phi d ∣ G - F*T

variable {F G H W : ℤ[X]} {d k n p : ℕ}

theorem LocalDiv.of_dvd (d : ℕ) (h : F ∣ G) : LocalDiv d F G := by
  obtain ⟨R,rfl⟩ := h
  exact ⟨R,by simp⟩

theorem LocalDiv.refl (d : ℕ) (F : ℤ[X]) : LocalDiv d F F :=
  .of_dvd _ (dvd_refl _)

theorem LocalDiv.vanish (h : phi d ∣ G) : LocalDiv d F G := ⟨0,by simpa⟩

theorem LocalDiv.trans (a : LocalDiv d F G) (b : LocalDiv d G H) : LocalDiv d F H := by
  obtain ⟨R,h⟩ := a
  obtain ⟨S,u⟩ := b
  refine ⟨R*S,?_⟩
  have v := dvd_add u (dvd_mul_of_dvd_left h S)
  rwa [sub_mul,mul_assoc,sub_add_sub_cancel] at v

theorem LocalDiv.add (a : LocalDiv d F G) (b : LocalDiv d F H) : LocalDiv d F (G+H) := by
  obtain ⟨R,h⟩ := a
  obtain ⟨S,u⟩ := b
  exact ⟨R+S,by rw [mul_add,add_sub_add_comm]; exact dvd_add h u⟩

theorem LocalDiv.sub (a : LocalDiv d F G) (b : LocalDiv d F H) : LocalDiv d F (G-H) := by
  obtain ⟨R,h⟩ := a
  obtain ⟨S,u⟩ := b
  exact ⟨R-S,by rw [mul_sub,sub_sub_sub_comm]; exact dvd_sub h u⟩

theorem LocalDiv.mul (a : LocalDiv d F G) (b : LocalDiv d H W) : LocalDiv d (F*H) (G*W) := by
  obtain ⟨R,h⟩ := a
  obtain ⟨S,u⟩ := b
  refine ⟨R*S,?_⟩
  convert dvd_add (dvd_mul_of_dvd_left h W) (dvd_mul_of_dvd_left u (F*R)) using 1
  ring

theorem LocalDiv.pow (a : LocalDiv d F G) (k : ℕ) : LocalDiv d (F^k) (G^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact .refl _ _
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem LocalDiv.right (a : LocalDiv d F G) (h : G ∣ H) : LocalDiv d F H :=
  a.trans (.of_dvd _ h)

theorem LocalDiv.cancel (a : LocalDiv d (F*G) (F*H)) (pd : 0 < d)
    (ne : ¬phi d ∣ F) : LocalDiv d G H := by
  obtain ⟨T,h⟩ := a
  refine ⟨T,?_⟩
  have hz := Complex.isPrimitiveRoot_exp d pd.ne'
  rw [point pd hz] at ne h ⊢
  rw [mul_assoc F G,←mul_sub,map_mul] at h
  exact (mul_eq_zero.mp h).resolve_left ne

theorem LocalDiv.multi {ι : Type*} {s : Finset ι} {f g : ι → ℤ[X]}
    (h : ∀ i ∈ s, LocalDiv d (f i) (g i)) :
    LocalDiv d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact .refl _ _
  | @insert x s hn ih =>
    rw [prod_insert hn,prod_insert hn]
    exact (h x (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem LocalDiv.prod {ι : Type*} {s : Finset ι} {f : ι → ℤ[X]} {g : ι → ℕ}
    (h : ∀ i ∈ s, LocalDiv d (f i) (G^g i)) :
    LocalDiv d (∏ i ∈ s, f i) (G^(∑ i ∈ s, g i)) := by
  rw [← prod_pow_eq_pow_sum]
  exact LocalDiv.multi h

end
end Shortest.Frequency
