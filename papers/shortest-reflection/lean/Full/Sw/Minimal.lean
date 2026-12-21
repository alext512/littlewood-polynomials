import Sw.Leading
import Sw.Sweep

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {d n L : ℕ} {a : Seq ℂ} {s : Finset ℕ} {μ m : ℕ → ℕ} {A : ℤ[X]}

theorem field_mono (h : ∀ i ∈ s, m i ≤ μ i) : fieldP s m ∣ fieldP s μ :=
  prod_dvd_prod_of_dvd _ _ fun i hi => pow_dvd_pow _ (h i hi)

theorem covered (hd : d ∈ orders L) :
    delta d ∣ ∏ e ∈ orders L, phi e := by
  have he := orders_mem.mp hd
  rw [delta,← prod_cyclotomic_eq_X_pow_sub_one he.1]
  apply prod_dvd_prod_of_subset
  intro i hi
  exact orders_mem.mpr ⟨Nat.pos_of_mem_divisors hi,
    (Nat.le_of_dvd he.1 (Nat.mem_divisors.mp hi).1).trans he.2⟩

theorem cover : (∏ j ∈ orders L, delta j) ∣ fieldP (orders L) (fun _ => L) := by
  unfold fieldP
  rw [prod_pow]
  convert prod_dvd_prod_of_dvd delta (fun _ => ∏ i ∈ orders L, phi i)
    (s:=orders L) (fun _ hj => covered hj) using 1
  rw [prod_const,orders_card]

structure Admits (s : Finset ℕ) (L : ℕ) (a : Seq ℂ) (m μ : ℕ → ℕ) : Prop where
  lower : ∀ j ∈ s, m j ≤ μ j
  upper : ∀ j ∈ s, μ j ≤ L
  kills : act (fieldP s μ) a = 0

def Tight (s : Finset ℕ) (L : ℕ) (a : Seq ℂ) (m μ : ℕ → ℕ) : Prop :=
  Admits s L a m μ ∧ ∀ ν, Admits s L a m ν → s.sum μ ≤ s.sum ν

theorem tight (hA : A.natDegree ≤ L) (unit : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (test : ∀ b, 0 < b → b ≤ L+1 → act (A.comp (X^b)) a = 0)
    (hm : ∀ j ∈ orders L, m j ≤ L) :
    ∃ μ, Tight (orders L) L a m μ := by
  classical
  let P := fun t => ∃ μ, Admits (orders L) L a m μ ∧ (orders L).sum μ = t
  have h : ∃ t, P t :=
    ⟨_,fun _ => L,⟨hm,fun _ _ => le_rfl,act_kill cover (vanish hA unit test)⟩,rfl⟩
  obtain ⟨μ,u,v⟩ := Nat.find_spec h
  refine ⟨μ,u,fun ν hv => ?_⟩
  rw [v]
  exact Nat.find_min' h ⟨ν,hv,rfl⟩

theorem Tight.drop (h : Tight s L a m μ) (hd : d ∈ s) (ne : m d < μ d)
    (ic : Integral (act (fieldP s m) a)) :
    let w := act (phi d ^ (μ d - 1)) (act (fieldP (s.erase d) μ) a)
    act (phi d) w = 0 ∧ w ≠ 0 ∧ Integral w := by
  let ν := Function.update μ d (μ d - 1)
  have no (i) (hi : i ∈ s.erase d) : ν i = μ i := Function.update_of_ne (mem_erase.mp hi).1 _ _
  have νd : ν d = μ d - 1 := Function.update_self ..
  have left (i) (hi : i ∈ s) : m i ≤ ν i := by
    by_cases q : i=d
    · subst i; rw [νd]; omega
    · rw [no _ (mem_erase.mpr ⟨q,hi⟩)]; exact h.1.lower _ hi
  have right (i) (hi : i ∈ s) : ν i ≤ L := by
    have e := h.1.upper i hi
    by_cases q : i=d
    · subst i; rw [νd]; omega
    · rw [no _ (mem_erase.mpr ⟨q,hi⟩)]; exact e
  have piece : fieldP s ν = phi d ^ (μ d - 1) * fieldP (s.erase d) μ := by
    unfold fieldP
    rw [← mul_prod_erase _ _ hd,νd]
    congr 1
    exact prod_congr rfl fun i hi => by rw [no _ hi]
  dsimp only
  rw [←act_mul (phi d ^ (μ d - 1)),←piece]
  refine ⟨?_,?_,?_⟩
  · rw [← act_mul, piece,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
    have t : fieldP s μ = phi d ^ μ d * fieldP (s.erase d) μ :=
      (mul_prod_erase s (fun i => phi i ^ μ i) hd).symm
    rw [← t,h.1.kills]
  · intro eq
    have e := h.2 ν ⟨left,right,eq⟩
    rw [← add_sum_erase _ _ hd,← add_sum_erase _ ν hd,νd,
      sum_congr (s₁:=s.erase d) rfl no] at e
    change μ d + (s.erase d).sum μ ≤ μ d - 1 + (s.erase d).sum μ at e
    omega
  · obtain ⟨Q,hQ⟩ := field_mono left
    rw [hQ,mul_comm,act_mul]
    exact ic.op Q

end
end Shortest.Frequency
