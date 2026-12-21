import Sw.SmallPulse
import Sw.EvenMatch
import Sw.OutsidePay

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
variable {s : Frame} {W L K : ℕ}
variable {pay : Tag → ℕ} {a₁ a₂ : ℕ → ℕ} {I : Finset Tag}

structure SiteTerm (s : Frame) (v : Tag) (r n d : ℕ) (u : ℕ → ℕ) (A : ℤ[X]) where
  Z : ℤ[X]
  cost : ℤ
  positive : 0 < cost
  len : Z.natDegree < n
  flat : ∀ i, (d:ℤ)*|Z.coeff i| ≤ cost*(u i:ℤ)
  base : Alone s v r Z
  hit : factor v ^ s.count v ∣ Z-C cost*A

theorem SiteTerm.join (U : SiteTerm s v r n d a₁ A) (V : SiteTerm s w r n d a₂ A)
    (hv : v ∈ s.tests) (hw : w ∈ s.tests) (ne : v ≠ w)
    (sum : ∀ i, a₁ i+a₂ i ≤ pay v+pay w) :
    Nonempty (Portion s r n d {v,w} pay A) := by
  let Z := C U.cost*V.Z + C V.cost*U.Z
  refine ⟨⟨Z,U.cost*V.cost,mul_pos U.positive V.positive,?_,?_,?_,?_,?_⟩⟩
  · have l (k : ℤ) (F : ℤ[X]) (h : F.natDegree < n) :
        (C k*F).natDegree < n :=
      natDegree_mul_le.trans_lt (by rwa [natDegree_C,zero_add])
    exact (natDegree_add_le ..).trans_lt (max_lt (l _ _ V.len) (l _ _ U.len))
  · intro j
    rw [sum_pair ne]
    unfold Z
    rw [coeff_add,coeff_C_mul,coeff_C_mul]
    exact (peak_join U.positive V.positive (U.flat j) (V.flat j)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast sum j) (mul_pos U.positive V.positive).le)
  · exact dvd_add (dvd_mul_of_dvd_right V.base.first _) (dvd_mul_of_dvd_right U.base.first _)
  · intro t h e
    simp only [mem_insert,mem_singleton,not_or] at e
    exact dvd_add (dvd_mul_of_dvd_right (V.base.others _ h e.2) _)
      (dvd_mul_of_dvd_right (U.base.others _ h e.1) _)
  · intro t h
    simp only [mem_insert,mem_singleton] at h
    unfold Z
    rw [map_mul]
    rcases h with rfl|rfl
    · convert dvd_add (dvd_mul_of_dvd_right (V.base.others _ hv ne) (C U.cost))
        (dvd_mul_of_dvd_right U.hit (C V.cost)) using 1
      ring
    convert dvd_add (dvd_mul_of_dvd_right V.hit (C U.cost))
      (dvd_mul_of_dvd_right (U.base.others _ hw ne.symm) (C V.cost)) using 1
    ring

theorem extend_terms {J : Finset Tag} (initial : Nonempty (Portion s r n d I pay A))
    (ok : I ⊆ s.tests) (sub : J ⊆ s.tests)
    (f : ∀ v ∈ J, v ∉ I → Nonempty (Term s v r n d (pay v) A)) :
    Nonempty (Portion s r n d (J ∪ I) pay A) := by
  induction J using Finset.induction_on with
  | empty => rwa [empty_union]
  | @insert v J ne ih =>
    have p : J ⊆ s.tests := fun _ h => sub (mem_insert_of_mem h)
    have h := ih p (fun _ hw => f _ (mem_insert_of_mem hw))
    rw [insert_union]
    by_cases q : v ∈ I
    · rwa [insert_eq_of_mem (mem_union_right _ q)]
    obtain ⟨B⟩ := h
    obtain ⟨V⟩ := f v (mem_insert_self ..) q
    exact B.insert (union_subset p ok) (sub (mem_insert_self ..)) (by simp [ne,q]) V

theorem two_sites (hv : v ∈ s.fresh)
    (h : Nonempty (SiteTerm s v r n d a₁ A)) (g : Nonempty (SiteTerm s s.endTag r n d a₂ A))
    (ok : ∀ i, a₁ i + a₂ i ≤ pay v + pay s.endTag)
    (f : ∀ w ∈ s.fresh.erase v, Nonempty (Term s w r n d (pay w) A)) :
    Nonempty (Portion s r n d s.flex pay A) := by
  obtain ⟨U⟩ := h
  obtain ⟨V⟩ := g
  obtain ⟨ne,k⟩ := s.get_fresh _ hv
  have sub : s.flex ⊆ s.tests := filter_subset ..
  have j := U.join V (sub k) s.end_mem ne ok
  have p : ({v,s.endTag}:Finset Tag) ⊆ s.flex := by
    intro w hw; simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact k
    exact s.end_free
  have a := extend_terms j (Subset.trans p sub) sub (by
    intro t ht hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact f t (mem_erase.mpr ⟨hn.1,mem_erase.mpr ⟨hn.2,ht⟩⟩))
  rwa [union_eq_left.mpr p] at a

end Little

end
end Shortest.Frequency
