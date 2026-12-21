import Arithmetic.BitsBound
import Arithmetic.Necessity

/-! A finite search on integer polynomials, with the single zero
representative for an empty list. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

abbrev Digits (t h : ℕ) := Fin t → Fin (2*h+1)

def decode {t h : ℕ} (u : Digits t h) : ℤ[X] :=
  wordPoly ℤ t fun i => if hi : i < t then (u ⟨i,hi⟩).val - (h:ℤ) else 0

def classList (n : ℕ) (P V : ℤ[X]) : Finset ℤ[X] :=
  univ.image (decode (t := V.natDegree) (h := integerHeight n (P*V).natDegree))

variable {m n k t h : ℕ} {a c : ℝ} {P V G : ℤ[X]} {s : Finset ℕ} {r : Bool}

theorem decode_degree (u : Digits t h) : (decode u).degree < (t:WithBot ℕ) := by
  by_cases ht : t = 0
  · simp [ht,decode,wordPoly]
  exact degree_le_natDegree.trans_lt (by
    have hh : (decode u).natDegree < t := (word_degree _ _).trans_lt (by omega)
    exact_mod_cast hh)

theorem classList_degree (hG : G ∈ classList n P V) : G.degree < (V.natDegree:WithBot ℕ) := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hG
  exact decode_degree u

theorem classList_one (n : ℕ) (P : ℤ[X]) : classList n P 1 = {0} := by
  ext G
  rw [classList,mem_image,mem_singleton,natDegree_one]
  constructor
  · rintro ⟨u,_,rfl⟩
    simp [decode,wordPoly]
  · rintro rfl
    exact ⟨Fin.elim0,mem_univ _,by simp [decode,wordPoly]⟩

theorem reduced_in_classList (hv : V.Monic)
    (hh : ∀ i, ((G %ₘ V).coeff i).natAbs ≤ integerHeight n (P*V).natDegree) :
    G %ₘ V ∈ classList n P V := by
  let t := V.natDegree
  let h := integerHeight n (P*V).natDegree
  let Q := G %ₘ V
  have he (i : ℕ) : (Q.coeff i).natAbs ≤ h := hh i
  let u : Digits t h := fun j => ⟨(Q.coeff j + h).toNat,by have := he j; omega⟩
  refine mem_image.mpr ⟨u,mem_univ _,?_⟩
  ext i
  by_cases hi : i < t
  · rw [decode,word_coeff _ hi,dif_pos hi]
    change ((Q.coeff i + h).toNat:ℤ) - h = Q.coeff i
    have := he i
    omega
  have ht := le_of_not_gt hi
  have hd : Q.degree < (t:WithBot ℕ) := by
    unfold Q t
    rw [← degree_eq_natDegree hv.ne_zero]
    exact degree_modByMonic_lt _ hv
  exact ((degree_lt_iff_coeff_zero _ _).mp (decode_degree u) i ht).trans
    ((degree_lt_iff_coeff_zero _ _).mp hd i ht).symm

theorem pad_unit (hm : 0 < m) (hk : k ≤ 2*block m) (hs : ∀ i ∈ s, 0 < i) :
    UnitRoots ((orderPoly m k * listPoly s).map toC) := by
  rw [Polynomial.map_mul]
  apply (order_unit hm hk).mul
  simp only [listPoly,Polynomial.map_prod,map_cyclotomic]
  exact UnitRoots.prod _ _ fun i hi => unit_cyclo (hs i hi)

theorem Success.reduced (hG : Success m n k r a c G) :
    Success m n k r a c (G %ₘ listPoly (retained m k a)) := by
  apply hG.replace
  rw [modByMonic_eq_sub_mul_div _ (list_monic _),sub_sub_cancel]
  exact dvd_mul_right _ _

theorem Success.bounded (hG : Success m n k r a c G) (hm : 0 < m) (hn : InBlock m n)
    (hc : c ≤ 1) :
    G %ₘ listPoly (retained m k a) ∈ classList n (orderPoly m k) (listPoly (retained m k a)) := by
  have hk := (hG.strict_order hn.pos).le.trans hn.2.le
  exact reduced_in_classList (list_monic _) (hG.2.2.height hc (order_monic hm hk)
    (list_monic _) (pad_unit hm hk (fun _ hd => (powers_primePow hd).pos)))

theorem finite_classes (hm : 0 < m) (hn : InBlock m n) (hc : c ≤ 1) :
    Box m n k r a c ↔ ∃ G ∈ classList n (orderPoly m k) (listPoly (retained m k a)),
      Success m n k r a c G := by
  constructor
  · rintro ⟨G,hG⟩
    exact ⟨_,hG.bounded hm hn hc,hG.reduced⟩
  · rintro ⟨G,_,hG⟩
    exact ⟨G,hG⟩

end
end Arithmetic
