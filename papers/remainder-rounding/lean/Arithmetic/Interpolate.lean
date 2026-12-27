import Arithmetic.Windows

/-! Interpolation of arbitrary compatible real errors at one order. The
window is applied after annihilation, so the cost is inversely proportional
to the available length, regardless of the previous moments. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {z w : ℂ} {n m k b d D H : ℕ} {a E : ℝ} {s : Finset ℕ}

theorem packet_for_list (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hs : s ⊆ Icc 1 D) (hne : d ∉ s) (f : ℕ → ℕ) (hf : ∀ i ∈ s, f i ≤ H) :
    ∏ i ∈ s, cyclotomic i ℂ ^ f i ∣ packet z d D H := by
  refine dvd_trans ?_ (prod_dvd_prod_of_subset s (Icc 1 D)
    (fun i => window z (d*i) ^ H) hs)
  apply prod_dvd_prod_of_dvd
  intro i hi
  have hw := window_cyclo hd hz (mem_Icc.mp (hs hi)).1 (show d ≠ i by
    rintro rfl; exact hne hi)
  exact (pow_dvd_pow_of_dvd hw _).trans (pow_dvd_pow _ (hf i hi))

theorem packet_for_pad (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hd : d ∈ extra m k) (hne : d ∉ s)
    (hz : IsPrimitiveRoot z d) :
    (pad m k s).map toC ∣ packet z d (m^5) (k+1) := by
  have hg := hm.1
  let f := fun i => if i = 1 then k else mult m k i + 1
  have he : insert 1 s ⊆ Icc 1 (m^5) := by
    apply insert_subset
    · exact mem_Icc.mpr ⟨le_rfl,one_le_pow₀ (by omega)⟩
    · exact size_sub hg hm.2.1 hk ht
  have hd' := powers_primePow hd
  have hn : d ∉ insert 1 s := by simp [hd'.ne_one,hne]
  have hf : ∀ i ∈ insert 1 s, f i ≤ k+1 := by
    intro i _
    unfold f
    split <;> have := mult_le m k i <;> omega
  have h1 : 1 ∉ s := fun hi => (powers_primePow (ht hi)).ne_one rfl
  have hw := packet_for_list hd'.pos hz he hn f hf
  rw [prod_insert h1,cyclotomic_one,show f 1 = k by simp [f]] at hw
  rw [pad_eq hm hk ha hs ht,productPoly]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,
    Polynomial.map_one,Polynomial.map_prod,map_cyclotomic]
  have hx : (∏ i ∈ s, cyclotomic i ℂ ^ f i) =
      ∏ i ∈ s, cyclotomic i ℂ ^ (mult m k i + 1) := by
    exact prod_congr rfl fun i hi => by rw [show f i = mult m k i + 1 by simp [f,(powers_primePow (ht hi)).ne_one]]
  rwa [hx] at hw

theorem packet_for_top (hm : Room m) (hk : k ≤ cap m) (hs : s ⊆ extra m k) :
    (productPoly m k s).map toC ∣ packet 1 1 (m^5) (k+1) := by
  simp only [productPoly,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic]
  exact packet_for_list (by decide : 0 < 1) IsPrimitiveRoot.one
    (size_sub hm.1 hm.2.1 hk hs) (fun hi => (powers_primePow (hs hi)).ne_one rfl)
    (fun i => mult m k i+1) (fun i _ => Nat.succ_le_succ (mult_le m k i))

def interpolateC (d D H b : ℕ) (A : ℂ[X]) : ℂ[X] :=
  ∑ z ∈ primitiveRoots d ℂ, C (eval z A) * (packet z d D H * window z b)

theorem interpolate_congr (hd : 0 < d) (hD : d ≤ D) (hh : 0 < H) (hb : 0 < b)
    (A : ℂ[X]) : cyclotomic d ℂ ∣ interpolateC d D H b A - A := by
  apply cyclo_dvd_values hd
  intro z hz
  rw [eval_sub,sub_eq_zero,interpolateC,eval_finset_sum,
    sum_eq_single_of_mem z ((mem_primitiveRoots hd).mpr hz)]
  · rw [eval_mul,eval_C,eval_mul,packet_at hd hz,window_at (hz.ne_zero hd.ne') hb,one_mul,mul_one]
  · intro w hw hne
    have hp := packet_off hd ((mem_primitiveRoots hd).mp hw) (mem_Icc.mpr ⟨hd,hD⟩) hz
      hne.symm H
    have e : eval z (packet w d D H) = 0 :=
      dvd_iff_isRoot.mp ((dvd_pow_self _ hh.ne').trans hp)
    rw [eval_mul,eval_mul,e,zero_mul,mul_zero]

theorem interpolate_degree (hd : 0 < d) (hD : d ≤ D) (hb : 0 < b)
    (H : ℕ) (A : ℂ[X]) :
    (interpolateC d D H b A).natDegree ≤ D * (H * (D*D)) + b := by
  apply natDegree_sum_le_of_forall_le
  intro z hz
  have hr := (mem_primitiveRoots hd).mp hz
  exact (natDegree_C_mul_le _ _).trans
    (((packet_control hd hD hr H).mul (window_control (primitive_norm hd hr) hb)).degree)

theorem interpolate_bound (hd : 0 < d) (hD : d ≤ D) (hb : 0 < b)
    (H : ℕ) (A : ℂ[X]) (hE : 0 ≤ E) (he : ∀ z, IsPrimitiveRoot z d → ‖eval z A‖ ≤ E) :
    CoeffBound (interpolateC d D H b A) (d * (E / b)) := by
  refine CoeffBound.mono (CoeffBound.sum _ _ (c := E / b) ?_) ?_
  · intro z hz
    have hr := (mem_primitiveRoots hd).mp hz
    have hc := (packet_control hd hD hr H).coeff _ _ (window_coeff (primitive_norm hd hr) hb)
    rw [one_mul] at hc
    exact (hc.scale _).mono (by rw [div_eq_mul_inv]; gcongr; exact he z hr)
  · rw [Complex.card_primitiveRoots]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le d) (by positivity)

theorem interpolate_real {P A : ℝ[X]} (hd : 0 < d) (hD : d ≤ D) (hb : 0 < b)
    (hh : 0 < H) (hE : 0 ≤ E)
    (he : ∀ z, IsPrimitiveRoot z d → ‖eval z (A.map rC)‖ ≤ E)
    (hp : ∀ z, IsPrimitiveRoot z d → P.map rC ∣ packet z d D H) :
    ∃ B : ℝ[X], B.natDegree ≤ D*(H*(D*D))+b ∧
      (∀ j, |B.coeff j| ≤ d * (E / b)) ∧ P ∣ B ∧ cyclotomic d ℝ ∣ B-A := by
  refine ⟨project (interpolateC d D H b (A.map rC)),
    (project_degree _).trans (interpolate_degree hd hD hb H _),
    (interpolate_bound hd hD hb H _ hE he).project,project_dvd ?_,project_congr ?_⟩
  · apply dvd_sum
    intro z hz
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (hp z ((mem_primitiveRoots hd).mp hz)) _) _
  · rw [map_cyclotomic]
    exact interpolate_congr hd hD hh hb _

end
end Arithmetic
