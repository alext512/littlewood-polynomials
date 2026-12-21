import Sw.PoleIntegral

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

theorem match_top (hd : d ∈ s) (h : Tight s L a m μ)
    (live : m d < μ d) (same : act (fieldP s m) (a-u) = 0) :
    top d (μ d-1) (fieldP (s.erase d) μ) a = top d (μ d-1) (fieldP (s.erase d) μ) u := by
  have g : fieldP s m ∣ phi d^(μ d-1)*fieldP (s.erase d) μ := by
    conv_lhs => rw [fieldP,←mul_prod_erase s _ hd]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (field_mono (fun _ hi =>
      h.1.lower _ (mem_erase.mp hi).2))
  have eq := act_kill g same
  rwa [act_minus,act_mul,act_mul,sub_eq_zero] at eq

theorem paper_22_76 (r : Neighbor.Grid L k q n G a μ)
    (hd : d ∈ orders L) (live : base k q d < μ d)
    (same : act (fieldP (orders L) (base k q)) (a-u) = 0) :
    let b := μ d-1
    let s := (orders L).erase d
    let F := fieldP s μ
    ∃ B : ℤ[X], ∀ z, IsPrimitiveRoot z d →
      (X-C z)*deleted d b F z = cast (fieldP (orders L) μ) ∧
      aeval jump (deleted d b F z) u 0 = aeval z B ∧ aeval z B ≠ 0 ∧
      aeval z B = z^b * leading d b s μ a z * slope d z^(μ d) *
        ∏ e ∈ s, aeval z (phi e) ^ μ e := by
  intro b s F
  have pd := (orders_mem.mp hd).1
  have hs : ∀ i ∈ s, 0 < i ∧ i ≠ d :=
    fun i hi => ⟨(orders_mem.mp (mem_erase.mp hi).2).1,(mem_erase.mp hi).1⟩
  have eq : top d b F a = top d b F u := match_top hd r.tight live same
  obtain ⟨kill,hit,whole⟩ := r.tight.drop hd live r.ic
  obtain ⟨B,hB⟩ := integral_deleted d b F (u:=a) whole
  have eb : b+1 = μ d := by unfold b; omega
  refine ⟨B,fun z hz => ⟨?_,?_,?_,?_⟩⟩
  · rw [deleted_id pd hz,eb]
    exact congrArg cast (mul_prod_erase _ (fun i => phi i^μ i) hd)
  · rw [←hB,deleted_run,deleted_run,eq]
  · have g := read_top (v:=top d b F a) pd hz kill
    intro bad
    rw [←hB,deleted_run] at bad
    rw [bad,mul_zero] at g
    exact (mul_ne_zero (slope_live pd hz) (entry_live pd hz whole kill hit)) g.symm
  · rw [←hB,deleted_value pd hz (outside pd hz hs μ) kill,eb]
    simp only [leading,b,F,fieldP,map_prod,map_pow]

end Poles

end
end Shortest.Frequency
