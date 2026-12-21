import Arithmetic.TailEvent

/-! The two distinct residue fibers contribute to the probability in (64). -/
namespace Arithmetic.ContinuousTime
open Finset
open Residues (mean)
noncomputable section

def probability (J : ℕ) (u : ℕ → ℝ) (a : ℝ) :=
  mean J (fun r => interior a (u r))

variable {J L M p r s : ℕ} {u c : ℕ → ℝ} {a D : ℝ}

theorem probability_eq (J : ℕ) (u : ℕ → ℝ) (a : ℝ) :
    probability J u a = (((range J).filter (fun i => a/32 ≤ 1 - |u i|)).card : ℝ)/J := by
  simp only [probability,mean,interior,sum_boole]

theorem two_fibers {f : ℕ → ℝ} (hj : 0 < J) (hl : L ∣ J) (hf : Function.Periodic f J)
    (hn : ∀ i, 0 ≤ f i) (h : r%L ≠ s%L) :
    projectRow J L f r + projectRow J L f s ≤ L * mean J f := by
  have hp := Nat.pos_of_dvd_of_pos hl hj
  rw [← project_smaller hf hj hl,mean,mul_div_cancel₀ _ (by positivity : (L:ℝ) ≠ 0),
    ← period_mod (project_periodic hf L) r,← period_mod (project_periodic hf L) s,
    ← sum_pair h]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => ?_)
  · simp [insert_subset_iff,Nat.mod_lt _ hp]
  · exact mean_nonneg (J:=J) (u:= fun d => f (i+d*L)) (fun _ _ => hn _)

theorem interior_pair (hj : 0 < J) (hl : L ∣ J) (hu : Function.Periodic u J)
    (hb : ∀ i, |u i| ≤ 1) (hc : Function.Periodic c L)
    (ha : a/8 ≤ D) (hd : D = |c r - c s|) (hp : 0 < D) (hD : D ≤ 1/2)
    (he : fiberError J L u c r + fiberError J L u c s < D/8) :
    1/(2*(L:ℝ)) ≤ probability J u a := by
  have hne : r % L ≠ s % L := by
    intro h
    rw [← period_mod hc r,← period_mod hc s,h,sub_self,abs_zero] at hd
    exact hp.ne hd.symm
  have h := abundant_tails hj hc hd hp he
  let f (i : ℕ) := interior a (u i)
  have hh : 1/2 ≤ projectRow J L f r + projectRow J L f s := by
    change 1/2 ≤ mean J (fun i => f (r+i*L)) + mean J (fun i => f (s+i*L))
    rw [← mean_add]
    exact h.trans (mean_le fun _ _ => between_interior ha hD (hb _) (hb _))
  have hg := hh.trans (two_fibers (f:=f) hj hl (hu.comp (interior a))
    (fun i => by unfold f interior; split <;> norm_num) hne)
  have hp' := Nat.pos_of_dvd_of_pos hl hj
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*L),probability]
  change 1 ≤ mean J f * _
  linarith only [hg]

theorem sixty_four (hu : Function.Periodic u J) (hb : ∀ i, |u i| ≤ 1) (hc : Function.Periodic c L)
    (hl : L ∣ J) (hj : 0 < J) (hp : 0 < p) (ha : 0 < a) (hd : a/4 ≤ pairMean p L M c)
    (he : spread J u c < a/128) (hD : (L:ℝ)*p*pairMean p L M c ≤ 1/2) :
    1/(2*(L:ℝ)) ≤ probability J u a := by
  obtain ⟨d,hd',r,hr,hg,ht⟩ := sixty_three hu hc hl hj hp hd he
  exact interior_pair hj hl hu hb hc hg rfl ((by positivity : 0 < a/8).trans_le hg)
    ((pair_cap hp (Nat.pos_of_dvd_of_pos hl hj) M c hd' hr).trans hD) ht

end
end Arithmetic.ContinuousTime
