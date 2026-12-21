import Arithmetic.PropositionTwo
import Margin.Count

/-! Exact finite cardinal bounds for a subfamily of unresolved lengths.
The transfer hypothesis is used only at two members of that same subfamily. -/
namespace Arithmetic
open Finset
open scoped Classical
noncomputable section

variable {m k L J : ℕ} {a θ T : ℝ} {s : Finset ℕ} {r : Bool}

theorem count_rules (hL : 0 < L) (hJ : 0 < J) (hd : L ∣ J) (ht : 0 ≤ T)
    (hs : ∀ n ∈ s, InBlock m n ∧ L ∣ n)
    (hp : ∀ n ∈ s, ∀ h : ℕ, J ∣ h → T ≤ h → n+2*h ∉ s) :
    Margin.Rules (block m) L J T (fun n => n ∈ s) (fun n => n ∉ s) ∧
    Margin.Unresolved (block m) (fun n => n ∈ s) (fun n => n ∉ s) s :=
  ⟨⟨block_pos _,hL,hJ,hd,ht,fun n _ _ hn => (hs n hn).2,
    fun n h _ _ hn _ hh he => hp n hn h hh he⟩,
    fun n hn => ⟨(hs n hn).1.1,(hs n hn).1.2,hn,not_not.mpr hn⟩⟩

theorem divisor_count (hL : 0 < L) (hs : ∀ n ∈ s, InBlock m n ∧ L ∣ n) :
    (L:ℝ) * s.card ≤ 2*(block m:ℝ) := by
  have hp : ∀ n ∈ s, ∀ h : ℕ, L ∣ h → 2*(block m:ℝ) ≤ h → n+2*h ∉ s := by
    intro n _ h _ he hn
    have := (hs _ hn).1.2
    have hh : 2*block m ≤ h := by exact_mod_cast he
    omega
  obtain ⟨hr,hu⟩ := count_rules hL hL dvd_rfl (by positivity) hs hp
  exact_mod_cast hr.divisor_bound hu

theorem period_count (hL : 0 < L) (hd : L ∣ stride m k a)
    (hs : s ⊆ gaps m k r) (hdvd : ∀ n ∈ s, L ∣ n) (hp : ∀ N ∈ s, Transfer m k a θ N) :
    (L:ℝ) * s.card ≤ 2*((stride m k a:ℝ) + sizeAt m θ) := by
  have hh : ∀ n ∈ s, ∀ h : ℕ, stride m k a ∣ h → sizeAt m θ ≤ h → n+2*h ∉ s := by
    intro n hn h he ht hN
    obtain ⟨hn',ho,_⟩ := mem_gaps.mp (hs hn)
    obtain ⟨hN',_,hi⟩ := mem_gaps.mp (hs hN)
    exact hi (hp _ hN n h r rfl hn' hN' he ht ho)
  obtain ⟨hr,hu⟩ := count_rules hL (stride_pos _ _ _) hd (sizeAt_pos _ _).le
    (fun n hn => ⟨(mem_gaps.mp (hs hn)).1,hdvd n hn⟩) hh
  exact hr.period_bound hu

theorem forced_count (hm : Broad m) (hk : k ≤ cap m) (r : Bool) :
    (primeProduct (forced m k):ℝ) * (gaps m k r).card ≤ 2*(block m:ℝ) := by
  apply divisor_count (primeProduct_pos (over_prime hm hk _))
  intro n hn
  obtain ⟨hn,ho,_⟩ := mem_gaps.mp hn
  exact ⟨hn,ho.forced_dvd hm⟩

theorem direct_count (m k : ℕ) (r : Bool) (a θ : ℝ)
    (hp : ∀ N, Transfer m k a θ N) :
    ((gaps m k r).card:ℝ) ≤ 2*((stride m k a:ℝ) + sizeAt m θ) := by
  simpa only [Nat.cast_one,one_mul] using period_count (by decide : 0 < 1)
    (one_dvd (stride m k a)) (Subset.refl (gaps m k r)) (fun _ _ => one_dvd _)
    (fun N _ => hp N)

end
end Arithmetic
