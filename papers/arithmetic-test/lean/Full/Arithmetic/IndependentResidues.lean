import Arithmetic.ProjectionGcd

/-! Independence on the residue coordinates. Each shift used for
resampling fixes the complementary component and visits every residue. -/
namespace Arithmetic.ContinuousTime
open Finset
open Residues (mean)
noncomputable section

variable {p J L M : ℕ} {K : Type} [Field K]

theorem crt_mean (hl : 0 < L) (hm : 0 < M) (hc : L.Coprime M) (f : ℕ → ℕ → K) :
    mean (L*M) (fun r => f (r%L) (r%M)) = mean L (fun i => mean M (f i)) := by
  let e (r : ℕ) := (r%L,r%M)
  have he : Set.MapsTo e (range (L*M) : Set ℕ) ((range L ×ˢ range M : Finset _) : Set _) :=
    fun r _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt r hl),mem_range.mpr (Nat.mod_lt r hm)⟩
  have hi : Set.InjOn e (range (L*M) : Set ℕ) := by
    intro x hx y hy h
    have hh : x ≡ y [MOD L*M] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    exact hh.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have hs := surjOn_of_injOn_of_card_le e he hi (by simp)
  have hh := sum_nbij (f := fun r => f (r%L) (r%M)) (g := fun w => f w.1 w.2)
    e (fun r hr => he hr) hi hs (fun _ _ => rfl)
  simp only [mean,hh,sum_product,Nat.cast_mul,← sum_div,div_div,mul_comm (M:K)]

theorem resample_mean (hp : 0 < p) (hc : p.Coprime M) (r : ℕ) (f : ℕ → ℕ → K) :
    mean p (fun d => f ((r+d*M)%p) ((r+d*M)%M)) = mean p (fun t => f t (r%M)) := by
  let e (d : ℕ) := (r+d*M)%p
  have he : Set.MapsTo e (range p : Set ℕ) (range p : Set ℕ) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
  have hi : Set.InjOn e (range p : Set ℕ) := by
    intro x hx y hy h
    have hh : x*M ≡ y*M [MOD p] := Nat.ModEq.add_left_cancel (a:=r) Nat.ModEq.rfl h
    exact (Nat.ModEq.cancel_right_of_coprime hc hh).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have hs := surjOn_of_injOn_of_card_le e he hi le_rfl
  unfold mean
  congr 1
  exact sum_nbij e (fun _ h => he h) hi hs (fun _ _ => by rw [Nat.add_mul_mod_self_right])

theorem independent_pairs (hp : 0 < p) (hm : 0 < M) (hc : p.Coprime M)
    (f : ℕ → ℕ → ℕ → K) :
    mean (p*M) (fun r => mean p (fun d => f (r%p) ((r+d*M)%p) ((r+d*M)%M))) =
      mean p (fun i => mean M (fun j => mean p (fun t => f i t j))) := by
  rw [← crt_mean hp hm hc (fun i j => mean p (fun t => f i t j))]
  exact mean_congr fun r _ => resample_mean hp hc r (f (r%p))

theorem independent_lone {s : Finset ℕ} (hs : ∀ d ∈ s, IsPrimePow d) (hp : Lone p s)
    (f : ℕ → ℕ → K) :
    mean (s.lcm id) (fun r => f (r%p) (r%(s.erase p).lcm id)) =
      mean p (fun i => mean ((s.erase p).lcm id) (f i)) := by
  rw [lcm_lone hs hp]
  exact crt_mean hp.prime.pos (lcm_pos (fun _ hd => hs _ (mem_erase.mp hd).2))
    (hp.prime.coprime_iff_not_dvd.mpr (hp.avoids hs (erase_subset _ _) (not_mem_erase _ _))) f

end
end Arithmetic.ContinuousTime
