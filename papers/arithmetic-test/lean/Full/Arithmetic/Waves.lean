import Arithmetic.Penalties
import Arithmetic.Center

/-! A normalized real separating row in the coordinates of the full
moment problem. Extend its polynomials by zero off the finite list. -/
namespace Arithmetic
open Polynomial Finset
open scoped Classical
noncomputable section

abbrev Amplitudes := ℂ → ℂ[X]

def signal (s : Finset ℕ) (Q : Amplitudes) (x : ℝ) (j : ℕ) : ℂ :=
  ∑ z ∈ nodes s, z^j * eval (x:ℂ) (Q z)

def sample (s : Finset ℕ) (Q : Amplitudes) (n j : ℕ) := signal s Q (Margin.node n j) j

def functional (s : Finset ℕ) (Q : Amplitudes) (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range n, w j * (sample s Q n j).re

structure Scaled (m k : ℕ) (s : Finset ℕ) (Q : Amplitudes) : Prop where
  degree : ∀ z ∈ nodes s, (Q z).natDegree ≤ nodeCap m k (orderOf z)
  bounded : ∀ z ∈ nodes s, OnUnit (Q z) (condition (m^14))

structure SupportRow (m k n : ℕ) (s : Finset ℕ) (Q : Amplitudes) : Prop extends Scaled m k s Q where
  total : ∑ j ∈ range n, ‖sample s Q n j‖ = n

variable {m k n : ℕ} {s t : Finset ℕ} {Q : Amplitudes} {w h : ℕ → ℝ}
  {c : ℝ} {G : ℤ[X]} {r : Bool}

theorem nodes_mono (ht : t ⊆ s) : nodes t ⊆ nodes s := by
  intro z hz
  obtain ⟨d,hd,hd0,he⟩ := mem_nodes.mp hz
  exact mem_nodes.mpr ⟨d,insert_subset_insert 1 ht hd,hd0,he⟩

theorem Scaled.sub (h : Scaled m k s Q) (ht : t ⊆ s) : Scaled m k t Q :=
  ⟨fun _ hz => h.degree _ (nodes_mono ht hz),fun _ hz => h.bounded _ (nodes_mono ht hz)⟩

theorem sample_eq (Q : Amplitudes) (m k n j : ℕ) (s : Finset ℕ) :
    sample s Q n j = train (family m k s) (fun i => Q i.val) n j := by
  rw [sample,signal,train,phasor]
  exact (sum_attach _ _).symm

def amplitude (m k : ℕ) (s : Finset ℕ) (c : ↥(nodes s) → ℕ → ℂ) : Amplitudes :=
  fun z => if hz : z ∈ nodes s then colPoly ((family m k s).rows c ⟨z,hz⟩) else 0

theorem amplitude_at (m k : ℕ) (s : Finset ℕ) (c : ↥(nodes s) → ℕ → ℂ)
    (i : ↥(nodes s)) :
    amplitude m k s c i.val = colPoly ((family m k s).rows c i) := by
  rw [amplitude,dif_pos i.property]

theorem Roster.scaled (hs : Roster m k s) (hn : m^100 ≤ n)
    (Q : Amplitudes)
    (hd : ∀ i : ↥(nodes s), (Q i.val).natDegree ≤ (family m k s).cap i)
    (ht : ∑ j ∈ range n, ‖sample s Q n j‖ = n) : SupportRow m k n s Q := by
  have hm := hs.room.1
  have hn0 : 0 < n := (pow_pos (show 0 < m by omega) _).trans_le hn
  have hs' := family_spectrum hs.room hs.bound hs.sub
  refine ⟨⟨fun z hz => hd ⟨z,hz⟩,?_⟩,ht⟩
  intro z hz
  have hq := hs'.conditioning (space_for_interval hm hn) (Q := fun i => Q i.val)
    (fun i => (hd i).trans (hs'.degree i)) ⟨z,hz⟩
  have hu : ∑ j ∈ range n, ‖train (family m k s) (fun i => Q i.val) n j‖ = n := by
    rw [← ht]
    exact sum_congr rfl fun j _ => congrArg norm (sample_eq Q m k n j s).symm
  rw [hu,div_self (by exact_mod_cast hn0.ne' : (n:ℝ) ≠ 0),mul_one] at hq
  exact hq

theorem Roster.support (hs : Roster m k s) (hn : m^100 ≤ n)
    {a : ↥(nodes s) → ℕ → ℂ} (ha : Margin.Represents n ((family m k s).rows a) h)
    (hh : Margin.Normalized n h) :
    SupportRow m k n s (amplitude m k s a) ∧
      ∀ j < n, sample s (amplitude m k s a) n j = h j := by
  let Q := amplitude m k s a
  have he (j : ℕ) (hj : j < n) : sample s Q n j = h j := by
    rw [sample_eq Q m k,ha j hj,train,phasor]
    exact sum_congr rfl fun i _ => by rw [show Q = amplitude m k s a from rfl,amplitude_at,colPoly_eval]; rfl
  have ht : ∑ j ∈ range n, ‖sample s Q n j‖ = n := by
    refine Eq.trans (sum_congr rfl fun j hj => ?_) hh
    rw [he _ (mem_range.mp hj),Complex.norm_real,Real.norm_eq_abs]
  have hdeg (i : ↥(nodes s)) : (Q i.val).natDegree ≤ (family m k s).cap i := by
    rw [show Q = amplitude m k s a from rfl,amplitude_at]
    exact colPoly_degree _
  exact ⟨hs.scaled hn Q hdeg ht,he⟩

theorem Roster.dual (hs : Roster m k s) (hn : InBlock m n) (hn' : m^100 ≤ n)
    (ha : Admissible n r (orderPoly m k) (listPoly s) G)
    (hc : 0 ≤ c) (hf : ¬Feasible n r (orderPoly m k) (listPoly s) G c) :
    ∃ Q w, SupportRow m k n s Q ∧ Realizes n (orderPoly m k) (listPoly s) G w ∧
      c * n < functional s Q n w := by
  obtain ⟨H,hH⟩ := ha.lift hn.pos hs.monic hs.rev (fun _ hd => hs.primePow hd)
    (hs.room.grade hn hs.bound hs.sub)
  let w := (H.map toReal).coeff
  have hw : Realizes n (orderPoly m k) (listPoly s) G w := by
    rw [Realizes,word_of_coeff hn.pos (natDegree_map_le.trans hH.1),← Polynomial.map_sub]
    exact Polynomial.map_dvd _ hH.2.2.1
  have hh : ¬∃ v, Margin.InBox n c v ∧ Margin.SameData (family m k s) n v w := by
    rintro ⟨v,hv,he⟩
    exact hf ⟨ha,v,hv,hs.realizes.mpr fun i l hl =>
      (he i l hl).trans (hs.realizes.mp hw i l hl)⟩
  obtain ⟨a,h,he,ht,hb⟩ := family_separation m k s hn.pos w hc hh
  obtain ⟨hq,hq'⟩ := hs.support hn' he ht
  refine ⟨_,w,hq,hw,?_⟩
  let v := fun j => if 0 ≤ h j then c else -c
  have hv : Margin.InBox n c v := by
    intro j _
    unfold v
    split <;> simp [abs_of_nonneg hc]
  have hx : ∑ j ∈ range n, v j * h j = c*n := by
    rw [← ht,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold v
    split_ifs with hj
    · rw [abs_of_nonneg hj]
    · rw [abs_of_neg (not_le.mp hj),neg_mul,mul_neg]
  rw [← hx]
  refine (hb v hv).trans_eq (sum_congr rfl fun j hj => ?_)
  rw [hq' _ (mem_range.mp hj),Complex.ofReal_re]

end
end Arithmetic
