import Arithmetic.RestrictedGram

/-! Conjugate-compatible errors on all lists, with a simultaneous
real-valued correction and its supremum bound. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

variable {m k b d i : ℕ} {s : Finset ℕ} {z : ℂ} {E : ℝ} {Y : ℂ → ℕ → ℂ}

def Sampled (m k : ℕ) (s : Finset ℕ) (z : ℂ) (i : ℕ) : Prop :=
  ∃ d ∈ insert 1 s, IsPrimitiveRoot z d ∧ i < Grid.depth m k k d

theorem Sampled.conjugate (h : Sampled m k s z i) (hs : Roster m k s) :
    Sampled m k s (conj z) i := by
  obtain ⟨d,hd,hz,hi⟩ := h
  rw [← Complex.inv_eq_conj (primitive_norm (hs.index hd) hz)]
  exact ⟨d,hd,hz.inv,hi⟩

theorem Sampled.locate (h : Sampled m k s z i) (hs : Roster m k s) :
    ∃ t : Index m k, root t = z ∧ level t = i := by
  obtain ⟨d,hd,hz,hi⟩ := h
  let t : Grid.Wave m k k s := ⟨⟨d,hd⟩,⟨i,hi⟩,⟨z,(mem_primitiveRoots (hs.index hd)).mpr hz⟩⟩
  exact ⟨includeWave hs t,rfl,rfl⟩

def normalized (b : ℕ) (u : ℕ → ℂ) (z : ℂ) (i : ℕ) : ℂ :=
  (∑ t ∈ range b, u t * column b 1 z i t) / b

theorem normalized_real (b : ℕ) (u : ℕ → ℂ) (z : ℂ) (i : ℕ) :
    normalized b (fun t => ↑(u t).re) z i =
      (normalized b u z i + conj (normalized b u (conj z) i))/2 := by
  simp only [normalized,map_div₀,map_natCast,_root_.map_sum,_root_.map_mul,column,
    _root_.map_pow,RCLike.conj_conj,Complex.conj_ofReal,← add_div,← sum_add_distrib]
  rw [div_right_comm _ (b:ℂ)]
  apply congrArg (· / (b:ℂ))
  rw [sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [← add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem correct_errors (hm : Regular m) (hm' : 32768 ≤ m) (hs : Roster m k s)
    (hb : m^36 ≤ b) (hE : 0 ≤ E)
    (hy : ∀ z i, Sampled m k s z i → ‖Y z i‖ ≤ E)
    (hc : ∀ z i, Sampled m k s z i → Y (conj z) i = conj (Y z i)) :
    ∃ v : ℕ → ℝ, (∀ t < b, |v t| ≤ 336 * (m:ℝ)^10 * E) ∧
      ∀ z i, Sampled m k s z i → normalized b (fun t => ↑(v t)) z i = Y z i := by
  let y (t : Index m k) := if Sampled m k s (root t) (level t) then Y (root t) (level t) else 0
  have he (t : Index m k) : ‖y t‖ ≤ E := by
    unfold y
    split_ifs with h
    · exact hy _ _ h
    · rwa [norm_zero]
  obtain ⟨u,hu,hv⟩ := solve hm hm' hs.pos hs.bound hb le_rfl hE y he
  have hmatch (z : ℂ) (i : ℕ) (h : Sampled m k s z i) : normalized b u z i = Y z i := by
    obtain ⟨t,rfl,rfl⟩ := h.locate hs
    exact (congrFun hu t).trans (if_pos h)
  refine ⟨fun t => (u t).re,fun t ht => (Complex.abs_re_le_norm _).trans (hv t ht),?_⟩
  intro z i h
  rw [normalized_real,hmatch _ _ h,hmatch _ _ (h.conjugate hs),hc _ _ h,RCLike.conj_conj]
  ring

end
end Arithmetic.Legendre
