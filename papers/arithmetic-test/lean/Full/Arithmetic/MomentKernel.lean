import Arithmetic.ShiftedData

/-! Exact matching against a target PG is equivalent to matching all
the translated coordinates. No degree restriction on G is needed. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

variable {m n k b i d : ℕ} {u : ℕ → ℝ} {z : ℂ} {s : Finset ℕ}
    {G : ℤ[X]} {A B : ℂ[X]} {R : ℕ → ℝ[X]}

theorem depth_eq (hk : 0 < k) (m d : ℕ) :
    Grid.depth m k k d = nodeCap m k d + 1 := by
  unfold Grid.depth nodeCap
  split_ifs <;> omega

theorem data_kernel (hn : 0 < n) (hs : Roster m k s)
    (hr : ∀ i, (R i).natDegree = i) (h0 : ∀ i, R i ≠ 0) :
    (pad m k s).map toC ∣ A-B ↔
      ∀ z i, Sampled m k s z i → datum n (R i) A z = datum n (R i) B z := by
  rw [hs.equal]
  constructor
  · intro h z i he
    obtain ⟨d,hd,hz,hi⟩ := he
    apply (datum_triangular hn hr h0).mpr _ i hi
    intro j hj
    have hu : z ∈ nodes s := mem_nodes.mpr ⟨d,hd,hs.index hd,hz⟩
    refine h ⟨z,hu⟩ j ?_
    change j ≤ nodeCap m k (orderOf z)
    rwa [depth_eq hs.pos,hz.eq_orderOf,Nat.lt_succ_iff] at hj
  · intro h z j hj
    obtain ⟨hd,_,hz⟩ := node_root z.property
    change j ≤ nodeCap m k (orderOf z.val) at hj
    exact (datum_triangular hn hr h0).mp
      (fun i hi => h z.val i ⟨_,hd,hz,hi⟩) j (by rw [depth_eq hs.pos]; exact Nat.lt_succ_of_le hj)

theorem data_realizes (hn : 0 < n) (hs : Roster m k s)
    (hr : ∀ i, (R i).natDegree = i) (h0 : ∀ i, R i ≠ 0) :
    Realizes n (orderPoly m k) (listPoly s) G u ↔ ∀ z i, Sampled m k s z i →
      (∑ t ∈ range n, (u t:ℂ) * (z^t * ((eval (point n (t+1)) (R i):ℝ):ℂ))) / n =
        datum n (R i) ((orderPoly m k * G).map toC) z := by
  change (pad m k s).map toReal ∣ _ ↔ _
  rw [← map_dvd_map rC Complex.ofReal_injective ((pad_monic hs.room hs.bound s).map toReal),
    Polynomial.map_sub,rC_toReal,rC_toReal,word_map,data_kernel hn hs hr h0]
  simp only [datum_word hn]
  rfl

theorem forty_seven (hn : 0 < n) (hs : Roster m k s) :
    Realizes n (orderPoly m k) (listPoly s) G u ↔ ∀ z i, Sampled m k s z i →
      (∑ t ∈ range n, (u t:ℂ) * (z^t * ((point n (t+1)):ℂ)^i)) / n =
        datum n (X^i) ((orderPoly m k * G).map toC) z := by
  simpa only [eval_pow,eval_X,Complex.ofReal_pow] using
    (data_realizes (G := G) (u := u) hn hs (R := fun i => X^i)
      natDegree_X_pow (fun _ => pow_ne_zero _ X_ne_zero))

def required (m n k : ℕ) (G : ℤ[X]) (z : ℂ) (i : ℕ) :=
  datum n (L i) ((orderPoly m k * G).map toC) z

def observed (n : ℕ) (u : ℕ → ℝ) (z : ℂ) (i : ℕ) :=
  normalized n (fun t => ↑(u t)) z i

theorem normalized_realizes (hn : 0 < n) (hs : Roster m k s) :
    Realizes n (orderPoly m k) (listPoly s) G u ↔ ∀ z i, Sampled m k s z i →
      observed n u z i = required m n k G z i := by
  exact data_realizes hn hs L_degree (fun i => by
    intro he
    have := L_positive i
    rw [he,coeff_zero] at this
    exact (lt_irrefl _ this))

theorem required_conj (m n k : ℕ) (G : ℤ[X]) (z : ℂ) (i : ℕ) :
    required m n k G (conj z) i = conj (required m n k G z i) := by
  rw [required,required,← rC_toReal]
  exact datum_conj _ _ _ _

theorem observed_conj (n : ℕ) (u : ℕ → ℝ) (z : ℂ) (i : ℕ) :
    observed n u (conj z) i = conj (observed n u z i) := by
  simp only [observed,normalized,column,map_div₀,map_natCast,_root_.map_sum,_root_.map_mul,
    _root_.map_pow,Complex.conj_ofReal]

theorem observed_add (n : ℕ) (u v : ℕ → ℝ) (z : ℂ) (i : ℕ) :
    observed n (u+v) z i = observed n u z i + observed n v z i := by
  simp only [observed,normalized,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib,add_div]

theorem repair (hm : Regular m) (hm' : 32768 ≤ m) (hs : Roster m k s)
    (hn : m^36 ≤ n) {c E : ℝ} (hE : 0 ≤ E) (hu : ∀ t < n, |u t| ≤ c)
    (he : ∀ z i, Sampled m k s z i → ‖required m n k G z i - observed n u z i‖ ≤ E) :
    ∃ v, (∀ t < n, |v t| ≤ c + 336 * (m:ℝ)^10 * E) ∧
      Realizes n (orderPoly m k) (listPoly s) G v := by
  let Y (z : ℂ) (i : ℕ) := required m n k G z i - observed n u z i
  have hc (z : ℂ) (i : ℕ) (_ : Sampled m k s z i) : Y (conj z) i = conj (Y z i) := by
    unfold Y
    rw [required_conj,observed_conj,_root_.map_sub]
  obtain ⟨v,hv,hd⟩ := correct_errors hm hm' hs hn hE he hc
  refine ⟨u+v,fun t ht => (abs_add_le _ _).trans (add_le_add (hu t ht) (hv t ht)),?_⟩
  apply (normalized_realizes ((pow_pos (by omega : 0 < m) _).trans_le hn) hs).mpr
  intro z i hi
  rw [observed_add,show observed n v z i = _ from hd _ _ hi,add_sub_cancel]

theorem required_zero (m n k : ℕ) (G : ℤ[X]) (z : ℂ) :
    required m n k G z 0 = eval z ((orderPoly m k * G).map toC) / n := by
  simp [required,datum,L,raw,normFactor,translated,pair_zero]

end
end Arithmetic.Legendre
