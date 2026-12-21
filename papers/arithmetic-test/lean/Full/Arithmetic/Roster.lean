import Arithmetic.Spectrum
import Arithmetic.Oscillating

/-! A list used in the transfer may omit any number of zero-multiplicity
factors. In particular this covers shortened lists with threshold above
7/8 and lists enlarged one factor at a time. -/
namespace Arithmetic
open Finset Polynomial
open scoped Classical
noncomputable section

structure Roster (m k : ℕ) (s : Finset ℕ) : Prop where
  room : Room m
  pos : 0 < k
  bound : k ≤ cap m
  sub : s ⊆ extra m k
  required : ∀ d, IsPrimePow d → 0 < mult m k d → d ∈ s

variable {m k d b : ℕ} {a : ℝ} {s t : Finset ℕ} {P Q : ℂ[X]} {z : ℂ}

theorem Roster.of_retained (hm : Room m) (hk0 : 0 < k) (hk : k ≤ cap m)
    (ha : eps m ≤ a) (ha' : a ≤ 1) (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) :
    Roster m k s := by
  have := hm.1
  refine ⟨hm,hk0,hk,ht,fun d hd h => hs ?_⟩
  exact mult_retained (by omega) ((hm.order_le hk).trans (by omega))
    ((eps_pos (by omega : 2 ≤ m)).trans_le ha) ha' hd h

theorem Roster.move (h : Roster m k s) (hs : s ⊆ t) (ht : t ⊆ extra m k) :
    Roster m k t :=
  ⟨h.room,h.pos,h.bound,ht,fun _ hd hb => hs (h.required _ hd hb)⟩

theorem Roster.primePow (h : Roster m k s) (hd : d ∈ s) : IsPrimePow d :=
  powers_primePow (h.sub hd)

theorem Roster.one (h : Roster m k s) : 1 ∉ s := fun hd => (h.primePow hd).ne_one rfl

theorem Roster.index (h : Roster m k s) (hd : d ∈ insert 1 s) : 0 < d := by
  rcases mem_insert.mp hd with rfl|hd
  · exact Nat.one_pos
  · exact (h.primePow hd).pos

theorem Roster.order (h : Roster m k s) :
    orderPoly m k = (X-1)^k * ∏ d ∈ s, cyclotomic d ℤ ^ mult m k d :=
  orderPoly_eq _ (fun _ hd => h.primePow hd) h.required

theorem Roster.factorization (h : Roster m k s) :
    pad m k s = (X-1)^k * productPoly m k s := by
  rw [pad,h.order,mul_assoc,listPoly,← prod_mul_distrib,productPoly]
  exact congrArg _ (prod_congr rfl fun _ _ => (pow_succ _ _).symm)

theorem Roster.factors (h : Roster m k s) :
    pad m k s = ∏ d ∈ insert 1 s, cyclotomic d ℤ ^ (nodeCap m k d + 1) := by
  have hk := h.pos
  rw [h.factorization,prod_insert h.one,cyclotomic_one,
    show nodeCap m k 1 + 1 = k by simp only [nodeCap,if_true]; omega]
  exact congrArg _ (prod_congr rfl fun d hd => by rw [nodeCap,if_neg (h.primePow hd).ne_one])

theorem cycloC_coprime {d e : ℕ} (h : d ≠ e) :
    IsCoprime (cyclotomic d ℂ) (cyclotomic e ℂ) := by
  simpa only [coe_mapRingHom,map_cyclotomic] using
    (cyclotomic.isCoprime_rat h).map (mapRingHom (algebraMap ℚ ℂ))

theorem cycloC_pair (hd : 0 < d) (b : ℕ) (P : ℂ[X]) :
    cyclotomic d ℂ ^ b ∣ P ↔ ∀ z : ℂ, IsPrimitiveRoot z d → ∀ r < b, pair P z r = 0 := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd.ne'),← prod_pow]
  constructor
  · intro h z hz
    exact (pair_dvd (hz.ne_zero hd.ne') _ _).mp
      ((dvd_prod_of_mem _ ((mem_primitiveRoots hd).mpr hz)).trans h)
  · intro h
    apply prod_dvd_of_coprime
    · intro z _ w _ hne
      exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow
    · intro z hz
      have he := (mem_primitiveRoots hd).mp hz
      exact (pair_dvd (he.ne_zero hd.ne') _ _).mpr (h z he)

theorem Roster.dvd_iff (h : Roster m k s) (P : ℂ[X]) :
    (pad m k s).map toC ∣ P ↔
      ∀ i : ↥(nodes s), ∀ r ≤ (family m k s).cap i, pair P i.val r = 0 := by
  rw [h.factors,Polynomial.map_prod]
  simp only [Polynomial.map_pow,map_cyclotomic]
  constructor
  · intro hd i r hr
    obtain ⟨ha,hb,hc⟩ := node_root i.property
    have hi := (dvd_prod_of_mem _ ha).trans hd
    exact (cycloC_pair hb _ _).mp hi _ hc _ (Nat.lt_succ_of_le hr)
  · intro hw
    apply prod_dvd_of_coprime
    · exact fun _ _ _ _ hne => (cycloC_coprime hne).pow
    · intro d hd
      apply (cycloC_pair (h.index hd) _ _).mpr
      intro z hz r hr
      have he : z ∈ nodes s := mem_nodes.mpr ⟨d,hd,h.index hd,hz⟩
      apply hw ⟨z,he⟩
      change r ≤ nodeCap m k (orderOf z)
      rw [← hz.eq_orderOf]
      exact Nat.le_of_lt_succ hr

end
end Arithmetic
