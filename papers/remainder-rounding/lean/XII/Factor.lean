import Arithmetic.PowerAssociates
import Arithmetic.Resultant
import F167.Weights

/-! Part B §2 (3). A direct integer ideal calculation for all distinct cyclotomic orders. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {p s t i j u a e D : ℕ} {z : ℂ}

/-- For j=0 the order below p^i is one, with a sign unit. -/
theorem smaller_associate (hp : p.Prime) (hj : j < i) (hz : IsPrimitiveRoot z (p^i)) :
    AssociatedAt z (aeval z (cyclotomic (p^j) ℤ)) ((1-z)^(p^j).totient) := by
  rcases Nat.eq_zero_or_pos j with rfl|h
  · rw [pow_zero,Nat.totient_one,pow_one,cyclotomic_one,_root_.map_sub,aeval_X,map_one,
      ← neg_sub]
    exact AssociatedAt.neg _ _
  rw [cyclo_eval]
  exact lower_associate hp hj h hz

/-- An integral Bezout identity at a ramified prime, with an arbitrary
admissible integer exponent e. The inequality includes exact equality. -/
theorem chain_scalar (hp : p.Prime) (hj : j < i)
    (he : (p^j).totient * a ≤ (p^i).totient * e) :
    ScalarIn (cyclotomic (p^i) ℤ) (cyclotomic (p^j) ℤ ^ a) (p^e) := by
  have hi : 0 < i := by omega
  have hd := hp.isPrimePow.pow hi.ne'
  let z := Complex.exp (2 * Real.pi * Complex.I / (p^i:ℕ))
  have hz : IsPrimitiveRoot z (p^i) := Complex.isPrimitiveRoot_exp _ hd.ne_zero
  have hl := (smaller_associate hp hj hz).pow a
  have hu := (prime_associate hd hz).symm.pow e
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le he
  rw [← pow_mul] at hl
  rw [← pow_mul,hr,pow_add,hp.pow_minFac hi.ne'] at hu
  obtain ⟨A,_,hA,_⟩ := hl
  obtain ⟨B,_,hB,_⟩ := hu
  refine scalar_iff.mpr ⟨A*(1-X)^r*B,(cyclo_dvd_iff hd.pos hz _).mpr ?_⟩
  rw [_root_.map_sub,map_natCast,_root_.map_mul,_root_.map_mul,_root_.map_mul,
    _root_.map_pow,_root_.map_pow,_root_.map_sub,map_one,aeval_X,← mul_assoc,← mul_assoc,
    hA,hB,Nat.cast_pow,sub_self]

theorem divides_expand (hu : 0 < u) (hs : 0 < s) :
    cyclotomic (u*s) ℤ ∣ expand ℤ u (cyclotomic s ℤ) := by
  have hv := Nat.mul_pos hu hs
  let z := Complex.exp (2 * Real.pi * Complex.I / (u*s:ℕ))
  have hz : IsPrimitiveRoot z (u*s) := Complex.isPrimitiveRoot_exp _ hv.ne'
  have ht : IsPrimitiveRoot (z^u) s := hz.pow hv rfl
  rw [cyclo_dvd_iff hv hz,← eval_toC,map_expand,expand_eval,eval_toC]
  exact (cyclo_dvd_iff hs ht _).mp dvd_rfl

theorem scalar_expand (hu : 0 < u) (hs : 0 < s) (ht : 0 < t)
    (h : ScalarIn (cyclotomic s ℤ) (cyclotomic t ℤ ^ a) e) :
    ScalarIn (cyclotomic (u*s) ℤ) (cyclotomic (u*t) ℤ ^ a) e := by
  have hx : ScalarIn (expand ℤ u (cyclotomic s ℤ)) (expand ℤ u (cyclotomic t ℤ)^a) e := by
    obtain ⟨A,B,hAB⟩ := h
    refine ⟨expand ℤ u A,expand ℤ u B,?_⟩
    have hh := congrArg (expand ℤ u) hAB
    rwa [_root_.map_add,_root_.map_mul,_root_.map_mul,_root_.map_pow,map_natCast] at hh
  exact ((hx.swap.of_right (divides_expand hu hs)).swap).of_right
    (pow_dvd_pow_of_dvd (divides_expand hu ht) _)

theorem smaller_scalar (_hs : 0 < s) (ht : 0 < t) (hd : t ∣ s)
    (hp : IsPrimePow (s/t)) (he : t.totient * a ≤ s.totient * e) :
    ScalarIn (cyclotomic s ℤ) (cyclotomic t ℤ ^ a) ((s/t).minFac ^ e) := by
  obtain ⟨p,r,hr,hq⟩ := power_cases hp
  obtain ⟨j,u,hpu,htu⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' p hr.ne_one
  have ht' : t = u*p^j := htu.trans (mul_comm _ _)
  have hs' : s = u*p^(j+(r+1)) := by
    calc s = t*(s/t) := (Nat.mul_div_cancel' hd).symm
      _ = _ := by rw [hq,ht',pow_add p j,mul_assoc]
  have hu : 0 < u := Nat.pos_of_dvd_of_pos (Dvd.intro _ ht'.symm) ht
  rw [ht',hs',Nat.totient_mul (hr.coprime_pow_of_not_dvd hpu),
    Nat.totient_mul (hr.coprime_pow_of_not_dvd hpu),mul_assoc,mul_assoc] at he
  rw [hq,minFac_pow_succ hr,ht',hs']
  exact scalar_expand hu (pow_pos hr.pos _) (pow_pos hr.pos _)
    (chain_scalar hr (by omega) (Nat.le_of_mul_le_mul_left he (Nat.totient_pos.mpr hu)))

/-- No hypothesis on m, the number of prime factors of s or t, or the parity of the base. -/
theorem factor_scalar (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) (m : ℕ → ℕ) :
    ScalarIn (cyclotomic s ℤ) (cyclotomic t ℤ ^ m t) (F167.factor m s t) := by
  have hv : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  by_cases hu : s ∣ t
  · have hh := (scalar_ratio ht hu hne).pow (m t)
    have hφ : (s.totient:ℝ) ≤ t.totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr ht) (Nat.totient_dvd_of_dvd hu)
    have hnu : ¬t ∣ s := fun h => hne (Nat.dvd_antisymm hu h)
    simpa only [F167.factor,F167.primeRatio,hu,hnu,true_and,false_and,if_false,
      min_eq_left ((one_le_div hv).mpr hφ),mul_one,Nat.ceil_natCast] using hh
  by_cases hd : t ∣ s
  · by_cases hp : IsPrimePow (s/t)
    · have hφ : (t.totient:ℝ) ≤ s.totient := by
        exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hs) (Nat.totient_dvd_of_dvd hd)
      rw [F167.factor,F167.primeRatio,if_neg (fun h => hu h.1),if_pos ⟨hd,hp⟩,
        min_eq_right ((div_le_one hv).mpr hφ)]
      apply smaller_scalar hs ht hd hp
      let E := ⌈(m t:ℝ) * ((t.totient:ℝ)/s.totient)⌉₊
      change t.totient * m t ≤ s.totient * E
      have hh : (m t:ℝ) * ((t.totient:ℝ)/s.totient) ≤ E := Nat.le_ceil _
      rw [← mul_div_assoc,div_le_iff₀ hv,mul_comm (m t:ℝ),mul_comm _ (s.totient:ℝ)] at hh
      exact_mod_cast hh
    have hh := ((scalar_ratio hs hd (Ne.symm hne)).swap).pow (m t)
    rw [F167.factor_one m s t (fun h => hu h.1) (fun h => hp h.2)]
    simpa only [if_neg hp,one_pow] using hh
  rw [F167.factor_one m s t (fun h => hu h.1) (fun h => hd h.1)]
  exact scalar_one_iff.mpr (coprime_incomparable hs ht hu hd).pow_right

theorem scalar_witness {P Q : ℤ[X]} {a : ℕ} (h : ScalarIn P Q a) :
    ∃ U : ℤ[X], P ∣ C (a:ℤ) - U*Q := by
  obtain ⟨U,hU⟩ := scalar_iff.mp h
  refine ⟨U,?_⟩
  rw [mul_comm U,show C (a:ℤ) = (a:ℤ[X]) by simp]
  exact hU

theorem factor_single (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) (a : ℕ) :
    ∃ Q : ℤ[X], cyclotomic s ℤ ∣
      C ((F167.factor (fun _ => a) s t : ℕ) : ℤ) - Q * cyclotomic t ℤ ^ a :=
  scalar_witness (factor_scalar hs ht hne (fun _ => a))

theorem row_scalar (m : ℕ → ℕ) (hs : s ∈ Icc 1 D) :
    ScalarIn (cyclotomic s ℤ) (∏ t ∈ (Icc 1 D).erase s, cyclotomic t ℤ ^ m t)
      (∏ t ∈ Icc 1 D, F167.factor m s t) := by
  have hs' := (mem_Icc.mp hs).1
  rw [← mul_prod_erase _ (F167.factor m s) hs,F167.diagonal_factor _ hs',one_mul]
  apply ScalarIn.prod
  intro t ht
  exact factor_scalar hs' (mem_Icc.mp (mem_of_mem_erase ht)).1 (Ne.symm (mem_erase.mp ht).1) m

/-- Literal polynomial form of the B §2 interface for Part D. The diagonal is 1. -/
theorem factor_product (m : ℕ → ℕ) (hs : s ∈ Icc 1 D) :
    ∃ Q : ℤ[X], cyclotomic s ℤ ∣
      C (((∏ t ∈ Icc 1 D, F167.factor m s t : ℕ) : ℤ)) -
        Q * ∏ t ∈ (Icc 1 D).erase s, cyclotomic t ℤ ^ m t :=
  scalar_witness (row_scalar m hs)

end
end XII
