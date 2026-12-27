import XII.Balanced

/-! Both largest dyadic choices in §3 with predecessor and maximality explicitly included. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k d L r Z z : ℕ} {a A ε γ : ℝ}

def Dyad (Z : ℕ) := ∃ i : ℕ, Z = 2^(i+1)

theorem dyad_two : Dyad 2 := ⟨0,rfl⟩

theorem Dyad.double (h : Dyad Z) : Dyad (2*Z) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i+1,(pow_succ' _ _).symm⟩

theorem Dyad.pp (h : Dyad Z) : IsPrimePow Z := by
  obtain ⟨i,rfl⟩ := h
  exact Nat.prime_two.isPrimePow.pow (Nat.succ_ne_zero _)

theorem Dyad.base (h : Dyad Z) : Z.minFac = 2 := by
  obtain ⟨i,rfl⟩ := h
  exact minFac_pow_succ Nat.prime_two i

theorem Dyad.even (h : Dyad Z) : 2 ∣ Z := h.base ▸ Nat.minFac_dvd Z

theorem Dyad.totient (h : Dyad Z) : 2*Z.totient = Z := by
  obtain ⟨i,rfl⟩ := h
  rw [Nat.totient_prime_pow_succ Nat.prime_two,pow_succ']
  simp

theorem Dyad.rate_id (h : Dyad Z) : rate Z * Z = 2 * Real.log 2 := by
  have hh : (2:ℝ)*Z.totient = Z := by exact_mod_cast h.totient
  have hp := Nat.totient_pos.mpr h.pp.pos
  rw [rate,h.base,← hh]
  field_simp
  ring

theorem Dyad.score_id (h : Dyad Z) (k : ℕ) :
    score k Z * Z = 2*k * Real.log 2 := by rw [score_eq,mul_assoc,h.rate_id]; ring

theorem Dyad.rate_double (h : Dyad Z) : rate Z = 2 * rate (2*Z) := by
  apply mul_right_cancel₀ (by exact_mod_cast h.pp.ne_zero : (Z:ℝ) ≠ 0)
  rw [h.rate_id,← h.double.rate_id,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem Dyad.dvd (h : Dyad Z) (hz : Dyad z) (hu : z ≤ Z) : z ∣ Z := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := hz
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu)

theorem dyad_iff (hp : IsPrimePow P) : Dyad P ↔ P.minFac = 2 := by
  refine ⟨Dyad.base,?_⟩
  obtain ⟨p,i,hp',rfl⟩ := power_cases hp
  rw [minFac_pow_succ hp']
  rintro rfl
  exact ⟨i,rfl⟩

def reservedTime (P Z : ℕ) := if P.minFac = 2 then Z else P*Z

def edgePrice (n k P Z : ℕ) := if P.minFac = 2 then score k Z else mix n k P Z

structure Edge (P n k Z : ℕ) : Prop where
  dyad : Dyad Z
  hit : level k ≤ edgePrice n k P Z
  last : edgePrice n k P (2*Z) < level k
  half : P.minFac = 2 → P ∣ Z/2

theorem Range.edge_limit (h : Range n k) (hp : IsPrimePow P) (hz : Dyad Z)
    (hu : level k ≤ edgePrice n k P Z) : Z ≤ 2*k := by
  rw [edgePrice] at hu
  split_ifs at hu with he
  · exact cutoff_power h.pos hz.pp hu
  have ht : Pair P Z := ⟨hp,hz.pp,by rwa [hz.base]⟩
  rw [mix_comm] at hu
  exact cutoff_power h.pos hz.pp (hu.trans (h.mix_control ht.swap))

theorem Range.last_edge (h : Range n k) (hp : IsPrimePow P) (hz : Dyad z)
    (hu : level k ≤ edgePrice n k P z) (hh : P.minFac = 2 → 2*P ≤ z) :
    ∃ Z, Edge P n k Z ∧ ∀ x, Dyad x → level k ≤ edgePrice n k P x → x ≤ Z := by
  let S := (Icc 1 (2*k)).filter fun x => Dyad x ∧ level k ≤ edgePrice n k P x
  have hs : S.Nonempty := ⟨z,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hz.pp.pos,h.edge_limit hp hz hu⟩,hz,hu⟩⟩
  let Z := S.max' hs
  have hm : Z ∈ S := max'_mem _ hs
  obtain ⟨hz',hu'⟩ := (mem_filter.mp hm).2
  have hmax (x : ℕ) (hx : Dyad x) (hb : level k ≤ edgePrice n k P x) : x ≤ Z :=
    le_max' S x (mem_filter.mpr ⟨mem_Icc.mpr ⟨hx.pp.pos,h.edge_limit hp hx hb⟩,hx,hb⟩)
  refine ⟨Z,⟨hz',hu',lt_of_not_ge (fun he => ?_),?_⟩,hmax⟩
  · have := hmax _ hz'.double he
    have := hz'.pp.pos
    omega
  intro he
  have hd := hz'.dvd ((dyad_iff hp).mpr he).double ((hh he).trans (hmax _ hz hu))
  obtain ⟨u,hu⟩ := hd
  rw [hu,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact dvd_mul_right _ _

theorem Family.has_edge (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, ∃ Z, Edge P (sites P Q r) (demand Q r) Z ∧
      ∀ x, Dyad x → level (demand Q r) ≤ edgePrice (sites P Q r) (demand Q r) P x → x ≤ Z := by
  obtain ⟨A,hA⟩ := cheb_exists
  by_cases hp : P.minFac = 2
  · have hd := ((dyad_iff h.left).mpr hp).double
    filter_upwards [h.mild hA,h.level_small 1 (rate_pos hd.pp)] with r hm hr
    refine hm.1.last_edge h.left hd ?_ (fun _ => le_rfl)
    rw [edgePrice,if_pos hp,score_eq,mul_comm (demand Q r:ℝ)]
    rw [one_mul] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast
      (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) r).trans (h.k_lower r)) (rate_pos hd.pp).le)
  filter_upwards [h.mild hA,h.deep_left,h.level_small 1
    (mul_pos (half_pos (rate_pos h.left)) (rate_pos dyad_two.pp))] with r hm hd hr
  refine hm.1.last_edge h.left dyad_two ?_ (fun e => (hp e).elim)
  rw [edgePrice,if_neg hp,mix]
  have hu := mul_le_mul_of_nonneg_right hd (rate_pos dyad_two.pp).le
  linarith only [hu,hr,mul_nonneg (Nat.cast_nonneg (α:=ℝ)
    (b (sites P Q r) (demand Q r) 2)) (rate_pos h.left).le]

end
end XII
