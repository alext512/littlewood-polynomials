import XII.Pin

/-! The two exact retained lists, actual quotient by the deleted factor, and every parent divisor. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d t Z : ℕ} {m : ℕ → ℕ} {B H G : ℤ[X]} {z : ℂ} {τ : ℝ}

def omitted (P Q n k d : ℕ) := if d = P*Q then 0 else copies n k d

def pureRows (n k d : ℕ) := if d = 1 ∨ IsPrimePow d then copies n k d else 0

def Deletion (P Q n k : ℕ) (m : ℕ → ℕ) : Prop :=
  m = omitted P Q n k ∨ P.minFac = 2 ∧ m = pureRows n k

theorem Deletion.le (h : Deletion P Q n k m) (d : ℕ) : m d ≤ copies n k d := by
  rcases h with rfl|⟨_,rfl⟩
  · unfold omitted
    split <;> omega
  unfold pureRows
  split <;> omega

theorem Deletion.dvd (h : Deletion P Q n k m) (hr : Range n k) :
    layers (4*k) m ∣ modulus n k := by
  rw [hr.modulus_eq]
  exact layers_dvd fun d _ => h.le d

theorem Deletion.missing (h : Deletion P Q n k m) (hp : Pair P Q) : m (P*Q) = 0 := by
  rcases h with rfl|⟨_,rfl⟩
  · exact if_pos rfl
  exact if_neg (not_or.mpr ⟨hp.ne,hp.not_pp⟩)

theorem Deletion.one (h : Deletion P Q n k m) (hp : Pair P Q) : m 1 = k := by
  rcases h with rfl|⟨_,rfl⟩
  · rw [omitted,if_neg hp.ne.symm,copies_one]
  rw [pureRows,if_pos (Or.inl rfl),copies_one]

theorem Deletion.pp (h : Deletion P Q n k m) (hp : Pair P Q) (hd : IsPrimePow d) :
    m d = copies n k d := by
  rcases h with rfl|⟨_,rfl⟩
  · exact if_neg fun e : d = P*Q => hp.not_pp (e ▸ hd)
  exact if_pos (Or.inr hd)

theorem Deletion.at_Q (h : Deletion P Q n k m) (hb : Balanced P Q r n k L) :
    m Q = r+2 := (h.pp hb.toPair hb.right).trans hb.q_copies

theorem Deletion.at_t (h : Deletion P Q n k m) (hb : Companion P Q r n k L t) : m t = 1 := by
  rcases h with rfl|⟨he,rfl⟩
  · rw [omitted,if_neg hb.ne_s,hb.simple]
  rw [pureRows,if_pos (Or.inr (hb.pure he)),hb.simple]

theorem radix_ge (hp : IsPrimePow P) : 1 < radix P := by
  unfold radix
  split
  · exact hp.one_lt
  exact (Nat.minFac_prime hp.ne_one).one_lt

theorem parent_lt (hp : Pair P Q) : parent P Q < P*Q :=
  Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self hp.left.pos (radix_ge hp.left)) hp.right.pos

theorem Balanced.down (h : Balanced P Q r n k L) (he : d ∣ P*Q) :
    0 < copies n k d := by
  by_cases hh : d = 1
  · rw [hh,copies_one]; exact h.pos
  have ha := h.mono d (P*Q) h.s_pos he
  rw [raised_of_ne h.toPair.ne,raised_of_ne hh,h.active] at ha
  exact ha

theorem Deletion.parents (h : Deletion P Q n k m) (hb : Balanced P Q r n k L)
    (he : d ∣ parent P Q) : 0 < m d := by
  have hlt := (Nat.le_of_dvd (parent_pos hb.toPair) he).trans_lt (parent_lt hb.toPair)
  have hc := hb.down (he.trans (parent_dvd P Q))
  rcases h with rfl|⟨hu,rfl⟩
  · rwa [omitted,if_neg hlt.ne]
  have hp : d ∣ Q := by rwa [parent,child_binary hb.left hu,one_mul] at he
  rw [pureRows,if_pos (or_iff_not_imp_left.mpr (fun hn => hb.right.dvd hp hn))]
  exact hc

theorem quotient_exact (hm : B.Monic) (he : H = B*G) : H /ₘ B = G := by
  have hh := modByMonic_add_div H hm
  rw [(modByMonic_eq_zero_iff_dvd hm).mpr ⟨G,he⟩,zero_add] at hh
  exact mul_left_cancel₀ hm.ne_zero (hh.trans he)

theorem Balanced.delete_eq (h : Balanced P Q r n k L) :
    modulus n k = cyclotomic (P*Q) ℤ * layers (4*k) (omitted P Q n k) := by
  have hh := h.active_index h.s_pos h.s_active
  have hu : coRows (4*k) (omitted P Q n k) (P*Q) = coRows (4*k) (copies n k) (P*Q) := by
    apply prod_congr rfl
    intro d hd
    rw [omitted,if_neg (mem_erase.mp hd).1]
  rw [h.modulus_eq,split_row hh,split_row hh,h.active,pow_one,hu,omitted,if_pos rfl,
    pow_zero,one_mul]

theorem Balanced.delete_quotient (h : Balanced P Q r n k L) :
    modulus n k /ₘ cyclotomic (P*Q) ℤ = layers (4*k) (omitted P Q n k) :=
  quotient_exact (cyclotomic.monic _ _) h.delete_eq

end
end XII
