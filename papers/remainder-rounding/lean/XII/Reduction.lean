import XII.Powering

/-! Integer arithmetic for binary powering, with every partial sum bounded. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k i j d m : ℕ} {P U V : ℤ[X]}

theorem coord_small (hp : P.Monic) (hj : j < P.natDegree) (i : ℕ) :
    coord P j i = if i=j then 1 else 0 := by
  have hh : (X^j:ℤ[X]).degree < P.degree := by
    rw [degree_X_pow,degree_eq_natDegree hp.ne_zero]
    exact_mod_cast hj
  rw [coord,(modByMonic_eq_self_iff hp).mpr hh,coeff_X_pow]

theorem coord_step (hp : P.Monic) (m i : ℕ) :
    coord P (m+P.natDegree) i = -∑ j ∈ range P.natDegree, P.coeff j * coord P (m+j) i := by
  have he := coord_recurs hp (m+P.natDegree+1) i m (by omega)
  rw [drive_range _ _ _ (Nat.lt_succ_self _),Nat.succ_eq_add_one,Finset.sum_range_succ,hp.coeff_natDegree,one_mul] at he
  exact eq_neg_of_add_eq_zero_right he

theorem product_column (P : ℤ[X]) (hu : U.natDegree < d) (hv : V.natDegree < d) (i : ℕ) :
    (U*V %ₘ P).coeff i =
      ∑ a ∈ range d, ∑ b ∈ range d, U.coeff a * V.coeff b * coord P (a+b) i := by
  conv_lhs => rw [← F167.on_sites hu,← F167.on_sites hv]
  rw [wordPoly,wordPoly,sum_mul,← modByMonicHom_apply,_root_.map_sum,finset_sum_coeff]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,_root_.map_sum,finset_sum_coeff]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm,← pow_add,← _root_.map_mul,C_mul',map_smul,modByMonicHom_apply,
    coeff_smul,smul_eq_mul,coord]

theorem Range.size_F_digit (h : Range n k) : Size (digitBound n k) (modulus n k) := by
  have hn := h.npos
  have hu : 2^rank n k ≤ digitBound n k := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left (capCol n k) hn)
    exact (Nat.pow_le_pow_left (by omega : 2 ≤ 1+2*n) _).trans (F167.cap_dominates h.rank_pos _)
  exact fun i => (h.size_F i).trans (by exact_mod_cast hu)

theorem Range.digit_ge (h : Range n k) : n ≤ digitBound n k :=
  Nat.le_mul_of_pos_right _ h.col_pos

theorem Range.coord_digit (h : Range n k) (hj : j ≤ n) (i : ℕ) :
    |coord (modulus n k) j i| ≤ (digitBound n k:ℤ) :=
  (h.coord_size hj i).trans (by exact_mod_cast (Nat.le_mul_of_pos_left (capCol n k) h.npos))

theorem sum_width {ι : Type} (S : Finset ι) (f : ι → ℤ) {u v : ℕ}
    (hu : S.card ≤ u) (hv : ∀ i ∈ S, |f i| ≤ (v:ℤ)) :
    |∑ i ∈ S, f i| ≤ ((u*v:ℕ):ℤ) := by
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ hv)).trans ?_
  rw [nsmul_eq_mul]
  exact_mod_cast Nat.mul_le_mul_right v hu

theorem Guards.coord_step_width (h : Guards n k) (i m : ℕ)
    (hm : m+(modulus n k).natDegree ≤ n)
    (S : Finset ℕ) (hs : S ⊆ range (modulus n k).natDegree) :
    |∑ j ∈ S, (modulus n k).coeff j * coord (modulus n k) (m+j) i| ≤
      ((digitBound n k ^ 3:ℕ):ℤ) := by
  rw [pow_succ']
  apply sum_width
  · have hh := card_le_card hs
    rw [card_range] at hh
    exact hh.trans (h.mod_short.le.trans h.digit_ge)
  intro j hj
  rw [abs_mul,Nat.cast_pow,sq]
  have := mem_range.mp (hs hj)
  exact mul_le_mul (h.size_F_digit j) (h.coord_digit (by omega) i) (abs_nonneg _) (by positivity)

theorem Guards.product_width (h : Guards n k) (i : ℕ)
    (hu : Size (digitBound n k) U) (hv : Size (digitBound n k) V)
    (S : Finset (ℕ × ℕ)) (hs : S ⊆ range (modulus n k).natDegree ×ˢ range (modulus n k).natDegree) :
    |∑ ab ∈ S, U.coeff ab.1 * V.coeff ab.2 * coord (modulus n k) (ab.1+ab.2) i| ≤
      ((digitBound n k ^ 5:ℕ):ℤ) := by
  rw [show (5:ℕ)=2+3 by decide,pow_add]
  apply sum_width
  · have hh := card_le_card hs
    rw [card_product,card_range] at hh
    rw [sq]
    exact hh.trans (Nat.mul_le_mul (h.mod_short.le.trans h.digit_ge)
      (h.mod_short.le.trans h.digit_ge))
  intro ab hab
  obtain ⟨ha,hb⟩ := mem_product.mp (hs hab)
  rw [mem_range] at ha hb
  have he : ab.1+ab.2 ≤ n := by have := h.mod_room; omega
  rw [abs_mul,abs_mul,Nat.cast_pow,pow_succ,sq]
  exact mul_le_mul (mul_le_mul (hu _) (hv _) (abs_nonneg _) (by positivity))
    (h.coord_digit he i) (abs_nonneg _) (by positivity)

end
end XII
