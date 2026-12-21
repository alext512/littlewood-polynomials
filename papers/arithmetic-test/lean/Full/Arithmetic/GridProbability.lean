import Arithmetic.GridHit

/-! Applying Lemma 1 to both tables after the uniform lifting step. -/
namespace Arithmetic.Grid
open Finset Polynomial Fourier
noncomputable section

variable {m n k b : ℕ} {a : ℝ} {w : ℕ → ℝ} {G H : ℤ[X]} {r : Bool}

abbrev Ready (m n k : ℕ) (r : Bool) (a : ℝ) (G H : ℤ[X]) (w : ℕ → ℝ) :=
  Prepared n k r (orderPoly m k) (listPoly (retained m k a)) G (strongPoly m k)
    H w (delta m a / 2)

theorem ready_match (hs : Roster m k (retained m k a)) (h : Ready m n k r a G H w) :
    (tablePoly (orderPoly m k) (listPoly (retained m k a))).map toReal ∣
      wordPoly ℝ n w - H.map toReal := by
  apply Dvd.dvd.trans _ h.matched
  exact Polynomial.map_dvd _ (mul_dvd_mul_left _ (mul_dvd_mul_left _ (list_dvd hs.sub)))

theorem ready_small (h : Ready m n k r a G H w) (i : ℕ) (hi : i < n) :
    |w i| ≤ 1 - 2 * (delta m a / 16) := by
  linarith [delta_pos m a,h.small _ hi]

theorem full_probability (hs : Roster m k (retained m k a))
    (hn : InBlock m n) (hc : CloseGrid m n k a) (h : Ready m n k false a G H w) :
    (2:ℝ)^(-modeCost m k (retained m k a)) <
      ∑ f ∈ hits (table hs n) (restrictTo n H.coeff), Biased.weight (restrictTo n w) f := by
  have hH := h.lift.1.trans_lt (show n-1 < n by have := hn.pos; omega)
  exact LocalFourier.lemma_one hn (table_size hs n)
    (fun j => h.lift.odd j.isLt) (table_matches hs hH (ready_match hs h))
    (fun i => ready_small h _ i.isLt) (close_full hs hc hH h.matched)

theorem paired_probability (hs : Roster m k (retained m k a))
    (hn : InBlock m (b+b)) (hc : CloseGrid m (b+b) k a)
    (h : Ready m (b+b) k true a G H w) :
    (2:ℝ)^(-modeCost m k (retained m k a)) <
      ∑ f ∈ hits (folded hs b) (restrictTo b H.coeff), Biased.weight (restrictTo b w) f := by
  have hH := h.lift.1.trans_lt (show b+b-1 < b+b by have := hn.pos; omega)
  have he := h.lift.meets hn.pos rfl
  have hw := h.reflected rfl
  exact LocalFourier.lemma_one hn (folded_size hs b)
    (fun j => h.lift.odd (by omega)) (folded_matches hs hH he hw (ready_match hs h))
    (fun i => ready_small h _ (by omega)) (close_paired hs hc hH he hw h.matched)

theorem reciprocal_cost (m k : ℕ) (s : Finset ℕ) :
    (2:ℝ)^(-modeCost m k s) =
      1/2 * ((LocalFourier.modulus m k:ℝ)^rowCount m k s)⁻¹ := by
  rw [modeCost,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    LocalFourier.frequency_size _ (LocalFourier.modulus_pos _ _),mul_inv,one_div]

end
end Arithmetic.Grid
