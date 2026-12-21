import Arithmetic.GridCenter
import Arithmetic.CycloEntries

/-! The integer table of §5, in the two conventions for independent sites.
The choice of enumeration only names the rows. -/
namespace Arithmetic.Grid
open Finset Polynomial
noncomputable section

variable {m n k b Q : ℕ} {a : ℝ} {s : Finset ℕ}

def labels (hs : Roster m k s) : Fin (rowCount m k s) ≃ Row m k (k+1) s :=
  (Fintype.equivFinOfCardEq (row_card hs)).symm

def table (hs : Roster m k s) (n : ℕ) : Biased.Table n (rowCount m k s) :=
  fun i t => columns (labels hs t) i

def folded (hs : Roster m k s) (b : ℕ) : Biased.Table b (rowCount m k s) :=
  fun i t => columns (labels hs t) i + (-1:ℤ)^k * columns (labels hs t) (b+b-1-i)

theorem table_size (hs : Roster m k s) (n : ℕ) (t : Fin (rowCount m k s)) :
    ∑ i, |table hs n i t| ≤ (n:ℤ)^(k+1) := by
  have h := sum_le_card_nsmul univ (fun j => |table hs n j t|) ((n:ℤ)^k)
    (fun j _ => entry_bound hs (labels hs t) j.isLt)
  rwa [card_univ,Fintype.card_fin,nsmul_eq_mul,← pow_succ'] at h

theorem folded_size (hs : Roster m k s) (b : ℕ) (t : Fin (rowCount m k s)) :
    ∑ i, |folded hs b i t| ≤ ((b+b:ℕ):ℤ)^(k+1) := by
  refine le_trans ?_ (table_size hs (b+b) t)
  change _ ≤ ∑ j : Fin (b+b), |columns (labels hs t) j|
  rw [Fin.sum_univ_eq_sum_range (fun j => |columns (labels hs t) j|),sum_halves]
  apply sum_le_sum
  intro i _
  rw [folded]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg_one_pow,one_mul]

def phase (hs : Roster m k s) (v : Biased.Mode (rowCount m k s) Q) (j : ℕ) : ℝ :=
  (1 / (Q:ℝ)) * ∑ t, (v t).val * (columns (labels hs t) j:ℝ)

def pairedPhase (hs : Roster m k s) (v : Biased.Mode (rowCount m k s) Q) (b : ℕ) :=
  phase hs v + reflectSeq (b+b) k (phase hs v)

theorem phase_span (hs : Roster m k s) (v : Biased.Mode (rowCount m k s) Q) (n : ℕ) :
    BaseSpan m n k s (phase hs v) := by
  rw [base_span_iff hs,← product_top hs,columns_recurs hs]
  refine ⟨fun t => (1 / (Q:ℝ)) * (v ((labels hs).symm t)).val,fun j _ => ?_⟩
  rw [phase,← (labels hs).sum_comp (fun t => 1 / (Q:ℝ) * (v ((labels hs).symm t)).val *
    (columns t j:ℝ)),mul_sum]
  simp only [Equiv.symm_apply_apply,mul_assoc]

theorem paired_span (hs : Roster m k s) (v : Biased.Mode (rowCount m k s) Q) (b : ℕ) :
    BaseSpan m (b+b) k s (pairedPhase hs v b) := by
  have hg := hs.room.1
  have hk : k ≤ 2*block m := (hs.room.order_le hs.bound).trans (by omega)
  have he := (base_span_iff hs _).mp (phase_span hs v (b+b))
  apply (base_span_iff hs _).mpr
  exact he.add (he.reflect_prev (cast_reverse
    (table_monic (order_monic (by omega) hk) (list_monic _))
    (table_reciprocal (reverse_order (by omega) hk)
      (reverse_list _ fun _ hi => hs.primePow hi))))

theorem phase_reflects (hs : Roster m k s) (v : Biased.Mode (rowCount m k s) Q) (b : ℕ) :
    Reflects (b+b) k (pairedPhase hs v b) := by
  intro i hi
  simp only [pairedPhase,Pi.add_apply,reflectSeq,show b+b-1-(b+b-1-i) = i by omega]
  rw [mul_add,← mul_assoc,sign_sq,one_mul,add_comm]

theorem angle_paired (hs : Roster m k s) (v : Biased.Mode (rowCount m k s) Q)
    (i : Fin b) :
    LocalFourier.angle (folded hs b) v i = pairedPhase hs v b i := by
  simp only [LocalFourier.angle,folded,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,mul_add,sum_add_distrib,pairedPhase,Pi.add_apply,
    reflectSeq,phase]
  rw [mul_left_comm ((-1:ℝ)^k) (1/(Q:ℝ)),add_right_inj]
  apply congrArg ((1/(Q:ℝ)) * ·)
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem u_full (hs : Roster m k s) (v : Biased.Mode (rowCount m k s) Q) (i : Fin n) :
    LocalFourier.u (table hs n) v i = centeredGrid (phase hs v) i := by
  rw [LocalFourier.u,LocalFourier.adjust,Int.cast_neg,centeredGrid,center,sub_eq_add_neg]
  rfl

theorem u_paired (hs : Roster m k s) (v : Biased.Mode (rowCount m k s) Q) (i : Fin b) :
    LocalFourier.u (folded hs b) v i = centeredGrid (pairedPhase hs v b) i := by
  rw [LocalFourier.u,LocalFourier.adjust,Int.cast_neg,angle_paired,centeredGrid,center,
    sub_eq_add_neg]

theorem paired_squares (hs : Roster m k s) (v : Biased.Mode (rowCount m k s) Q) (b : ℕ) :
    ∑ i ∈ range (b+b), (centeredGrid (pairedPhase hs v b) i)^2 =
      2 * ∑ i, (LocalFourier.u (folded hs b) v i)^2 := by
  rw [centered_sum (phase_reflects hs v b)]
  simp only [u_paired]

end
end Arithmetic.Grid
