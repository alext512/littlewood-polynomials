import Residues.Cross

open Finset
namespace Residues
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {J r q : ℕ} {D R : Finset ℕ} {ms : List ℕ}
variable {g : ℕ → ℕ → K} {T : ℤ → K}

theorem unchanged (h : Ready J D ms) (sub : R ⊆ D) (cen : Centered R g)
    (keep : Fixed J T) (v l : Seq K) (S : K) :
    score (output J ms R g S v l) T = score v T := by
  rw [score_output,keeps keep h.positive]
  have zero : (∑ p ∈ R, score (chain J ms l) (fun i => T i * table p (g p) i)) = 0 :=
    sum_eq_zero fun p hp => against_fixed h (sub hp) keep l (cen p hp)
  rw [zero,zero_div,add_zero]

theorem removed (h : Ready J D ms) (sub : R ⊆ D) (cen : Centered R g)
    (hq : q ∈ D) (keep : Fixed J T) (v l : Seq K) (S : K) (f : ℕ → K) :
    score (output J ms R g S v l) (fun i => T i * table q f i) =
      score v T * mean q f +
        if q ∈ R then (score l T / S) * mean q (fun k => g q k * f k) else 0 := by
  rw [score_output,weighted h hq keep,collapse h sub cen hq keep]
  split <;> ring

theorem removed_plain (h : Ready J D ms) (sub : R ⊆ D) (cen : Centered R g)
    (hq : q ∈ D) (v l : Seq K) (S : K) (f : ℕ → K) :
    score (output J ms R g S v l) (table q f) =
      mass v * mean q f +
        if q ∈ R then (mass l / S) * mean q (fun k => g q k * f k) else 0 := by
  simpa only [one_mul,mass] using removed h sub cen hq (fixed_one J) v l S f

theorem retained_class (h : Ready J D ms) (sub : R ⊆ D) (cen : Centered R g)
    (hr : 0 < r) (hd : r ∣ J) (v l : Seq K) (S : K) (a : ℕ) :
    classSum r a (output J ms R g S v l) = classSum r a v := by
  rw [as_score,as_score]
  exact unchanged h sub cen (fixed_res hr hd (cell a)) v l S

theorem removed_class (h : Ready J D ms) (sub : R ⊆ D) (cen : Centered R g)
    (hq : q ∈ D) (v l : Seq K) (S : K) {a : ℕ} (ha : a < q) :
    classSum q a (output J ms R g S v l) =
      (mass v + if q ∈ R then (mass l / S) * g q a else 0) / q := by
  rw [as_score,removed_plain h sub cen hq,cell_mean ha,mean_times_cell ha]
  split <;> ring

theorem normalized (h : Ready J D ms) (sub : R ⊆ D) (cen : Centered R g)
    (hq : q ∈ D) (v l : Seq K) (S : K) (N : ℕ) {f : ℕ → K} (zero : mean q f = 0) :
    score (output J ms R g S v l) (table q f) / N =
      if q ∈ R then ((mass l / N) / S) * mean q (fun k => g q k * f k) else 0 := by
  rw [removed_plain h sub cen hq,zero]
  split <;> ring

end
end Residues
