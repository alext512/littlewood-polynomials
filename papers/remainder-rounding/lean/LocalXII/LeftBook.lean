import LocalXII.ReadBook

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve
variable {n d s j D : ℕ} {m g b : ℕ → ℕ} {mode : Option ℤ} {U J H L P G : ℤ[X]} {A B W : ℝ[X]} {bad : Option ℂ}

open Compression Input

variable {l : Book} {Q K : ℤ[X]}

def first (D : ℕ) : Book → ℤ[X]
  | [] => 0
  | e::l => first D l + e.inc D

theorem first_mix (n D : ℕ) (mode : Option ℤ) (l : Book) :
    mix n (first D l) mode = zSum n D mode l := by
  induction l with
  | nil => cases mode <;> simp [first,mix,zSum]
  | cons e l ih => rw [first,mix_add,ih,zSum]

theorem first_short (p : LeanBook D l) (hd : 0 < D) : (first D l).natDegree < D := by
  induction l with
  | nil => simpa [first]
  | cons e l ih =>
    have sm : LeanBook D l :=
      ⟨le_trans (Nat.le_succ _) p.1,fun t ht => p.2 _ (List.mem_cons_of_mem _ ht)⟩
    exact add_small (ih sm) (p.2 e List.mem_cons_self).tiny

theorem left_prefix (n : ℕ) (mode : Option ℤ) (low : K.natDegree < n/2) :
    clip (n/2) (blank n mode + mix n K mode) = pack (n/2) (fun _ => 1) + K := by
  have h : n/2 ≤ extent n mode := by cases mode <;> simp [extent,Nat.div_le_self]
  have z : (seed n mode).natDegree < extent n mode :=
    pack_width ((Nat.zero_le _).trans_lt (low.trans_le h)) _
  rw [clip_add,blank]
  congr 1
  · ext i
    rw [clip,Compression.site,Compression.site]
    split
    next hi => rw [left_read z (hi.trans_le h),seed,pack_coeff _ (hi.trans_le h)]
    next => rfl
  · ext i
    rw [clip,Compression.site]
    split
    next hi => exact left_read (low.trans_le h) (hi.trans_le h)
    next hi => exact (coeff_eq_zero_of_natDegree_lt (low.trans_le (le_of_not_gt hi))).symm

def tip (G : ℤ[X]) (n : ℕ) (K : ℤ[X]) :=
  fromWord G (((pack (n/2) (fun _ => (1:ℤ)) + K) %ₘ G).map toReal)

theorem tip_value (hp : G.Monic) (mode : Option ℤ) (low : K.natDegree < n/2) :
    tip G n K = pref G (castZ (blank n mode + mix n K mode).coeff) (n/2) := by
  rw [tip,← left_prefix n mode low,Polynomial.map_modByMonic toReal hp,← vector G hp,
    pack_cast]
  rfl

theorem combine (n D : ℕ) (mode : Option ℤ) (K : ℤ[X]) (l : Book) :
    blank n mode + mix n K mode + zSum n D mode l =
      blank n mode + mix n (K + first D l) mode := by
  rw [mix_add,first_mix,add_assoc]

end Schedule

end
end LocalXII
