import LocalXII.LeftBook
import LocalXII.ChosenD
import LocalXII.TheoremD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve
variable {n d s j D : ℕ} {m g b : ℕ → ℕ} {mode : Option ℤ} {U J H L P G : ℤ[X]} {A B W : ℝ[X]} {bad : Option ℂ}

open Compression Input

structure Data where
  early : ℤ[X]
  logs : Book

def baseAt (n : ℕ) (mode : Option ℤ) (G V : ℤ[X]) :=
  (blank n mode + mix n V mode)%ₘ G

inductive Issued (P G : ℤ[X]) (mode : Option ℤ) (m g : ℕ → ℕ) (n D : ℕ)
    (T : ℤ[X]) (E : ℝ[X]) : Data → Prop
  | issue {V U : ℤ[X]} {l : Book} (fit : Decision P T n mode V U)
    (done : Record n D mode m G (baseAt n mode G (2 * complete mode V U)) E g l) :
    Issued P G mode m g n D T E ⟨2 * complete mode V U,l⟩

theorem issue_exists (hn : 0 < n) (fr : Frame n mode H W)
    (hp : P.Monic) (recip : P ∣ P.reverse) (G : ℤ[X]) (m g : ℕ → ℕ) (D : ℕ) (E : ℝ[X]) :
    ∃ x, Issued P G mode m g n D (H%ₘ P) E x := by
  obtain ⟨V,U,d⟩ := solvable hn fr hp recip
  obtain ⟨l,r⟩ := record_exists n D mode m g G (baseAt n mode G (2 * complete mode V U)) E
  exact ⟨_,Issued.issue d r⟩

def Data.integer (n D : ℕ) (mode : Option ℤ) (x : Data) :=
  blank n mode + mix n (x.early + first D x.logs) mode

def Data.real (n D : ℕ) (mode : Option ℤ) (x : Data) (W : ℝ[X]) :=
  W + rSum n D mode x.logs

structure Reduced (n D : ℕ) (x : Data) : Prop where
  short : x.early.natDegree ≤ D
  small : LeanBook D x.logs
  fits : (x.early + first D x.logs).natDegree < n/2

structure Built (m g : ℕ → ℕ) (n D : ℕ) (mode : Option ℤ) (H : ℤ[X]) (W : ℝ[X])
    (a : ℝ) (x : Data) : Prop extends Reduced n D x where
  frame : Frame n mode (Data.integer n D mode x) (Data.real n D mode x W)
  keep : layers D (shared m g) ∣ Data.integer n D mode x-H
  agree : Agree (layers D g) (Data.integer n D mode x) (Data.real n D mode x W)
  protect : Protect m g (Data.integer n D mode x) mode
  budget : Patch (Data.real n D mode x W-W) n (4*(D:ℝ)^9*a)

theorem issued_correct {x : Data} {a : ℝ} (hd : 1 ≤ D) (long : 100*D^7 ≤ n)
    (size : (layers D g).natDegree ≤ D) (offer : Offer m g D n a)
    (fr : Frame n mode H W) (ok : Agree (layers D (shared m g)) H W)
    (rc : Issued (layers D (shared m g)) (layers D g) mode m g n D
      (H%ₘ layers D (shared m g)) (W%ₘ (layers D g).map toReal) x) :
    Built m g n D mode H W a x := by
  have far := (long_enough hd long).1
  have lo : (layers D (shared m g)).natDegree ≤ D := by
    refine le_trans (natDegree_le_of_dvd ?_ (layers_monic D g).ne_zero) size
    exact (common_layers D m g).output
  cases rc with
  | @issue V U l d r =>
    obtain ⟨ss,ef,retain⟩ := system_correct (by omega) fr (layers_monic D _)
      (layer_rc hd _) (by omega) d.digits d.quotient
    have ea : Agree (layers D (shared m g)) (lifted n mode (complete mode V U)) W := by
      have m := Polynomial.map_dvd toReal retain
      rw [Polynomial.map_sub] at m
      unfold Agree
      convert dvd_sub ok m using 1
      abel
    obtain ⟨compact,frame,keep,agree,pt,cost⟩ := r.budget (layers_monic D g)
      size hd dvd_rfl long offer ef ea
    have sh : (2 * complete mode V U).natDegree ≤ D :=
      natDegree_mul_le.trans (by rw [natDegree_ofNat,zero_add]; exact ss.small.trans lo)
    have fit := first_short compact hd
    refine ⟨⟨sh,compact,(natDegree_add_le _ _).trans_lt (max_lt
      (show (2 * complete mode V U).natDegree < n/2 by omega) (show (first D l).natDegree < n/2 by omega))⟩,?_,?_,?_,?_,cost⟩
    · rw [Data.integer,← combine]; exact frame
    · rw [Data.integer,← combine,← sub_add_sub_cancel _ (lifted n mode (complete mode V U)) _]
      exact dvd_add keep retain
    · rw [Data.integer,← combine]; exact agree
    · rw [Data.integer,← combine]; exact pt

end Schedule

end
end LocalXII
