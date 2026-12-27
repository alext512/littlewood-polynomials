import LocalXII.Session

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve
variable {n d s j D : ℕ} {m g b : ℕ → ℕ} {mode : Option ℤ} {U J H L P G : ℤ[X]} {A B W : ℝ[X]} {bad : Option ℂ}

open Compression
variable {x : Data} {b₀ w : ℕ}

def update (G : ℤ[X]) (mode : Option ℤ) (x : Data) (n D b : ℕ) (u : Vec G) : Vec G :=
  u + fromWord G (readList (G.map toReal) n D b mode x.logs)

theorem readback (h : Signed L d) (c : GcdOf L d G) (small : Reduced n D x)
    (long : 100*D^7 ≤ n) (le : b₀ ≤ n) (mode : Option ℤ) (W : ℝ[X]) :
    update G mode x n D b₀ (pref G W.coeff b₀) =
      pref G (Data.real n D mode x W).coeff b₀ := by
  rw [update,readList_eq small.small long (c.monic.map toReal) (reverse_closed h c) le]
  rw [clip,vector G c.monic]
  simp only [pref,Data.real,coeff_add,add_smul,sum_add_distrib]

def localSign (L G : ℤ[X]) (d w n D : ℕ) (mode : Option ℤ) (x : Data)
    (i : ℕ) (u v : Vec G) : ℤ :=
  answer L G d w n i mode (tip G n (x.early + first D x.logs))
    (update G mode x n D (ask w n i mode 0) u)
    (update G mode x n D (ask w n i mode 1) v)

def reply (L G : ℤ[X]) (d w n D : ℕ) (mode : Option ℤ) (x : Data)
    (oracle : ℕ → Vec G) (i : ℕ) :=
  localSign L G d w n D mode x i (oracle (ask w n i mode 0)) (oracle (ask w n i mode 1))

theorem reply_word (h : Signed L d) (c : GcdOf L d G) (small : Reduced n D x)
    (long : 100*D^7 ≤ n) (mode : Option ℤ) (w : ℕ) (W : ℝ[X]) {oracle : ℕ → Vec G}
    (exact : ∀ b ≤ n, oracle b = pref G W.coeff b) :
    reply L G d w n D mode x oracle = blocks L G d w n
      (pref G (castZ (Data.integer n D mode x).coeff) (n/2))
      (pref G (Data.real n D mode x W).coeff) mode := by
  funext i
  have fit (j) : ask w n i mode j ≤ n := (cut_le _ _ _).trans (Input.extent_le _ _)
  rw [reply,localSign,exact _ (fit 0),exact _ (fit 1),tip_value c.monic mode small.fits,
    readback h c small long (fit 0),readback h c small long (fit 1),two_queries]
  rfl

theorem on_range (G : ℤ[X]) (f : ℕ → ℝ) (le : b₀ ≤ n) :
    pref G f b₀ = pref G (pack n f).coeff b₀ :=
  sum_congr rfl fun i hi => by rw [pack_coeff f ((mem_range.mp hi).trans_le le)]

end Schedule

end
end LocalXII
