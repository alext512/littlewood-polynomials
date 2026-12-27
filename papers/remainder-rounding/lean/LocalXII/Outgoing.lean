import LocalXII.EncodedQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
open Input
variable {U V J : ℤ[X]} {a : Data}
theorem StoredQ.tip_bits (hp : Circle D G) (val : ∀ σ, mode = some σ → Bit σ)
    (low : D < n) (red : Reduced n D a) (h : StoredQ D n mode a u v q) :
    SignReserve.Short (u+3+mapBits D n)
      (tip G n (a.early + first D a.logs)) := by
  let V := a.early + first D a.logs
  let R := pack (n/2) (fun _ => (1:ℤ)) + V
  have int := h.bytes.integer val low red
  have f : Bits (u+3) R := by
    change Bits _ (pack (n/2) _ + _)
    rw [← left_prefix n mode red.fits,bits_iff]
    intro i
    rw [Compression.clip,Compression.site]
    split
    · exact bits_iff.mp int _
    · rw [abs_zero]; positivity
  have len : R.natDegree ≤ n := by
    have d : 0 < n/2 := (Nat.zero_le _).trans_lt red.fits
    exact (natDegree_add_le _ _).trans ((max_lt (pack_width d _) red.fits).le.trans
      (Nat.div_le_self _ _))
  have p := f.rem hp len
  refine ⟨1,by decide,by rw [abs_one]; exact one_le_pow₀ (by decide),fun i => ?_⟩
  refine ⟨(R%ₘ G).coeff i.val,bits_iff.mp p _,?_⟩
  rw [tip,fromWord,coeff_map,Int.cast_one,mul_one]
  rfl

theorem StoredQ.read_bits (p : Signed L d) (c : GcdOf L d G) (le : d ≤ D)
    (red : Reduced n D a) (long : 100*D^7 ≤ n) (cut : b ≤ n)
    (h : StoredQ D n mode a u v q) :
    let V := readList (G.map toReal) n D b mode a.logs
    Scales q V ∧ Height (u+mapBits D n) V := by
  refine ⟨h.den.read p c red.small long cut,?_⟩
  rw [readList_eq red.small long (c.monic.map toReal) (reverse_closed p c) cut]
  exact ((h.bytes.entries.r).clip b).rem (signed_circles p c le (fun _ => 0)).1
    ((word_degree b _).trans ((Nat.sub_le _ _).trans cut))

end Cost

end
end LocalXII
