import LocalXII.FirstQ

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
def setupBits (b D n : ℕ) := b+10+2*mapBits D n
def recordBits (b D n : ℕ) := setupBits b D n+D*slope D n

structure Stored (b D n : ℕ) (mode : Option ℤ) (a : Data) : Prop where
  head : Bits b a.early
  entries : Expenses b D n mode a.logs

theorem credit (d : Decision P T n mode V U) (hp : Circle D P)
    (n0 : ∀ σ, mode = some σ → Bit σ) (low : D < n)
    (size : T.natDegree ≤ n) (h : Bits b T) :
    Bits (b+7+mapBits D n) (2 * complete mode V U) := by
  have v : Bits 0 V := bits_iff.mpr fun i => by rcases d.digits.2 i with e|e <;> simp [e]
  have z := cheap_debt d hp n0 low size h
  cases mode with
  | none => exact ((v.mono (Nat.zero_le _)).add z.twice).twice.mono (by omega)
  | some => exact ((v.mono (Nat.zero_le _)).add z).twice.mono (by omega)

theorem starter (hp : Circle D P) (hg : Circle D G) (hd : 1 ≤ D)
    (val : ∀ σ, mode = some σ → Bit σ) (long : 100*D^7 ≤ n)
    (fit : (layers D g).natDegree ≤ D) (size : T.natDegree ≤ n) (h : Bits b T)
    (r : Height b W) (red : Reduced n D a)
    (req : Issued P G mode m g n D T W a) :
    Stored (recordBits b D n) D n mode a := by
  have low : D < n := by have := (long_enough hd long).1; omega
  cases req with
  | @issue V U l d rc =>
    have early := credit d hp val low size h
    have head := head_size (by omega : 0 < n) val
      (show (2 * complete mode V U).natDegree < n from red.short.trans_lt low) early
    have cap : Bits (setupBits b D n) (baseAt n mode G (2 * complete mode V U)) :=
      (head.2.rem hg head.1.le).mono (by unfold setupBits; omega)
    exact ⟨early.mono (by unfold recordBits setupBits; omega),
      final_bound hg cap (r.mono (by unfold setupBits; omega)) val hd long fit red.small rc⟩

end Cost

end
end LocalXII
