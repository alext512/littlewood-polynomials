import LocalXII.BandStop

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

open Circuit
variable {e : Entry} {a : Data}

def slot (e : Entry) := before e.g e.s e.s
def driveTerm (D : ℕ) (e : Entry) := (e.inc D).map toReal - e.A
def weightTotal (D n : ℕ) (e : Entry) := boxDiv e.s D e.g * (n/2)
def soundTotal (q n : ℕ) (e : Entry) := q * stride n (slot e) ^ slot e
def prefixBits (b D n : ℕ) := itemBits (ampBits b D) D n + (D+1)*(D^3+1)

theorem load_bounds (c : Circle D P) (long : 100*D^7 ≤ n)
    (sm : Small D e) (h : Affordable b D n e) (y : Scales q e.A)
    (w : ℕ) (I : Finset (Band (slot e) D)) :
    Precise c.monic (soundTotal q n e * weightTotal D n e) (prefixBits b D n)
      (∑ z ∈ I, portion P (mem_Icc.mp sm.mem).1 (slot e) D n w e.g (driveTerm D e) z) := by
  obtain ⟨p,le⟩ := mem_Icc.mp sm.mem
  have two : 2 ≤ n := by have := (long_enough (p.trans le) long).1; omega
  have pos := stride_pos (by omega : 0 < n) (slot e)
  have size : Height (b+1) (driveTerm D e) := Height.sub h.edit h.aim
  have degree : (driveTerm D e).natDegree ≤ D :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans sm.tiny.le) sm.arg)
  have sc : Scales q (driveTerm D e) := (mapped q (e.inc D)).sub y
  refine Precise.raise (Precise.sum (b:=itemBits (ampBits b D) D n) c I _ ?_) ?_
  · intro z _
    unfold slot
    rw [portion_exact p _ _ _ _ _ _ _ _ (starts (p.trans le) long sm.index z)]
    exact part_precision c sm.mem sm.mass sm.index two
      (fun i _ => sc.amp (slot e) _ pos i) (fun i _ => amp_bound sm.mem size degree pos (slot e) i)
      _ (starts (p.trans le) long sm.index z) _ _
  · unfold prefixBits
    have le' := Finset.card_le_univ I
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at le'
    exact Nat.add_le_add_left (le'.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right sm.index _))) _

theorem band_budget (sm : Small D e) (long : 100*D^7 ≤ n)
    (live : 0 < q) (cap : q ≤ 2^v) :
    0 < soundTotal q n e * weightTotal D n e ∧
    soundTotal q n e * weightTotal D n e ≤ 2^(v+stepBits D n) := by
  have factor : 2 * (soundTotal q n e * weightTotal D n e) = q*token D n e := by
    unfold soundTotal weightTotal slot token
    ring
  obtain ⟨lo,hi⟩ := token_bound sm long
  rw [pow_add]
  have low := Nat.mul_pos live lo
  have high := Nat.mul_le_mul cap hi
  omega

theorem projected (c : Circle D P) (sm : Small D e) (long : 100*D^7 ≤ n) (w : ℕ) :
    let sp := (mem_Icc.mp sm.mem).1
    let prog := network (B:=Residue P) sp (slot e) D n w
    Gates prog (phaseBudget e.s D n (slot e)) ∧
    take c.monic (prog (pins (rep P) e.s (slot e) D n e.g (driveTerm D e)) ()) =
      front (P.map toReal) e D n w := by
  have h := costed (B:=Residue P) sm.mem sm.mass long sm.index w
  refine ⟨h.1,?_⟩
  unfold slot
  rw [h.2.2 _ _,take_rep,front_eq sm]
  rfl

end Cost

end
end LocalXII
