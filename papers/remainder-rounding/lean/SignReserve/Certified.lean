import SignReserve.InnerLimits
import SignReserve.TrackBits
import SignReserve.Reflection
import SignReserve.Coset

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- A certificate for the actual data read and written in one execution.
The determinant, strip and exterior primitives are specified separately. -/
def Certified (L G : ℤ[X]) (d q n : ℕ) (size : G.natDegree ≤ n)
    (D : DetFn G.natDegree) (P : InnerFn d q n) (E : OuterFn G.natDegree)
    (B : Finset ℕ) (p : ℕ → ℤ) (a : ZV G.natDegree) :=
  let V := column G
  let A := chooseBasis d size (volumeScore D V)
  let T := prepare L.coeff d q B A
  let U := range n \ (T.mask ∪ B)
  let x := net V B p a
  let e := rounded E V U x
  let v := half (net V U e x)
  let f := run L.coeff V d q size D P E B p a
  Output V n B p a f ∧ (∀ i ∈ U, f i = e i) ∧
  (∀ j, |a j| ≤ 2^rhsBits d n) ∧ (∀ j, |x j| ≤ 2^rhsBits d n) ∧
  (∃ z : ℕ → ℝ, (∀ i ∈ U, |z i| ≤ (1:ℝ)) ∧ ∑ i ∈ U, z i • realCol V i = toR x ∧
    (interior U z).card ≤ G.natDegree ∧ (∀ i ∈ U, e i = near (z i)) ∧
    Short (outerBits d n) (fun i : ↥U => z i)) ∧
  net V U e x = (2:ℤ) • v ∧ Light V n v ∧ (∀ j, |v j| ≤ 2^rhsBits d n) ∧
  Short (coordBits d n) (fun i => (anchorCoords D V A v i:ℝ)) ∧
  (∀ u ≤ depth d q n, Short (coordBits d n) (fun i => (scaled D V q n 0 u (-1) v i:ℝ)) ∧
    ∀ j, Short (coordBits d n+coordBits d n)
      (fun i => (scaled D V q n (A j) u (anchorCoords D V A v j) (V (A j)) i:ℝ))) ∧
  (∀ (u : Fin (depth d q n+1)) (i : Option (Fin G.natDegree)),
    QuerySize L G d n q D P u (origin d q A u i) (amount D V d q A v u i)) ∧
  (∀ t, |code L.coeff d q D P V A v t| ≤ (C0 d q:ℤ)) ∧
  ∑ i ∈ T.mask, f i • V i = (2:ℤ) • v

variable {L G : ℤ[X]} {d n q : ℕ} {D : DetFn G.natDegree}
    {P : InnerFn d q n} {E : OuterFn G.natDegree}
    {B : Finset ℕ} {p : ℕ → ℤ} {a : ZV G.natDegree}

theorem output_box {r : ℕ} {V : ℕ → ZV r} {x : ZV r} {f : ℕ → ℤ}
    (out : Output V n B p x f) : Box V (range n) 1 (toR x) := by
  refine ⟨fun i => (f i:ℝ),fun i hi => ?_,?_⟩
  · change |(f i:ℝ)| ≤ 1
    exact_mod_cast (out.1 i hi).abs.le
  · simpa only [realCol,toR_sum,toR_smul] using congrArg toR out.2.2

theorem certified (h : Signed L d) (g : GcdOf L d G)
    (pr : q.Prime) (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n)
    (cd : IsDet D) (hp : ShortFloor P) (ho : ShortOuter E) (size : G.natDegree ≤ n)
    (bits : ∀ i ∈ B, Bit (p i)) (odd : OddOn (column G) n a)
    (input : Box (column G) (range n \ ((ready L.coeff (column G) d q size D B).mask ∪ B)) 1
      (toR (net (column G) B p a)) ∨
      Box (column G) (range n) (allowance d n (J d q n) B.card) (toR a)) :
    Certified L G d q n size D P E B p a := by
  let s := scale_of h g pr lo hi long
  let V := column G
  let A := chooseBasis d size (volumeScore D V)
  let T := prepare L.coeff d q B A
  let U := range n \ (T.mask ∪ B)
  let x := net V B p a
  let e := rounded E V U x
  let v := half (net V U e x)
  let f := run L.coeff V d q size D P E B p a
  have work := ready_ok h g pr lo hi bs long cd size
  have box : Box V U 1 (toR x) := input.elim id (work.exterior p bits a)
  have sp := chosen_spanner h g cd size
  obtain ⟨out,keep⟩ := run_ok h g pr lo hi bs long cd hp.valid ho.valid size bits odd input
  obtain ⟨_,eq,light⟩ := work.universal.outer_step work.sites bs work.avoid ho.valid bits odd box
  have sub : U ⊆ range n := sdiff_subset
  have cap := (code_ok g h s cd hp.valid sp light).1
  refine ⟨out,keep,box_bound g h (Finset.Subset.refl _) (output_box out),box_bound g h sub box,
    outer_query g h sub ho box,eq,light,light_bound g h size light,anchor_bits g h s cd sp light,
    fun _ hu => track_bits g h s cd sp light hu,inner_queries g h s cd hp long sp light,cap,?_⟩
  let c := code L.coeff d q D P V A v
  have e1 (i) (hi : i ∈ T.mask) : f i = emit T c i := by
    have no : i ∉ B := fun bi => disjoint_left.mp work.avoid hi bi
    change fill B T.mask p e (emit T c) i = emit T c i
    simp [fill,no,hi]
  exact (sum_congr rfl fun i hi => congrArg (fun z : ℤ => z • V i) (e1 i hi)).trans
    (emit_code g h s cd hp.valid sp long light).2

end
end SignReserve
