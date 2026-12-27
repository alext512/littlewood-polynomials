import XII.IntegerTest

/-! Executable short power table and register multiplication using only integer coefficients. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

variable {d n k i j m : ℕ} {P U V : ℤ[X]}

abbrev Vec := ℕ → ℤ
abbrev PairVec := Vec × Vec

/-- Starting with the identity rows, tabulate X^j in order of increasing j.
Only the prefix of length d+m is used at stage m. -/
def extend (d : ℕ) (f : Vec) : ℕ → ℕ → Vec
  | 0 => fun j i => if i = j then 1 else 0
  | m+1 =>
    let u := extend d f m
    fun j i => if j = m+d then -∑ a ∈ range d, f a * u (m+a) i else u j i

def blocks (d : ℕ) (f : Vec) := extend d f (d+1)

theorem extend_spec (hp : P.Monic) (m : ℕ) (hj : j < m + P.natDegree) :
    extend P.natDegree P.coeff m j = coord P j := by
  induction m generalizing j with
  | zero =>
    funext i
    rw [extend,coord_small hp (by omega)]
  | succ m ih =>
    funext i
    rw [extend]
    dsimp only
    split_ifs with he
    · subst j
      rw [coord_step hp]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      rw [ih (show m+a < m+P.natDegree by have := mem_range.mp ha; omega)]
    rw [ih (by omega : j < m + P.natDegree)]

theorem blocks_spec (hp : P.Monic) (hj : j ≤ 2*P.natDegree) :
    blocks P.natDegree P.coeff j = coord P j :=
  extend_spec hp _ (by omega)

def multiply (d : ℕ) (C : ℕ → Vec) (A B : Vec) : Vec :=
  fun i => ∑ a ∈ range d, ∑ b ∈ range d, A a * B b * C (a+b) i

theorem multiply_spec (hp : P.Monic) (hu : U.natDegree < P.natDegree)
    (hv : V.natDegree < P.natDegree) :
    multiply P.natDegree (blocks P.natDegree P.coeff) U.coeff V.coeff =
      (U*V %ₘ P).coeff := by
  funext i
  rw [multiply,product_column P hu hv]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have := mem_range.mp ha
  have := mem_range.mp hb
  rw [blocks_spec hp (by omega : a+b ≤ 2*P.natDegree)]

def join (d : ℕ) (C : ℕ → Vec) (u v : PairVec) : PairVec :=
  (multiply d C u.1 v.1,fun i => u.2 i + multiply d C u.1 v.2 i)

noncomputable def encode (u : Registers) : PairVec := (u.1.coeff,u.2.coeff)

theorem join_spec (h : Range n k) (i j : ℕ) :
    let F := modulus n k
    join F.natDegree (blocks F.natDegree F.coeff)
      (encode (registers F i)) (encode (registers F j)) =
        encode (registers F (i+j)) := by
  dsimp only
  rw [← append_spec h.monic]
  simp only [join,encode,registers,concatenate,
    multiply_spec h.monic (h.reduced _) (h.reduced _),add_modByMonic,coeff_add,
    (modByMonic_eq_self_iff h.monic).mpr (degree_lt_degree (h.reduced (ones ℤ i)))]
  congr 1
  funext l
  rw [coeff_add]

end
end XII.Binary
