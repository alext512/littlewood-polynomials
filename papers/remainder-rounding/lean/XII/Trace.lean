import XII.Live

/-! A typed specification of live integer entries in the column, powering and elimination calculation. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

/-- Arithmetic values that may occupy a signed cell. The subscript sets
allow every subtotal, independently of summation order. -/
inductive Entry (n k : ℕ) (a : Bool) (R : ℤ[X]) : ℤ → Prop where
  | control (x : ℤ) (hx : |x| ≤ 2*(n:ℤ)+24) : Entry n k a R x
  | modulusCell (i : ℕ) : Entry n k a R ((modulus n k).coeff i)
  | input (i : ℕ) : Entry n k a R (R.coeff i)
  | choose (j i : ℕ) (hj : j ≤ (modulus n k).natDegree) : Entry n k a R (j.choose i:ℤ)
  | base (m j i : ℕ) (hm : m ≤ (modulus n k).natDegree+1)
      (hj : j < m+(modulus n k).natDegree) :
      Entry n k a R (extend (modulus n k).natDegree (modulus n k).coeff m j i)
  | short (m i : ℕ) (hm : m ≤ (modulus n k).natDegree)
      (S : Finset ℕ) (hs : S ⊆ range (modulus n k).natDegree) :
      Entry n k a R (∑ j ∈ S, (modulus n k).coeff j *
        extend (modulus n k).natDegree (modulus n k).coeff m (m+j) i)
  | register (j b i : ℕ) (hj : j ≤ n) (hb : j < 2^b) (s : Bool) :
      Entry n k a R (
      let u := power (modulus n k).natDegree (blocks (modulus n k).natDegree
        (modulus n k).coeff) b j
      (if s then u.1 i else u.2 i))
  | factors (j m i l : ℕ) (hj : j ≤ n) (hm : m ≤ n) (s : Bool) :
      Entry n k a R (
      let F := modulus n k
      let u := table F.natDegree F.coeff j
      let v := table F.natDegree F.coeff m
      (u.1 i * (if s then v.1 l else v.2 l)))
  | product (j m i : ℕ) (hj : j ≤ n) (hm : m ≤ n) (s : Bool)
      (S : Finset (ℕ × ℕ))
      (hs : S ⊆ range (modulus n k).natDegree ×ˢ range (modulus n k).natDegree) :
      Entry n k a R (
      let F := modulus n k
      let u := table F.natDegree F.coeff j
      let v := table F.natDegree F.coeff m
      (subtotal (blocks F.natDegree F.coeff) u.1 (if s then v.1 else v.2) i S))
  | added (j m i : ℕ) (hj : j ≤ n) (hm : m ≤ n)
      (S : Finset (ℕ × ℕ))
      (hs : S ⊆ range (modulus n k).natDegree ×ˢ range (modulus n k).natDegree) :
      Entry n k a R (
      let F := modulus n k
      let u := table F.natDegree F.coeff j
      let v := table F.natDegree F.coeff m
      (u.2 i + subtotal (blocks F.natDegree F.coeff) u.1 v.2 i S))
  | delta (i : ℕ) :
      Entry n k a R (
      let F := modulus n k
      ((table F.natDegree F.coeff n).2 i -
        (table F.natDegree F.coeff (independent n a)).2 i))
  | centerCell (i : ℕ) :
      Entry n k a R (origin n k (modulus n k).natDegree a (modulus n k).coeff i)
  | col (j i : ℕ) (hj : j ≤ n) : Entry n k a R (column n k a j i)
  | binomial (i : ℕ) (S : Finset ℕ) (hs : S ⊆ range (modulus n k).natDegree) :
      Entry n k a R (∑ j ∈ S, R.coeff j*(j.choose i:ℤ))
  | mirror (i : ℕ) (S : Finset ℕ) (hs : S ⊆ range (modulus n k).natDegree) :
      Entry n k a R (∑ j ∈ S, R.coeff j*((-1:ℤ)^k * coord (modulus n k) (n-1-j) i))
  | rhs (i : ℕ) (s : Bool) :
      Entry n k a R (
      let x := R.coeff i - origin n k (modulus n k).natDegree a (modulus n k).coeff i
      (if s then x else x / 2))
  | negate {z : ℤ} (e : Entry n k a R z) : Entry n k a R (-z)

end
end XII.Binary
