import Arithmetic.GridSpan
import Arithmetic.RowCount
import Arithmetic.Projection

/-! The two descriptions of the list in §5. At order one use b rows.
Thus b = k represents the test and b = k+1 also fixes the top moment. -/
namespace Arithmetic.Grid
open Finset Polynomial
open scoped Classical
noncomputable section

def depth (m k b d : ℕ) := if d = 1 then b else mult m k d + 1

def product (m k b : ℕ) (s : Finset ℕ) :=
  ∏ d ∈ insert 1 s, cyclotomic d ℤ ^ depth m k b d

abbrev Row (m k b : ℕ) (s : Finset ℕ) :=
  Σ d : ↥(insert 1 s), Fin (depth m k b d) × Fin d.val.totient

abbrev Wave (m k b : ℕ) (s : Finset ℕ) :=
  Σ d : ↥(insert 1 s), Fin (depth m k b d) × ↥(primitiveRoots d.val ℂ)

variable {m n k b d : ℕ} {s : Finset ℕ}

def entry (d h i j : ℕ) : ℤ := (j:ℤ)^h * coord (cyclotomic d ℤ) j i
def columns (t : Row m k b s) (j : ℕ) := entry t.1 t.2.1 t.2.2 j
def waves (t : Wave m k b s) (j : ℕ) := (j:ℂ)^t.2.1.val * t.2.2.val^j

theorem product_monic (m k b : ℕ) (s : Finset ℕ) : (product m k b s).Monic :=
  monic_prod_of_monic _ _ fun d _ => (cyclotomic.monic d ℤ).pow _

theorem split_product (hs : Roster m k s) (b : ℕ) :
    product m k b s = (X-1)^b * productPoly m k s := by
  rw [product,prod_insert hs.one,cyclotomic_one,show depth m k b 1 = b by simp [depth]]
  exact congrArg _ (prod_congr rfl fun d hd => by rw [depth,if_neg (hs.primePow hd).ne_one])

theorem product_base (hs : Roster m k s) :
    product m k k s = pad m k s := by rw [split_product hs,hs.factorization]

theorem product_top (hs : Roster m k s) :
    product m k (k+1) s = tablePoly (orderPoly m k) (listPoly s) := by
  change _ = (X-1) * pad m k s
  rw [split_product hs,hs.factorization,pow_succ',mul_assoc]

theorem row_card (hs : Roster m k s) :
    Fintype.card (Row m k (k+1) s) = rowCount m k s := by
  simp only [Row,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  rw [sum_coe_sort (insert 1 s) (fun d => depth m k (k+1) d * d.totient),sum_insert hs.one,
    Nat.totient_one,mul_one,show depth m k (k+1) 1 = k+1 by simp [depth],rowCount]
  exact congrArg _ (sum_congr rfl fun d hd => by rw [depth,if_neg (hs.primePow hd).ne_one])

theorem wave_card (m k b : ℕ) (s : Finset ℕ) :
    Fintype.card (Wave m k b s) = Fintype.card (Row m k b s) := by
  simp only [Wave,Row,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,Complex.card_primitiveRoots]

theorem wave_dot (w : ℕ → ℂ) (t : Wave m k b s) :
    dot n w (waves t) = pair (wordPoly ℂ n w) t.2.2.val t.2.1.val := by
  rw [pair_word,dot]
  exact sum_congr rfl fun _ _ => by rw [waves]; ring

theorem wave_dvd (hs : Roster m k s) (b n : ℕ) (w : ℕ → ℂ) :
    (product m k b s).map toC ∣ wordPoly ℂ n w ↔
      ∀ t : Wave m k b s, dot n w (waves t) = 0 := by
  simp only [product,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic,wave_dot]
  constructor
  · intro h t
    have hd := hs.index t.1.property
    exact (cycloC_pair hd _ _).mp ((dvd_prod_of_mem
      (fun d => cyclotomic d ℂ ^ depth m k b d) t.1.property).trans h)
      _ ((mem_primitiveRoots hd).mp t.2.2.property) _ t.2.1.isLt
  · intro h
    apply prod_dvd_of_coprime
    · exact fun _ _ _ _ hne => (cycloC_coprime hne).pow
    · intro d hd
      apply (cycloC_pair (hs.index hd) _ _).mpr
      intro z hz i hi
      exact h ⟨⟨d,hd⟩,⟨i,hi⟩,⟨z,(mem_primitiveRoots (hs.index hd)).mpr hz⟩⟩

theorem wave_recurs (hs : Roster m k s) (b : ℕ) (u : ℕ → ℂ) :
    Recurs n ((product m k b s).map toC) u ↔ InSpan n (waves (s := s) (m := m)
      (k := k) (b := b)) u := recurs_span (wave_dvd hs b n)

theorem real_waves (hs : Roster m k s) (b : ℕ) (u : ℕ → ℝ) :
    Recurs n ((product m k b s).map toReal) u ↔
      InSpan n (fun t : Wave m k b s => waves t) (fun j => (u j:ℂ)) := by
  rw [← recurs_map rC,rC_toReal]
  exact wave_recurs hs b _

end
end Arithmetic.Grid
