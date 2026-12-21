import Arithmetic.Roster
import Arithmetic.Separation
import Arithmetic.Classes
import Arithmetic.Projection

/-! Identification of the finite support power coordinates with the exact
real quotient, including the last derivative in every column. -/
namespace Arithmetic
open Polynomial Finset
noncomputable section

variable {m n k b : ℕ} {s : Finset ℕ} {G P V : ℤ[X]} {u v : ℕ → ℝ} {w : ℕ → ℂ}
  {A B : ℂ[X]} {z : ℂ} {r : ℕ}

theorem pair_sub (A B : ℂ[X]) (z : ℂ) (r : ℕ) :
    pair (A-B) z r = pair A z r - pair B z r := by rw [pair,drive_sub]; rfl

theorem pair_add (A B : ℂ[X]) (z : ℂ) (r : ℕ) :
    pair (A+B) z r = pair A z r + pair B z r := by rw [pair,drive_add]; rfl

theorem Roster.equal (hs : Roster m k s) (A B : ℂ[X]) :
    (pad m k s).map toC ∣ A-B ↔
      ∀ i : ↥(nodes s), ∀ r ≤ (family m k s).cap i, pair A i.val r = pair B i.val r := by
  simp only [hs.dvd_iff,pair_sub,sub_eq_zero]

theorem Roster.initial (hs : Roster m k s) (ha : (orderPoly m k).map toC ∣ A)
    (i : ↥(nodes s)) (hr : r < (family m k s).cap i) : pair A i.val r = 0 := by
  obtain ⟨hd,h0,hz⟩ := node_root i.property
  change r < nodeCap m k (orderOf i.val) at hr
  rw [hs.order,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_prod] at ha
  simp only [Polynomial.map_pow,map_cyclotomic,Polynomial.map_sub,map_X,Polynomial.map_one] at ha
  rcases mem_insert.mp hd with he|he
  · rw [nodeCap,if_pos he] at hr
    rw [he] at hz
    have hu := (cycloC_pair Nat.one_pos k A).mp (by
      rw [cyclotomic_one]
      exact (dvd_mul_right _ _).trans ha)
    exact hu _ hz _ (by omega)
  · rw [nodeCap,if_neg (hs.primePow he).ne_one] at hr
    exact (cycloC_pair h0 _ A).mp
      (((dvd_prod_of_mem (fun d => cyclotomic d ℂ ^ mult m k d) he).trans (dvd_mul_left _ _)).trans ha) _ hz _ hr

theorem Realizes.order_dvd (h : Realizes n P V G u) :
    P.map toReal ∣ wordPoly ℝ n u := by
  unfold Realizes at h
  rw [Polynomial.map_mul,Polynomial.map_mul] at h
  simpa only [sub_add_cancel] using dvd_add ((dvd_mul_right _ _).trans h)
    (dvd_mul_right (P.map toReal) (G.map toReal))

theorem pair_realWord (u : ℕ → ℝ) (n : ℕ) (z : ℂ) (r : ℕ) :
    pair ((wordPoly ℝ n u).map rC) z r =
      ∑ j ∈ range n, (u j : ℂ)*z^j*(j:ℂ)^r := by
  rw [word_map,pair_word]; rfl

theorem Roster.low (hs : Roster m k s)
    (hu : Realizes n (orderPoly m k) V G u) :
    ∀ i, ∀ r < (family m k s).cap i,
      (∑ j ∈ range n, (u j : ℂ) * (family m k s).phase i ^ j * (j:ℂ)^r) = 0 := by
  intro i r hr
  have ha := Polynomial.map_dvd rC hu.order_dvd
  rw [rC_toReal] at ha
  rw [← pair_realWord]
  exact hs.initial ha i hr

theorem Roster.realizes (hs : Roster m k s) :
    Realizes n (orderPoly m k) (listPoly s) G u ↔
    ∀ i, ∀ r ≤ (family m k s).cap i, (family m k s).moment n u i r =
      pair (((orderPoly m k)*G).map toC) i.val r := by
  have hm := (pad_monic hs.room hs.bound s).map toReal
  change (pad m k s).map toReal ∣ _ ↔ _
  rw [← map_dvd_map rC Complex.ofReal_injective hm,Polynomial.map_sub,
    rC_toReal,rC_toReal,hs.equal]
  simp only [pair_realWord]
  rfl

theorem family_separation (m k : ℕ) (s : Finset ℕ) (hn : 0 < n) (u : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Margin.Separation (family m k s) n u c :=
  Margin.Readback.normalize (family_closed _ _ _) hn hc (Dual.raw _ _ _ hc)

theorem shift_moment (u : ℕ → ℝ) (n b : ℕ) (z : ℂ) (r : ℕ) :
    pair (X^b * (wordPoly ℝ n u).map rC) z r =
      ∑ j ∈ range n, (u j : ℂ) * z^(b+j) * ((b+j:ℕ):ℂ)^r := by
  rw [word_map]
  simp only [pair,drive_mul,drive_Xpow,wordPoly,drive_sum,drive_C,
    zero_add,oscillation,mul_assoc]
  rfl

theorem Roster.shift (hs : Roster m k s)
    (hu : Realizes n (orderPoly m k) (listPoly s) G u)
    (hv : ∀ i, ∀ r ≤ (family m k s).cap i,
      (family m k s).moment (n+2*b) v i r =
      ∑ j ∈ range n, (u j : ℂ) * i.val^(b+j) * ((b+j:ℕ):ℂ)^r) :
    Realizes (n+2*b) (orderPoly m k) (listPoly s) (X^b*G) v := by
  have hd := Polynomial.map_dvd rC hu
  rw [Polynomial.map_sub,rC_toReal,rC_toReal] at hd
  have hh := dvd_mul_of_dvd_right hd (X^b)
  rw [mul_sub] at hh
  apply hs.realizes.mpr
  intro i r hr
  rw [mul_left_comm,Polynomial.map_mul,Polynomial.map_pow,map_X,← (hs.equal _ _).mp hh i r hr,
    shift_moment]
  exact hv i r hr

end
end Arithmetic
