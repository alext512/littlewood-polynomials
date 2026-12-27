import LocalXII.TheoremD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve
variable {L G : ℤ[X]} {n d s : ℕ} {u : ℕ → ℝ} {M : ℝ} {f : ℕ → ℤ} {W : ℕ → ℝ}

def readRow (G : ℤ[X]) (u : ℕ → ℝ) : Form G where
  toFun x := ∑ i : Fin G.natDegree, x i * u i.val
  map_add' x y := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,RingHom.id_apply]

theorem row_matches (h : Signed L d) (c : GcdOf L d G) (law : drive (G.map toReal) u = 0)
    (i : ℕ) : readRow G u (vec G i) = u i := by
  let R := X^i %ₘ G
  have large : G ≠ 1 := fun e => by have a := (c.rank h).1; simp [e] at a
  have width : (R.map toReal).natDegree < G.natDegree :=
    natDegree_map_le.trans_lt (natDegree_modByMonic_lt _ c.monic large)
  have old := congrArg (Polynomial.map toReal) (modByMonic_add_div (X^i) c.monic)
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X] at old
  have hit := drive_kill (dvd_mul_right _ ((X^i /ₘ G).map toReal)) law
  have eq := congrArg (fun P => drive P u) old
  dsimp only at eq
  rw [drive_add,hit,add_zero] at eq
  have eq' : drive (R.map toReal) u 0 = drive (X^i) u 0 := congrFun eq 0
  rw [drive_range _ _ _ width,drive_Xpow,zero_add,
    ← Fin.sum_univ_eq_sum_range] at eq'
  change ∑ j : Fin G.natDegree, (R.coeff j.val:ℝ) * u j.val = u i
  simp only [coeff_map,zero_add] at eq'
  exact eq'

theorem periodic_row (h : Signed L d) (c : GcdOf L d G)
    (div : (X^s-1) ∣ G) (per : ∀ i, u (i+s) = u i) (i : ℕ) :
    readRow G u (vec G i) = u i := by
  apply row_matches h c
  apply drive_kill (Polynomial.map_dvd toReal div)
  rw [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one,drive_sub,
    show (1:ℝ[X]) = C 1 by rw [_root_.map_one]]
  funext j
  rw [Pi.sub_apply,drive_Xpow,per,drive_C,one_mul,sub_self,Pi.zero_apply]

theorem Discrepancy.periodic (o : Discrepancy G n W f M) (h : Signed L d) (c : GcdOf L d G)
    (div : (X^s-1) ∣ G) (per : ∀ i, u (i+s) = u i) (cap : ∀ i < n, |u i| ≤ 1)
    {i j : ℕ} (le : i ≤ j) (fit : j ≤ n) :
    |∑ k ∈ Ico i j, u k * ((f k:ℝ)-W k)| ≤ M := by
  have same := periodic_row h c div per
  have bound : Bounded G n (readRow G u) := fun k hk => by rw [same]; exact cap k hk
  simpa only [same] using o _ bound _ _ le fit

theorem Discrepancy.residue (o : Discrepancy G n W f M) (h : Signed L d) (c : GcdOf L d G)
    (pos : 0 < s) (orders : ∀ t, t ∣ s → cyclotomic t ℤ ∣ G)
    (a : ℕ) {i j : ℕ} (le : i ≤ j) (fit : j ≤ n) :
    |∑ k ∈ (Ico i j).filter (fun k => k%s=a), ((f k:ℝ)-W k)| ≤ M := by
  have div : X^s-1 ∣ G := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one pos]
    simpa only [pow_one] using cyclo_prod_dvd (Q:=G) s.divisors (fun _ => 1)
      (fun t ht => by rw [pow_one]; exact orders _ (Nat.dvd_of_mem_divisors ht))
  let p (k : ℕ) := if k%s=a then (1:ℝ) else 0
  have per (i : ℕ) : p (i+s) = p i := by simp [p]
  have bound : ∀ i < n, |p i| ≤ 1 := by intro i _; unfold p; split <;> simp
  simpa only [p,sum_filter,ite_mul,one_mul,zero_mul] using o.periodic h c div per bound le fit

theorem Discrepancy.total (o : Discrepancy G n W f M) (h : Signed L d) (c : GcdOf L d G)
    {i j : ℕ} (le : i ≤ j) (fit : j ≤ n) :
    |∑ k ∈ Ico i j, ((f k:ℝ)-W k)| ≤ M := by
  have e : X-1 ∣ L := by
    rw [show (1:ℤ[X]) = C 1 by rw [_root_.map_one],dvd_iff_isRoot]
    exact h.endzero
  have d1 := power_to_gcd c 1 (by rwa [pow_one])
  rw [pow_one] at d1
  simpa only [one_mul] using o.periodic h c (s:=1) (u:=fun _ => 1)
    (by rwa [pow_one]) (fun _ => rfl) (by simp) le fit

end
end LocalXII
