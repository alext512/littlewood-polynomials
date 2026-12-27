import XII.Coset

/-! Eliminate the signed lattice at two, keeping the complete integral remainder. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k d : ℕ} {r : Bool} {V H G R : ℤ[X]}

def bitPoly {d : ℕ} (u : Fin d → Bool) : ℤ[X] :=
  wordPoly ℤ d (fun i => if hi : i < d then if u ⟨i,hi⟩ then 1 else 0 else 0)

def invariant (n k : ℕ) (r : Bool) (R : ℤ[X]) : Prop :=
  r = true → modulus n k ∣ turn k (n-1) (R %ₘ modulus n k) - R %ₘ modulus n k

def residueCheck (n k : ℕ) (r : Bool) (R : ℤ[X]) : Prop :=
  ∃ u : Fin (modulus n k).natDegree → Bool,
    ∀ i < (modulus n k).natDegree,
      ((R %ₘ modulus n k).coeff i - (shift n k r (bitPoly u) %ₘ modulus n k).coeff i) % 4 = 0

theorem bit_degree (hd : 0 < d) (u : Fin d → Bool) : (bitPoly u).natDegree < d :=
  (word_degree _ _).trans_lt (by omega)

theorem split_bits (hv : V.natDegree < d) :
    ∃ (u : Fin d → Bool) (A : ℤ[X]), V - bitPoly u = 2*A := by
  let u := fun i : Fin d => decide (V.coeff i % 2 = 1)
  have he : C (2:ℤ) ∣ V - bitPoly u := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub]
    by_cases hi : i < d
    · rw [bitPoly,word_coeff _ hi,dif_pos hi]
      simp only [u,decide_eq_true_eq,Int.dvd_iff_emod_eq_zero]
      split <;> omega
    rw [coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < i),
      coeff_eq_zero_of_natDegree_lt ((bit_degree (by omega : 0 < d) u).trans_le (by omega))]
    simp
  rw [_root_.map_ofNat] at he
  exact ⟨u,he⟩

theorem residue_iff_four (h : Range n k) :
    residueCheck n k r R ↔ ∃ u : Fin (modulus n k).natDegree → Bool,
      (4:ℤ[X]) ∣ R %ₘ modulus n k - shift n k r (bitPoly u) %ₘ modulus n k := by
  unfold residueCheck
  apply exists_congr
  intro u
  rw [← _root_.map_ofNat C 4,C_dvd_iff_dvd_coeff]
  simp only [coeff_sub,Int.dvd_iff_emod_eq_zero]
  refine ⟨?_,fun ht i _ => ht i⟩
  intro hu i
  by_cases hi : i < (modulus n k).natDegree
  · exact hu i hi
  rw [coeff_eq_zero_of_natDegree_lt ((h.reduced R).trans_le (by omega)),
    coeff_eq_zero_of_natDegree_lt ((h.reduced _).trans_le (by omega))]
  simp

theorem Coset.residue (hc : Coset n k r R) (h : Range n k) : residueCheck n k r R := by
  obtain ⟨V,hv,he⟩ := hc
  obtain ⟨u,A,hA⟩ := split_bits hv
  refine (residue_iff_four h).mpr ⟨u,?_⟩
  rw [he,← sub_modByMonic,shift,shift,add_sub_add_left_eq_sub,← mul_sub,← fold_sub,
    hA,fold_two,← mul_assoc,show (2:ℤ[X])*2 = 4 by norm_num,
    ← _root_.map_ofNat C 4,C_mul',smul_modByMonic,smul_eq_C_mul]
  exact dvd_mul_right _ _

theorem Range.transport (h : Range n k) (hg : G.natDegree < n) (hv : V.natDegree < n)
    (hd : modulus n k ∣ G-V) (he : modulus n k ∣ turn k (n-1) V - V) :
    modulus n k ∣ turn k (n-1) G - G := by
  have ht := turn_dvd h.reciprocal
    (show (G-V).natDegree ≤ n-1 from (natDegree_sub_le _ _).trans
      (max_le (by omega) (by omega))) hd k
  rw [turn_sub] at ht
  convert dvd_sub (dvd_add ht he) hd using 1
  ring

theorem Coset.invariant (hc : Coset n k r R) (h : Guards n k) : XII.invariant n k r R := by
  obtain ⟨H,hh,he⟩ := (coset_iff h).mp hc
  intro hr
  have hg := hh.grade
  have hm := (turn_fixed_iff h.npos (by omega : H.natDegree ≤ n-1)).mpr (hh.mirror hr)
  refine h.transport ((h.reduced R).trans h.mod_short) hg ?_ (by rw [hm,sub_self]; exact dvd_zero _)
  have hd := (mod_eq_iff h.monic).mp he
  simpa only [sub_sub_sub_cancel_left] using dvd_sub hd (h.difference R)

theorem recover_fixed (h : Guards n k) (hh : OddWord n k true H)
    (hg : G.natDegree < n) (hd : (4:ℤ[X]) ∣ G - H)
    (he : modulus n k ∣ turn k (n-1) G - G) :
    ∃ U, OddWord n k true U ∧ modulus n k ∣ G-U := by
  have ht := hh.grade
  have hr := (turn_fixed_iff h.npos (by omega : H.natDegree ≤ n-1)).mpr (hh.mirror rfl)
  have hl : G.natDegree ≤ n-1 := by omega
  obtain ⟨Z,hZ⟩ := hd
  let U := H + 2*(Z + turn k (n-1) Z)
  have hp : 2*(1:ℤ[X]) ∣ U-H := by
    rw [mul_one,show U = _ from rfl,add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hU : 2*U = G + turn k (n-1) G := by
    have hh' := congrArg (turn k (n-1)) hZ
    rw [turn_sub,hr,show (4:ℤ[X]) = ((4:ℕ):ℤ[X]) by norm_num,turn_nat] at hh'
    push_cast at hh'
    unfold U
    linear_combination -hZ - hh'
  have hm := average_le hl hU
  refine ⟨U,⟨by omega,odd_of_even_shift hh.odd hp,
    fun _ => (turn_fixed_iff h.npos hm).mp (average_fixed hU)⟩,?_⟩
  apply monic_dvd_twice h.monic
  convert dvd_neg.mpr he using 1
  linear_combination -hU

theorem coset_binary (h : Guards n k) :
    Coset n k r R ↔ invariant n k r R ∧ residueCheck n k r R := by
  refine ⟨fun hc => ⟨hc.invariant h,hc.residue h.toRange⟩,?_⟩
  rintro ⟨hi,hc⟩
  obtain ⟨u,hu⟩ := (residue_iff_four h.toRange).mp hc
  let P := modulus n k
  let H := shift n k r (bitPoly u)
  let G := H + (R %ₘ P - H %ₘ P)
  have hd : 0 < P.natDegree := (Nat.zero_le _).trans_lt (h.reduced R)
  have hh : OddWord n k r H :=
    shift_odd ((bit_degree hd u).trans_le (h.independent_ge r)) h.even k
  have hg : G.natDegree < n :=
    (natDegree_add_le _ _).trans_lt (max_lt hh.grade
      ((natDegree_sub_le _ _).trans_lt (max_lt ((h.reduced R).trans h.mod_short)
        ((h.reduced H).trans h.mod_short))))
  have he : P ∣ G - R %ₘ P := by
    convert h.difference H using 1
    unfold G P
    ring
  have hr : P ∣ R - G := by
    convert dvd_sub (h.difference R) he using 1
    unfold P
    ring
  have hf : (4:ℤ[X]) ∣ G-H := by rw [show G = _ from rfl,add_sub_cancel_left]; exact hu
  apply (coset_iff h).mpr
  cases r
  · have ht : 2*(1:ℤ[X]) ∣ G-H := by
      rw [mul_one]
      exact dvd_trans (show (2:ℤ[X]) ∣ 4 from ⟨2,by norm_num⟩) hf
    exact ⟨G,⟨hg,odd_of_even_shift hh.odd ht,fun e => Bool.noConfusion e⟩,
      (mod_eq_iff h.monic).mpr hr⟩
  obtain ⟨U,hU,hs⟩ := recover_fixed h hh hg hf
    (h.transport hg ((h.reduced R).trans h.mod_short) he (hi rfl))
  refine ⟨U,hU,(mod_eq_iff h.monic).mpr ?_⟩
  simpa only [sub_add_sub_cancel] using dvd_add hr hs

end
end XII
