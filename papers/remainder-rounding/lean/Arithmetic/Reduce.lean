import Arithmetic.TwoFactorials

/-! Reduction of the close-row statement to an explicit finite family of
logarithmic inequalities. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n k : ℕ} {a : ℝ} {u : ℕ → ℝ} {g G : ℕ → ℤ} {P : ℤ[X]} {f : ℕ → ℕ}

theorem Recurs.complex (h : Recurs n (P.map toReal) (u - Symmetry.liftZ g))
    (hP : P.Monic) (he : ∀ i < n, G i = g i) :
    Recurs n (P.map toC) ((fun i => (u i:ℂ)) - intSeq G) := by
  have hc : Recurs n (P.map toC) (fun i => rC ((u - Symmetry.liftZ g) i)) := by
    intro i hi
    rw [← rC_toReal,drive_map]
    rw [h i (by rwa [hP.natDegree_map,← hP.natDegree_map toC]),_root_.map_zero]
  apply hc.congr
  intro i hi
  simp [intSeq,Symmetry.liftZ,rC,he i hi]

theorem real_kill (h : drive (P.map toC) (intSeq G) = 0) :
    drive (P.map toReal) (Symmetry.liftZ G) = 0 := by
  unfold intSeq at h
  rw [drive_act,Symmetry.act_cast] at h
  unfold Symmetry.liftZ
  rw [drive_act,Symmetry.act_cast]
  funext i
  have he : Symmetry.act P G i = 0 := Int.cast_eq_zero.mp (congrFun h i)
  simp [he]

def basePad (m k : ℕ) (a : ℝ) := padding m k (retained m k a)
def fullPad (m k : ℕ) := padding m k (extra m k)

def Rigid (m k : ℕ) (a : ℝ) :=
  ∀ f : ℕ → ℕ, (∀ i ∈ Icc 1 (depth m), basePad m k a i ≤ f i) →
    (∀ i ∈ Icc 1 (depth m), f i ≤ depth m) → PriceBound m (basePad m k a) f →
      ∀ i ∈ Icc 1 (depth m), f i ≤ fullPad m k i

theorem Deep.pad_size (h : Deep m) (hk : k ≤ cap m) (s : Finset ℕ) (i : ℕ) :
    padding m k s i ≤ depth m := by
  have := h.ge
  exact (padding_le _ _ _ _).trans (Nat.succ_le_of_lt
    ((hk.trans (cap_size h.ge)).trans_lt (Nat.pow_lt_pow_right (by omega) (by decide))))

theorem Deep.five (h : Deep m) : m^5 ≤ depth m :=
  Nat.pow_le_pow_right (by have := h.ge; omega) (by decide)

theorem CloseRow.chain (h : CloseRow m n k a u g) (hm : Deep m) :
    ∃ (G : ℕ → ℤ) (f : ℕ → ℕ), (∀ i < n, G i = g i) ∧
      Chain (depth m) (basePad m k a) f G ∧ PriceBound m (basePad m k a) f := by
  obtain ⟨A,G,hA,he,hg,hs⟩ := h.extension hm
  have hL := hA.limited hg hs
  have hC := hL.chain (p := basePad m k a) fun i _ => hm.pad_size h.bound _ i
  refine ⟨G,_,he,hC,hC.two_factorials (u := fun i => (u i:ℂ)) hm h.grid ?_ ?_⟩
  · rw [basePad,layers_base hm.room h.bound h.level hm.five]
    exact h.recur.complex (base_monic hm.room h.bound h.level) he
  · intro i hi
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact h.small hm i hi

theorem CloseRow.strong (h : CloseRow m n k a u g) (hm : Deep m) (hr : Rigid m k a) :
    Recurs n ((strongPoly m k).map toReal) u := by
  obtain ⟨G,f,he,hC,hb⟩ := h.chain hm
  have hd : layers (depth m) f ∣ strongPoly m k := by
    rw [← layers_strong hm.room h.bound hm.five]
    exact layers_dvd (hr _ hC.ge hC.le hb)
  have hg := real_kill (drive_kill (Polynomial.map_dvd toC hd) hC.kill)
  have hg' : Recurs n ((strongPoly m k).map toReal) (Symmetry.liftZ G) :=
    fun i _ => congrFun hg i
  have hu := h.recur.of_dvd (Polynomial.map_dvd toReal (base_dvd_strong k hm.ge h.level))
  exact (hu.add hg').congr fun i hi => by simp [Symmetry.liftZ,he i hi]

theorem Deep.close (hm : Deep m)
    (hr : ∀ k, 0 < k → k ≤ cap m → ∀ a, Allowed m a → Rigid m k a) : CloseAt m := by
  intro n k hn hk hk' a ha u g hu hnear he
  have h : CloseRow m n k a u g := ⟨hn,hk,hk',ha,hu,hnear,he⟩
  exact ⟨fun i hi => (h.small hm i hi).trans hm.spread_le,h.strong hm (hr k hk hk' a ha)⟩

end
end Arithmetic
