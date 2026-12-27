import LocalXII.ZeroPlan

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec
open SignReserve Schedule Compression
variable {n k d D q w : ℕ} {mode : Option ℤ} {L G T₀ : ℤ[X]}
  {A δ : ℝ} {x y : Data}

def feedback (G : ℤ[X]) (n k : ℕ) (mode : Option ℤ) (x : Data) (cut : ℕ) :=
  fromWord G (readList (G.map toReal) n (D₀ k) cut mode x.logs)

theorem feedback_eq (h : Signed L d) (c : GcdOf L d G)
    (low : Reduced n (D₀ k) x) (long : 100*(D₀ k)^7 ≤ n) {i : ℕ} (hi : i ≤ n) :
    feedback G n k mode x i = pref G (leftR n k mode x).coeff i := by
  rw [feedback,readList_eq low.small long (c.monic.map toReal) (reverse_closed h c) hi,
    clip,vector G c.monic]
  rfl

def secondData (n k D : ℕ) (mode : Option ℤ) (x : Data) :=
  leftZ n k mode x %ₘ layers D (heavy (K k))

def NextPlan (G : ℤ[X]) (n k D : ℕ) (mode : Option ℤ) (x y : Data) :=
  Plan (heavy (K k)) n D mode G (secondData n k D mode x) (feedback G n k mode x n) y

def oneSite (L G : ℤ[X]) (n k d w D : ℕ) (mode : Option ℤ) (x y : Data) :=
  reply L G d w n D mode y (feedback G n k mode x)

theorem follow {Y : ℝ[X]} (hn : 0 < n) (hk : 0 < k) (p : FirstStep n k mode A (leftZ n k mode x) Y)
    (h : Signed L d) (dd : d ≤ D) (le : D₀ k ≤ D) (G : ℤ[X]) :
    ∃ y, NextPlan G n k D mode x y := by
  have act := plan_exists h dd hn (p.slack hk le) G (feedback G n k mode x n)
  rwa [pack_back p.frame.fitZ] at act

theorem deployed (hk : 0 < k) (le : D₀ k ≤ D)
    (p : FirstStep n k mode A (leftZ n k mode x) (leftR n k mode x))
    (low : Reduced n (D₀ k) x) (long : 100*(D₀ k)^7 ≤ n)
    (rel : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (ord : (X-1:ℤ[X])^(k+1) ∣ L)
    (large : 6*D^12 ≤ n) (price : P₀ D * ((D:ℝ)^7 + logSlack (1/2)) ≤ n*(1/2:ℝ))
    (sizes : Sizes d q w (1/2)) (bnd : (w:ℝ) ≤ 4*(supportBase d:ℝ)^80*logSlack (1/2)/(1/2))
    (issued : NextPlan G n k D mode x y) :
    Reduced n D y ∧ Result n k mode (oneSite L G n k d w D mode x y) := by
  have hd := (D₀_two hk).trans le
  have prices := second_offer hk le large (LocalXII.spectrum G)
  have sl := p.slack hk le
  obtain ⟨len,margin,room⟩ := poly_guards hd dd sl.pos sl.upper prices.one bnd price
  have second : Plan (heavy (K k)) n D mode G
      (pack n (leftZ n k mode x).coeff %ₘ layers D (heavy (K k))) (feedback G n k mode x n) y := by
    rw [pack_back p.frame.fitZ]
    exact issued
  obtain ⟨comp,done⟩ := local_explicit rel c dd len margin sizes room prices sl
    (fun _ hi => feedback_eq rel c low long hi) second
  exact ⟨comp,survive hk le p (power_to_gcd c _ ord) done⟩

end Spec

end
end LocalXII
