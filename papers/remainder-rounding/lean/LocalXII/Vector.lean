import SignReserve.Grid

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

abbrev Vec (G : ℤ[X]) := RV G.natDegree
abbrev Lat (G : ℤ[X]) := ZV G.natDegree
abbrev vec (G : ℤ[X]) := realCol (column G)
def castZ (f : ℕ → ℤ) := fun i => (f i : ℝ)
def pref (G : ℤ[X]) (f : ℕ → ℝ) (b : ℕ) : Vec G := ∑ i ∈ range b, f i • vec G i
def seg (G : ℤ[X]) (a m : ℕ) (f : ℕ → ℝ) : Vec G :=
  ∑ i ∈ range m, f (a+i) • vec G (a+i)
def center (G : ℤ[X]) (n : ℕ) : Vec G := ∑ i ∈ range n, vec G i

variable {L G : ℤ[X]} {d n : ℕ}

theorem pref_add (G : ℤ[X]) (f : ℕ → ℝ) (a m : ℕ) :
    pref G f (a+m) = pref G f a + seg G a m f := by
  exact sum_range_add _ _ _

theorem pref_sub (G : ℤ[X]) (f t : ℕ → ℝ) (b : ℕ) :
    pref G (f-t) b = pref G f b - pref G t b := by
  simp only [pref,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem pref_zero_iff (h : Signed L d) (g : GcdOf L d G) (f : ℕ → ℝ) (b : ℕ) :
    pref G f b = 0 ↔ lifts ℝ G ∣ pack b f :=
  comb_zero g h (range b) id f

theorem pack_cast (n : ℕ) (f : ℕ → ℤ) : pack n (castZ f) = lifts ℝ (pack n f) := by
  simp [pack,SignReserve.lifts,castZ,Polynomial.map_sum]

theorem pack_sub {R : Type} [CommRing R] (n : ℕ) (f t : ℕ → R) :
    pack n (f-t) = pack n f - pack n t := by
  simp only [pack,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]

theorem pref_eq_iff (h : Signed L d) (g : GcdOf L d G) (f t : ℕ → ℝ) (b : ℕ) :
    pref G f b = pref G t b ↔ lifts ℝ G ∣ pack b f - pack b t := by
  rw [← sub_eq_zero,← pref_sub,pref_zero_iff h g,pack_sub]

theorem pref_cast_iff (h : Signed L d) (g : GcdOf L d G) (f t : ℕ → ℤ) (b : ℕ) :
    pref G (castZ f) b = pref G (castZ t) b ↔ G ∣ pack b f - pack b t := by
  rw [pref_eq_iff h g,pack_cast,pack_cast,← map_dvd_map (algebraMap ℤ ℝ)
    (Int.cast_injective (α:=ℝ)) g.monic,Polynomial.map_sub]
  rfl

theorem pref_cast (G : ℤ[X]) (f : ℕ → ℤ) (b : ℕ) :
    pref G (castZ f) b = toR (∑ i ∈ range b, f i • column G i) := by
  simp only [pref,castZ,toR_sum,toR_smul,vec,realCol]

theorem vec_start (g : GcdOf L d G) (x : Vec G) :
    ∑ i : Fin G.natDegree, x i • vec G i.val = x := by
  ext j
  simp [sum_apply, vec,realCol,toR,init_col g (Fin.isLt _),← Fin.ext_iff]

/-- Linear action specified on the power basis by an index substitution. -/
def action (G : ℤ[X]) (t : ℕ → ℕ) : Vec G →ₗ[ℝ] Vec G where
  toFun x := ∑ i : Fin G.natDegree, x i • vec G (t i.val)
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul, RingHom.id_apply,smul_sum,mul_smul]

def actionZ (G : ℤ[X]) (t : ℕ → ℕ) (x : Lat G) : Lat G :=
  ∑ i : Fin G.natDegree, x i • column G (t i.val)

@[simp] theorem action_cast (G : ℤ[X]) (t : ℕ → ℕ) (z : Lat G) :
    action G t (toR z) = toR (actionZ G t z) := by
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,actionZ,toR_sum,toR_smul]
  rfl

theorem action_value (g : GcdOf L d G) {t : ℕ → ℕ}
    (size : G.natDegree ≤ n)
    (good : ∀ c : ℕ → ℝ, pref G c n = 0 → ∑ i ∈ range n, c i • vec G (t i) = 0)
    {k : ℕ} (hk : k < n) :
    action G t (vec G k) = vec G (t k) := by
  let c (i : ℕ) := if hi : i < G.natDegree then vec G k ⟨i,hi⟩ else 0
  have move (u : ℕ → ℕ) :
      ∑ i ∈ range n, c i • vec G (u i) = action G u (vec G k) := by
    rw [← sum_subset (range_mono size) (fun i _ hi => by simp [c,mt mem_range.mpr hi]),
      ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by simp [c]
  let delta := fun i : ℕ => if i = k then (1:ℝ) else 0
  have read (u : ℕ → ℕ) :
      ∑ i ∈ range n, (c-delta) i • vec G (u i) = action G u (vec G k) - vec G (u k) := by
    simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,move]
    simp [delta,hk,ite_smul]
  have zero : pref G (c-delta) n = 0 := (read id).trans (sub_eq_zero.mpr (vec_start g _))
  exact sub_eq_zero.mp ((read t).symm.trans (good (c-delta) zero))

end
end LocalXII
