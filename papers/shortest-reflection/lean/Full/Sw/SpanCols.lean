import Sw.Delivery
import Sw.TuneFinish

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {u v w : Biased.Bias n}
  {x y g : Fin n → ℤ} {V : Biased.Table n d} {a : Biased.Mode d L}
  {z : Seq ℝ} {A : ℤ[X]} {bad : Finset ℕ}

def InSpan (k q : ℕ) (u : Biased.Bias n) : Prop :=
  ∃ f c : Seq ℝ, Plain k f ∧ Repeats q c ∧ ∀ i, u i = f i.val + c i.val

theorem InSpan.plain {f : Seq ℝ} (h : Plain k f) :
    InSpan k q (fun i : Fin n => f i.val) :=
  ⟨f,0,h,fun _ => rfl,fun _ => (add_zero _).symm⟩

theorem InSpan.periodic {c : Seq ℝ} (h : Repeats q c) :
    InSpan k q (fun i : Fin n => c i.val) :=
  ⟨0,c,act_nil _,h,fun _ => (zero_add _).symm⟩

theorem InSpan.add (a : InSpan k q u) (b : InSpan k q v) :
    InSpan k q (fun i => u i+v i) := by
  obtain ⟨f,c,h,p,e⟩ := a
  obtain ⟨g,d,t,z,l⟩ := b
  refine ⟨f+g,c+d,?_,?_,?_⟩
  · rw [Plain,act_plus,show act (delta 1 ^ k) f = 0 from h,
      show act (delta 1 ^ k) g = 0 from t,add_zero]
  · intro j; rw [Pi.add_apply,Pi.add_apply,p j,z j]
  · intro i; dsimp only; rw [e,l,Pi.add_apply,Pi.add_apply]; ring

theorem InSpan.scale (a : InSpan k q u) (r : ℝ) :
    InSpan k q (fun i => r*u i) := by
  obtain ⟨f,c,h,p,e⟩ := a
  refine ⟨r • f,r • c,?_,?_,?_⟩
  · rw [Plain,act_scale,show act (delta 1 ^ k) f = 0 from h,smul_zero]
  · intro j; rw [Pi.smul_apply,Pi.smul_apply,p j]
  · intro i; dsimp only; rw [e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_add]

theorem InSpan.sum {ι : Type} {t : ι → Biased.Bias n}
    (j : Finset ι) (h : ∀ i ∈ j, InSpan k q (t i)) :
    InSpan k q (fun a => ∑ i ∈ j, t i a) := by
  classical
  induction j using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact InSpan.plain (f:=0) (act_nil _)
  | @insert b l ne ih =>
    simp only [sum_insert ne]
    exact (h b (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

def Columns (k q : ℕ) (V : Biased.Table n d) : Prop :=
  ∀ j, InSpan k q (fun i => (V i j:ℝ))

theorem Columns.wave (h : Columns k q V) (a : Biased.Mode d L) :
    InSpan k q (Biased.phaseRow V a) :=
  (InSpan.sum (t:=fun j i => ((a j).val:ℝ)*(V i j:ℝ)) univ
    (fun j _ => (h j).scale _)).scale _

def valuesOf (A : ℤ[X]) (n : ℕ) := fun i : Fin n => A.coeff i.val
def traceAt (z : Seq ℝ) (n : ℕ) : Biased.Bias n := fun i => z i.val

theorem InSpan.pair (a : InSpan k s.Q u) (p : 0 < k)
    (b : Aligned s k n z A) :
    ∑ i, traceAt z n i*u i = ∑ i, (valuesOf A n i:ℝ)*u i := by
  obtain ⟨f,c,h,w,e⟩ := a
  have x : act (s.complete k) (f+c) = 0 := by
    have d : delta 1^k ∣ s.complete k := by
      rw [delta,pow_one,Frame.complete]; exact dvd_mul_right ..
    rw [act_plus,act_kill d h,act_kill (s.complete_dvd p) (repeats_iff.mp w),add_zero]
  have y := b.on_range (u:=f+c) (fun _ _ => rfl) x
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range] at y
  simp only [e]
  exact y

end
end Shortest.Frequency
