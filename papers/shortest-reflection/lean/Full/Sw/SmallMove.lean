import Sw.SmallBalance

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}

def mods (G : ℤ[X]) := C (2:ℤ)*(RH*G)

theorem realize (z : ℤ) (x y : Word) :
    ∃ G : ℤ[X], G.natDegree < 1458 ∧
        ∀ i < l, fst (mods G) i = 2*C₀*(3*z+9*forward x i) ∧
        snd (mods G) i = 2*C₀*(-(3*z)+9*forward y i) := by
  obtain ⟨U,h⟩ := can_move z (poly m (corrections x y))
  obtain ⟨G,len,t⟩ := reduce_one U (by decide : 0 < m)
  rw [ter] at len
  have g : phi m ∣ C C₀ * fix z x y - RH*G := by
    have e := dvd_add h (dvd_mul_of_dvd_right t RH)
    rw [mul_sub RH,sub_add_sub_cancel] at e
    exact e
  refine ⟨G,len,?_⟩
  intro i hi
  have a := same.mp g i hi
  have b := at_fix z x y hi
  have d (c : ℤ) (P : ℤ[X]) : fst (C c*P) i = c*fst P i ∧ snd (C c*P) i = c*snd P i := by
    simp only [fst,snd,scalar_slot,mul_sub,and_self]
  rw [mods,(d _ _).1,(d _ _).2,←a.1,←a.2,(d _ _).1,(d _ _).2,b.1,b.2]
  simp only [mul_assoc,and_self]

def add_pair (n : ℕ) (F G : ℤ[X]) := F+G+(-reflect n G)

theorem fix_lower (h : LowHalf f g z x y)
    (start : ∀ i < l, fst F i = C₀*f i ∧ snd F i = C₀*g i)
    (step : ∀ i < l, fst G i = 2*C₀*(3*z+9*forward x i) ∧
        snd G i = 2*C₀*(-(3*z)+9*forward y i)) (len : G.natDegree ≤ n)
    (b : m ∣ n+1) (c : m ≤ n+1) (hi : i ≤ 364) : Good (add_pair n F G) i := by
  have t := h i hi
  have u : i < l := by unfold l; omega
  have v := reverse_pair len b c u
  have w := step (rev i) (rev_lt i)
  have f0 (x : Word) : forward x (rev i) = 0 := if_neg (by unfold rev l; omega)
  rw [f0,f0] at w
  have aa (A B : ℤ[X]) : fst (A+B) i=fst A i + fst B i ∧
      snd (A+B) i=snd A i + snd B i := by
    simp only [fst,snd,map_add]; omega
  refine ⟨_,_,?_,?_,t⟩
  · rw [add_pair,(aa _ _).1,(aa _ _).1,v.1,w.1,(start i u).1,(step i u).1]
    ring
  rw [add_pair,(aa _ _).2,(aa _ _).2,v.2,w.1,w.2,(start i u).2,(step i u).2]
  ring

theorem adjust (h : R ∣ F) (a : F.natDegree ≤ n)
    (b : m ∣ n+1) (c : m ≤ n+1) (sym : F = -reflect n F)
    (fit : ∀ G : ℤ[X], G.natDegree < 1458 → (mods G).natDegree ≤ n) :
    ∃ G : ℤ[X], G.natDegree < 1458 ∧ ∀ i < l, Good (add_pair n F (mods G)) i := by
  obtain ⟨f,g,mid,d⟩ := initial_pair h a b c sym
  obtain ⟨z,x,y,hz⟩ := low_adjust f g mid
  obtain ⟨G,L,e⟩ := realize z x y
  have u := fit G L
  refine ⟨G,L,Good.complete (fun _ => fix_lower hz d e u b c) ?_ b c ?_⟩
  · exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le a u))
      (by rw [natDegree_neg]; exact mirror_len u))
  rw [add_pair,reflect_add,reflect_add,reflect_neg,mirror_twice,neg_add,neg_add,neg_neg,←sym]
  abel

end Little

end
end Shortest.Frequency
