import Block14.Rule

open Finset
namespace Block14

def seen (d : ℕ) (rs : List Rule) (i : ℕ) :=
  decide (i < d) || rs.any (fun r => decide (r.site = i))

def cover (w d : ℕ) (rs : List Rule) :=
  every (fun i => seen d rs i || seen d rs (mate w i)) 31

variable {w C d i : ℕ} {σ : ℤ} {rs : List Rule} {x y : Word}

theorem unique_residue (cap : C = 2 ∨ C = 4) {u v : ℤ}
    (hu : Position w C i u) (hv : Position w C i v) (eq : u ≡ v [ZMOD 31]) : u = v := by
  have lu := abs_le.mp hu.1
  have lv := abs_le.mp hv.1
  have := Int.modEq_iff_dvd.mp eq
  omega

theorem on_seen (f : Frame w C d) (v : rs.all (valid w d σ) = true)
    (xok : Modular w C x) (sx : Aligned w σ x) (yok : Modular w C y) (sy : Aligned w σ y)
    (e : code C x d = code C y d) (si : seen d rs i = true) : x i = y i := by
  have first := same_start (starts_of_modular xok f.length rfl f.cap f.width)
    (starts_of_modular yok f.length rfl f.cap f.width) e
  rw [seen,Bool.or_eq_true] at si
  rcases si with h|h
  · exact first i (of_decide_eq_true h)
  obtain ⟨r,mem,eq⟩ := List.any_eq_true.mp h
  have site := of_decide_eq_true eq
  subst i
  have validRow := List.all_eq_true.mp v r mem
  have lt : r.site < 31 := of_decide_eq_true ((Bool.and_eq_true _ _).mp validRow).1
  apply unique_residue f.cap (xok.1 r.site lt) (yok.1 r.site lt)
  have dots : dot (input r.weights) x d = dot (input r.weights) y d := by
    refine sum_congr rfl ?_
    intro j hj
    rw [first j (mem_range.mp hj)]
  have left := predicts f xok sx validRow
  rw [dots] at left
  exact left.symm.trans (predicts f yok sy validRow)

theorem code_determines (f : Frame w C d) (v : rs.all (valid w d σ) = true)
    (t : cover w d rs = true)
    (xok : Modular w C x) (sx : Reflects w σ x) (yok : Modular w C y) (sy : Reflects w σ y)
    (e : code C x d = code C y d) : ∀ i < 31, x i = y i := by
  intro i hi
  have basic := fun j => on_seen (i := j) f v xok (.inr sx) yok (.inr sy) e
  rcases Bool.or_eq_true _ _ |>.mp (every_eq t i hi) with h|h
  · exact basic i h
  · have a := sx _ (mate_lt w i)
    have b := sy _ (mate_lt w i)
    rw [mate_twice f.width hi, basic _ h] at a
    rw [mate_twice f.width hi] at b
    exact a.trans b.symm

end Block14
