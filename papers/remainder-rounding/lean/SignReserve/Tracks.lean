import SignReserve.Path
import SignReserve.Spanner

namespace SignReserve
open Finset
noncomputable section

variable {r n q d j : ℕ} {V : ℕ → ZV r}

def whole (V : ℕ → ZV r) (q n j u : ℕ) (z : Fin r → ℤ) : ZV r :=
  ∑ i, z i • V (path r q n j u i)
def drift (V : ℕ → ZV r) (q n j u : ℕ) (e : Fin r → ℝ) : RV r :=
  ∑ i, e i • realCol V (path r q n j u i)

/-- Keep the same real target at every scale. The integer packets at different
scales need not live in the same integer image. -/
structure Track (V : ℕ → ZV r) (q n d j : ℕ) where
  aim : RV r
  z : ℕ → Fin r → ℤ
  e : ℕ → Fin r → ℝ
  short : ∀ u i, |e u i| ≤ 2*(d:ℝ)
  exact : ∀ u, toR (whole V q n j u (z u)) + drift V q n j u (e u) = aim

def packet (t : Track V q n d j) (u : ℕ) := whole V q n j u (t.z u)

open Polynomial
variable {L G : ℤ[X]}

theorem round_at (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) (j u : ℕ) (x : RV G.natDegree) :
    ∃ (z : Fin G.natDegree → ℤ) (e : Fin G.natDegree → ℝ),
      (∀ i, |e i| ≤ 2*(d:ℝ)) ∧ toR (whole (column G) q n j u z) +
        drift (column G) q n j u e = x := by
  obtain ⟨c,hc⟩ := basis_expansion
    (block_independent g h s.prime s.large u (start G.natDegree q n u j)) x
  refine ⟨fun i => ⌊c i⌋,fun i => c i - ⌊c i⌋,fun i => ?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    have a : (1:ℝ) ≤ d := by exact_mod_cast h.pos
    linarith [Int.lt_floor_add_one (c i)]
  · unfold whole drift realCol path
    simp only [toR_sum,toR_smul,sub_smul,sum_sub_distrib]
    rw [add_comm, sub_add_cancel]
    exact hc

theorem initial_track (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) (j : ℕ) (x : RV G.natDegree)
    (z₀ : Fin G.natDegree → ℤ) (e₀ : Fin G.natDegree → ℝ)
    (small : ∀ i, |e₀ i| ≤ 2*(d:ℝ))
    (eq : toR (whole (column G) q n j 0 z₀) + drift (column G) q n j 0 e₀ = x) :
    ∃ t : Track (column G) q n d j,
      t.aim = x ∧ packet t 0 = whole (column G) q n j 0 z₀ := by
  choose z e size E using (fun u => round_at g h s j u x)
  refine ⟨⟨x, fun u => if u = 0 then z₀ else z u,
    fun u => if u = 0 then e₀ else e u,?_,?_⟩,rfl,?_⟩
  · intro u i
    by_cases b : u = 0
    · simpa only [if_pos b] using small i
    · simpa only [if_neg b] using size u i
  · intro u
    by_cases b : u = 0
    · subst u; simpa using eq
    · simpa only [if_neg b] using E u
  · simp [packet]

def anchor (B : Fin r → Fin n) : Option (Fin r) → ℕ
  | none => 0
  | some i => (B i).val

theorem anchor_lt (B : Fin r → Fin n) (hn : 0 < n) (a : Option (Fin r)) :
    anchor B a < n := by
  cases a with
  | none => exact hn
  | some i => exact (B i).isLt

theorem tracks (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) {B : Fin G.natDegree → Fin n}
    (b : Spanner (column G) B) {v : ZV G.natDegree} (light : Light (column G) n v) :
    ∃ t : (a : Option (Fin G.natDegree)) → Track (column G) q n d (anchor B a),
      (∑ a, (t a).aim) = 0 ∧ (∑ a, packet (t a) 0) = -v := by
  classical
  obtain ⟨c,cap,rep⟩ := b.light light
  let X : Option (Fin G.natDegree) → RV G.natDegree :=
    fun a => Option.elim a (-toR v) (fun i => c i • realCol (column G) (B i))
  let Z : Option (Fin G.natDegree) → ZV G.natDegree := fun a => Option.elim a (-v) (fun _ => 0)
  have ex (a : Option (Fin G.natDegree)) :
      ∃ t : Track (column G) q n d (anchor B a), t.aim = X a ∧ packet t 0 = Z a := by
    cases a with
    | none =>
      have ze : whole (column G) q n 0 0 (-v) = -v := by
        simpa only [whole,path_start] using basis_start g (-v)
      obtain ⟨t,ta,tz⟩ := initial_track g h s 0 (-toR v) (-v) 0
        (by intro i; simp only [Pi.zero_apply,abs_zero]; positivity) (by rw [ze]; simp [drift]; ext; simp [toR])
      exact ⟨t,ta,tz.trans ze⟩
    | some i =>
      obtain ⟨k,hk⟩ := s.initial (B i).isLt
      let f := fun j => if k = j then c i else 0
      have z : whole (column G) q n (B i) 0 0 = 0 := by simp [whole]
      have fr (j) : |f j| ≤ 2*(d:ℝ) := by
        have dim : (G.natDegree:ℝ) ≤ d := by exact_mod_cast s.size
        unfold f
        split
        · linarith [cap i]
        · rw [abs_zero]; positivity
      have er : drift (column G) q n (B i) 0 f = c i • realCol (column G) (B i) := by
        simp [drift,f,ite_smul,hk]
      obtain ⟨t,ta,tz⟩ := initial_track g h s (B i) (c i • realCol (column G) (B i)) 0 f fr
        (by rw [z,toR_zero,zero_add]; exact er)
      exact ⟨t,ta,tz.trans z⟩
  choose t ht hz using ex
  refine ⟨t,?_,?_⟩
  · simp only [ht,Fintype.sum_option,X,Option.elim,rep,neg_add_cancel]
  · simp [hz,Fintype.sum_option,Z,Option.elim]

end
end SignReserve
