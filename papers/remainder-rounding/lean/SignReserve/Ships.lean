import SignReserve.Packet
import SignReserve.Coefficients

namespace SignReserve
open Finset Polynomial
variable {r n q d : ℕ}

def amount (D : DetFn r) (V : ℕ → ZV r) (d q : ℕ) (A : Fin r → Fin n) (v : ZV r)
    (u : ℕ) (a : Option (Fin r)) : ZV r :=
  let Z := ship D V q A v
  if u < depth d q n then Z a (u+1) - Z a u
  else if a = none then -(∑ i, Z i u) else 0

noncomputable section

variable {L G : ℤ[X]} {D : DetFn G.natDegree} {A : Fin G.natDegree → Fin n} {v : ZV G.natDegree}

theorem ships (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) (cd : IsDet D) (b : Spanner (column G) A)
    (light : Light (column G) n v) :
    ∃ t : Fleet (column G) d q A, (∑ a, (t a).aim) = 0 ∧ (∑ a, packet (t a) 0) = -v ∧
      ∀ a u, packet (t a) u = ship D (column G) q A v a u := by
  obtain ⟨c,cap,rep⟩ := b.light light
  have det : (rows (sample (column G) fun i => A i)).det ≠ 0 := abs_pos.mp b.pos
  have coef (i) : (anchorCoords D (column G) A v i:ℝ) = c i := cd.coefs det rep i
  let aims : Option (Fin G.natDegree) → RV G.natDegree :=
    fun a => Option.elim a (-toR v) (fun i => c i • realCol (column G) (A i))
  have base : whole (column G) q n 0 0 (-v) = -v := by
    simpa only [whole,path_start] using basis_start g (-v)
  have ex (a : Option (Fin G.natDegree)) :
      ∃ t : Track (column G) q n d (anchor A a),
        t.aim = aims a ∧ ∀ u, packet t u = ship D (column G) q A v a u := by
    cases a with
    | none =>
      obtain ⟨t,ta,tz⟩ := sent_track g h s cd 0 (-1) v (-v) 0
        (by intro i; simp only [Pi.zero_apply,abs_zero]; positivity)
        (by rw [base]; simp [drift]; ext; simp [toR])
      exact ⟨t,by simpa [aims] using ta,tz⟩
    | some i =>
      obtain ⟨k,hk⟩ := s.initial (A i).isLt
      let f := fun j => if k = j then c i else 0
      have fr (j) : |f j| ≤ 2*(d:ℝ) := by
        have dim : (G.natDegree:ℝ) ≤ d := by exact_mod_cast s.size
        unfold f
        split
        · linarith [cap i]
        · rw [abs_zero]; positivity
      obtain ⟨t,ta,tz⟩ := sent_track g h s cd (A i) (anchorCoords D (column G) A v i)
        (column G (A i)) 0 f fr (by simp [coef,whole,drift,realCol,f,ite_smul,hk])
      exact ⟨t,by simpa [aims,realCol,coef] using ta,tz⟩
  choose t ht hz using ex
  refine ⟨t,?_,?_,hz⟩
  · simp only [ht,Fintype.sum_option,aims,Option.elim,rep,neg_add_cancel]
  · have zero (i) : ship D (column G) q A v (some i) 0 = 0 := by simp [ship,send,whole]
    have start : ship D (column G) q A v none 0 = -v := by simpa [ship,send] using base
    simp only [hz,Fintype.sum_option,start,zero,sum_const_zero,add_zero]

theorem amount_spec {t : Fleet (column G) d q A}
    (eq : ∀ a u, packet (t a) u = ship D (column G) q A v a u)
    (u : ℕ) (a : Option (Fin G.natDegree)) :
    amount D (column G) d q A v u a = pay t u a := by
  simp only [amount,pay,total,eq]

end
end SignReserve
