import SignReserve.Motion
import SignReserve.Terminal

namespace SignReserve
open Finset Polynomial
noncomputable section

abbrev Slot (d r q n : ℕ) :=
  Fin (depth d q n + 1) × Option (Fin r) × Fin (width d q n)

variable {d r q n : ℕ} {V : ℕ → ZV r} {B : Fin r → Fin n}

def origin (d q : ℕ) (B : Fin r → Fin n) (u : ℕ) (a : Option (Fin r)) :=
  if u < depth d q n then lower d r q n u (anchor B a) else 0

def site (d q : ℕ) (B : Fin r → Fin n) (t : Slot d r q n) :=
  grid q t.1 (origin d q B t.1 t.2.1) t.2.2

theorem site_lt (s : Scale d r q n) (B : Fin r → Fin n) (t : Slot d r q n) :
    site d q B t < n := by
  obtain ⟨⟨u,hu⟩,a,i⟩ := t
  change grid q u (origin d q B u a) i.val < n
  unfold origin
  split
  · exact s.in_range ‹_› _ i.isLt
  · have eq : u = depth d q n := by omega
    subst u
    exact s.top_in i.isLt

def pay (t : Fleet V d q B) (u : ℕ) (a : Option (Fin r)) :=
  if u < depth d q n then packet (t a) (u+1) - packet (t a) u
  else if a = none then -total t u else 0

theorem telescope (t : Fleet V d q B) :
    (∑ u : Fin (depth d q n+1), ∑ a, pay t u a) = -total t 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun u => ∑ a, pay t u a),sum_range_succ]
  have low : (∑ u ∈ range (depth d q n), ∑ a, pay t u a) =
      total t (depth d q n) - total t 0 := by
    rw [← sum_range_sub (total t)]
    apply sum_congr rfl
    intro u hu
    simp only [pay,if_pos (mem_range.mp hu),sum_sub_distrib,total]
  rw [low]
  have top : (∑ a, pay t (depth d q n) a) = -total t (depth d q n) := by
    simp [pay]
  rw [top,sub_eq_add_neg,add_right_comm,add_neg_cancel,zero_add]

variable {L G : ℤ[X]}

theorem pay_window (g : GcdOf L d G) (h : Signed L d) (s : Scale d G.natDegree q n)
    {B : Fin G.natDegree → Fin n} (t : Fleet (column G) d q B)
    (balance : (∑ a, (t a).aim) = 0)
    (u : Fin (depth d q n+1)) (a : Option (Fin G.natDegree)) :
    ∃ c : Fin (width d q n) → ℤ, (∀ k, |c k| ≤ (bound d (width d q n) : ℤ)) ∧
      ∑ k, c k • column G (site d q B (u,a,k)) = pay t u a := by
  obtain ⟨u,hu⟩ := u
  by_cases lo : u < depth d q n
  · have npos : 0 < n := (W_pos d).trans_le s.length
    simpa only [site,origin,pay,if_pos lo] using step g h s lo (anchor_lt B npos a) (t a)
  · have eq : u = depth d q n := by omega
    subst u
    by_cases non : a = none
    · simpa only [site,origin,pay,if_neg lo,if_pos non] using terminal g h s t balance
    · refine ⟨fun _ => 0,fun _ => ?_,?_⟩
      · simp
      · simp [pay,non]

/-- Fixed labelled occurrences, chosen before v. Several may have the same site. -/
theorem coefficients (g : GcdOf L d G) (h : Signed L d) (s : Scale d G.natDegree q n)
    {B : Fin G.natDegree → Fin n} (b : Spanner (column G) B)
    {v : ZV G.natDegree} (light : Light (column G) n v) :
    ∃ c : Slot d G.natDegree q n → ℤ, (∀ t, |c t| ≤ (bound d (width d q n) : ℤ)) ∧
      ∑ t, c t • column G (site d q B t) = v := by
  obtain ⟨t,bal,start⟩ := tracks g h s b light
  choose c limit he using pay_window g h s t bal
  refine ⟨fun k => c k.1 k.2.1 k.2.2,fun k => limit _ _ _,?_⟩
  simp only [Fintype.sum_prod_type,he]
  rw [telescope, total,start,neg_neg]

theorem slot_cost (s : Scale d r q n) :
    2*d*bound d (width d q n)*Fintype.card (Slot d r q n) ≤ J d q n := by
  simp only [Slot,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
  rw [mul_comm (depth d q n+1)]
  exact s.cost

end
end SignReserve
