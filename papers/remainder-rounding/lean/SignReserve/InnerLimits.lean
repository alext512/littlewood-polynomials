import SignReserve.Limits

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {L G : ℤ[X]} {d n q b : ℕ} {D : DetFn G.natDegree}
    {P : InnerFn d q n} {v : ZV G.natDegree} {A : Fin G.natDegree → Fin n}

/-- Bounds on the actual local LP instance and a simultaneous answer. -/
def QuerySize (L G : ℤ[X]) (d n q : ℕ) (D : DetFn G.natDegree)
    (P : InnerFn d q n) (u a : ℕ) (x : ZV G.natDegree) : Prop :=
  let w := width d q n
  let R := stencil L.coeff d w
  let z := baseline D (column G) q u a w x
  let H := bound d w
  (∀ i, |x i| ≤ 2^rhsBits d n) ∧ (∀ i, |z i| ≤ 2^coordBits d n) ∧
    (∀ i j, |R i j| ≤ 1) ∧ H ≤ n ∧ w ≤ n ∧ Fintype.card (Stencil d w) ≤ n ∧
      (∃ t, stripPoint R z H t ∧ (∀ i, P R z H i = ⌊t i⌋) ∧ Short (innerBits d n) t) ∧
      ∀ i, |P R z H i| ≤ 2^innerBits d n

theorem window_query (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) (cd : IsDet D) (hp : ShortFloor P)
    (long : 16*d^2*(J d q n+b+1) ≤ n)
    (u a : ℕ) (inside : ∀ i < width d q n, grid q u a i < n) (x : ZV G.natDegree)
    (rep : ∃ c : ZV (width d q n), (∀ i, |c i| ≤ (bound d (width d q n):ℤ)) ∧
      gridValue (column G) q u a c = x) :
    QuerySize L G d n q D P u a x := by
  obtain ⟨c,cap,eq⟩ := rep
  obtain ⟨wle,lossle,Hle,_,_⟩ := s.limits long
  have large : G.natDegree ≤ width d q n := by have := s.wide; omega
  have start := baseline_value g h cd s.prime s.large u a large eq
  have feas := feasible s.fits h g s.prime s.large u a (start.trans eq.symm) cap
  have lim (j) : |x j| ≤ 2^rhsBits d n := by
    rw [←eq]
    exact grid_bound g h wle inside (fun i => (cap i).trans (Int.ofNat_le.mpr Hle)) j
  have zlim := baseline_bound g h cd s.prime s.large large inside lim
  let R := stencil L.coeff d (width d q n)
  have unit (i j) : |R i j| ≤ 1 := by unfold R; exact_mod_cast shift_small h i j
  have num : Fintype.card (Stencil d (width d q n)) ≤ n := (stencil_card ..).trans_le lossle
  obtain ⟨t,ok,es,short⟩ := hp _ _ _ feas
  have out := short (lpBits d n)
    (fun i j => (unit i j).trans (one_le_pow₀ (by decide)))
    (fun i => (zlim i).trans (pow_le_pow_right₀ (by decide) (Nat.le_add_left _ _)))
    ((Int.ofNat_le.mpr Hle).trans (nat_lp d n))
  have cost : Short (innerBits d n) t :=
    out.weaken (pointBits_mono (Nat.add_le_add num wle) wle _)
  exact ⟨lim,zlim,unit,Hle,wle,num,⟨t,ok,es,cost⟩,fun i => by rw [es]; exact cost.floor i⟩

/-- All indices used by the local solves, including the terminal row. -/
theorem inner_queries (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) (cd : IsDet D) (hp : ShortFloor P)
    (long : 16*d^2*(J d q n+b+1) ≤ n) (sp : Spanner (column G) A)
    (light : Light (column G) n v)
    (u : Fin (depth d q n+1)) (a : Option (Fin G.natDegree)) :
    QuerySize L G d n q D P u (origin d q A u a) (amount D (column G) d q A v u a) := by
  obtain ⟨t,bal,_,eq⟩ := ships g h s cd sp light
  apply window_query g h s cd hp long u (origin d q A u a) (fun i hi => site_lt s A (u,a,⟨i,hi⟩))
  rw [amount_spec eq]
  exact pay_window g h s t bal u a

end
end SignReserve
