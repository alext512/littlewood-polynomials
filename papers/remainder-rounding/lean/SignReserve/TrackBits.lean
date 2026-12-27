import SignReserve.Limits

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {ι κ : Type} {b k : ℕ}

theorem Short.scale {f : ι → ℝ} {e : κ → ℝ} (a : Short b f) (c : Short k e) (j : ι) :
    Short (b+k) (fun i => f j * e i) := by
  obtain ⟨D,nz,le,ok⟩ := a
  obtain ⟨E,en,el,em⟩ := c
  obtain ⟨x,cap,eq⟩ := ok j
  have mul {m n : ℤ} (u : |m| ≤ 2^b) (v : |n| ≤ 2^k) : |m*n| ≤ 2^(b+k) := by
    rw [abs_mul,pow_add]
    exact mul_le_mul u v (abs_nonneg _) (by positivity)
  refine ⟨D*E,mul_ne_zero nz en,mul le el,fun i => ?_⟩
  obtain ⟨y,small,ey⟩ := em i
  exact ⟨x*y,mul cap small,by rw [Int.cast_mul,Int.cast_mul,eq,ey]; ring⟩

variable {L G : ℤ[X]} {n d q r u : ℕ} {D : DetFn G.natDegree}
    {A : Fin G.natDegree → Fin n} {v : ZV G.natDegree}

theorem path_lt (s : Scale d r q n) (hu : u ≤ depth d q n) (j : ℕ) (i : Fin r) :
    path r q n j u i < n :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    ((Nat.add_lt_add_left i.isLt _).trans_le (s.inside (j:=j) hu)) (pow_pos s.prime.pos u))
    (Nat.div_mul_le_self _ _)

theorem frame_bits (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) (cd : IsDet D) (hu : u ≤ depth d q n) (j : ℕ)
    {x : ZV G.natDegree} (small : ∀ i, |x i| ≤ 2^rhsBits d n) :
    Short (coordBits d n) (fun i => (coords D (frame (column G) q n j u) x i:ℝ)) := by
  have ind : LinearIndependent ℝ (fun i => toR (frame (column G) q n j u i)) :=
    block_independent g h s.prime s.large u (start _ q n u j)
  exact cd.ratio s.size (fun i => col_cap g h (path_lt s hu j i)) (rows_det ind) small

theorem anchor_bits (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) (cd : IsDet D) (sp : Spanner (column G) A)
    (light : Light (column G) n v) :
    Short (coordBits d n) (fun i => (anchorCoords D (column G) A v i:ℝ)) :=
  cd.ratio (U:=sample (column G) fun i => A i) s.size (fun i => col_cap g h (A i).isLt)
    (abs_pos.mp sp.pos) (light_bound g h s.enough light)

theorem track_bits (g : GcdOf L d G) (h : Signed L d)
    (s : Scale d G.natDegree q n) (cd : IsDet D) (sp : Spanner (column G) A)
    (light : Light (column G) n v) (hu : u ≤ depth d q n) :
    let V := column G
    let m := coordBits d n
    Short m (fun i => (scaled D V q n 0 u (-1) v i:ℝ)) ∧ ∀ j,
      Short (m+m) (fun i => (scaled D V q n (A j) u (anchorCoords D V A v j) (V (A j)) i:ℝ)) := by
  intro V m
  have one : Short 0 (fun _ : Unit => (-1:ℝ)) :=
    ⟨1,by decide,by decide,fun _ => ⟨-1,by decide,by norm_num⟩⟩
  constructor
  · have le := one.scale (frame_bits g h s cd hu 0 (light_bound g h s.enough light)) ()
    simpa only [zero_add,V,m,scaled,Rat.cast_mul,Rat.cast_neg,Rat.cast_one] using le
  · intro j
    have le := (anchor_bits g h s cd sp light).scale
      (frame_bits g h s cd hu (A j) (col_cap g h (A j).isLt)) j
    simpa only [V,m,scaled,Rat.cast_mul] using le

end
end SignReserve
