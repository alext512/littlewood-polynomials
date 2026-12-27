import SignReserve.Fill

namespace SignReserve
open Finset
variable {r n : ℕ} {S B : Finset ℕ} {V : ℕ → ZV r} {p : ℕ → ℤ}
    {a : ZV r} {E : OuterFn r}

/-- Only the exterior columns are presented to the exterior solver. -/
def restrictTo (V : ℕ → ZV r) (S : Finset ℕ) (i : ℕ) := if i ∈ S then V i else 0

def rounded (E : OuterFn r) (V : ℕ → ZV r) (S : Finset ℕ) (x : ZV r) :=
  E (restrictTo V S) S x

theorem IsOuter.on_columns (hp : IsOuter E) (box : Box V S 1 (toR a)) :
    ∃ z : ℕ → ℝ, (∀ i ∈ S, |z i| ≤ 1) ∧ ∑ i ∈ S, z i • realCol V i = toR a ∧
      (interior S z).card ≤ r ∧ ∀ i ∈ S, rounded E V S a i = near (z i) := by
  have eq (z : ℕ → ℝ) : ∑ i ∈ S, z i • realCol (restrictTo V S) i =
      ∑ i ∈ S, z i • realCol V i :=
    sum_congr rfl fun i hi => by rw [realCol,restrictTo,if_pos hi]; rfl
  obtain ⟨f,cap,rep⟩ := box
  obtain ⟨z,c,rp,few,out⟩ := hp (restrictTo V S) S a ⟨f,cap,(eq f).trans rep⟩
  exact ⟨z,c,(eq z).symm.trans rp,few,out⟩

theorem Universal.outer_step (u : Universal V n S)
    (ss : S ⊆ range n) (bs : B ⊆ range n) (dis : Disjoint S B)
    (hp : IsOuter E) (bits : ∀ i ∈ B, Bit (p i)) (odd : OddOn V n a)
    (box : Box V (range n \ (S ∪ B)) 1 (toR (net V B p a))) :
    let T := range n \ (S ∪ B)
    let e := rounded E V T (net V B p a)
    let z := net V T e (net V B p a)
    (∀ i ∈ T, Bit (e i)) ∧ z = (2:ℤ) • half z ∧ Light V n (half z) := by
  intro T e z
  obtain ⟨f,cap,rep,few,agree⟩ := hp.on_columns box
  have he (i) (hi : i ∈ T) : Bit (e i) := by
    exact (congrArg Bit (agree i hi)).mpr (near_bit _)
  obtain ⟨v,hv⟩ := u.integral ss bs dis bits he odd
  have e2 : z = (2:ℤ) • v := hv
  rw [half_spec e2]
  refine ⟨he,hv,nearest_light (a:=net V B p a) sdiff_subset cap rep few ?_⟩
  have eq : ∑ i ∈ T, near (f i) • V i = ∑ i ∈ T, e i • V i :=
    sum_congr rfl fun i hi => congrArg (fun c : ℤ => c • V i) (agree i hi).symm
  change net V B p a - ∑ i ∈ T, near (f i) • V i = (2:ℤ) • v
  rw [eq]
  exact hv

end SignReserve
