import Sw.Contribution

open Finset Block14
namespace Grid31

variable {S B : Vec} {d n k : ℕ} {z : Word} {r : Row}

theorem advance {c a b t : ℕ} {x : ℤ} (hb : b ≤ 31)
    (e : x = 1-(b:ℤ)+2*t) :
    (((c+(32-b)*a+2*t*a)%31 : ℕ) : ℤ) ≡ c + (a:ℤ)*x [ZMOD 31] := by
  rw [Int.natCast_emod]
  change ((↑(c+(32-b)*a+2*t*a) : ℤ)%31)%31 = _
  rw [Int.emod_emod]
  apply Int.modEq_iff_dvd.mpr
  rw [e]
  push_cast [Nat.cast_sub (show b ≤ 32 by omega)]
  exact ⟨-(a:ℤ),by ring⟩

theorem mask_covers {c : ℕ} {x : ℤ} (a : Proper S B z 0 k) (hc : c < 31)
    (val : (c:ℤ) + part S r.weights z 0 k ≡ x [ZMOD 31])
    (yes : r.allowed.testBit (x%31).toNat = true) :
    (mask B r k c).testBit (code S B z 0 k) = true := by
  induction k generalizing c with
  | zero =>
    have e : (x%31).toNat = c := by
      unfold Int.ModEq at val
      simp only [part,range_zero,sum_empty,add_zero] at val
      omega
    rw [e] at yes
    rw [mask,code,if_pos yes]
    rfl
  | succ k ih =>
    rw [mask,code]
    obtain ⟨hb,ht,hz⟩ := a k (by omega)
    simp only [zero_add] at hb ht hz ⊢
    apply fan_hit ht
    apply ih a.less (Nat.mod_lt _ (by decide))
    apply Int.ModEq.trans _ val
    have u := advance (c:=c) (a:=nth r.weights k) hb hz
    rw [part,part,sum_range_succ,zero_add k]
    rw [← add_assoc,add_right_comm (c:ℤ)]
    exact Int.ModEq.add u (Int.ModEq.refl _)

/-- Two pieces of the same integer sum feed the checker. -/
theorem row_covers (lo : Proper S B z 0 d) (hi : Proper S B z d n)
    (val : part S r.weights z 0 (d+n) ≡ z r.site [ZMOD 31])
    (yes : r.allowed.testBit (z r.site%31).toNat = true) :
    (indexed (mask B r d) (top B r.weights d (code S B z d n) n)).testBit
      (code S B z 0 d) = true := by
  rw [indexed_eq]
  apply mask_covers lo (Nat.mod_lt _ (by decide)) _ yes
  rw [part_cut,add_comm] at val
  apply Int.ModEq.trans _ val
  apply Int.ModEq.add _ (Int.ModEq.refl _)
  rw [Int.natCast_emod]
  exact (Int.mod_modEq _ _).trans (top_mod hi r.weights)

theorem sieve_covers (lo : Proper S B z 0 d) (hi : Proper S B z d n)
    {rows : List Row} (val : ∀ r ∈ rows,
        part S r.weights z 0 (d+n) ≡ z r.site [ZMOD 31] ∧
        r.allowed.testBit (z r.site%31).toNat = true) :
    (sieve B d n (code S B z d n) rows).testBit (code S B z 0 d) = true := by
  induction rows with
  | nil =>
    change ((1 <<< units B 0 d) - 1).testBit _ = true
    rw [Nat.shiftLeft_eq,mul_comm, mul_one,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true lo.bound
  | cons r rs ih =>
    have prev := ih (fun row hm => val row (List.mem_cons_of_mem _ hm))
    rw [sieve]
    split
    · rename_i e
      rw [Nat.beq_eq] at e
      simp [e] at prev
    obtain ⟨hv,hy⟩ := val r (by simp)
    change (_ &&& sieve _ _ _ _ _).testBit _ = true
    rw [Nat.testBit_and,prev,row_covers lo hi hv hy]
    rfl

theorem listed_sound {p : Plan} {u v : ℕ} {l : List Candidate}
    (h : (listed p v l).testBit u = true) :
    ∃ a ∈ l, v = code p.slots p.bases (entry a) p.cut p.rest ∧
             u = code p.slots p.bases (entry a) 0 p.cut := by
  induction l with
  | nil => simp [listed] at h
  | cons a l ih =>
    rw [listed] at h
    by_cases eq : v = code p.slots p.bases (entry a) p.cut p.rest
    · rw [if_pos (by rwa [Nat.beq_eq])] at h
      change ((listed p v l) ||| (1 <<< code p.slots p.bases (entry a) 0 p.cut)).testBit u = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with left|right
      · obtain ⟨b,hb,hb'⟩ := ih left
        exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at right
      exact ⟨a,by simp,eq,by omega⟩
    rw [if_neg (by rwa [Nat.beq_eq])] at h
    obtain ⟨b,hb,hb'⟩ := ih h
    exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩

end Grid31
