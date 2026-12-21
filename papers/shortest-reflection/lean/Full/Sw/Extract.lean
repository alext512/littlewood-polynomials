import Sw.Exchange

namespace Shortest
open Polynomial Finset Rays

variable {p m k b a : ℕ} {F : ℤ[X]}

theorem extract_one (hp : Nat.Prime p) (hm : ∃ t, m = p^t) (hk : m ≤ k)
    (h : Level p ((p-1)*m) (k+(p-1)*m) F) :
    ∃ G, X^(p*m)-1 ∣ F-C (p:ℤ)*G ∧ Level p ((p-1)*m) k G := by
  induction h with
  | add _ _ h1 h2 =>
    obtain ⟨U,hu,lu⟩ := h1
    obtain ⟨V,hv,lv⟩ := h2
    exact ⟨U+V,by rw [mul_add,add_sub_add_comm]; exact dvd_add hu hv,.add lu lv⟩
  | term a b g h =>
    cases a with
    | succ a =>
      rw [Nat.succ_mul] at h
      refine ⟨_,?_,Level.term a b g (by omega)⟩
      rw [pow_succ',map_mul,mul_assoc,sub_self]
      exact dvd_zero _
    | zero =>
      rw [zero_mul,zero_add] at h
      have ht := (jump_size (m:=m) hp).1
      have hq : p*m ≤ b := by omega
      obtain ⟨w,hw,lw⟩ := exchange hp hm
      refine ⟨w*((X-1)^(b-p*m)*g),?_,?_⟩
      · rw [pow_zero,map_one,one_mul]
        have he : ((X:ℤ[X])-1)^b = (X-1)^(p*m)*(X-1)^(b-p*m) := by
          rw [← pow_add,Nat.add_sub_of_le hq]
        rw [he,hw,mul_assoc,add_mul,mul_assoc (C _),add_sub_cancel_right]
        exact dvd_mul_right _ _
      · exact (lw.mul ((Level.linear _ _ _).of_dvd (dvd_mul_right _ g))).lower (by omega)

theorem extract (hp : Nat.Prime p) (hm : ∃ t, m = p^t) (hb : m ≤ b)
    (h : Level p ((p-1)*m) (b+a*((p-1)*m)) F) :
    ∃ G, X^(p*m)-1 ∣ F-C ((p:ℤ)^a)*G ∧ Level p ((p-1)*m) b G := by
  induction a generalizing F with
  | zero =>
    rw [zero_mul,add_zero] at h
    exact ⟨F,by simp,h⟩
  | succ a ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at h
    obtain ⟨w,hw,lw⟩ := extract_one hp hm (by omega) h
    obtain ⟨G,hG,lG⟩ := ih lw
    refine ⟨G,?_,lG⟩
    have H := dvd_add hw (dvd_mul_of_dvd_right hG (C (p:ℤ)))
    rwa [mul_sub,sub_add_sub_cancel,← mul_assoc,← map_mul,← pow_succ'] at H

theorem Level.residual {φ : ℕ} (h : Level p φ b F) :
    (X-1)^b ∣ reduce p F := by
  induction h with
  | add _ _ h1 h2 =>
    rw [map_add]
    exact dvd_add h1 h2
  | term u v g h =>
    cases u with
    | zero =>
      rw [zero_mul,zero_add] at h
      rw [pow_zero,map_one,one_mul,map_mul,map_pow]
      have he : reduce p (X-1) = X-1 := by simp [reduce]
      rw [he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
    | succ u =>
      rw [pow_succ',map_mul C,mul_assoc]
      have e : reduce p (C (p:ℤ)*(C ((p:ℤ)^u)*((X-1)^v*g))) = 0 :=
        (red_zero _ _).mpr (dvd_mul_right _ _)
      rw [e]
      exact dvd_zero _

theorem residue (hp : Nat.Prime p) (hm : ∃ t, m = p^t) (hb : m ≤ b)
    (h : Level p ((p-1)*m) (b+a*((p-1)*m)) F) :
    ∃ G, (∀ i, slot (p*m) i F = (p:ℤ)^a * slot (p*m) i G) ∧ (X-1)^b ∣ reduce p G := by
  obtain ⟨G,⟨U,hU⟩,hg⟩ := extract hp hm hb h
  refine ⟨G,fun i => ?_,hg.residual⟩
  have eq := congrArg (slot (p*m) i) hU
  rw [map_sub,mul_comm _ U,mul_sub,map_sub,wrap,mul_one,sub_self] at eq
  rw [sub_eq_zero.mp eq]
  clear eq hU h hg
  induction G using Polynomial.induction_on' with
  | add g l ih1 ih2 => rw [mul_add,map_add,map_add,ih1,ih2,mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,← mul_assoc,← map_mul,read_term,read_term]
    split <;> simp

end Shortest
