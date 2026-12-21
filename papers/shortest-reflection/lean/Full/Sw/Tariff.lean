import Sw.Basis
import Sw.Bulks

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve
variable {v : Tag} {p i q l j r n t : ℕ} {s : Frame}

theorem jdiv (hp : Nat.Prime p) (h : 2 < p) (le : p ≤ q) : p ∣ J q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [jsucc]
    rcases lt_or_eq_of_le le with g|e
    · exact dvd_mul_of_dvd_left (ih (by omega)) _
    · rw [←e,atPrime,if_pos ⟨h,hp⟩]; exact dvd_mul_left _ _

def Frame.bulk (s : Frame) (l : ℕ) := ∏ i ∈ range l, J (s.cut i)

theorem Frame.bulk_dvd (s : Frame) (hp : Nat.Prime p) (h : 2 < p)
    (lt : j < l) (cut : p ≤ s.cut j) : p^(j+1) ∣ s.bulk l := by
  have sub : range (j+1) ⊆ range l := range_mono lt
  have y := prod_dvd_prod_of_subset (f:=fun i => J (s.cut i)) _ _ sub
  have e : (∏ _i ∈ range (j+1), p) = p^(j+1) := by simp
  rw [←e]
  refine dvd_trans (prod_dvd_prod_of_dvd _ _ fun i hi => jdiv hp h ?_) y
  exact cut.trans (s.antitone (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem Frame.bulk_ok (big : s.cut l ≤ 1) (inP : ∀ i < s.m, s.P ≤ s.cut i)
    (hv : v ∈ s.odds) : idx v ∣ s.bulk l := by
  obtain ⟨a,ne,live⟩ := mem_filter.mp hv
  obtain ⟨hp,_,e⟩ := Frame.member.mp a
  have pc : 2 < v.1 := lt_of_le_of_ne hp.two_le (Ne.symm ne)
  have cut : v.1 ≤ s.cut v.2 := by
    by_cases w : v.1=s.P
    · rcases lt_or_eq_of_le (e w) with g|g
      · exact w.le.trans (inP _ g)
      · rw [show v=s.endTag from Prod.ext w g,s.end_start] at live
        omega
    · by_contra! h
      have f : s.Free v := .inr ⟨ne,h⟩
      rw [Frame.start,if_pos f,Frame.count,if_neg w,if_pos f] at live
      omega
  have lt : v.2 < l := by
    by_contra! no
    have := cut.trans ((s.antitone no).trans big)
    omega
  exact s.bulk_dvd hp pc lt cut

theorem Frame.allow (s : Frame) (big : s.cut l ≤ 1) (inP : ∀ i < s.m, s.P ≤ s.cut i)
    (pr : 0 < r) (room : 2*s.U ≤ 2^t) (space : r+s.x*(2*s.U) < 2^t)
    (mult : 2^t * s.bulk l ∣ n) (fit : r+2*s.U^2+s.U ≤ n) : Allowed s n r := by
  obtain ⟨a,eq⟩ := mult
  have u : n = (s.bulk l*a)*2^t := by rw [eq]; ac_rfl
  have py : 0 < s.bulk l*a := Nat.pos_of_ne_zero fun he => by rw [he,zero_mul] at u; omega
  exact ⟨pr,s.parity u py room space (fun v hv =>
    dvd_mul_of_dvd_left (Frame.bulk_ok big inP hv) a),fit⟩

end
end Shortest.Frequency
