import Sw.OneEntry

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r : ℕ} {F G H D R : ℤ[X]} {v : Tag} {s : Frame}

theorem wide_mod (hd : 0 < d) (hp : 0 < p) (hD : LocalDiv d D (C (p:ℤ)))
    (hR : LocalDiv d R (C (p:ℤ)^t*D^b)) (F : ℤ[X]) :
    ∃ B Y : ℤ[X], Y.natDegree < d.totient ∧ (∀ i, |Y.coeff i| ≤ 2*(p:ℤ)^(b+t)) ∧
      phi d ∣ C (p:ℤ)^b*(F-C 2*R*(C 2*B))-D^b*Y := by
  obtain ⟨U,l⟩ := (hD.pow b).right (dvd_mul_right _ F)
  obtain ⟨T,g⟩ := hR
  obtain ⟨B,Y,len,hY,w⟩ := centered_shift U hd (mul_pos (by decide : (0:ℤ)<2) (pow_pos (by exact_mod_cast hp : 0 < (p:ℤ)) (b+t)))
  rw [map_mul,map_mul,map_pow,pow_add] at w
  refine ⟨T*B,Y,len,hY,?_⟩
  have hw := dvd_mul_of_dvd_right w (D^b)
  have hg := dvd_mul_of_dvd_right g (C 2 * C 2 * C (p:ℤ)^b * B)
  convert dvd_add (dvd_add l hw) hg using 1
  ring

theorem wide_short (hd : 0 < d) (hp : 0 < p) (hD : LocalDiv d D (C (p:ℤ)))
    (hR : LocalDiv d R (C (p:ℤ)^t*D^b)) (F : ℤ[X]) :
    ∃ B Y : ℤ[X], B.natDegree < d.totient ∧ Y.natDegree < d.totient ∧
      (∀ i, |Y.coeff i| ≤ 2*(p:ℤ)^(b+t)) ∧
      phi d ∣ C (p:ℤ)^b*(F-C 2*R*(C 2*B))-D^b*Y := by
  obtain ⟨B,Y,len,hY,w⟩ := wide_mod hd hp hD hR F
  obtain ⟨G,hl,a⟩ := reduce_one B hd
  refine ⟨G,Y,hl,len,hY,?_⟩
  convert dvd_add w (dvd_mul_of_dvd_right a (C (p:ℤ)^b * C 2 * R * C 2)) using 1
  ring

structure Wide (s : Frame) (v : Tag) (r : ℕ) (A Y : ℤ[X]) : Prop where
  len : Y.natDegree < (idx v).totient
  peak : ∀ i, |Y.coeff i| ≤ 2*(v.1:ℤ)^(s.start v + s.bill r v)
  hit : factor v ^ s.count v ∣
    C (v.1:ℤ)^s.start v*A - (X^(idx v)-1)^s.start v*Y

theorem Frame.wide (hv : v ∈ s.flex) (hA : s.beginning r ∣ F) :
    ∃ B Y : ℤ[X], B.natDegree < (idx v).totient ∧
      Wide s v r (F-C 2*s.change r v*(C 2*B)) Y := by
  have h := (mem_filter.mp hv).1
  have hp := (Frame.member.mp h).1
  obtain ⟨A,hF⟩ := (Frame.primary h r).trans hA
  obtain ⟨B,Y,hl,hY,peak,w⟩ := wide_short (idx_pos h) hp.pos
    (prime_bridge hp (rfl : idx v=v.1^(v.2+1))) (Frame.tuned hv r) A
  refine ⟨B,Y,hl,hY,peak,?_⟩
  have e : X^(idx v)-1 = (X^(v.1^v.2)-1)*factor v := (phi_factor hp v.2).symm
  rw [hF,Frame.strip hv,e,mul_pow,←Frame.full_step hv,pow_succ]
  convert mul_dvd_mul_left (factor v ^ s.start v) w using 1
  ring

end
end Shortest.Frequency
