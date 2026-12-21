import Sw.SmallSeed

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B J Y : ℤ[X]} {a c : ℤ}

def other := frame3.tests.filter (fun v => v.1 ≠ 3)
def E : ℤ[X] := ∏ v ∈ other, factor v ^ frame3.start v

theorem multSplit (s : Frame) (f : Tag → ℕ) :
    s.mult f =
      (∏ i ∈ range (s.m+1), factor (tag s.P i)^f (tag s.P i)) *
      ∏ v ∈ s.tests.filter (fun v => v.1 ≠ s.P), factor v^f v := by
  have g : Set.InjOn (tag s.P) (range (s.m+1)) :=
    fun _ _ _ _ e => congrArg Prod.snd e
  have eq : (range (s.m+1)).image (tag s.P) = s.tests.filter (fun v => v.1=s.P) := by
    ext v
    constructor
    · intro a
      obtain ⟨i,hi,rfl⟩ := mem_image.mp a
      exact mem_filter.mpr ⟨s.primary_member (Nat.le_of_lt_succ (mem_range.mp hi)),rfl⟩
    intro a
    obtain ⟨b,e⟩ := mem_filter.mp a
    exact mem_image.mpr ⟨v.2,mem_range.mpr (Nat.lt_succ_of_le ((Frame.member.mp b).2.2 e)),
        Prod.ext e.symm rfl⟩
  have y := prod_image (f:=fun v => factor v^f v) g
  rw [eq] at y
  rw [Frame.mult,←y]
  exact (prod_filter_mul_prod_filter_not s.tests (fun v => v.1=s.P) _).symm

theorem unitOther (s : Frame) :
    LocalDiv m (∏ v ∈ s.tests.filter (fun v => v.1 ≠ 3), factor v^s.start v) 1 := by
  let t := s.tests.filter (fun v => v.1 ≠ 3)
  have h : LocalDiv m (∏ v ∈ t, factor v^s.start v) (∏ _v ∈ t, (1:ℤ[X])) := by
    refine LocalDiv.multi ?_
    intro v hv
    have p : v∈s.tests := (mem_filter.mp hv).1
    have ne : v.1 ≠3 := (mem_filter.mp hv).2
    have a := (distinct_pay (v:=tag 3 6) (by decide)
      (Frame.member.mp p).1 (Ne.symm ne)).pow (s.start v)
    rwa [one_pow] at a
  simpa only [prod_const_one] using h

theorem unitE : LocalDiv m E 1 := unitOther frame3

def rcount (i : ℕ) := 3^(7-i)-3
def rest : ℤ[X] := ∏ i ∈ range 6, factor (tag 3 i) ^ rcount i
def R : ℤ[X] := (X-1)^(H-2)*rest*E

theorem separation :
    (∏ i ∈ range 8, factor (tag 3 i)^frame3.start (tag 3 i)) =
      (∏ i ∈ range 7, factor (tag 3 i))^2 * rest := by
  rw [show 8=7+1 by rfl,prod_range_succ,← prod_pow,show frame3.start (tag 3 7)=0
    from frame3.end_start,pow_zero,mul_one]
  let f (i : ℕ) := factor (tag 3 i)^rcount i
  have b : rest = ∏ i ∈ range 7, f i := by
    rw [show 7=6+1 by rfl,prod_range_succ,show f 6=1 by
      change factor (tag 3 6)^0=1
      rw [pow_zero],mul_one]
    rfl
  rw [b,←prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have z : frame3.start (tag 3 i)= 3^(7-i)-1 := by
    rw [Frame.start,if_pos (show frame3.Free _ from Or.inl rfl)]
    exact congrArg (· - 1) (frame3.first_count h.le)
  unfold f rcount
  rw [←pow_add,z]
  have v := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ 7-i)
  rw [show 2+(3^(7-i)-3) = 3^(7-i)-1 by omega]

theorem rearrange (a b c d e : ℤ[X]) : a*b*(c*d*e) = a*c*(b*d*e) := by ring

theorem split_main :
    frame3.beginning H = (X^m-1)^2 * R := by
  rw [Frame.beginning,multSplit]
  change (X-1)^H*((∏ i ∈ range 8, factor (tag 3 i)^frame3.start (tag 3 i))*E) = _
  rw [separation,show m=3^7 from rfl,primary_expand (by decide : Nat.Prime 3),mul_pow,R]
  have g : (X-1:ℤ[X])^H = (X-1)^2*(X-1)^(H-2) :=
    pow_add (X-1) 2 (H-2)
  rw [g]
  exact rearrange _ _ _ _ _

end Little

end
end Shortest.Frequency
