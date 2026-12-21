import Sw.Contribution
import Block14.Forms

open Finset Block14
namespace Grid31

structure Block (w C s : ℕ) (σ : ℤ) (z : Word) : Prop where
  pos : ∀ i < 31, Position w C i (z i)
  low : ∀ b < s, (31:ℤ) ∣ moment b z
  law : Aligned w σ z

def Basis (S B : Vec) (d w C : ℕ) :=
  ∀ i < d, nth S i < 31 ∧ nth B i =
    if C%2 = (if nth S i < w then 1 else 0) then C+1 else C

def basisTest (S B : Vec) (d w C : ℕ) : Bool :=
  every (fun i => decide (nth S i < 31 ∧ nth B i =
    if C%2 = (if nth S i < w then 1 else 0) then C+1 else C)) d

def witness (s : ℕ) (v : Vec) (i : ℕ) :=
  tot (fun b => ((nth v b:ℤ)*bin i b)) s

def adjust (S : Vec) (d j : ℕ) (a : Vec) (i : ℕ) : ℤ :=
  (if i=j then 1 else 0) - tot (fun k => if i=nth S k then (nth a k:ℤ) else 0) d

def flagsTest (w C : ℕ) (r : Row) : Bool :=
  every (fun t =>
    let x := (t:ℤ)-C
    if x%2 = (if r.site<w then 1 else 0) then r.allowed.testBit (x%31).toNat
    else true) (2*C+1)

def rowTest (w C s : ℕ) (σ : ℤ) (S : Vec) (d : ℕ) (r : Row) : Bool :=
  decide (r.site < 31) && flagsTest w C r &&
  every (fun i => decide (pair w σ (witness s r.cert) i % 31 =
      pair w σ (adjust S d r.site r.weights) i % 31)) 31

variable {S B : Vec} {d w C s h n : ℕ} {σ : ℤ} {z : Word} {r : Row}

theorem basis_in (v : basisTest S B d w C = true) : Basis S B d w C :=
  fun i hi => of_decide_eq_true (every_eq v i hi)

theorem Basis.proper (b : Basis S B d w C) (cap : C < 31) (m : Block w C s σ z)
    (le : h+n ≤ d) : Proper S B z h n := by
  intro i hi
  obtain ⟨hb,e⟩ := b (h+i) (by omega)
  obtain ⟨size,par⟩ := m.pos _ hb
  rw [abs_le] at size
  dsimp only
  rw [e]
  simp only [digit]
  split_ifs at * <;> omega

theorem Block.minus (m : Block w C s σ z) : Block w C s σ (-z) := by
  constructor
  · intro i hi
    obtain ⟨a,b⟩ := m.pos i hi
    simp only [Position,Pi.neg_apply,abs_neg]
    exact ⟨a,by omega⟩
  · intro i hi
    have := m.low i hi
    simpa only [moment,Pi.neg_apply,mul_neg,sum_neg_distrib,dvd_neg] using this
  · rcases m.law with h|h
    · exact .inl h
    exact .inr (fun i hi => by rw [Pi.neg_apply,h i hi,Pi.neg_apply,mul_neg])

theorem flags_hit (m : Block w C s σ z) (le : r.site < 31)
    (v : flagsTest w C r = true) :
    r.allowed.testBit (z r.site%31).toNat = true := by
  obtain ⟨a,b⟩ := m.pos _ le
  rw [abs_le] at a
  let t := (z r.site + C).toNat
  have e : (t:ℤ)-C = z r.site := by dsimp [t]; omega
  have yes := every_eq v t (by omega)
  dsimp only at yes
  rwa [e,if_pos b] at yes

theorem Block.zero (m : Block w C s σ z) (v : Vec) :
    (31:ℤ) ∣ inner (witness s v) z := by
  simp only [inner,witness,tot_eq,bin_eq,sum_mul,mul_assoc]
  rw [sum_comm]
  apply dvd_sum
  intro b hb
  rw [← mul_sum]
  exact dvd_mul_of_dvd_right (m.low b (mem_range.mp hb)) _

theorem adjust_value (a : Vec) (j : ℕ) (hj : j < 31) (b : Basis S B d w C) :
    inner (adjust S d j a) z = z j - part S a z 0 d := by
  simp only [inner,adjust,tot_eq,sub_mul,sum_sub_distrib,sum_mul,part,zero_add]
  rw [sum_comm (s:=range 31) (t:=range d)]
  congr 1
  · simp [hj]
  · apply sum_congr rfl
    intro i hi
    simp [(b i (mem_range.mp hi)).1]

theorem predicts_row (hw : w ≤ 31) (b : Basis S B d w C) (m : Block w C s σ z)
    (v : rowTest w C s σ S d r = true) :
    part S r.weights z 0 d ≡ z r.site [ZMOD 31] ∧
        r.allowed.testBit (z r.site%31).toNat = true := by
  unfold rowTest at v
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
  refine ⟨?_,flags_hit m v.1.1 v.1.2⟩
  have h : ∀ i < 31, pair w σ (witness s r.cert) i ≡
      pair w σ (adjust S d r.site r.weights) i [ZMOD 31] :=
    fun i hi => of_decide_eq_true (every_eq v.2 i hi)
  have e := rows_equal (z:=z) h
  rw [pair_inner hw m.law,pair_inner hw m.law,adjust_value _ _ v.1.1 b] at e
  have p := Int.modEq_iff_dvd.mp e
  have zero := m.zero r.cert
  rw [Int.modEq_iff_dvd]
  split at p <;> omega

end Grid31
