import Sw.Plies
import Sw.Windows

/-! The two prime-power cut lists. Only the single largest prime of each
list is left to the quadratic estimate. -/
namespace Shortest
open Sieve Reflection
set_option exponentiation.threshold 6000000
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

variable {n : ℕ} {u : Word}

def factors : List ℕ := [2,3,2,109,2,11,2,3,2,7,2,107,2,3,2,17,2,5,2,3,2,13,2,7,2,3,2,5,2,337,2,3,2,71,2]

theorem gap {p : ℕ} (a : 3953317 < p) (b : p < 3953353) : ¬Nat.Prime p := by
  have check : ∀ i : Fin 35, let d := factors.getD i.val 0
                            1 < d ∧ d < 3953318+i.val ∧ d ∣ 3953318+i.val := by decide +kernel
  obtain ⟨hl,hu,hd⟩ := check ⟨p-3953318, by omega⟩
  have e : 3953318+(⟨p-3953318,by omega⟩:Fin 35).val = p := Nat.add_sub_of_le a
  rw [e] at hu hd
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with l|l <;> omega

theorem rim (s : Signs n u) (o : Vanishes n 168779537 u) (l : n < 2^61183)
    {p : ℕ} (hp : Nat.Prime p) (l0 : 42379 < p) (l1 : p < 42409) : p ∣ n := by
  have cap : n/(p*1)+1 < p^3980 := by
    rw [mul_one]
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [Nat.mul_add,mul_one,←pow_succ']
    calc
      _ ≤ n+p := Nat.add_le_add_right (Nat.mul_div_le _ _) _
      _ < 2^61183+42409 := Nat.add_lt_add l l1
      _ < 42379^3981 := by decide +kernel
      _ ≤ p^3981 := Nat.pow_le_pow_left l0.le _
  have hi : p ≤ 42407 := by
    have := hp.eq_two_or_odd
    clear cap l
    omega
  have h := (cap_forces hp (j:=3980) (m:=1) ⟨0,pow_zero p |>.symm⟩ s o
    (by clear cap l; rw [mul_one]; omega) cap).2
  rwa [mul_one] at h

def largeCuts : List ℕ := [3953353,1367,107,29,13,7,5,5,3,3,3]

theorem largeProduct (f : ℕ → ℕ) : largeAt f = 2^40 * (largeCuts.map f).prod := by
  simp only [largeAt,largeCuts,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  ac_rfl

theorem large_rest (s : Signs n u) (o : Vanishes n 1028811986701 u)
    (l : n < 2^5703034) (top : 3953353 ∣ n) : large ∣ n := by
  have first : Paid n 0 3953317 := paid_cut (g:=260239) (by decide)
    (by decide +kernel) l s o
  have c : Paid n 0 3953353 := by
    intro p p2 hp h
    rcases lt_or_eq_of_le h with h|rfl
    · rcases le_or_gt p 3953317 with e|e
      · exact first p p2 hp e
      · exact (gap e h hp).elim
    · rw [pow_one]; exact top
  have dy : 2^40 ∣ n := dyadic (t:=39) s o (by decide)
  have pay : Need n 0 largeCuts := by
    simp only [largeCuts,Need]
    exact ⟨c,
      paid_cut (g:=547485) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=845964) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=1173952) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=1541178) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=2031462) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=2456164) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=2456164) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=3598214) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=3598214) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=3598214) (by decide) (by decide +kernel) l s o,
      True.intro⟩
  rw [large,largeProduct]
  exact assemble pay dy

def smallCuts : List ℕ := [42409,139,23,7,5,3,3]

theorem smallProduct (f : ℕ → ℕ) : smallAt f = 2^28 * (smallCuts.map f).prod := by
  simp only [smallAt,smallCuts,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  ac_rfl

theorem small_rest (s : Signs n u) (o : Vanishes n 168779537 u)
    (l : n < 2^61183) (top : 42409 ∣ n) : small ∣ n := by
  have first : Paid n 0 42379 := paid_cut (g:=3981) (by decide)
    (by decide +kernel) l s o
  have c : Paid n 0 42409 := by
    intro p p2 hp h
    rcases lt_or_eq_of_le h with h|rfl
    · rcases le_or_gt p 42379 with e|e
      · exact first p p2 hp e
      · rw [pow_one]; exact rim s o l hp e h
    · rw [pow_one]; exact top
  have dy : 2^28 ∣ n := dyadic (t:=27) s o (by decide)
  have pay : Need n 0 smallCuts := by
    simp only [smallCuts,Need]
    exact ⟨c,
      paid_cut (g:=8595) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=13526) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=21794) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=26351) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=38603) (by decide) (by decide +kernel) l s o,
      paid_cut (g:=38603) (by decide) (by decide +kernel) l s o,
      True.intro⟩
  rw [small,smallProduct]
  exact assemble pay dy

end Shortest
