import XII.Rational

/-! Total rational formula for every pair in A §1, even before imposing A §3. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Topology
section
namespace Compute

/-- Outside the degree guard use the longer support and search over exponents. -/
def fullDegree (n k : ℕ) := ∑ d ∈ Icc 1 (384*k), profile n k d * d.totient

def accepts (n k j : ℕ) : Bool :=
  let D := 2^j
  let r := fullDegree n k
  decide (2 ≤ D ∧ r ≤ D ∧ (∀ t ≤ 384*k, D < t → profile n k t = 0) ∧
    (1+2*(D+1)*F167.capC r D)^r < 2^D)

def last (n k : ℕ) :=
  let r := fullDegree n k
  2*Nat.clog 2 (2*((4+(1+r+2*r))*r)+384*k+r+4)

def findD (n k : ℕ) :=
  let S := (range (last n k + 1)).filter (fun j => accepts n k j = true)
  if h : S.Nonempty then 2^(S.min' h) else 0

def margin (n k : ℕ) : ℚ :=
  let D := findD n k
  let r := fullDegree n k
  let E := 100 * r * F167.bits r n
  2 * (2^32 * (D:ℚ)^13 * peak (profile n k) n D ^ 2 * (E:ℚ)^3 / n)

variable {n k j : ℕ}

theorem profile_all (hk : 0 < k) (hn : k < n) : profile n k = raised n k := by
  funext d
  rw [profile,raised,count_eq hk hn]

theorem support_all (hk : 0 < k) (hn : k < n) : F167.Supported (raised n k) (384*k) := by
  intro d hd
  exact Nat.eq_zero_of_not_pos fun h => (not_le_of_gt hd) (raw_list hk hn d h).1

theorem degree_all (hk : 0 < k) (hn : k < n) :
    fullDegree n k = F167.rankB (raised n k) := by
  rw [F167.rankB,(support_all hk hn).finite_product,layer_degree,fullDegree,profile_all hk hn]

theorem rank_all (hk : 0 < k) (hn : k < n) : 0 < F167.rankB (raised n k) := by
  rw [← degree_all hk hn,fullDegree,profile_all hk hn]
  refine sum_pos' (fun _ _ => Nat.zero_le _) ?_
  exact ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,by simp [raised_one]⟩

theorem accepts_iff (hk : 0 < k) (hn : k < n) :
    accepts n k j = true ↔ F167.Fits (raised n k) (2^j) := by
  simp only [accepts,decide_eq_true_eq,degree_all hk hn,profile_all hk hn]
  refine ⟨?_,fun hh => ⟨hh.two,hh.rank,fun d _ hd => hh.cover d hd,hh.strict⟩⟩
  rintro ⟨hd,hr,hc,hu⟩
  refine ⟨hd,hr,?_,hu⟩
  intro t ht
  by_cases he : 384*k < t
  · exact support_all hk hn _ he
  exact hc t (by omega) ht

theorem last_accepts (hk : 0 < k) (hn : k < n) : accepts n k (last n k) = true := by
  rw [accepts_iff hk hn,last,degree_all hk hn]
  let r := F167.rankB (raised n k)
  let z := (4+(1+r+2*r))*r
  let x := 2*z+384*k+r+4
  let j := Nat.clog 2 x
  have hx : 2 ≤ x := by unfold x; omega
  have hj : x ≤ 2^j := Nat.le_pow_clog (by decide) _
  have ht : 2^j ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have he := hj.trans ht
  have hd : 2 ≤ 2^(2*j) := hx.trans he
  have hr : r ≤ 2^(2*j) := by unfold x at he; omega
  refine ⟨hd,hr,fun t htt => support_all hk hn t ?_,?_⟩
  · change 2^(2*j) < t at htt
    unfold x at he
    omega
  refine (F167.code_size hd (rank_all hk hn) hr).trans_lt ?_
  change (2^(2*j))^z < 2^(2^(2*j))
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [show 2*j*z = j*(2*z) by ring,two_mul j,pow_add]
  exact (Nat.mul_le_mul_left j (by unfold x at hj; omega : 2*z ≤ 2^j)).trans_lt
    (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))

theorem find_eq (hk : 0 < k) (hn : k < n) : findD n k = lengthD n k := by
  obtain ⟨hf,⟨j,hj⟩,hmin⟩ := F167.firstD_spec ⟨_,support_all hk hn⟩ (rank_all hk hn)
  let S := (range (last n k + 1)).filter (fun j => accepts n k j = true)
  have hs : S.Nonempty := ⟨last n k,mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_self _),last_accepts hk hn⟩⟩
  have hv := hmin _ ((accepts_iff hk hn).mp (last_accepts hk hn))
  rw [hj] at hv
  have hu := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hv
  have hm : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),
    (accepts_iff hk hn).mpr (hj ▸ hf)⟩
  change (if h : S.Nonempty then 2^(S.min' h) else 0) = lengthD n k
  rw [dif_pos hs]
  refine le_antisymm ((Nat.pow_le_pow_right (by decide : 0 < 2) (min'_le _ _ hm)).trans hj.ge) ?_
  exact hmin _ ((accepts_iff hk hn).mp (mem_filter.mp (min'_mem _ hs)).2)

theorem margin_eq (hk : 0 < k) (hn : k < n) : (margin n k:ℝ) = slack n k := by
  simp only [margin,find_eq hk hn,degree_all hk hn,profile_all hk hn,Rat.cast_div,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,peak_eq,Nat.cast_mul,Nat.cast_ofNat,
    slack,halfSlack,F167.delta,F167.energy]

end Compute

end
end XII
