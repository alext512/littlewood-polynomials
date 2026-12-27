import LocalXII.ReadBounds
import LocalXII.CanonicalE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}

/-- The measured quantities of Part D on a single admissible call. -/
structure Run where
  D : ℕ
  d : ℕ
  n : ℕ
  a : ℕ
  δ : ℝ
  length : ℕ
  pos : 0 < d
  le : d ≤ D
  positive : 0 < δ
  slack : δ ≤ 1
  cap : length ≤ 2*Direct.width d δ

def Run.size (i : Run) := i.D + ⌈i.δ⁻¹⌉₊ + digits i.n + i.a

theorem single_uniform :
    ∃ c : ℕ, ∀ (D n d a l : ℕ) (δ : ℝ), 0 < d → d ≤ D → 0 < δ → δ ≤ 1 →
      l ≤ 2*Direct.width d δ →
      perSite D n d a l ≤ (D + ⌈δ⁻¹⌉₊ + digits n + a + 2)^c := by
  have large : Poly Run.size Run.D := field fun i => by unfold Run.size; omega
  have degree : Poly Run.size Run.d := large.smaller Run.le
  have arg : Poly Run.size Run.a := field fun i => by unfold Run.size; omega
  have l : HasLength Run.size Run.n := field fun i => by unfold Run.size; omega
  have t : Poly Run.size (fun i => ⌈i.δ⁻¹⌉₊) := field fun i => by unfold Run.size; omega
  have small : Poly Run.size Run.length :=
    ((fix 2).times (degree.widths t Run.pos Run.positive Run.slack)).smaller Run.cap
  obtain ⟨c,r⟩ := large.perSite l arg degree small
  exact ⟨c,fun D n d a l δ h l' p s u => r ⟨D,d,n,a,δ,l,h,l',p,s,u⟩⟩

def twoStages (d k n t l : ℕ) :=
  let D := max (D₀ k) d
  let v := shiftBits (D₀ k) n
  let y := laterBits D n k
  page (D₀ k) n 3 + page D n 2 +
    storage (D₀ k) n (initialBits n k) v + storage D n y (v + shiftBits D n) +
    localBits D n (max (y+3+mapBits D n) (lastBits n k D)) + decoder t l

theorem Poly.pair (p : Poly N d) (l : HasLength N n)
    (q : Poly N k) (s : Poly N r) (u : Poly N w) :
    Poly N fun i => twoStages (d i) (k i) (n i) (r i) (w i) :=
  let h := q.bigD.peak p
  let v := q.bigD.shift l
  let y := h.later l q
  let a := (q.bigD.page l (fix 3)).plus (h.page l (fix 2))
  let b := (a.plus (q.bigD.storage l (q.initial l) v)).plus (h.storage l y (v.plus (h.shift l)))
  (b.plus (h.output l ((((y.plus (fix 3)).plus (h.table l))).peak (h.last l q)))).plus
    (s.decoder u)

structure TwoRun where
  d : ℕ
  k : ℕ
  n : ℕ
  t : ℕ
  length : ℕ
  input : k ≤ d
  pos : 0 < t
  le : t ≤ d
  cap : length ≤ 2*Direct.width t (1/2)

def TwoRun.size (i : TwoRun) := i.d + digits i.n

theorem double_uniform :
    ∃ c : ℕ, ∀ d k n t l : ℕ, k ≤ d → 0 < t → t ≤ d → l ≤ 2*Direct.width t (1/2) →
      twoStages d k n t l ≤ (d + digits n + 2)^c := by
  have degree : Poly TwoRun.size TwoRun.d := field fun _ => Nat.le_add_right _ _
  have small : Poly TwoRun.size TwoRun.t := degree.smaller TwoRun.le
  have l : HasLength TwoRun.size TwoRun.n := field fun _ => Nat.le_add_left _ _
  have len : Poly TwoRun.size TwoRun.length :=
    ((fix 2).times (small.widths (δ:=fun _ => 1/2)
      (fix _) TwoRun.pos (fun _ => by norm_num) (fun _ => by norm_num))).smaller TwoRun.cap
  obtain ⟨c,r⟩ := degree.pair l (degree.smaller TwoRun.input) small len
  exact ⟨c,fun d k n t l h p s u => r ⟨d,k,n,t,l,h,p,s,u⟩⟩

end Resources

end
end LocalXII
