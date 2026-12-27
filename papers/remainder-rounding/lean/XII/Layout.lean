import XII.Packed

/-! A typed storage layout with an injective bit encoding of every simultaneous register and binary stage. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
section

/-- Banks for short reductions, Pascal data, columns, registers, scalar
temporaries and the full stack of repeated squaring. -/
abbrev Slot (d l : ℕ) :=
  (Fin 2 × Fin (2*d+1) × Fin d) ⊕
  (Fin (d+1) × Fin (d+1)) ⊕
  (Fin 2 × Fin d × Fin d) ⊕
  (Fin 8 × Fin (d+1)) ⊕
  (Fin 4 × Fin (d+1) × Fin (d+1)) ⊕
  Fin 24 ⊕ (Fin (l+1) × ((Fin 8 × Fin d) ⊕ Fin 16))

theorem slot_count (d l : ℕ) : Fintype.card (Slot d l) = cells d l := by
  simp only [Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,cells]
  ring

abbrev Tape (d l m : ℕ) :=
  (Slot d l → Bool × Fin (2^m)) × (Fin (d+1) → Fin d → Fin (d+1) → Bool)

theorem tape_count (d l m : ℕ) :
    Fintype.card (Tape d l m) = 2^(cells d l*(m+1) + eliminationBits d) := by
  simp only [Tape,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,slot_count,
    Fintype.card_bool,eliminationBits]
  rw [show 2*2^m = 2^(m+1) by rw [pow_succ']]
  simp only [← pow_mul,pow_add (2:ℕ) (cells d l*(m+1))]
  congr 2
  ring

abbrev State (n k d l : ℕ) :=
  (Slot d l → {z : ℤ // fits n k z}) × (Fin (d+1) → Rows d)

def record {n k d l : ℕ} (u : State n k d l) : Tape d l (magnitude n k) :=
  (fun i => storeZ n k (u.1 i),fun j => store (u.2 j))

theorem record_injective (n k d l : ℕ) :
    Function.Injective (record (n:=n) (k:=k) (d:=d) (l:=l)) := by
  rintro ⟨A,b⟩ ⟨U,v⟩ he
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  have hu : A = U := funext fun i => storeZ_injective n k (congrFun ha i)
  have hv : b = v := funext fun i => store_injective (congrFun hb i)
  rw [hu,hv]

theorem tape_bits (n k : ℕ) :
    Fintype.card (Tape (modulus n k).natDegree (Nat.clog 2 (n+1)) (magnitude n k)) =
      2^storedBits n k := tape_count _ _ _

end
end XII.Binary
