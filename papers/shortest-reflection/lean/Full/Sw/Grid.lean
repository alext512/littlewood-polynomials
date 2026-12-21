/-! The finite Boolean checker. Every closed test is reduced in the kernel.
Rows carry witnesses in the binomial span. Their verification and the
link with capped integral blocks are separate from this computation. -/
namespace Grid31

abbrev Vec := List Nat
abbrev Candidate := List Int

def nth (l : Vec) (i : Nat) := l[i]?.getD 0
def entry (l : Candidate) (i : Nat) := l[i]?.getD 0

structure Row where
  site : Nat
  allowed : Nat
  weights : Vec
  cert : Vec

structure Plan where
  slots : Vec
  bases : Vec
  cut : Nat
  rest : Nat
  rows : List Row
  keep : List Candidate

def units (B : Vec) (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => Nat.mul (units B d k) (nth B (Nat.add d k))

def tag (b t : Nat) := Nat.add (Nat.sub 32 b) (Nat.mul 2 t)

def indexed (f : Nat → Nat) (r : Nat) : Nat :=
  match Nat.mod r 31 with
  | 0 => f 0
  | x+1 => f (x+1)

def fan (h : Nat) (g : Nat → Nat) (v a : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => Nat.lor (fan h g v a j) (Nat.shiftLeft
      (indexed g (Nat.add v (Nat.mul (Nat.mul 2 j) a))) (Nat.mul j h))

def mask (B : Vec) (r : Row) : Nat → Nat → Nat
  | 0, c => if r.allowed.testBit c then 1 else 0
  | k+1, c =>
    let b := nth B k
    let a := nth r.weights k
    fan (units B 0 k) (mask B r k) (Nat.add c (Nat.mul (Nat.sub 32 b) a)) a b

def top (B a : Vec) (d x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let i := Nat.add d k
    let b := nth B i
    let t := Nat.mod (Nat.div x (units B d k)) b
    Nat.add (top B a d x k) (Nat.mul (tag b t) (nth a i))

def sieve (B : Vec) (d n x : Nat) : List Row → Nat
  | [] => Nat.sub (Nat.shiftLeft 1 (units B 0 d)) 1
  | r::rs =>
    let prev := sieve B d n x rs
    if Nat.beq prev 0 then 0 else
      Nat.land (indexed (mask B r d) (top B r.weights d x n)) prev

def digit (b : Nat) (x : Int) := ((x+b-1)/2).toNat

def code (S B : Vec) (z : Nat → Int) (d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => code S B z d k + digit (nth B (d+k)) (z (nth S (d+k))) * units B d k

def listed (p : Plan) (x : Nat) : List Candidate → Nat
  | [] => 0
  | a::l =>
    let tail := listed p x l
    if Nat.beq x (code p.slots p.bases (entry a) p.cut p.rest)
    then Nat.lor tail (Nat.shiftLeft 1 (code p.slots p.bases (entry a) 0 p.cut))
    else tail

def check (p : Plan) (x : Nat) :=
  Nat.beq (sieve p.bases p.cut p.rest x p.rows) (listed p x p.keep)

def run (p : Plan) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => run p a n && check p (Nat.add a n)

end Grid31
