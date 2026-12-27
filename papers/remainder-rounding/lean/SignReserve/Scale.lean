import SignReserve.Window

namespace SignReserve

def N (d : ℕ) := 32*(d+1)^6
def M (d q : ℕ) := q*N d + 1
def C0 (d q : ℕ) := M d q + 2*d^2 + 2*d
def J0 (d q : ℕ) := 2*d*C0 d q*M d q
def J (d q n : ℕ) := J0 d q * (1+Nat.log 2 n)

def depth (d q n : ℕ) := Nat.log q (n / W d)
def width (d q n : ℕ) := n / q^(depth d q n)

structure Scale (d r q n : ℕ) : Prop where
  dim : 0 < r
  size : r ≤ d
  prime : q.Prime
  large : d < q
  upper : q ≤ 2*d
  length : W d ≤ n

variable {d r q n w u b : ℕ}

theorem N_big (d : ℕ) : W d ≤ N d := by
  exact Nat.mul_le_mul (by decide : 4 ≤ 32)
    (Nat.pow_le_pow_right (Nat.succ_pos d) (by decide : 2 ≤ 6))

theorem J_big (hd : 0 < d) (hq : 0 < q) (n : ℕ) : N d < J d q n := by
  have a : N d < M d q := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hq)
  have p : 0 < 2*d*C0 d q := by unfold C0 M; positivity
  exact lt_of_lt_of_le a ((Nat.le_mul_of_pos_left _ p).trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+Nat.log 2 n)))

theorem length_min (hd : 0 < d) (hq : 0 < q) (long : 16*d^2*(J d q n + b + 1) ≤ n) :
    W d ≤ n := by
  have h : J d q n + b + 1 ≤ n := le_trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*d^2)) long
  have := N_big d
  have := J_big hd hq n
  omega

theorem Scale.deep (s : Scale d r q n) : depth d q n ≤ Nat.log 2 n :=
  (Nat.log_anti_left (by decide : 1 < 2) s.prime.two_le).trans
    (Nat.log_mono_right (Nat.div_le_self _ _))

theorem Scale.fits (s : Scale d r q n) : W d ≤ width d q n := by
  have pos := W_pos d
  have k : 0 < n / W d := Nat.div_pos s.length pos
  rw [width,Nat.le_div_iff_mul_le (pow_pos s.prime.pos _),mul_comm]
  exact (Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self _ k.ne')

theorem Scale.short (s : Scale d r q n) : width d q n < q * W d := by
  have h : n / W d < q ^ (depth d q n + 1) :=
    Nat.lt_pow_succ_log_self s.prime.one_lt _
  rw [Nat.div_lt_iff_lt_mul (W_pos d),pow_succ] at h
  rw [width,Nat.div_lt_iff_lt_mul (pow_pos s.prime.pos _)]
  exact h.trans_eq (by ring)

theorem Scale.room (s : Scale d r q n) (hu : u ≤ depth d q n) :
    width d q n ≤ n / q^u := by
  rw [Nat.le_div_iff_mul_le (pow_pos s.prime.pos _)]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right s.prime.pos hu))
    (Nat.div_mul_le_self _ _)

theorem Scale.wide (s : Scale d r q n) : (r+1)*q+r < width d q n :=
  lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right s.size 1)) s.size)
    ((W_big s.upper).trans_le s.fits)

theorem Scale.capacity (s : Scale d r q n) :
    (r+1)*width d q n ≤ M d q ∧ bound d (width d q n) ≤ C0 d q := by
  have ht := s.short.le
  have p := s.prime.pos
  have wb : (d+2)*W d + slack d ≤ N d := by
    calc
      _ ≤ (2*(d+1))*W d + slack d :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ = 12*(d+1)^3 := by unfold W slack; ring
      _ ≤ N d := Nat.mul_le_mul (by decide : 12 ≤ 32)
        (Nat.pow_le_pow_right (Nat.succ_pos d) (by decide : 3 ≤ 6))
  have wa : (d+1)*W d ≤ N d :=
    (Nat.mul_le_mul_right _ (by omega : d+1 ≤ d+2)).trans
      ((Nat.le_add_right _ _).trans wb)
  constructor
  · have a := Nat.mul_le_mul (Nat.add_le_add_right s.size 1) ht
    unfold M
    rw [mul_left_comm (d+1) q] at a
    exact a.trans ((Nat.mul_le_mul_left q wa).trans (Nat.le_succ _))
  · unfold bound loss C0 M
    have a := Nat.mul_le_mul_left (d+2) ht
    have x := Nat.mul_le_mul_left q wb
    have b := Nat.le_mul_of_pos_left (slack d) p
    rw [mul_left_comm (d+2) q] at a
    rw [mul_add q] at x
    omega

theorem Scale.cost (s : Scale d r q n) :
    2*d*bound d (width d q n)*((r+1)*width d q n*(depth d q n+1)) ≤ J d q n := by
  obtain ⟨a,b⟩ := s.capacity
  unfold J J0
  rw [← mul_assoc,add_comm 1]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ b) a)
    (Nat.add_le_add_right s.deep 1)

end SignReserve
