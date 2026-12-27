import LocalXII.Carry
import LocalXII.Common

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve

variable {L G : ℤ[X]} {n d D q w : ℕ} {m : ℕ → ℕ} {A δ M : ℝ} {mode : Option ℤ}
    {H : ℕ → ℤ} {W : ℕ → ℝ} {f : ℕ → ℤ}

structure Slack (B : ℤ[X]) (n : ℕ) (H : ℕ → ℤ) (W : ℕ → ℝ) (mode : Option ℤ)
    (δ : ℝ) : Prop where
  pos : 0 < δ
  upper : δ ≤ 1
  odd : AllOdd n H
  align : Agree B (pack n H) (pack n W)
  cap : ∀ i < n, |W i| ≤ 1-δ
  symmetry : PairSpec n H W mode

def joint (m : ℕ → ℕ) (G : ℤ[X]) (D : ℕ) := layers D (shared m (spectrum G))

structure Realized (m : ℕ → ℕ) (G : ℤ[X]) (D n : ℕ) (H : ℕ → ℤ) (W : ℕ → ℝ)
    (mode : Option ℤ) (f : ℕ → ℤ) (M : ℝ) : Prop where
  bits : ∀ i < n, Bit (f i)
  reflection : WordSpec n f mode
  common : Common (layers D m) G (joint m G D)
  keep : joint m G D ∣ pack n f - pack n H
  exactOrder : (X-1)^(m 1) ∣ pack n H → (X-1)^(m 1+1) ∣ G →
    RightSign mode (m 1) → Exactly (m 1) (pack n f)
  rows : Discrepancy G n W f M

theorem Realized.increase {N : ℝ} (z : Realized m G D n H W mode f M)
    (le : M ≤ N) : Realized m G D n H W mode f N :=
  ⟨z.bits,z.reflection,z.common,z.keep,z.exactOrder,z.rows.increase le⟩

theorem Realized.all_input (z : Realized m G D n H W mode f M) (g : GcdOf L d G)
    (mono : Decreasing m) (div : layers D m ∣ L) : layers D m ∣ pack n f - pack n H := by
  rw [← z.common.of_input (decreasing_retained mono div g) (layers_monic _ _)]
  exact z.keep

theorem Realized.jets (z : Realized m G D n H W mode f M) {k : ℕ}
    (b : (X-1)^k ∣ layers D m) (g : (X-1)^k ∣ G) :
    ∀ i < k, (taylor (1:ℤ) (pack n f)).coeff i = (taylor (1:ℤ) (pack n H)).coeff i :=
  same_jets ((z.common.greatest _ b g).trans z.keep)

theorem Slack.frame (p : Slack (layers D m) n H W mode δ) (pos : 0 < n) :
    Frame n mode (pack n H) (pack n W) :=
  Frame.of_pair (pack_width pos _) (pack_width pos _)
    (fun i hi => by rw [pack_coeff _ hi]; exact p.odd _ hi) (pair_replace p.symmetry)

theorem exact_at_target {T : ℤ[X]} (hd : 1 ≤ D) (g : GcdOf L d G)
    (hc : Common (layers D m) G (joint m G D))
    (protect : Protect m (spectrum G) T mode) (retain : joint m G D ∣ T-pack n H)
    (result : G ∣ pack n f-T)
    (van : (X-1)^(m 1) ∣ pack n H) (up : (X-1)^(m 1+1) ∣ G) (right : RightSign mode (m 1)) :
    Exactly (m 1) (pack n f) := by
  have more : m 1 < spectrum G 1 :=
    within_spectrum g.monic (by decide : 0 < 1) (by rwa [cyclotomic_one])
  have stay := hc.greatest _ (layer_one hd m)
    ((pow_dvd_pow _ (Nat.le_succ (m 1))).trans up)
  exact Exactly.congr ⟨(dvd_sub_left van).mp (stay.trans retain),neq_order (protect more right)⟩
    (up.trans result)

end
end LocalXII
