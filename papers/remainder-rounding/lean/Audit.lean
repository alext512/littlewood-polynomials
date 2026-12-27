import XII.Statements

/-! Part A, Lemma 1. The finite reconstruction theorem. -/
open F167 Finset Polynomial
open scoped Classical

#print F167.base
#print F167.capC
#print F167.Fits
#print F167.firstD
#check F167.firstD_spec
#check F167.bits_log
#print F167.energy
#print F167.primeRatio
#print F167.neighbor
#print F167.factor
#check F167.price_formula
#check F167.amplitude_spec
#print F167.delta
#print F167.Guard
#print F167.allWords
#print F167.represents
#print F167.neither
#print F167.fixed
#print F167.Many
#print F167.reflects
#check F167.finite_reconstruction
#check F167.polynomial_reconstruction

example (m : ℕ → ℕ) (D : ℕ) :
    Fits m D ↔ 2 ≤ D ∧ (base m).natDegree ≤ D ∧ (∀ t, D < t → m t = 0) ∧
        (1+2*(D+1)*((base m).natDegree * 2^(base m).natDegree *
          (D+(base m).natDegree)^(base m).natDegree))^(base m).natDegree < 2^D := by
  exact ⟨fun h => ⟨h.two,h.rank,h.cover,h.strict⟩,
    fun ⟨ht,hr,hc,hs⟩ => ⟨ht,hr,hc,hs⟩⟩

example (m : ℕ → ℕ) (n D : ℕ) :
    delta m n D =
      2^32 * (D:ℝ)^13 * amplitude m n D ^ 2 *
        (100 * (base m).natDegree * (Nat.clog 2
          (1000*n*(base m).natDegree*capC (base m).natDegree n):ℝ))^3 / n := rfl

example (m : ℕ → ℕ) (n : ℕ)
    (hm : ∀ s t : ℕ, 0 < t → s ∣ t → m t ≤ m s)
    (hs : ∃ U, ∀ t, U < t → m t = 0)
    (hr : 1 ≤ (base m).natDegree)
    (hl : 18 * firstD m ^ 7 ≤ n) (hd : delta m n (firstD m) ≤ 1)
    (H : ℤ[X]) (W : ℝ[X]) (hH : H.natDegree < n) (hW : W.natDegree < n)
    (ho : ∀ i < n, Odd (H.coeff i))
    (hw : ∀ i < n, |W.coeff i| ≤ 1 - delta m n (firstD m))
    (he : W %ₘ (base m).map (Int.castRingHom ℝ) =
      (H %ₘ base m).map (Int.castRingHom ℝ)) :
    (∃ S : Finset ℤ[X], Real.exp (n * delta m n (firstD m) / 8) ≤ (S.card:ℝ) ∧
      ∀ F ∈ S, F.natDegree < n ∧ (∀ i < n, F.coeff i = 1 ∨ F.coeff i = -1) ∧
        F %ₘ base m = H %ₘ base m ∧
        (¬ ∀ i < n, F.coeff (n-1-i) = 1 * F.coeff i) ∧
        (¬ ∀ i < n, F.coeff (n-1-i) = -1 * F.coeff i)) ∧
    (Even n → ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      (∀ j < n, H.coeff (n-1-j) = σ * H.coeff j) →
      (∀ j < n, W.coeff (n-1-j) = (σ:ℝ) * W.coeff j) →
      ∃ S : Finset ℤ[X], Real.exp (n * delta m n (firstD m) / 8) ≤ (S.card:ℝ) ∧
        ∀ F ∈ S, F.natDegree < n ∧ (∀ i < n, F.coeff i = 1 ∨ F.coeff i = -1) ∧
          F %ₘ base m = H %ₘ base m ∧ ∀ j < n, F.coeff (n-1-j) = σ * F.coeff j) :=
  polynomial_reconstruction m n hm hs hr hl hd H W hH hW ho hw he

#print axioms F167.firstD_spec
#print axioms F167.bits_log
#print axioms F167.price_formula
#print axioms F167.Guard.short
#print axioms F167.Guard.extension
#print axioms F167.Guard.no_peak
#print axioms F167.Guard.closes
#print axioms F167.Guard.plain_mass
#print axioms F167.Guard.fixed_mass
#print axioms F167.Guard.count_neither
#print axioms F167.Guard.count_fixed
#print axioms F167.finite_reconstruction
#print axioms F167.polynomial_reconstruction


#print XII.level
#print XII.charge
#print XII.indices
#print XII.b
#print XII.mix
#print XII.Pair
#print XII.Mixed
#print XII.pureCount
#print XII.copies
#print XII.raised
#print XII.force
#print XII.modulus
#print XII.enlarged
#print XII.lengthD
#print XII.halfSlack
#print XII.slack
#print XII.Range
#print XII.gain
#print XII.jump
#print XII.window
#print XII.Guards
#print XII.Common
#print XII.Test
#print XII.Littlewood
#print XII.OrderEq
#print XII.Neither
#print XII.Count
#print XII.InWindow
#print XII.Compute.index
#print XII.Compute.count
#print XII.Compute.profile
#print XII.Compute.findD
#print XII.Compute.margin
#print XII.Compute.check
#print XII.arithmeticTest
#print XII.RealImage
#print XII.bitsAllocated
#print XII.Binary.eliminationBits
#print XII.TheoremOne
#print XII.Family
#print XII.demand
#print XII.horizon
#print XII.commonMultiple
#print XII.extraPower
#print XII.spacing
#print XII.floorLength
#print XII.sites
#print XII.tolerance
#print XII.pureList
#print XII.RealPass
#print XII.Separation
#print XII.Examples
#print XII.TheoremTwo
#print XII.Binary.cells
#print XII.Binary.storedBits
#print XII.Binary.Digits
#print XII.Binary.verifyDigits
#print XII.Binary.Slot
#print XII.Binary.Tape
#print XII.Binary.Entry

#check XII.mem_indices
#check XII.b_integer
#check XII.pure_integer
#check XII.mixed_integer
#check XII.Range.free
#check XII.Range.cover
#check XII.Range.mono
#check XII.Range.support
#check XII.raw_formula
#check XII.Range.form
#check XII.Range.enlarged_eq
#check XII.Range.at_one
#check XII.order_one
#check XII.OrderEq.reflection
#check XII.Littlewood.even
#check XII.Littlewood.forced
#check XII.Littlewood.parity
#check XII.Common.forced
#check XII.Common.parity
#check XII.finite_conditions
#check XII.finite_pass
#check XII.necessity
#check XII.retaining
#check XII.uniform_guards
#check XII.possible_orders
#check XII.six
#check XII.theorem_one
#check XII.factor_single
#check XII.factor_product
#check XII.Range.pay
#check XII.Family.pay_high
#check XII.Family.pay_Q
#check XII.Pair.residue
#check XII.Pair.bracket
#check XII.Pair.distance
#check XII.Tuned.incompatible
#check XII.Changed.forbidden
#check XII.Family.largest
#check XII.Family.proportion_eq
#check XII.Family.log_gap
#check XII.Family.jet_control
#check XII.Frame.prices
#check XII.Frame.uniform_space
#check XII.Family.every_polynomial
#check XII.printed_clog
#check XII.printed_spacing
#check XII.RealPass.spec
#check XII.Separation.spec
#check XII.printed_examples
#check XII.theorem_two
#check XII.theorem_two_powers
#check XII.theorem_two_six
#check XII.Range.column_recurs
#check XII.folded_columns
#check XII.center_columns
#check XII.binary_power
#check XII.Range.live_registers
#check XII.Guards.coord_step_width
#check XII.Guards.product_width
#check XII.Guards.arithmetic_width
#check XII.Range.center_binary
#check XII.Range.column_binary
#check XII.Binary.eliminate_iff
#check XII.Binary.check_remainder
#check XII.Binary.space
#check XII.Binary.store_injective
#check XII.Binary.storeZ_injective
#check XII.Binary.extend_spec
#check XII.Binary.multiply_spec
#check XII.Binary.join_spec
#check XII.Binary.table_spec
#check XII.Binary.rhs_width
#check XII.Binary.verify_iff
#check XII.Binary.bit_bound
#check XII.Littlewood.balances
#check XII.values_iff_residues
#check XII.residue_margin
#check XII.sixth_root_margins
#check XII.reflection_orientation
#check XII.Common.moments
#check XII.Range.extra_degree
#check XII.Pair.full_parts
#check XII.Range.forced_remainder
#check XII.strict_costs
#check XII.Family.margin_limit
#check XII.Separation.kept
#check XII.Binary.digits_iff
#check XII.Binary.Entry.width
#check XII.Binary.lossless
#check XII.Binary.implementation

#print axioms XII.factor_single
#print axioms XII.factor_product
#print axioms XII.Common.forced
#print axioms XII.Common.parity
#print axioms XII.finite_conditions
#print axioms XII.finite_pass
#print axioms XII.retaining
#print axioms XII.Compute.count_eq
#print axioms XII.Compute.check_iff
#print axioms XII.Compute.margin_eq
#print axioms XII.finite_inner
#print axioms XII.six
#print axioms XII.theorem_one
#print axioms XII.Binary.check_remainder
#print axioms XII.Binary.space
#print axioms XII.Tuned.prepare
#print axioms XII.FullData.change
#print axioms XII.Changed.forbidden
#print axioms XII.Frame.Face.lift
#print axioms XII.Family.every_polynomial
#print axioms XII.theorem_two
#print axioms XII.theorem_two_powers
#print axioms XII.theorem_two_six
#print axioms XII.printed_examples
#print axioms XII.Binary.verify_iff
#print axioms XII.Binary.bit_bound
#print axioms XII.Littlewood.balances
#print axioms XII.values_iff_residues
#print axioms XII.sixth_root_margins
#print axioms XII.Range.extra_degree
#print axioms XII.Pair.full_parts
#print axioms XII.strict_costs
#print axioms XII.Family.margin_limit
#print axioms XII.Separation.kept
#print axioms XII.Binary.implementation
