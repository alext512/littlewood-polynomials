import SignReserve.Audit
import LocalXII.AdviceRates
import LocalXII.FoldGenerator
import LocalXII.ImageInner
import LocalXII.LongCheck
import LocalXII.NetSpecial
import LocalXII.Obstruction
import LocalXII.RequestComplete
import LocalXII.Reserve
import LocalXII.RowEnd
import LocalXII.SmallPrimeBound
import LocalXII.UnitsC

-- Public statement shapes and input structures.
#print LocalXII.P₀
#print LocalXII.errorBound
#print LocalXII.PairSpec
#print LocalXII.WordSpec
#print LocalXII.blocks
#print LocalXII.Exactly
#print LocalXII.Common
#print LocalXII.AllOdd
#print LocalXII.Sym
#print LocalXII.Frame
#print LocalXII.answer
#print LocalXII.logSlack
#print LocalXII.RightSign
#print LocalXII.Protect
#print LocalXII.Slack
#print LocalXII.joint
#print LocalXII.Realized
#print LocalXII.Bounded
#print LocalXII.Discrepancy
#print LocalXII.Offer
#print LocalXII.shared
#print LocalXII.Patch
#print LocalXII.Sizes
#print LocalXII.spectrum
#print LocalXII.Agree
#print LocalXII.SignedBlock
#print LocalXII.Spec.dyads
#print LocalXII.Spec.spend
#print LocalXII.Spec.T
#print LocalXII.Spec.cut
#print LocalXII.Spec.r
#print LocalXII.Spec.logTwoRate
#print LocalXII.Spec.logRates
#print LocalXII.Spec.logB
#print LocalXII.Spec.B
#print LocalXII.Spec.Relation
#print LocalXII.Spec.shareCost
#print LocalXII.Spec.neighborCost
#print LocalXII.Spec.b
#print LocalXII.Spec.FirstStep
#print LocalXII.Spec.Result
#print LocalXII.Spec.required
#print LocalXII.Spec.K
#print LocalXII.Spec.D₀
#print LocalXII.Spec.heavy
#print LocalXII.Spec.rootCost
#print LocalXII.Spec.floorLog
#print LocalXII.Spec.rate
#print LocalXII.Spec.Z
#print LocalXII.Spec.radius
#print LocalXII.Spec.digits
#print LocalXII.Spec.accepts
#print LocalXII.Spec.comparePowers
#print LocalXII.Spec.readB
#print LocalXII.Spec.lastTwo
#print LocalXII.Spec.lastCut
#print LocalXII.Spec.lastRoot
#print LocalXII.Spec.rho
#print LocalXII.Spec.along
#print LocalXII.Spec.endpoint
#print LocalXII.Spec.missing
#print LocalXII.Spec.advice
#print LocalXII.Spec.leastRank
#print LocalXII.Spec.vanCost
#print LocalXII.Spec.Decoder.valid
#print LocalXII.Spec.Decoder.work
#print LocalXII.Spec.Decoder.build
#print LocalXII.Input.System
#print LocalXII.Input.Short
#print LocalXII.Input.blank
#print LocalXII.Input.lifted
#print LocalXII.Schedule.Rounding
#print LocalXII.Schedule.Record
#print LocalXII.Schedule.Small
#print LocalXII.Schedule.LeanBook
#print LocalXII.Schedule.Issued
#print LocalXII.Schedule.Plan
#print LocalXII.Schedule.query
#print LocalXII.Schedule.Data
#print LocalXII.Schedule.reply
#print LocalXII.Schedule.localSign
#print LocalXII.Direct.compute
#print LocalXII.Direct.width
#print LocalXII.Direct.planner
#print LocalXII.Direct.signAt
#print LocalXII.Spec.ZeroPlan
#print LocalXII.Spec.NextPlan
#print LocalXII.Spec.Setup
#print LocalXII.Spec.Executable
#print LocalXII.Spec.oneSite
#print LocalXII.Cost.Circle
#print LocalXII.Cost.Whole
#print LocalXII.Cost.Scales
#print LocalXII.Cost.Height
#print LocalXII.Cost.Bits
#print LocalXII.Cost.StoredQ
#print LocalXII.Cost.Precise
#print LocalXII.Circuit.Gates
#print LocalXII.Backend.Bill
#print LocalXII.Backend.Usage
#print LocalXII.Backend.call
#print LocalXII.Full.Form
#print LocalXII.Full.fill
#print LocalXII.Full.oracle
#print LocalXII.Full.FullLedger
#print LocalXII.Full.batch
#print LocalXII.Resources.Measured
#print LocalXII.Resources.SiteLedger
#print LocalXII.Resources.PairLedger
#print LocalXII.Resources.perSite
#print LocalXII.Resources.twoStages
#print LocalXII.Resources.work
#print LocalXII.Resources.page
#print LocalXII.Resources.Generated
#print LocalXII.Inner.block
#print LocalXII.Inner.length
#print LocalXII.Inner.StringAt
#print LocalXII.Inner.service
#print LocalXII.Inner.paid
#print LocalXII.Inner.allowance
#print LocalXII.Inner.assemble
#print LocalXII.Inner.bench
#print LocalXII.Inner.kind
#print LocalXII.Inner.result
#print LocalXII.Reader.Source
#print LocalXII.Reader.real
#print LocalXII.Reader.denominator
#print LocalXII.Reader.visit
#print LocalXII.Reader.site
#print LocalXII.Reader.calculate
#print LocalXII.Reader.plan
#print LocalXII.Reader.initial
#print LocalXII.Reader.second
#print LocalXII.Reader.given
#print LocalXII.Reader.evaluate
#print LocalXII.Reader.test
#print LocalXII.Reader.Returns
#print LocalXII.Reader.run
#print LocalXII.Reader.fill
#print LocalXII.Reader.batch
#print LocalXII.Reader.make
#print LocalXII.Demo.base
#print LocalXII.Demo.relation
#print LocalXII.Demo.Modular.rows
#print LocalXII.Demo.Tracks.Layout
#print LocalXII.Demo.Tracks.Greedy
#print LocalXII.Demo.Tracks.visit
#print LocalXII.Demo.Tracks.word
#print LocalXII.Demo.Tracks.reserve
#print LocalXII.Demo.Tracks.chosen
#print LocalXII.Demo.Tracks.Lane
#print LocalXII.Demo.Tracks.start
#print LocalXII.Sampling.signal
#print LocalXII.Sampling.roster
#print LocalXII.Sampling.times
#print LocalXII.Sampling.Turn
#print LocalXII.Sampling.piece
#print LocalXII.Sampling.mass
#print LocalXII.Sampling.last
#print LocalXII.Sampling.topWidth
#print LocalXII.Sampling.widthAt
#print LocalXII.Sampling.allow
#print LocalXII.Sampling.Point
#print LocalXII.Sampling.payments
#print LocalXII.Advice.Tape
#print LocalXII.Advice.digit
#print LocalXII.Advice.decode
#print LocalXII.Advice.encode
#print LocalXII.Advice.moment
#print LocalXII.Advice.check
#print LocalXII.Advice.Cursor
#print LocalXII.Advice.ahead
#print LocalXII.Advice.next
#print LocalXII.Advice.scan
#print LocalXII.Advice.accept
#print LocalXII.Advice.steps
#print LocalXII.Advice.doubled
#print LocalXII.Advice.program
#print LocalXII.Advice.Report
#print LocalXII.Advice.input
#print LocalXII.Advice.exponent
#print LocalXII.Reader.complete
#print LocalXII.Boundary.countG
#print LocalXII.Requests.scalar
#print LocalXII.Requests.lp
#print LocalXII.Requests.det
#print LocalXII.Requests.solver
#print LocalXII.Requests.degrees
#print LocalXII.Requests.suite
#print LocalXII.Requests.window
#print LocalXII.Requests.Invoice
#print LocalXII.Requests.fullProgram
#print LocalXII.Requests.BothStages
#print LocalXII.Requests.Exchanges
#print LocalXII.Requests.tariffDegree
#print LocalXII.Requests.signBudget
#print LocalXII.Requests.stages
#print LocalXII.Requests.one_entry
#print LocalXII.Requests.spanBits
#print LocalXII.Requests.extension
#print LocalXII.Requests.wide
#print Arithmetic.layers
#print Arithmetic.score
#print Arithmetic.ones
#print F167.priceAt
#print F167.base
#print F167.amplitude
#print F167.Supported
#print F167.Decreasing
#print F167.factor
#print F167.primeRatio
#print XII.Common
#print XII.OrderEq
#print XII.Littlewood
#print Arithmetic.Mirror
#print XII.Neither
#print XII.InWindow
#print XII.copies
#print XII.modulus
#print SignReserve.Signed
#print SignReserve.GcdOf
#print SignReserve.ExactQuery
#print SignReserve.ExactDet
#print SignReserve.Light
#print SignReserve.N
#print SignReserve.M
#print SignReserve.C0
#print SignReserve.J
#print SignReserve.Works
#print SignReserve.column
#print SignReserve.realCol
#check @Arithmetic.layers
#check @Arithmetic.score
#check @Arithmetic.ones
#check @F167.priceAt
#check @F167.base
#check @F167.amplitude
#check @F167.Supported
#check @F167.Decreasing
#check @F167.factor
#check @F167.primeRatio
#check @XII.factor_single
#check @XII.factor_product
#check @XII.row_scalar
#check @XII.Common
#check @XII.OrderEq
#check @XII.Littlewood
#check @Arithmetic.Mirror
#check @XII.Neither
#check @XII.InWindow
#check @XII.copies
#check @XII.modulus
#check @SignReserve.Signed
#check @SignReserve.GcdOf
#check @SignReserve.ExactQuery
#check @SignReserve.ExactDet
#check @SignReserve.full_schedule
#check @SignReserve.theorem_one
#check @SignReserve.from_data
#check @SignReserve.Light
#check @SignReserve.N
#check @SignReserve.M
#check @SignReserve.C0
#check @SignReserve.J
#check @SignReserve.Works
#check @SignReserve.column
#check @SignReserve.realCol
#check @SignReserve.all_plus_fails

-- All named local theorem statements and dependency profiles.
#check @LocalXII.Advice.accept_iff
#print axioms LocalXII.Advice.accept_iff
#check @LocalXII.Advice.advice_tape
#print axioms LocalXII.Advice.advice_tape
#check @LocalXII.Advice.alphabet
#print axioms LocalXII.Advice.alphabet
#check @LocalXII.Advice.any_width
#print axioms LocalXII.Advice.any_width
#check @LocalXII.Advice.bits
#print axioms LocalXII.Advice.bits
#check @LocalXII.Advice.certify
#print axioms LocalXII.Advice.certify
#check @LocalXII.Advice.check_exact
#print axioms LocalXII.Advice.check_exact
#check @LocalXII.Advice.cost
#print axioms LocalXII.Advice.cost
#check @LocalXII.Advice.decoded
#print axioms LocalXII.Advice.decoded
#check @LocalXII.Advice.decoded_length
#print axioms LocalXII.Advice.decoded_length
#check @LocalXII.Advice.doubled_ok
#print axioms LocalXII.Advice.doubled_ok
#check @LocalXII.Advice.input_big
#print axioms LocalXII.Advice.input_big
#check @LocalXII.Advice.ledger_base
#print axioms LocalXII.Advice.ledger_base
#check @LocalXII.Advice.live
#print axioms LocalXII.Advice.live
#check @LocalXII.Advice.lower_order
#print axioms LocalXII.Advice.lower_order
#check @LocalXII.Advice.malformed
#print axioms LocalXII.Advice.malformed
#check @LocalXII.Advice.nonzero
#print axioms LocalXII.Advice.nonzero
#check @LocalXII.Advice.pascal
#print axioms LocalXII.Advice.pascal
#check @LocalXII.Advice.power_add
#print axioms LocalXII.Advice.power_add
#check @LocalXII.Advice.progressions
#print axioms LocalXII.Advice.progressions
#check @LocalXII.Advice.recover
#print axioms LocalXII.Advice.recover
#check @LocalXII.Advice.scan_bound
#print axioms LocalXII.Advice.scan_bound
#check @LocalXII.Advice.single_string
#print axioms LocalXII.Advice.single_string
#check @LocalXII.Advice.size
#print axioms LocalXII.Advice.size
#check @LocalXII.Advice.slow
#print axioms LocalXII.Advice.slow
#check @LocalXII.Advice.split_length
#print axioms LocalXII.Advice.split_length
#check @LocalXII.Advice.totals
#print axioms LocalXII.Advice.totals
#check @LocalXII.Agree.prefix
#print axioms LocalXII.Agree.prefix
#check @LocalXII.Backend.all_sites
#print axioms LocalXII.Backend.all_sites
#check @LocalXII.Backend.call_eq
#print axioms LocalXII.Backend.call_eq
#check @LocalXII.Backend.charged
#print axioms LocalXII.Backend.charged
#check @LocalXII.Backend.identical
#print axioms LocalXII.Backend.identical
#check @LocalXII.Backend.limits
#print axioms LocalXII.Backend.limits
#check @LocalXII.Backend.paid_cut
#print axioms LocalXII.Backend.paid_cut
#check @LocalXII.Backend.piece_bill
#print axioms LocalXII.Backend.piece_bill
#check @LocalXII.Backend.use_second
#print axioms LocalXII.Backend.use_second
#check @LocalXII.Backend.used
#print axioms LocalXII.Backend.used
#check @LocalXII.Balance.intervals
#print axioms LocalXII.Balance.intervals
#check @LocalXII.Border.neg
#print axioms LocalXII.Border.neg
#check @LocalXII.Border.row
#print axioms LocalXII.Border.row
#check @LocalXII.Boundary.arbitrary_sets
#print axioms LocalXII.Boundary.arbitrary_sets
#check @LocalXII.Boundary.blank_offer
#print axioms LocalXII.Boundary.blank_offer
#check @LocalXII.Boundary.blank_slack
#print axioms LocalXII.Boundary.blank_slack
#check @LocalXII.Boundary.subset
#print axioms LocalXII.Boundary.subset
#check @LocalXII.Bounded.reversed
#print axioms LocalXII.Bounded.reversed
#check @LocalXII.Circuit.Scalar.sum
#print axioms LocalXII.Circuit.Scalar.sum
#check @LocalXII.Circuit.actual_head
#print axioms LocalXII.Circuit.actual_head
#check @LocalXII.Circuit.actual_r
#print axioms LocalXII.Circuit.actual_r
#check @LocalXII.Circuit.actual_stored
#print axioms LocalXII.Circuit.actual_stored
#check @LocalXII.Circuit.actual_z
#print axioms LocalXII.Circuit.actual_z
#check @LocalXII.Circuit.clipped
#print axioms LocalXII.Circuit.clipped
#check @LocalXII.Circuit.compact
#print axioms LocalXII.Circuit.compact
#check @LocalXII.Circuit.constant
#print axioms LocalXII.Circuit.constant
#check @LocalXII.Circuit.costed
#print axioms LocalXII.Circuit.costed
#check @LocalXII.Circuit.distribute
#print axioms LocalXII.Circuit.distribute
#check @LocalXII.Circuit.ev_blank
#print axioms LocalXII.Circuit.ev_blank
#check @LocalXII.Circuit.ev_rear
#print axioms LocalXII.Circuit.ev_rear
#check @LocalXII.Circuit.fast_mix
#print axioms LocalXII.Circuit.fast_mix
#check @LocalXII.Circuit.fast_tail
#print axioms LocalXII.Circuit.fast_tail
#check @LocalXII.Circuit.geometric_budget
#print axioms LocalXII.Circuit.geometric_budget
#check @LocalXII.Circuit.geometric_exact
#print axioms LocalXII.Circuit.geometric_exact
#check @LocalXII.Circuit.half_geom
#print axioms LocalXII.Circuit.half_geom
#check @LocalXII.Circuit.initial_cost
#print axioms LocalXII.Circuit.initial_cost
#check @LocalXII.Circuit.join_geom
#print axioms LocalXII.Circuit.join_geom
#check @LocalXII.Circuit.network_cost
#print axioms LocalXII.Circuit.network_cost
#check @LocalXII.Circuit.plugged
#print axioms LocalXII.Circuit.plugged
#check @LocalXII.Circuit.recombine_cost
#print axioms LocalXII.Circuit.recombine_cost
#check @LocalXII.Circuit.short_blank
#print axioms LocalXII.Circuit.short_blank
#check @LocalXII.Circuit.short_entry
#print axioms LocalXII.Circuit.short_entry
#check @LocalXII.Circuit.single
#print axioms LocalXII.Circuit.single
#check @LocalXII.Circuit.span_ones
#print axioms LocalXII.Circuit.span_ones
#check @LocalXII.Circuit.square_cost
#print axioms LocalXII.Circuit.square_cost
#check @LocalXII.Circuit.swap_ones
#print axioms LocalXII.Circuit.swap_ones
#check @LocalXII.Circuit.term_cost
#print axioms LocalXII.Circuit.term_cost
#check @LocalXII.Circuit.term_eq
#print axioms LocalXII.Circuit.term_eq
#check @LocalXII.Circuit.tower_cost
#print axioms LocalXII.Circuit.tower_cost
#check @LocalXII.Circuit.tower_represents
#print axioms LocalXII.Circuit.tower_represents
#check @LocalXII.Circuit.tower_row
#print axioms LocalXII.Circuit.tower_row
#check @LocalXII.Common.of_input
#print axioms LocalXII.Common.of_input
#check @LocalXII.Compression.all_roots
#print axioms LocalXII.Compression.all_roots
#check @LocalXII.Compression.amp_period
#print axioms LocalXII.Compression.amp_period
#check @LocalXII.Compression.amplitude_const
#print axioms LocalXII.Compression.amplitude_const
#check @LocalXII.Compression.amplitude_eq
#print axioms LocalXII.Compression.amplitude_eq
#check @LocalXII.Compression.ask_sum
#print axioms LocalXII.Compression.ask_sum
#check @LocalXII.Compression.bar_map
#print axioms LocalXII.Compression.bar_map
#check @LocalXII.Compression.clip_add
#print axioms LocalXII.Compression.clip_add
#check @LocalXII.Compression.clip_end
#print axioms LocalXII.Compression.clip_end
#check @LocalXII.Compression.clip_fit
#print axioms LocalXII.Compression.clip_fit
#check @LocalXII.Compression.clip_flip
#print axioms LocalXII.Compression.clip_flip
#check @LocalXII.Compression.clip_scale
#print axioms LocalXII.Compression.clip_scale
#check @LocalXII.Compression.coefficient_wave
#print axioms LocalXII.Compression.coefficient_wave
#check @LocalXII.Compression.complement
#print axioms LocalXII.Compression.complement
#check @LocalXII.Compression.compressed
#print axioms LocalXII.Compression.compressed
#check @LocalXII.Compression.core_bound
#print axioms LocalXII.Compression.core_bound
#check @LocalXII.Compression.core_map
#print axioms LocalXII.Compression.core_map
#check @LocalXII.Compression.exact_rows
#print axioms LocalXII.Compression.exact_rows
#check @LocalXII.Compression.expand_kernel
#print axioms LocalXII.Compression.expand_kernel
#check @LocalXII.Compression.factor_wave
#print axioms LocalXII.Compression.factor_wave
#check @LocalXII.Compression.full
#print axioms LocalXII.Compression.full
#check @LocalXII.Compression.in_sum
#print axioms LocalXII.Compression.in_sum
#check @LocalXII.Compression.interval_coeff
#print axioms LocalXII.Compression.interval_coeff
#check @LocalXII.Compression.inverse
#print axioms LocalXII.Compression.inverse
#check @LocalXII.Compression.load_exact
#print axioms LocalXII.Compression.load_exact
#check @LocalXII.Compression.mod_add
#print axioms LocalXII.Compression.mod_add
#check @LocalXII.Compression.part_exact
#print axioms LocalXII.Compression.part_exact
#check @LocalXII.Compression.phase_bound
#print axioms LocalXII.Compression.phase_bound
#check @LocalXII.Compression.primitive
#print axioms LocalXII.Compression.primitive
#check @LocalXII.Compression.projected
#print axioms LocalXII.Compression.projected
#check @LocalXII.Compression.read_exact
#print axioms LocalXII.Compression.read_exact
#check @LocalXII.Compression.rem_scale
#print axioms LocalXII.Compression.rem_scale
#check @LocalXII.Compression.reverse_mod
#print axioms LocalXII.Compression.reverse_mod
#check @LocalXII.Compression.roll_value
#print axioms LocalXII.Compression.roll_value
#check @LocalXII.Compression.rotate
#print axioms LocalXII.Compression.rotate
#check @LocalXII.Compression.site
#print axioms LocalXII.Compression.site
#check @LocalXII.Compression.split_trace
#print axioms LocalXII.Compression.split_trace
#check @LocalXII.Compression.table_value
#print axioms LocalXII.Compression.table_value
#check @LocalXII.Compression.term_mod
#print axioms LocalXII.Compression.term_mod
#check @LocalXII.Compression.timed_join
#print axioms LocalXII.Compression.timed_join
#check @LocalXII.Compression.timed_split
#print axioms LocalXII.Compression.timed_split
#check @LocalXII.Compression.to_from
#print axioms LocalXII.Compression.to_from
#check @LocalXII.Compression.tone_C
#print axioms LocalXII.Compression.tone_C
#check @LocalXII.Compression.tone_X
#print axioms LocalXII.Compression.tone_X
#check @LocalXII.Compression.tone_boxes
#print axioms LocalXII.Compression.tone_boxes
#check @LocalXII.Compression.tone_coeff
#print axioms LocalXII.Compression.tone_coeff
#check @LocalXII.Compression.tone_delta
#print axioms LocalXII.Compression.tone_delta
#check @LocalXII.Compression.tone_window
#print axioms LocalXII.Compression.tone_window
#check @LocalXII.Compression.trace_size
#print axioms LocalXII.Compression.trace_size
#check @LocalXII.Compression.trace_value
#print axioms LocalXII.Compression.trace_value
#check @LocalXII.Compression.traces_eq
#print axioms LocalXII.Compression.traces_eq
#check @LocalXII.Compression.twice_rem
#print axioms LocalXII.Compression.twice_rem
#check @LocalXII.Compression.vector
#print axioms LocalXII.Compression.vector
#check @LocalXII.Cost.Affordable.mono
#print axioms LocalXII.Cost.Affordable.mono
#check @LocalXII.Cost.Bits.add
#print axioms LocalXII.Cost.Bits.add
#check @LocalXII.Cost.Bits.hasse
#print axioms LocalXII.Cost.Bits.hasse
#check @LocalXII.Cost.Bits.mix
#print axioms LocalXII.Cost.Bits.mix
#check @LocalXII.Cost.Bits.mono
#print axioms LocalXII.Cost.Bits.mono
#check @LocalXII.Cost.Bits.mul
#print axioms LocalXII.Cost.Bits.mul
#check @LocalXII.Cost.Bits.rem
#print axioms LocalXII.Cost.Bits.rem
#check @LocalXII.Cost.Bits.sub
#print axioms LocalXII.Cost.Bits.sub
#check @LocalXII.Cost.Bits.twice
#print axioms LocalXII.Cost.Bits.twice
#check @LocalXII.Cost.Circle.bits
#print axioms LocalXII.Cost.Circle.bits
#check @LocalXII.Cost.Circle.column
#print axioms LocalXII.Cost.Circle.column
#check @LocalXII.Cost.Covers.read
#print axioms LocalXII.Cost.Covers.read
#check @LocalXII.Cost.E_budget
#print axioms LocalXII.Cost.E_budget
#check @LocalXII.Cost.Expenses.cons
#print axioms LocalXII.Cost.Expenses.cons
#check @LocalXII.Cost.Expenses.mono
#print axioms LocalXII.Cost.Expenses.mono
#check @LocalXII.Cost.Height.add
#print axioms LocalXII.Cost.Height.add
#check @LocalXII.Cost.Height.clip
#print axioms LocalXII.Cost.Height.clip
#check @LocalXII.Cost.Height.hasse
#print axioms LocalXII.Cost.Height.hasse
#check @LocalXII.Cost.Height.lin
#print axioms LocalXII.Cost.Height.lin
#check @LocalXII.Cost.Height.mix
#print axioms LocalXII.Cost.Height.mix
#check @LocalXII.Cost.Height.mono
#print axioms LocalXII.Cost.Height.mono
#check @LocalXII.Cost.Height.mul
#print axioms LocalXII.Cost.Height.mul
#check @LocalXII.Cost.Height.rem
#print axioms LocalXII.Cost.Height.rem
#check @LocalXII.Cost.Height.sub
#print axioms LocalXII.Cost.Height.sub
#check @LocalXII.Cost.Port.action
#print axioms LocalXII.Cost.Port.action
#check @LocalXII.Cost.Port.add
#print axioms LocalXII.Cost.Port.add
#check @LocalXII.Cost.Port.back
#print axioms LocalXII.Cost.Port.back
#check @LocalXII.Cost.Port.by_four
#print axioms LocalXII.Cost.Port.by_four
#check @LocalXII.Cost.Port.doubled
#print axioms LocalXII.Cost.Port.doubled
#check @LocalXII.Cost.Port.floor
#print axioms LocalXII.Cost.Port.floor
#check @LocalXII.Cost.Port.half
#print axioms LocalXII.Cost.Port.half
#check @LocalXII.Cost.Port.mirror
#print axioms LocalXII.Cost.Port.mirror
#check @LocalXII.Cost.Port.mono
#print axioms LocalXII.Cost.Port.mono
#check @LocalXII.Cost.Port.neg
#print axioms LocalXII.Cost.Port.neg
#check @LocalXII.Cost.Port.out
#print axioms LocalXII.Cost.Port.out
#check @LocalXII.Cost.Port.quarter
#print axioms LocalXII.Cost.Port.quarter
#check @LocalXII.Cost.Port.shift
#print axioms LocalXII.Cost.Port.shift
#check @LocalXII.Cost.Port.snap
#print axioms LocalXII.Cost.Port.snap
#check @LocalXII.Cost.Port.sub
#print axioms LocalXII.Cost.Port.sub
#check @LocalXII.Cost.Port.unit
#print axioms LocalXII.Cost.Port.unit
#check @LocalXII.Cost.Precise.plus
#print axioms LocalXII.Cost.Precise.plus
#check @LocalXII.Cost.Precise.raise
#print axioms LocalXII.Cost.Precise.raise
#check @LocalXII.Cost.Precise.sum
#print axioms LocalXII.Cost.Precise.sum
#check @LocalXII.Cost.Precise.times
#print axioms LocalXII.Cost.Precise.times
#check @LocalXII.Cost.Scales.add
#print axioms LocalXII.Cost.Scales.add
#check @LocalXII.Cost.Scales.amp
#print axioms LocalXII.Cost.Scales.amp
#check @LocalXII.Cost.Scales.clip
#print axioms LocalXII.Cost.Scales.clip
#check @LocalXII.Cost.Scales.gap
#print axioms LocalXII.Cost.Scales.gap
#check @LocalXII.Cost.Scales.hasse
#print axioms LocalXII.Cost.Scales.hasse
#check @LocalXII.Cost.Scales.lin
#print axioms LocalXII.Cost.Scales.lin
#check @LocalXII.Cost.Scales.mix
#print axioms LocalXII.Cost.Scales.mix
#check @LocalXII.Cost.Scales.mul
#print axioms LocalXII.Cost.Scales.mul
#check @LocalXII.Cost.Scales.offset
#print axioms LocalXII.Cost.Scales.offset
#check @LocalXII.Cost.Scales.pow
#print axioms LocalXII.Cost.Scales.pow
#check @LocalXII.Cost.Scales.rem
#print axioms LocalXII.Cost.Scales.rem
#check @LocalXII.Cost.Scales.sub
#print axioms LocalXII.Cost.Scales.sub
#check @LocalXII.Cost.Stored.integer
#print axioms LocalXII.Cost.Stored.integer
#check @LocalXII.Cost.StoredQ.entries
#print axioms LocalXII.Cost.StoredQ.entries
#check @LocalXII.Cost.StoredQ.read_bits
#print axioms LocalXII.Cost.StoredQ.read_bits
#check @LocalXII.Cost.StoredQ.tip_bits
#print axioms LocalXII.Cost.StoredQ.tip_bits
#check @LocalXII.Cost.Whole.add
#print axioms LocalXII.Cost.Whole.add
#check @LocalXII.Cost.Whole.dilate
#print axioms LocalXII.Cost.Whole.dilate
#check @LocalXII.Cost.Whole.divide
#print axioms LocalXII.Cost.Whole.divide
#check @LocalXII.Cost.Whole.mul
#print axioms LocalXII.Cost.Whole.mul
#check @LocalXII.Cost.Whole.offset
#print axioms LocalXII.Cost.Whole.offset
#check @LocalXII.Cost.Whole.sub
#print axioms LocalXII.Cost.Whole.sub
#check @LocalXII.Cost.advice_budget
#print axioms LocalXII.Cost.advice_budget
#check @LocalXII.Cost.aim_bound
#print axioms LocalXII.Cost.aim_bound
#check @LocalXII.Cost.all_bound
#print axioms LocalXII.Cost.all_bound
#check @LocalXII.Cost.amp_bound
#print axioms LocalXII.Cost.amp_bound
#check @LocalXII.Cost.band_budget
#print axioms LocalXII.Cost.band_budget
#check @LocalXII.Cost.bar_scale
#print axioms LocalXII.Cost.bar_scale
#check @LocalXII.Cost.bit_monomial
#print axioms LocalXII.Cost.bit_monomial
#check @LocalXII.Cost.bits_iff
#print axioms LocalXII.Cost.bits_iff
#check @LocalXII.Cost.blank_size
#print axioms LocalXII.Cost.blank_size
#check @LocalXII.Cost.book_divisor
#print axioms LocalXII.Cost.book_divisor
#check @LocalXII.Cost.boxDiv_bound
#print axioms LocalXII.Cost.boxDiv_bound
#check @LocalXII.Cost.budget_five
#print axioms LocalXII.Cost.budget_five
#check @LocalXII.Cost.cheap_debt
#print axioms LocalXII.Cost.cheap_debt
#check @LocalXII.Cost.cheaper
#print axioms LocalXII.Cost.cheaper
#check @LocalXII.Cost.choose_low
#print axioms LocalXII.Cost.choose_low
#check @LocalXII.Cost.core_control
#print axioms LocalXII.Cost.core_control
#check @LocalXII.Cost.core_height
#print axioms LocalXII.Cost.core_height
#check @LocalXII.Cost.core_scale
#print axioms LocalXII.Cost.core_scale
#check @LocalXII.Cost.cost_add
#print axioms LocalXII.Cost.cost_add
#check @LocalXII.Cost.cover
#print axioms LocalXII.Cost.cover
#check @LocalXII.Cost.cramer_solution
#print axioms LocalXII.Cost.cramer_solution
#check @LocalXII.Cost.credit
#print axioms LocalXII.Cost.credit
#check @LocalXII.Cost.cycle
#print axioms LocalXII.Cost.cycle
#check @LocalXII.Cost.data_scale
#print axioms LocalXII.Cost.data_scale
#check @LocalXII.Cost.diff_scale
#print axioms LocalXII.Cost.diff_scale
#check @LocalXII.Cost.digits_full
#print axioms LocalXII.Cost.digits_full
#check @LocalXII.Cost.draw_bound
#print axioms LocalXII.Cost.draw_bound
#check @LocalXII.Cost.endpoints
#print axioms LocalXII.Cost.endpoints
#check @LocalXII.Cost.err_jet
#print axioms LocalXII.Cost.err_jet
#check @LocalXII.Cost.fee_count
#print axioms LocalXII.Cost.fee_count
#check @LocalXII.Cost.fee_factor
#print axioms LocalXII.Cost.fee_factor
#check @LocalXII.Cost.feedback_cost
#print axioms LocalXII.Cost.feedback_cost
#check @LocalXII.Cost.final_bound
#print axioms LocalXII.Cost.final_bound
#check @LocalXII.Cost.gap_bound
#print axioms LocalXII.Cost.gap_bound
#check @LocalXII.Cost.generator_row
#print axioms LocalXII.Cost.generator_row
#check @LocalXII.Cost.generator_size
#print axioms LocalXII.Cost.generator_size
#check @LocalXII.Cost.head_size
#print axioms LocalXII.Cost.head_size
#check @LocalXII.Cost.hzero
#print axioms LocalXII.Cost.hzero
#check @LocalXII.Cost.ink_bound
#print axioms LocalXII.Cost.ink_bound
#check @LocalXII.Cost.integer
#print axioms LocalXII.Cost.integer
#check @LocalXII.Cost.inverse_formula
#print axioms LocalXII.Cost.inverse_formula
#check @LocalXII.Cost.kernel_scale
#print axioms LocalXII.Cost.kernel_scale
#check @LocalXII.Cost.left_degree
#print axioms LocalXII.Cost.left_degree
#check @LocalXII.Cost.load_bounds
#print axioms LocalXII.Cost.load_bounds
#check @LocalXII.Cost.local_denominator
#print axioms LocalXII.Cost.local_denominator
#check @LocalXII.Cost.mapped
#print axioms LocalXII.Cost.mapped
#check @LocalXII.Cost.mat_port
#print axioms LocalXII.Cost.mat_port
#check @LocalXII.Cost.monomial_precision
#print axioms LocalXII.Cost.monomial_precision
#check @LocalXII.Cost.mult_inverse
#print axioms LocalXII.Cost.mult_inverse
#check @LocalXII.Cost.mult_product
#print axioms LocalXII.Cost.mult_product
#check @LocalXII.Cost.multiply
#print axioms LocalXII.Cost.multiply
#check @LocalXII.Cost.next_bound
#print axioms LocalXII.Cost.next_bound
#check @LocalXII.Cost.nonsingular
#print axioms LocalXII.Cost.nonsingular
#check @LocalXII.Cost.on_center
#print axioms LocalXII.Cost.on_center
#check @LocalXII.Cost.one_totient
#print axioms LocalXII.Cost.one_totient
#check @LocalXII.Cost.operate_budget
#print axioms LocalXII.Cost.operate_budget
#check @LocalXII.Cost.part_precision
#print axioms LocalXII.Cost.part_precision
#check @LocalXII.Cost.plan_cost
#print axioms LocalXII.Cost.plan_cost
#check @LocalXII.Cost.plan_encoded
#print axioms LocalXII.Cost.plan_encoded
#check @LocalXII.Cost.port_boundary
#print axioms LocalXII.Cost.port_boundary
#check @LocalXII.Cost.port_in
#print axioms LocalXII.Cost.port_in
#check @LocalXII.Cost.port_middle
#print axioms LocalXII.Cost.port_middle
#check @LocalXII.Cost.port_ordinary
#print axioms LocalXII.Cost.port_ordinary
#check @LocalXII.Cost.port_target
#print axioms LocalXII.Cost.port_target
#check @LocalXII.Cost.port_zero
#print axioms LocalXII.Cost.port_zero
#check @LocalXII.Cost.portion_exact
#print axioms LocalXII.Cost.portion_exact
#check @LocalXII.Cost.precision
#print axioms LocalXII.Cost.precision
#check @LocalXII.Cost.products
#print axioms LocalXII.Cost.products
#check @LocalXII.Cost.progression_budget
#print axioms LocalXII.Cost.progression_budget
#check @LocalXII.Cost.projected
#print axioms LocalXII.Cost.projected
#check @LocalXII.Cost.query_budget
#print axioms LocalXII.Cost.query_budget
#check @LocalXII.Cost.rep_take
#print axioms LocalXII.Cost.rep_take
#check @LocalXII.Cost.response
#print axioms LocalXII.Cost.response
#check @LocalXII.Cost.scalar_precision
#print axioms LocalXII.Cost.scalar_precision
#check @LocalXII.Cost.scalar_rem
#print axioms LocalXII.Cost.scalar_rem
#check @LocalXII.Cost.scaled_weight
#print axioms LocalXII.Cost.scaled_weight
#check @LocalXII.Cost.scales_prod
#print axioms LocalXII.Cost.scales_prod
#check @LocalXII.Cost.second_bound
#print axioms LocalXII.Cost.second_bound
#check @LocalXII.Cost.shield_grows
#print axioms LocalXII.Cost.shield_grows
#check @LocalXII.Cost.signed_circles
#print axioms LocalXII.Cost.signed_circles
#check @LocalXII.Cost.simple_seed
#print axioms LocalXII.Cost.simple_seed
#check @LocalXII.Cost.solved_size
#print axioms LocalXII.Cost.solved_size
#check @LocalXII.Cost.sound_height
#print axioms LocalXII.Cost.sound_height
#check @LocalXII.Cost.starter
#print axioms LocalXII.Cost.starter
#check @LocalXII.Cost.starts
#print axioms LocalXII.Cost.starts
#check @LocalXII.Cost.stride_bound
#print axioms LocalXII.Cost.stride_bound
#check @LocalXII.Cost.sum_cost
#print axioms LocalXII.Cost.sum_cost
#check @LocalXII.Cost.take_low
#print axioms LocalXII.Cost.take_low
#check @LocalXII.Cost.take_rep
#print axioms LocalXII.Cost.take_rep
#check @LocalXII.Cost.ticket_bound
#print axioms LocalXII.Cost.ticket_bound
#check @LocalXII.Cost.ticket_eq
#print axioms LocalXII.Cost.ticket_eq
#check @LocalXII.Cost.timed_precision
#print axioms LocalXII.Cost.timed_precision
#check @LocalXII.Cost.to_word
#print axioms LocalXII.Cost.to_word
#check @LocalXII.Cost.token_bound
#print axioms LocalXII.Cost.token_bound
#check @LocalXII.Cost.tower_precision
#print axioms LocalXII.Cost.tower_precision
#check @LocalXII.Cost.two_runs
#print axioms LocalXII.Cost.two_runs
#check @LocalXII.Cost.uniform_budget
#print axioms LocalXII.Cost.uniform_budget
#check @LocalXII.Cost.unpack
#print axioms LocalXII.Cost.unpack
#check @LocalXII.Cost.update_cost
#print axioms LocalXII.Cost.update_cost
#check @LocalXII.Cost.valid
#print axioms LocalXII.Cost.valid
#check @LocalXII.Cost.weight_precision
#print axioms LocalXII.Cost.weight_precision
#check @LocalXII.Cost.whole_sum
#print axioms LocalXII.Cost.whole_sum
#check @LocalXII.Cost.whole_zero
#print axioms LocalXII.Cost.whole_zero
#check @LocalXII.Cost.written
#print axioms LocalXII.Cost.written
#check @LocalXII.Cost.zero_bound
#print axioms LocalXII.Cost.zero_bound
#check @LocalXII.Demo.Modular.all_small
#print axioms LocalXII.Demo.Modular.all_small
#check @LocalXII.Demo.Modular.core_degree
#print axioms LocalXII.Demo.Modular.core_degree
#check @LocalXII.Demo.Modular.core_ne
#print axioms LocalXII.Demo.Modular.core_ne
#check @LocalXII.Demo.Modular.early
#print axioms LocalXII.Demo.Modular.early
#check @LocalXII.Demo.Modular.enough
#print axioms LocalXII.Demo.Modular.enough
#check @LocalXII.Demo.Modular.factor
#print axioms LocalXII.Demo.Modular.factor
#check @LocalXII.Demo.Modular.in_rows
#print axioms LocalXII.Demo.Modular.in_rows
#check @LocalXII.Demo.Modular.inj
#print axioms LocalXII.Demo.Modular.inj
#check @LocalXII.Demo.Modular.insert_output
#print axioms LocalXII.Demo.Modular.insert_output
#check @LocalXII.Demo.Modular.linear
#print axioms LocalXII.Demo.Modular.linear
#check @LocalXII.Demo.Modular.one_small
#print axioms LocalXII.Demo.Modular.one_small
#check @LocalXII.Demo.Modular.out_inj
#print axioms LocalXII.Demo.Modular.out_inj
#check @LocalXII.Demo.Modular.output_insert
#print axioms LocalXII.Demo.Modular.output_insert
#check @LocalXII.Demo.Modular.rank
#print axioms LocalXII.Demo.Modular.rank
#check @LocalXII.Demo.Modular.rank_test
#print axioms LocalXII.Demo.Modular.rank_test
#check @LocalXII.Demo.Modular.raw_eq
#print axioms LocalXII.Demo.Modular.raw_eq
#check @LocalXII.Demo.Modular.reduce
#print axioms LocalXII.Demo.Modular.reduce
#check @LocalXII.Demo.Modular.scaled
#print axioms LocalXII.Demo.Modular.scaled
#check @LocalXII.Demo.Modular.shift
#print axioms LocalXII.Demo.Modular.shift
#check @LocalXII.Demo.Modular.shift_read
#print axioms LocalXII.Demo.Modular.shift_read
#check @LocalXII.Demo.Modular.source_degree
#print axioms LocalXII.Demo.Modular.source_degree
#check @LocalXII.Demo.Modular.span_core
#print axioms LocalXII.Demo.Modular.span_core
#check @LocalXII.Demo.Modular.two_small
#print axioms LocalXII.Demo.Modular.two_small
#check @LocalXII.Demo.Tracks.Greedy.layout
#print axioms LocalXII.Demo.Tracks.Greedy.layout
#check @LocalXII.Demo.Tracks.Greedy.success
#print axioms LocalXII.Demo.Tracks.Greedy.success
#check @LocalXII.Demo.Tracks.Layout.inside
#print axioms LocalXII.Demo.Tracks.Layout.inside
#check @LocalXII.Demo.Tracks.Layout.nodup
#print axioms LocalXII.Demo.Tracks.Layout.nodup
#check @LocalXII.Demo.Tracks.Layout.reserved
#print axioms LocalXII.Demo.Tracks.Layout.reserved
#check @LocalXII.Demo.Tracks.Layout.small
#print axioms LocalXII.Demo.Tracks.Layout.small
#check @LocalXII.Demo.Tracks.Layout.unique
#print axioms LocalXII.Demo.Tracks.Layout.unique
#check @LocalXII.Demo.Tracks.Layout.width
#print axioms LocalXII.Demo.Tracks.Layout.width
#check @LocalXII.Demo.Tracks.achieved
#print axioms LocalXII.Demo.Tracks.achieved
#check @LocalXII.Demo.Tracks.adjust
#print axioms LocalXII.Demo.Tracks.adjust
#check @LocalXII.Demo.Tracks.all_trials
#print axioms LocalXII.Demo.Tracks.all_trials
#check @LocalXII.Demo.Tracks.alt_lane
#print axioms LocalXII.Demo.Tracks.alt_lane
#check @LocalXII.Demo.Tracks.anchor_span
#print axioms LocalXII.Demo.Tracks.anchor_span
#check @LocalXII.Demo.Tracks.anchor_start
#print axioms LocalXII.Demo.Tracks.anchor_start
#check @LocalXII.Demo.Tracks.at_reserve
#print axioms LocalXII.Demo.Tracks.at_reserve
#check @LocalXII.Demo.Tracks.at_wire
#print axioms LocalXII.Demo.Tracks.at_wire
#check @LocalXII.Demo.Tracks.augment
#print axioms LocalXII.Demo.Tracks.augment
#check @LocalXII.Demo.Tracks.away
#print axioms LocalXII.Demo.Tracks.away
#check @LocalXII.Demo.Tracks.basic
#print axioms LocalXII.Demo.Tracks.basic
#check @LocalXII.Demo.Tracks.binomial_iff
#print axioms LocalXII.Demo.Tracks.binomial_iff
#check @LocalXII.Demo.Tracks.block_zero
#print axioms LocalXII.Demo.Tracks.block_zero
#check @LocalXII.Demo.Tracks.busy_bound
#print axioms LocalXII.Demo.Tracks.busy_bound
#check @LocalXII.Demo.Tracks.cap
#print axioms LocalXII.Demo.Tracks.cap
#check @LocalXII.Demo.Tracks.challenge
#print axioms LocalXII.Demo.Tracks.challenge
#check @LocalXII.Demo.Tracks.chosen_spec
#print axioms LocalXII.Demo.Tracks.chosen_spec
#check @LocalXII.Demo.Tracks.col_read
#print axioms LocalXII.Demo.Tracks.col_read
#check @LocalXII.Demo.Tracks.compare_sum
#print axioms LocalXII.Demo.Tracks.compare_sum
#check @LocalXII.Demo.Tracks.complete
#print axioms LocalXII.Demo.Tracks.complete
#check @LocalXII.Demo.Tracks.completes
#print axioms LocalXII.Demo.Tracks.completes
#check @LocalXII.Demo.Tracks.corrected
#print axioms LocalXII.Demo.Tracks.corrected
#check @LocalXII.Demo.Tracks.demand
#print axioms LocalXII.Demo.Tracks.demand
#check @LocalXII.Demo.Tracks.entry_limit
#print axioms LocalXII.Demo.Tracks.entry_limit
#check @LocalXII.Demo.Tracks.fit
#print axioms LocalXII.Demo.Tracks.fit
#check @LocalXII.Demo.Tracks.flip_total
#print axioms LocalXII.Demo.Tracks.flip_total
#check @LocalXII.Demo.Tracks.forty_eight
#print axioms LocalXII.Demo.Tracks.forty_eight
#check @LocalXII.Demo.Tracks.four_read
#print axioms LocalXII.Demo.Tracks.four_read
#check @LocalXII.Demo.Tracks.image_grid
#print axioms LocalXII.Demo.Tracks.image_grid
#check @LocalXII.Demo.Tracks.image_sum
#print axioms LocalXII.Demo.Tracks.image_sum
#check @LocalXII.Demo.Tracks.inside
#print axioms LocalXII.Demo.Tracks.inside
#check @LocalXII.Demo.Tracks.jump
#print axioms LocalXII.Demo.Tracks.jump
#check @LocalXII.Demo.Tracks.jump_value
#print axioms LocalXII.Demo.Tracks.jump_value
#check @LocalXII.Demo.Tracks.lane4
#print axioms LocalXII.Demo.Tracks.lane4
#check @LocalXII.Demo.Tracks.lane_inner
#print axioms LocalXII.Demo.Tracks.lane_inner
#check @LocalXII.Demo.Tracks.lane_out
#print axioms LocalXII.Demo.Tracks.lane_out
#check @LocalXII.Demo.Tracks.lane_total
#print axioms LocalXII.Demo.Tracks.lane_total
#check @LocalXII.Demo.Tracks.large_steps
#print axioms LocalXII.Demo.Tracks.large_steps
#check @LocalXII.Demo.Tracks.last_value
#print axioms LocalXII.Demo.Tracks.last_value
#check @LocalXII.Demo.Tracks.law
#print axioms LocalXII.Demo.Tracks.law
#check @LocalXII.Demo.Tracks.limit
#print axioms LocalXII.Demo.Tracks.limit
#check @LocalXII.Demo.Tracks.long_check
#print axioms LocalXII.Demo.Tracks.long_check
#check @LocalXII.Demo.Tracks.mask_abs
#print axioms LocalXII.Demo.Tracks.mask_abs
#check @LocalXII.Demo.Tracks.narrow
#print axioms LocalXII.Demo.Tracks.narrow
#check @LocalXII.Demo.Tracks.near
#print axioms LocalXII.Demo.Tracks.near
#check @LocalXII.Demo.Tracks.next_free
#print axioms LocalXII.Demo.Tracks.next_free
#check @LocalXII.Demo.Tracks.no_last
#print axioms LocalXII.Demo.Tracks.no_last
#check @LocalXII.Demo.Tracks.not_zero
#print axioms LocalXII.Demo.Tracks.not_zero
#check @LocalXII.Demo.Tracks.on_outside
#print axioms LocalXII.Demo.Tracks.on_outside
#check @LocalXII.Demo.Tracks.open_site
#print axioms LocalXII.Demo.Tracks.open_site
#check @LocalXII.Demo.Tracks.paint_abs
#print axioms LocalXII.Demo.Tracks.paint_abs
#check @LocalXII.Demo.Tracks.painted
#print axioms LocalXII.Demo.Tracks.painted
#check @LocalXII.Demo.Tracks.pat_abs
#print axioms LocalXII.Demo.Tracks.pat_abs
#check @LocalXII.Demo.Tracks.position_read
#print axioms LocalXII.Demo.Tracks.position_read
#check @LocalXII.Demo.Tracks.relation_sum
#print axioms LocalXII.Demo.Tracks.relation_sum
#check @LocalXII.Demo.Tracks.safe
#print axioms LocalXII.Demo.Tracks.safe
#check @LocalXII.Demo.Tracks.signed_row
#print axioms LocalXII.Demo.Tracks.signed_row
#check @LocalXII.Demo.Tracks.signs
#print axioms LocalXII.Demo.Tracks.signs
#check @LocalXII.Demo.Tracks.skipped
#print axioms LocalXII.Demo.Tracks.skipped
#check @LocalXII.Demo.Tracks.slot_track
#print axioms LocalXII.Demo.Tracks.slot_track
#check @LocalXII.Demo.Tracks.snap_one
#print axioms LocalXII.Demo.Tracks.snap_one
#check @LocalXII.Demo.Tracks.spaced
#print axioms LocalXII.Demo.Tracks.spaced
#check @LocalXII.Demo.Tracks.track_read
#print axioms LocalXII.Demo.Tracks.track_read
#check @LocalXII.Demo.Tracks.trial_size
#print axioms LocalXII.Demo.Tracks.trial_size
#check @LocalXII.Demo.Tracks.trials
#print axioms LocalXII.Demo.Tracks.trials
#check @LocalXII.Demo.Tracks.unchanged
#print axioms LocalXII.Demo.Tracks.unchanged
#check @LocalXII.Demo.Tracks.unique_in
#print axioms LocalXII.Demo.Tracks.unique_in
#check @LocalXII.Demo.Tracks.unique_stride
#print axioms LocalXII.Demo.Tracks.unique_stride
#check @LocalXII.Demo.Tracks.visit_ok
#print axioms LocalXII.Demo.Tracks.visit_ok
#check @LocalXII.Demo.Tracks.wire_grid
#print axioms LocalXII.Demo.Tracks.wire_grid
#check @LocalXII.Demo.Tracks.wire_sum
#print axioms LocalXII.Demo.Tracks.wire_sum
#check @LocalXII.Demo.Tracks.wires
#print axioms LocalXII.Demo.Tracks.wires
#check @LocalXII.Demo.base_degree
#print axioms LocalXII.Demo.base_degree
#check @LocalXII.Demo.base_divides
#print axioms LocalXII.Demo.base_divides
#check @LocalXII.Demo.base_gcd
#print axioms LocalXII.Demo.base_gcd
#check @LocalXII.Demo.base_id
#print axioms LocalXII.Demo.base_id
#check @LocalXII.Demo.base_monic
#print axioms LocalXII.Demo.base_monic
#check @LocalXII.Demo.base_signed
#print axioms LocalXII.Demo.base_signed
#check @LocalXII.Demo.by_index
#print axioms LocalXII.Demo.by_index
#check @LocalXII.Demo.certified
#print axioms LocalXII.Demo.certified
#check @LocalXII.Demo.common
#print axioms LocalXII.Demo.common
#check @LocalXII.Demo.correct_gcd
#print axioms LocalXII.Demo.correct_gcd
#check @LocalXII.Demo.even_odd
#print axioms LocalXII.Demo.even_odd
#check @LocalXII.Demo.example_exact
#print axioms LocalXII.Demo.example_exact
#check @LocalXII.Demo.four_block
#print axioms LocalXII.Demo.four_block
#check @LocalXII.Demo.half
#print axioms LocalXII.Demo.half
#check @LocalXII.Demo.identity
#print axioms LocalXII.Demo.identity
#check @LocalXII.Demo.literal_column
#print axioms LocalXII.Demo.literal_column
#check @LocalXII.Demo.moments_reserve
#print axioms LocalXII.Demo.moments_reserve
#check @LocalXII.Demo.no_extra
#print axioms LocalXII.Demo.no_extra
#check @LocalXII.Demo.power_law
#print axioms LocalXII.Demo.power_law
#check @LocalXII.Demo.relation_signed
#print axioms LocalXII.Demo.relation_signed
#check @LocalXII.Demo.small_moments
#print axioms LocalXII.Demo.small_moments
#check @LocalXII.Demo.twin
#print axioms LocalXII.Demo.twin
#check @LocalXII.Demo.upper_four
#print axioms LocalXII.Demo.upper_four
#check @LocalXII.Direct.Eliminate.projected
#print axioms LocalXII.Direct.Eliminate.projected
#check @LocalXII.Direct.Eliminate.restore
#print axioms LocalXII.Direct.Eliminate.restore
#check @LocalXII.Direct.Eliminate.shrink_sum
#print axioms LocalXII.Direct.Eliminate.shrink_sum
#check @LocalXII.Direct.Eliminate.solve_correct
#print axioms LocalXII.Direct.Eliminate.solve_correct
#check @LocalXII.Direct.Eliminate.steps_le
#print axioms LocalXII.Direct.Eliminate.steps_le
#check @LocalXII.Direct.actual
#print axioms LocalXII.Direct.actual
#check @LocalXII.Direct.aim_integer
#print axioms LocalXII.Direct.aim_integer
#check @LocalXII.Direct.at_site
#print axioms LocalXII.Direct.at_site
#check @LocalXII.Direct.avoid_iff
#print axioms LocalXII.Direct.avoid_iff
#check @LocalXII.Direct.binary_iff
#print axioms LocalXII.Direct.binary_iff
#check @LocalXII.Direct.closeTo_spec
#print axioms LocalXII.Direct.closeTo_spec
#check @LocalXII.Direct.compute_eq
#print axioms LocalXII.Direct.compute_eq
#check @LocalXII.Direct.computed
#print axioms LocalXII.Direct.computed
#check @LocalXII.Direct.decoded
#print axioms LocalXII.Direct.decoded
#check @LocalXII.Direct.encoded
#print axioms LocalXII.Direct.encoded
#check @LocalXII.Direct.expand_valid
#print axioms LocalXII.Direct.expand_valid
#check @LocalXII.Direct.form
#print axioms LocalXII.Direct.form
#check @LocalXII.Direct.greatest_spec
#print axioms LocalXII.Direct.greatest_spec
#check @LocalXII.Direct.hand_scaled
#print axioms LocalXII.Direct.hand_scaled
#check @LocalXII.Direct.hand_spec
#print axioms LocalXII.Direct.hand_spec
#check @LocalXII.Direct.initial_spec
#print axioms LocalXII.Direct.initial_spec
#check @LocalXII.Direct.issue_spec
#print axioms LocalXII.Direct.issue_spec
#check @LocalXII.Direct.lifted_bits
#print axioms LocalXII.Direct.lifted_bits
#check @LocalXII.Direct.logWidth_spec
#print axioms LocalXII.Direct.logWidth_spec
#check @LocalXII.Direct.multiplicity_eq
#print axioms LocalXII.Direct.multiplicity_eq
#check @LocalXII.Direct.nearest_eq
#print axioms LocalXII.Direct.nearest_eq
#check @LocalXII.Direct.nextTo_eq
#print axioms LocalXII.Direct.nextTo_eq
#check @LocalXII.Direct.normal_spec
#print axioms LocalXII.Direct.normal_spec
#check @LocalXII.Direct.output
#print axioms LocalXII.Direct.output
#check @LocalXII.Direct.pay_exact
#print axioms LocalXII.Direct.pay_exact
#check @LocalXII.Direct.pick_spec
#print axioms LocalXII.Direct.pick_spec
#check @LocalXII.Direct.prime_between
#print axioms LocalXII.Direct.prime_between
#check @LocalXII.Direct.quarter_exact
#print axioms LocalXII.Direct.quarter_exact
#check @LocalXII.Direct.readRound_eq
#print axioms LocalXII.Direct.readRound_eq
#check @LocalXII.Direct.read_one
#print axioms LocalXII.Direct.read_one
#check @LocalXII.Direct.read_target
#print axioms LocalXII.Direct.read_target
#check @LocalXII.Direct.ready
#print axioms LocalXII.Direct.ready
#check @LocalXII.Direct.room_bounds
#print axioms LocalXII.Direct.room_bounds
#check @LocalXII.Direct.scale_mod
#print axioms LocalXII.Direct.scale_mod
#check @LocalXII.Direct.scaledBy.eq
#print axioms LocalXII.Direct.scaledBy.eq
#check @LocalXII.Direct.scaledBy.hasse
#print axioms LocalXII.Direct.scaledBy.hasse
#check @LocalXII.Direct.scaledBy.of_eq
#print axioms LocalXII.Direct.scaledBy.of_eq
#check @LocalXII.Direct.select_eq
#print axioms LocalXII.Direct.select_eq
#check @LocalXII.Direct.select_spec
#print axioms LocalXII.Direct.select_spec
#check @LocalXII.Direct.single_site
#print axioms LocalXII.Direct.single_site
#check @LocalXII.Direct.size_scaled
#print axioms LocalXII.Direct.size_scaled
#check @LocalXII.Direct.solveTicket_eq
#print axioms LocalXII.Direct.solveTicket_eq
#check @LocalXII.Direct.split_four
#print axioms LocalXII.Direct.split_four
#check @LocalXII.Direct.target_spec
#print axioms LocalXII.Direct.target_spec
#check @LocalXII.Direct.ticketOf_spec
#print axioms LocalXII.Direct.ticketOf_spec
#check @LocalXII.Direct.width_ok
#print axioms LocalXII.Direct.width_ok
#check @LocalXII.Direct.written_scaled
#print axioms LocalXII.Direct.written_scaled
#check @LocalXII.Discrepancy.change
#print axioms LocalXII.Discrepancy.change
#check @LocalXII.Discrepancy.increase
#print axioms LocalXII.Discrepancy.increase
#check @LocalXII.Discrepancy.periodic
#print axioms LocalXII.Discrepancy.periodic
#check @LocalXII.Discrepancy.residue
#print axioms LocalXII.Discrepancy.residue
#check @LocalXII.Discrepancy.total
#print axioms LocalXII.Discrepancy.total
#check @LocalXII.Exactly.congr
#print axioms LocalXII.Exactly.congr
#check @LocalXII.Finish.added
#print axioms LocalXII.Finish.added
#check @LocalXII.Finish.budget
#print axioms LocalXII.Finish.budget
#check @LocalXII.Finish.layer
#print axioms LocalXII.Finish.layer
#check @LocalXII.Finish.lift_rank
#print axioms LocalXII.Finish.lift_rank
#check @LocalXII.Finish.measure
#print axioms LocalXII.Finish.measure
#check @LocalXII.Finish.offer
#print axioms LocalXII.Finish.offer
#check @LocalXII.Finish.payment
#print axioms LocalXII.Finish.payment
#check @LocalXII.Finish.share
#print axioms LocalXII.Finish.share
#check @LocalXII.Finish.shrink
#print axioms LocalXII.Finish.shrink
#check @LocalXII.Frame.adjust
#print axioms LocalXII.Frame.adjust
#check @LocalXII.Frame.of_pair
#print axioms LocalXII.Frame.of_pair
#check @LocalXII.Frame.pair
#print axioms LocalXII.Frame.pair
#check @LocalXII.Frame.unit
#print axioms LocalXII.Frame.unit
#check @LocalXII.Fringe.double
#print axioms LocalXII.Fringe.double
#check @LocalXII.Fringe.neg
#print axioms LocalXII.Fringe.neg
#check @LocalXII.Fringe.row
#print axioms LocalXII.Fringe.row
#check @LocalXII.Fringe.turn
#print axioms LocalXII.Fringe.turn
#check @LocalXII.Full.actual_slack
#print axioms LocalXII.Full.actual_slack
#check @LocalXII.Full.at_point
#print axioms LocalXII.Full.at_point
#check @LocalXII.Full.band_iff
#print axioms LocalXII.Full.band_iff
#check @LocalXII.Full.batch_cap
#print axioms LocalXII.Full.batch_cap
#check @LocalXII.Full.batch_output
#print axioms LocalXII.Full.batch_output
#check @LocalXII.Full.box_budget
#print axioms LocalXII.Full.box_budget
#check @LocalXII.Full.col_bits
#print axioms LocalXII.Full.col_bits
#check @LocalXII.Full.fits
#print axioms LocalXII.Full.fits
#check @LocalXII.Full.full_output
#print axioms LocalXII.Full.full_output
#check @LocalXII.Full.full_rows
#print axioms LocalXII.Full.full_rows
#check @LocalXII.Full.input_le
#print axioms LocalXII.Full.input_le
#check @LocalXII.Full.inv_width
#print axioms LocalXII.Full.inv_width
#check @LocalXII.Full.matrix_bits
#print axioms LocalXII.Full.matrix_bits
#check @LocalXII.Full.obtain_slack
#print axioms LocalXII.Full.obtain_slack
#check @LocalXII.Full.obtained
#print axioms LocalXII.Full.obtained
#check @LocalXII.Full.prefix_short
#print axioms LocalXII.Full.prefix_short
#check @LocalXII.Full.rhs_bits
#print axioms LocalXII.Full.rhs_bits
#check @LocalXII.Full.row_left
#print axioms LocalXII.Full.row_left
#check @LocalXII.Full.scale_short
#print axioms LocalXII.Full.scale_short
#check @LocalXII.Full.valid
#print axioms LocalXII.Full.valid
#check @LocalXII.Full.wall_iff
#print axioms LocalXII.Full.wall_iff
#check @LocalXII.Inner.StringAt.retain
#print axioms LocalXII.Inner.StringAt.retain
#check @LocalXII.Inner.allowance_one
#print axioms LocalXII.Inner.allowance_one
#check @LocalXII.Inner.allowance_pos
#print axioms LocalXII.Inner.allowance_pos
#check @LocalXII.Inner.bills
#print axioms LocalXII.Inner.bills
#check @LocalXII.Inner.block_degree
#print axioms LocalXII.Inner.block_degree
#check @LocalXII.Inner.block_enlarged
#print axioms LocalXII.Inner.block_enlarged
#check @LocalXII.Inner.block_monic
#print axioms LocalXII.Inner.block_monic
#check @LocalXII.Inner.block_room
#print axioms LocalXII.Inner.block_room
#check @LocalXII.Inner.block_small
#print axioms LocalXII.Inner.block_small
#check @LocalXII.Inner.block_top
#print axioms LocalXII.Inner.block_top
#check @LocalXII.Inner.block_units
#print axioms LocalXII.Inner.block_units
#check @LocalXII.Inner.charge
#print axioms LocalXII.Inner.charge
#check @LocalXII.Inner.constructed
#print axioms LocalXII.Inner.constructed
#check @LocalXII.Inner.constructive
#print axioms LocalXII.Inner.constructive
#check @LocalXII.Inner.covered
#print axioms LocalXII.Inner.covered
#check @LocalXII.Inner.digit_bound
#print axioms LocalXII.Inner.digit_bound
#check @LocalXII.Inner.digit_upper
#print axioms LocalXII.Inner.digit_upper
#check @LocalXII.Inner.encoded
#print axioms LocalXII.Inner.encoded
#check @LocalXII.Inner.final_pass
#print axioms LocalXII.Inner.final_pass
#check @LocalXII.Inner.first_bill
#print axioms LocalXII.Inner.first_bill
#check @LocalXII.Inner.fits
#print axioms LocalXII.Inner.fits
#check @LocalXII.Inner.input_size
#print axioms LocalXII.Inner.input_size
#check @LocalXII.Inner.length_two
#print axioms LocalXII.Inner.length_two
#check @LocalXII.Inner.log_guard
#print axioms LocalXII.Inner.log_guard
#check @LocalXII.Inner.measured
#print axioms LocalXII.Inner.measured
#check @LocalXII.Inner.measured_pass
#print axioms LocalXII.Inner.measured_pass
#check @LocalXII.Inner.one_string
#print axioms LocalXII.Inner.one_string
#check @LocalXII.Inner.output
#print axioms LocalXII.Inner.output
#check @LocalXII.Inner.paid_pos
#print axioms LocalXII.Inner.paid_pos
#check @LocalXII.Inner.paid_size
#print axioms LocalXII.Inner.paid_size
#check @LocalXII.Inner.passing
#print axioms LocalXII.Inner.passing
#check @LocalXII.Inner.poly_bound
#print axioms LocalXII.Inner.poly_bound
#check @LocalXII.Inner.positive
#print axioms LocalXII.Inner.positive
#check @LocalXII.Inner.precise
#print axioms LocalXII.Inner.precise
#check @LocalXII.Inner.preserves
#print axioms LocalXII.Inner.preserves
#check @LocalXII.Inner.price_control
#print axioms LocalXII.Inner.price_control
#check @LocalXII.Inner.short_test
#print axioms LocalXII.Inner.short_test
#check @LocalXII.Inner.some_batch
#print axioms LocalXII.Inner.some_batch
#check @LocalXII.Inner.span_small
#print axioms LocalXII.Inner.span_small
#check @LocalXII.Inner.window
#print axioms LocalXII.Inner.window
#check @LocalXII.Input.Short.add
#print axioms LocalXII.Input.Short.add
#check @LocalXII.Input.Short.small
#print axioms LocalXII.Input.Short.small
#check @LocalXII.Input.all_sites
#print axioms LocalXII.Input.all_sites
#check @LocalXII.Input.blank_frame
#print axioms LocalXII.Input.blank_frame
#check @LocalXII.Input.chosen
#print axioms LocalXII.Input.chosen
#check @LocalXII.Input.clear_debt
#print axioms LocalXII.Input.clear_debt
#check @LocalXII.Input.clear_size
#print axioms LocalXII.Input.clear_size
#check @LocalXII.Input.column_eq
#print axioms LocalXII.Input.column_eq
#check @LocalXII.Input.debt_eq
#print axioms LocalXII.Input.debt_eq
#check @LocalXII.Input.early
#print axioms LocalXII.Input.early
#check @LocalXII.Input.exists_binary
#print axioms LocalXII.Input.exists_binary
#check @LocalXII.Input.extent_le
#print axioms LocalXII.Input.extent_le
#check @LocalXII.Input.extent_pos
#print axioms LocalXII.Input.extent_pos
#check @LocalXII.Input.folded_generation
#print axioms LocalXII.Input.folded_generation
#check @LocalXII.Input.folded_values
#print axioms LocalXII.Input.folded_values
#check @LocalXII.Input.four_iff
#print axioms LocalXII.Input.four_iff
#check @LocalXII.Input.half_read
#print axioms LocalXII.Input.half_read
#check @LocalXII.Input.left_read
#print axioms LocalXII.Input.left_read
#check @LocalXII.Input.lift_sum
#print axioms LocalXII.Input.lift_sum
#check @LocalXII.Input.lifted_frame
#print axioms LocalXII.Input.lifted_frame
#check @LocalXII.Input.mix_add
#print axioms LocalXII.Input.mix_add
#check @LocalXII.Input.mix_sum
#print axioms LocalXII.Input.mix_sum
#check @LocalXII.Input.pack_zeros
#print axioms LocalXII.Input.pack_zeros
#check @LocalXII.Input.possible
#print axioms LocalXII.Input.possible
#check @LocalXII.Input.rem_add
#print axioms LocalXII.Input.rem_add
#check @LocalXII.Input.rems
#print axioms LocalXII.Input.rems
#check @LocalXII.Input.residue
#print axioms LocalXII.Input.residue
#check @LocalXII.Input.short_rem
#print axioms LocalXII.Input.short_rem
#check @LocalXII.Input.solvable
#print axioms LocalXII.Input.solvable
#check @LocalXII.Input.solve_iff
#print axioms LocalXII.Input.solve_iff
#check @LocalXII.Input.split
#print axioms LocalXII.Input.split
#check @LocalXII.Input.split_parity
#print axioms LocalXII.Input.split_parity
#check @LocalXII.Input.system_correct
#print axioms LocalXII.Input.system_correct
#check @LocalXII.Input.zscale
#print axioms LocalXII.Input.zscale
#check @LocalXII.Jump.protect
#print axioms LocalXII.Jump.protect
#check @LocalXII.Orbit.all_orders
#print axioms LocalXII.Orbit.all_orders
#check @LocalXII.Orbit.ann_inverse
#print axioms LocalXII.Orbit.ann_inverse
#check @LocalXII.Orbit.annihilates
#print axioms LocalXII.Orbit.annihilates
#check @LocalXII.Orbit.columnZ_nat
#print axioms LocalXII.Orbit.columnZ_nat
#check @LocalXII.Orbit.decreasing
#print axioms LocalXII.Orbit.decreasing
#check @LocalXII.Orbit.divides_all
#print axioms LocalXII.Orbit.divides_all
#check @LocalXII.Orbit.minimum
#print axioms LocalXII.Orbit.minimum
#check @LocalXII.Orbit.on_divisors
#print axioms LocalXII.Orbit.on_divisors
#check @LocalXII.Orbit.on_powers
#print axioms LocalXII.Orbit.on_powers
#check @LocalXII.Orbit.positive
#print axioms LocalXII.Orbit.positive
#check @LocalXII.Orbit.power_le
#print axioms LocalXII.Orbit.power_le
#check @LocalXII.Orbit.power_stable
#print axioms LocalXII.Orbit.power_stable
#check @LocalXII.Orbit.reverse_dvd
#print axioms LocalXII.Orbit.reverse_dvd
#check @LocalXII.Orbit.supported
#print axioms LocalXII.Orbit.supported
#check @LocalXII.Orbit.unit_X
#print axioms LocalXII.Orbit.unit_X
#check @LocalXII.Orbit.value
#print axioms LocalXII.Orbit.value
#check @LocalXII.Params.dom
#print axioms LocalXII.Params.dom
#check @LocalXII.Patch.add
#print axioms LocalXII.Patch.add
#check @LocalXII.Patch.flip
#print axioms LocalXII.Patch.flip
#check @LocalXII.Patch.mix
#print axioms LocalXII.Patch.mix
#check @LocalXII.Patch.slack
#print axioms LocalXII.Patch.slack
#check @LocalXII.Patch.weaken
#print axioms LocalXII.Patch.weaken
#check @LocalXII.Patch.zero
#print axioms LocalXII.Patch.zero
#check @LocalXII.Reader.accept
#print axioms LocalXII.Reader.accept
#check @LocalXII.Reader.backward_eq
#print axioms LocalXII.Reader.backward_eq
#check @LocalXII.Reader.batch_eq
#print axioms LocalXII.Reader.batch_eq
#check @LocalXII.Reader.blend_eq
#print axioms LocalXII.Reader.blend_eq
#check @LocalXII.Reader.calculate_eq
#print axioms LocalXII.Reader.calculate_eq
#check @LocalXII.Reader.center_eq
#print axioms LocalXII.Reader.center_eq
#check @LocalXII.Reader.column_eq
#print axioms LocalXII.Reader.column_eq
#check @LocalXII.Reader.complete_eq
#print axioms LocalXII.Reader.complete_eq
#check @LocalXII.Reader.correction_eq
#print axioms LocalXII.Reader.correction_eq
#check @LocalXII.Reader.den_clear
#print axioms LocalXII.Reader.den_clear
#check @LocalXII.Reader.den_pos
#print axioms LocalXII.Reader.den_pos
#check @LocalXII.Reader.den_size
#print axioms LocalXII.Reader.den_size
#check @LocalXII.Reader.digitsOf_ok
#print axioms LocalXII.Reader.digitsOf_ok
#check @LocalXII.Reader.emit_eq
#print axioms LocalXII.Reader.emit_eq
#check @LocalXII.Reader.enough
#print axioms LocalXII.Reader.enough
#check @LocalXII.Reader.entries_eq
#print axioms LocalXII.Reader.entries_eq
#check @LocalXII.Reader.evaluate_eq
#print axioms LocalXII.Reader.evaluate_eq
#check @LocalXII.Reader.fill_eq
#print axioms LocalXII.Reader.fill_eq
#check @LocalXII.Reader.finite_sum
#print axioms LocalXII.Reader.finite_sum
#check @LocalXII.Reader.for_next
#print axioms LocalXII.Reader.for_next
#check @LocalXII.Reader.frontAt_eq
#print axioms LocalXII.Reader.frontAt_eq
#check @LocalXII.Reader.full_word
#print axioms LocalXII.Reader.full_word
#check @LocalXII.Reader.given_eq
#print axioms LocalXII.Reader.given_eq
#check @LocalXII.Reader.halfAt_eq
#print axioms LocalXII.Reader.halfAt_eq
#check @LocalXII.Reader.halfSpan
#print axioms LocalXII.Reader.halfSpan
#check @LocalXII.Reader.halfTip_eq
#print axioms LocalXII.Reader.halfTip_eq
#check @LocalXII.Reader.index_eq
#print axioms LocalXII.Reader.index_eq
#check @LocalXII.Reader.initial_eq
#print axioms LocalXII.Reader.initial_eq
#check @LocalXII.Reader.inverse_eq
#print axioms LocalXII.Reader.inverse_eq
#check @LocalXII.Reader.liftAt_eq
#print axioms LocalXII.Reader.liftAt_eq
#check @LocalXII.Reader.lookup_eq
#print axioms LocalXII.Reader.lookup_eq
#check @LocalXII.Reader.make_eq
#print axioms LocalXII.Reader.make_eq
#check @LocalXII.Reader.minusCenter_eq
#print axioms LocalXII.Reader.minusCenter_eq
#check @LocalXII.Reader.money
#print axioms LocalXII.Reader.money
#check @LocalXII.Reader.partD
#print axioms LocalXII.Reader.partD
#check @LocalXII.Reader.partD_inner
#print axioms LocalXII.Reader.partD_inner
#check @LocalXII.Reader.partE
#print axioms LocalXII.Reader.partE
#check @LocalXII.Reader.perOrder
#print axioms LocalXII.Reader.perOrder
#check @LocalXII.Reader.plan_eq
#print axioms LocalXII.Reader.plan_eq
#check @LocalXII.Reader.power_eq
#print axioms LocalXII.Reader.power_eq
#check @LocalXII.Reader.prefixAt_eq
#print axioms LocalXII.Reader.prefixAt_eq
#check @LocalXII.Reader.previousZ_eq
#print axioms LocalXII.Reader.previousZ_eq
#check @LocalXII.Reader.rational_site
#print axioms LocalXII.Reader.rational_site
#check @LocalXII.Reader.rationals_eq
#print axioms LocalXII.Reader.rationals_eq
#check @LocalXII.Reader.rejected
#print axioms LocalXII.Reader.rejected
#check @LocalXII.Reader.reserved_eq
#print axioms LocalXII.Reader.reserved_eq
#check @LocalXII.Reader.run_eq
#print axioms LocalXII.Reader.run_eq
#check @LocalXII.Reader.scales_null
#print axioms LocalXII.Reader.scales_null
#check @LocalXII.Reader.second_eq
#print axioms LocalXII.Reader.second_eq
#check @LocalXII.Reader.shield_valid
#print axioms LocalXII.Reader.shield_valid
#check @LocalXII.Reader.site_eq
#print axioms LocalXII.Reader.site_eq
#check @LocalXII.Reader.solve_eq
#print axioms LocalXII.Reader.solve_eq
#check @LocalXII.Reader.span_eq
#print axioms LocalXII.Reader.span_eq
#check @LocalXII.Reader.stored_gap
#print axioms LocalXII.Reader.stored_gap
#check @LocalXII.Reader.system_eq
#print axioms LocalXII.Reader.system_eq
#check @LocalXII.Reader.three
#print axioms LocalXII.Reader.three
#check @LocalXII.Reader.top_eq
#print axioms LocalXII.Reader.top_eq
#check @LocalXII.Reader.uniform
#print axioms LocalXII.Reader.uniform
#check @LocalXII.Reader.valid
#print axioms LocalXII.Reader.valid
#check @LocalXII.Reader.visit_eq
#print axioms LocalXII.Reader.visit_eq
#check @LocalXII.Realized.all_input
#print axioms LocalXII.Realized.all_input
#check @LocalXII.Realized.increase
#print axioms LocalXII.Realized.increase
#check @LocalXII.Realized.jets
#print axioms LocalXII.Realized.jets
#check @LocalXII.Requests.basic
#print axioms LocalXII.Requests.basic
#check @LocalXII.Requests.batch_invoice
#print axioms LocalXII.Requests.batch_invoice
#check @LocalXII.Requests.column_pay
#print axioms LocalXII.Requests.column_pay
#check @LocalXII.Requests.combined
#print axioms LocalXII.Requests.combined
#check @LocalXII.Requests.degree_bound
#print axioms LocalXII.Requests.degree_bound
#check @LocalXII.Requests.design_size
#print axioms LocalXII.Requests.design_size
#check @LocalXII.Requests.det_length
#print axioms LocalXII.Requests.det_length
#check @LocalXII.Requests.entry_price
#print axioms LocalXII.Requests.entry_price
#check @LocalXII.Requests.extension_price
#print axioms LocalXII.Requests.extension_price
#check @LocalXII.Requests.framing
#print axioms LocalXII.Requests.framing
#check @LocalXII.Requests.full_solve
#print axioms LocalXII.Requests.full_solve
#check @LocalXII.Requests.identity_bound
#print axioms LocalXII.Requests.identity_bound
#check @LocalXII.Requests.invoice
#print axioms LocalXII.Requests.invoice
#check @LocalXII.Requests.list_sum
#print axioms LocalXII.Requests.list_sum
#check @LocalXII.Requests.loose_size
#print axioms LocalXII.Requests.loose_size
#check @LocalXII.Requests.lp_length
#print axioms LocalXII.Requests.lp_length
#check @LocalXII.Requests.one_budget
#print axioms LocalXII.Requests.one_budget
#check @LocalXII.Requests.one_matrix
#print axioms LocalXII.Requests.one_matrix
#check @LocalXII.Requests.pair_invoice
#print axioms LocalXII.Requests.pair_invoice
#check @LocalXII.Requests.part_d
#print axioms LocalXII.Requests.part_d
#check @LocalXII.Requests.part_d_total
#print axioms LocalXII.Requests.part_d_total
#check @LocalXII.Requests.part_e
#print axioms LocalXII.Requests.part_e
#check @LocalXII.Requests.part_e_total
#print axioms LocalXII.Requests.part_e_total
#check @LocalXII.Requests.price_solve
#print axioms LocalXII.Requests.price_solve
#check @LocalXII.Requests.price_suite
#print axioms LocalXII.Requests.price_suite
#check @LocalXII.Requests.priced
#print axioms LocalXII.Requests.priced
#check @LocalXII.Requests.reserve
#print axioms LocalXII.Requests.reserve
#check @LocalXII.Requests.rhs_size
#print axioms LocalXII.Requests.rhs_size
#check @LocalXII.Requests.scalar_encoded
#print axioms LocalXII.Requests.scalar_encoded
#check @LocalXII.Requests.scalar_small
#print axioms LocalXII.Requests.scalar_small
#check @LocalXII.Requests.sign_cost
#print axioms LocalXII.Requests.sign_cost
#check @LocalXII.Requests.site_cost
#print axioms LocalXII.Requests.site_cost
#check @LocalXII.Requests.site_invoice
#print axioms LocalXII.Requests.site_invoice
#check @LocalXII.Requests.size_before
#print axioms LocalXII.Requests.size_before
#check @LocalXII.Requests.sizes
#print axioms LocalXII.Requests.sizes
#check @LocalXII.Requests.square_add
#print axioms LocalXII.Requests.square_add
#check @LocalXII.Requests.stage_base
#print axioms LocalXII.Requests.stage_base
#check @LocalXII.Requests.two_budget
#print axioms LocalXII.Requests.two_budget
#check @LocalXII.Requests.wide_degree
#print axioms LocalXII.Requests.wide_degree
#check @LocalXII.Resources.HasLength.twice
#print axioms LocalXII.Resources.HasLength.twice
#check @LocalXII.Resources.Measured.work
#print axioms LocalXII.Resources.Measured.work
#check @LocalXII.Resources.PairLedger.mono
#print axioms LocalXII.Resources.PairLedger.mono
#check @LocalXII.Resources.Poly.amps
#print axioms LocalXII.Resources.Poly.amps
#check @LocalXII.Resources.Poly.bands
#print axioms LocalXII.Resources.Poly.bands
#check @LocalXII.Resources.Poly.base
#print axioms LocalXII.Resources.Poly.base
#check @LocalXII.Resources.Poly.bigD
#print axioms LocalXII.Resources.Poly.bigD
#check @LocalXII.Resources.Poly.border
#print axioms LocalXII.Resources.Poly.border
#check @LocalXII.Resources.Poly.decoder
#print axioms LocalXII.Resources.Poly.decoder
#check @LocalXII.Resources.Poly.design
#print axioms LocalXII.Resources.Poly.design
#check @LocalXII.Resources.Poly.draws
#print axioms LocalXII.Resources.Poly.draws
#check @LocalXII.Resources.Poly.final
#print axioms LocalXII.Resources.Poly.final
#check @LocalXII.Resources.Poly.gcd
#print axioms LocalXII.Resources.Poly.gcd
#check @LocalXII.Resources.Poly.hissing
#print axioms LocalXII.Resources.Poly.hissing
#check @LocalXII.Resources.Poly.initial
#print axioms LocalXII.Resources.Poly.initial
#check @LocalXII.Resources.Poly.inks
#print axioms LocalXII.Resources.Poly.inks
#check @LocalXII.Resources.Poly.interim
#print axioms LocalXII.Resources.Poly.interim
#check @LocalXII.Resources.Poly.last
#print axioms LocalXII.Resources.Poly.last
#check @LocalXII.Resources.Poly.later
#print axioms LocalXII.Resources.Poly.later
#check @LocalXII.Resources.Poly.length
#print axioms LocalXII.Resources.Poly.length
#check @LocalXII.Resources.Poly.linear
#print axioms LocalXII.Resources.Poly.linear
#check @LocalXII.Resources.Poly.log
#print axioms LocalXII.Resources.Poly.log
#check @LocalXII.Resources.Poly.lp
#print axioms LocalXII.Resources.Poly.lp
#check @LocalXII.Resources.Poly.matrix
#print axioms LocalXII.Resources.Poly.matrix
#check @LocalXII.Resources.Poly.minor
#print axioms LocalXII.Resources.Poly.minor
#check @LocalXII.Resources.Poly.output
#print axioms LocalXII.Resources.Poly.output
#check @LocalXII.Resources.Poly.page
#print axioms LocalXII.Resources.Poly.page
#check @LocalXII.Resources.Poly.pair
#print axioms LocalXII.Resources.Poly.pair
#check @LocalXII.Resources.Poly.parts
#print axioms LocalXII.Resources.Poly.parts
#check @LocalXII.Resources.Poly.peak
#print axioms LocalXII.Resources.Poly.peak
#check @LocalXII.Resources.Poly.perSite
#print axioms LocalXII.Resources.Poly.perSite
#check @LocalXII.Resources.Poly.phases
#print axioms LocalXII.Resources.Poly.phases
#check @LocalXII.Resources.Poly.plans
#print axioms LocalXII.Resources.Poly.plans
#check @LocalXII.Resources.Poly.plus
#print axioms LocalXII.Resources.Poly.plus
#check @LocalXII.Resources.Poly.queries
#print axioms LocalXII.Resources.Poly.queries
#check @LocalXII.Resources.Poly.raise
#print axioms LocalXII.Resources.Poly.raise
#check @LocalXII.Resources.Poly.read
#print axioms LocalXII.Resources.Poly.read
#check @LocalXII.Resources.Poly.records
#print axioms LocalXII.Resources.Poly.records
#check @LocalXII.Resources.Poly.rhs
#print axioms LocalXII.Resources.Poly.rhs
#check @LocalXII.Resources.Poly.rooms
#print axioms LocalXII.Resources.Poly.rooms
#check @LocalXII.Resources.Poly.search
#print axioms LocalXII.Resources.Poly.search
#check @LocalXII.Resources.Poly.shift
#print axioms LocalXII.Resources.Poly.shift
#check @LocalXII.Resources.Poly.slopes
#print axioms LocalXII.Resources.Poly.slopes
#check @LocalXII.Resources.Poly.smaller
#print axioms LocalXII.Resources.Poly.smaller
#check @LocalXII.Resources.Poly.stencilWidth
#print axioms LocalXII.Resources.Poly.stencilWidth
#check @LocalXII.Resources.Poly.storage
#print axioms LocalXII.Resources.Poly.storage
#check @LocalXII.Resources.Poly.table
#print axioms LocalXII.Resources.Poly.table
#check @LocalXII.Resources.Poly.ticket
#print axioms LocalXII.Resources.Poly.ticket
#check @LocalXII.Resources.Poly.times
#print axioms LocalXII.Resources.Poly.times
#check @LocalXII.Resources.Poly.token
#print axioms LocalXII.Resources.Poly.token
#check @LocalXII.Resources.Poly.widths
#print axioms LocalXII.Resources.Poly.widths
#check @LocalXII.Resources.advice_base
#print axioms LocalXII.Resources.advice_base
#check @LocalXII.Resources.advice_cost
#print axioms LocalXII.Resources.advice_cost
#check @LocalXII.Resources.all_read
#print axioms LocalXII.Resources.all_read
#check @LocalXII.Resources.block_le
#print axioms LocalXII.Resources.block_le
#check @LocalXII.Resources.digits_log
#print axioms LocalXII.Resources.digits_log
#check @LocalXII.Resources.direct_uniform
#print axioms LocalXII.Resources.direct_uniform
#check @LocalXII.Resources.double_uniform
#print axioms LocalXII.Resources.double_uniform
#check @LocalXII.Resources.doubled
#print axioms LocalXII.Resources.doubled
#check @LocalXII.Resources.field
#print axioms LocalXII.Resources.field
#check @LocalXII.Resources.fix
#print axioms LocalXII.Resources.fix
#check @LocalXII.Resources.generated_bound
#print axioms LocalXII.Resources.generated_bound
#check @LocalXII.Resources.generated_progression
#print axioms LocalXII.Resources.generated_progression
#check @LocalXII.Resources.generated_slow
#print axioms LocalXII.Resources.generated_slow
#check @LocalXII.Resources.grows
#print axioms LocalXII.Resources.grows
#check @LocalXII.Resources.include_table
#print axioms LocalXII.Resources.include_table
#check @LocalXII.Resources.log_digits
#print axioms LocalXII.Resources.log_digits
#check @LocalXII.Resources.measured
#print axioms LocalXII.Resources.measured
#check @LocalXII.Resources.one_bound
#print axioms LocalXII.Resources.one_bound
#check @LocalXII.Resources.one_read
#print axioms LocalXII.Resources.one_read
#check @LocalXII.Resources.pair_proof
#print axioms LocalXII.Resources.pair_proof
#check @LocalXII.Resources.pair_scaled
#print axioms LocalXII.Resources.pair_scaled
#check @LocalXII.Resources.prior_cost
#print axioms LocalXII.Resources.prior_cost
#check @LocalXII.Resources.progression_cost
#print axioms LocalXII.Resources.progression_cost
#check @LocalXII.Resources.shrink
#print axioms LocalXII.Resources.shrink
#check @LocalXII.Resources.single_uniform
#print axioms LocalXII.Resources.single_uniform
#check @LocalXII.Resources.slow_cost
#print axioms LocalXII.Resources.slow_cost
#check @LocalXII.Resources.tiny
#print axioms LocalXII.Resources.tiny
#check @LocalXII.Resources.two_bound
#print axioms LocalXII.Resources.two_bound
#check @LocalXII.Resources.uniform_bits
#print axioms LocalXII.Resources.uniform_bits
#check @LocalXII.Resources.uniform_cost
#print axioms LocalXII.Resources.uniform_cost
#check @LocalXII.Resources.uniform_tiny
#print axioms LocalXII.Resources.uniform_tiny
#check @LocalXII.Resources.van_pos
#print axioms LocalXII.Resources.van_pos
#check @LocalXII.Resources.work_le
#print axioms LocalXII.Resources.work_le
#check @LocalXII.Sampling.Turn.budget
#print axioms LocalXII.Sampling.Turn.budget
#check @LocalXII.Sampling.Turn.extract
#print axioms LocalXII.Sampling.Turn.extract
#check @LocalXII.Sampling.Turn.samples
#print axioms LocalXII.Sampling.Turn.samples
#check @LocalXII.Sampling.Turn.variation
#print axioms LocalXII.Sampling.Turn.variation
#check @LocalXII.Sampling.adjacent
#print axioms LocalXII.Sampling.adjacent
#check @LocalXII.Sampling.anchors
#print axioms LocalXII.Sampling.anchors
#check @LocalXII.Sampling.averaged
#print axioms LocalXII.Sampling.averaged
#check @LocalXII.Sampling.change_at
#print axioms LocalXII.Sampling.change_at
#check @LocalXII.Sampling.column_expansion
#print axioms LocalXII.Sampling.column_expansion
#check @LocalXII.Sampling.compressed
#print axioms LocalXII.Sampling.compressed
#check @LocalXII.Sampling.coordinates
#print axioms LocalXII.Sampling.coordinates
#check @LocalXII.Sampling.cut_nodes
#print axioms LocalXII.Sampling.cut_nodes
#check @LocalXII.Sampling.description
#print axioms LocalXII.Sampling.description
#check @LocalXII.Sampling.difference
#print axioms LocalXII.Sampling.difference
#check @LocalXII.Sampling.dual_estimate
#print axioms LocalXII.Sampling.dual_estimate
#check @LocalXII.Sampling.enough
#print axioms LocalXII.Sampling.enough
#check @LocalXII.Sampling.expand_form
#print axioms LocalXII.Sampling.expand_form
#check @LocalXII.Sampling.extremes
#print axioms LocalXII.Sampling.extremes
#check @LocalXII.Sampling.fits
#print axioms LocalXII.Sampling.fits
#check @LocalXII.Sampling.frame
#print axioms LocalXII.Sampling.frame
#check @LocalXII.Sampling.from_dual
#print axioms LocalXII.Sampling.from_dual
#check @LocalXII.Sampling.from_pairs
#print axioms LocalXII.Sampling.from_pairs
#check @LocalXII.Sampling.interpolate
#print axioms LocalXII.Sampling.interpolate
#check @LocalXII.Sampling.isolate
#print axioms LocalXII.Sampling.isolate
#check @LocalXII.Sampling.last_room
#print axioms LocalXII.Sampling.last_room
#check @LocalXII.Sampling.last_size
#print axioms LocalXII.Sampling.last_size
#check @LocalXII.Sampling.left
#print axioms LocalXII.Sampling.left
#check @LocalXII.Sampling.linear_at
#print axioms LocalXII.Sampling.linear_at
#check @LocalXII.Sampling.linear_kill
#print axioms LocalXII.Sampling.linear_kill
#check @LocalXII.Sampling.literal
#print axioms LocalXII.Sampling.literal
#check @LocalXII.Sampling.make_packet
#print axioms LocalXII.Sampling.make_packet
#check @LocalXII.Sampling.mass_at
#print axioms LocalXII.Sampling.mass_at
#check @LocalXII.Sampling.mass_compact
#print axioms LocalXII.Sampling.mass_compact
#check @LocalXII.Sampling.mass_convex
#print axioms LocalXII.Sampling.mass_convex
#check @LocalXII.Sampling.node_bound
#print axioms LocalXII.Sampling.node_bound
#check @LocalXII.Sampling.node_injective
#print axioms LocalXII.Sampling.node_injective
#check @LocalXII.Sampling.on_basis
#print axioms LocalXII.Sampling.on_basis
#check @LocalXII.Sampling.origin
#print axioms LocalXII.Sampling.origin
#check @LocalXII.Sampling.overlap
#print axioms LocalXII.Sampling.overlap
#check @LocalXII.Sampling.piece_degree
#print axioms LocalXII.Sampling.piece_degree
#check @LocalXII.Sampling.piece_order
#print axioms LocalXII.Sampling.piece_order
#check @LocalXII.Sampling.price
#print axioms LocalXII.Sampling.price
#check @LocalXII.Sampling.price_at
#print axioms LocalXII.Sampling.price_at
#check @LocalXII.Sampling.product_cost
#print axioms LocalXII.Sampling.product_cost
#check @LocalXII.Sampling.reduce
#print axioms LocalXII.Sampling.reduce
#check @LocalXII.Sampling.repay
#print axioms LocalXII.Sampling.repay
#check @LocalXII.Sampling.represent
#print axioms LocalXII.Sampling.represent
#check @LocalXII.Sampling.right
#print axioms LocalXII.Sampling.right
#check @LocalXII.Sampling.roster_root
#print axioms LocalXII.Sampling.roster_root
#check @LocalXII.Sampling.roster_size
#print axioms LocalXII.Sampling.roster_size
#check @LocalXII.Sampling.roster_turn
#print axioms LocalXII.Sampling.roster_turn
#check @LocalXII.Sampling.rows
#print axioms LocalXII.Sampling.rows
#check @LocalXII.Sampling.sampled
#print axioms LocalXII.Sampling.sampled
#check @LocalXII.Sampling.shape_eval
#print axioms LocalXII.Sampling.shape_eval
#check @LocalXII.Sampling.shape_one
#print axioms LocalXII.Sampling.shape_one
#check @LocalXII.Sampling.shape_size
#print axioms LocalXII.Sampling.shape_size
#check @LocalXII.Sampling.shape_zero
#print axioms LocalXII.Sampling.shape_zero
#check @LocalXII.Sampling.short_ratio
#print axioms LocalXII.Sampling.short_ratio
#check @LocalXII.Sampling.side
#print axioms LocalXII.Sampling.side
#check @LocalXII.Sampling.sizes
#print axioms LocalXII.Sampling.sizes
#check @LocalXII.Sampling.slope_pos
#print axioms LocalXII.Sampling.slope_pos
#check @LocalXII.Sampling.slope_price
#print axioms LocalXII.Sampling.slope_price
#check @LocalXII.Sampling.small_ratio
#print axioms LocalXII.Sampling.small_ratio
#check @LocalXII.Sampling.sparse_cost
#print axioms LocalXII.Sampling.sparse_cost
#check @LocalXII.Sampling.split
#print axioms LocalXII.Sampling.split
#check @LocalXII.Sampling.spread_at
#print axioms LocalXII.Sampling.spread_at
#check @LocalXII.Sampling.spread_cost
#print axioms LocalXII.Sampling.spread_cost
#check @LocalXII.Sampling.squares
#print axioms LocalXII.Sampling.squares
#check @LocalXII.Sampling.stride_pos
#print axioms LocalXII.Sampling.stride_pos
#check @LocalXII.Sampling.telescope
#print axioms LocalXII.Sampling.telescope
#check @LocalXII.Sampling.terminal
#print axioms LocalXII.Sampling.terminal
#check @LocalXII.Sampling.tight_grid
#print axioms LocalXII.Sampling.tight_grid
#check @LocalXII.Sampling.tight_total
#print axioms LocalXII.Sampling.tight_total
#check @LocalXII.Sampling.tight_window
#print axioms LocalXII.Sampling.tight_window
#check @LocalXII.Sampling.tiles
#print axioms LocalXII.Sampling.tiles
#check @LocalXII.Sampling.times_size
#print axioms LocalXII.Sampling.times_size
#check @LocalXII.Sampling.top_iff
#print axioms LocalXII.Sampling.top_iff
#check @LocalXII.Sampling.unshifted
#print axioms LocalXII.Sampling.unshifted
#check @LocalXII.Sampling.upper_slope
#print axioms LocalXII.Sampling.upper_slope
#check @LocalXII.Sampling.wide
#print axioms LocalXII.Sampling.wide
#check @LocalXII.Schedule.Record.budget
#print axioms LocalXII.Schedule.Record.budget
#check @LocalXII.Schedule.Record.compact
#print axioms LocalXII.Schedule.Record.compact
#check @LocalXII.Schedule.Record.correct
#print axioms LocalXII.Schedule.Record.correct
#check @LocalXII.Schedule.Record.steps
#print axioms LocalXII.Schedule.Record.steps
#check @LocalXII.Schedule.Small.fits
#print axioms LocalXII.Schedule.Small.fits
#check @LocalXII.Schedule.advance
#print axioms LocalXII.Schedule.advance
#check @LocalXII.Schedule.apply_choice
#print axioms LocalXII.Schedule.apply_choice
#check @LocalXII.Schedule.apply_plan
#print axioms LocalXII.Schedule.apply_plan
#check @LocalXII.Schedule.certify
#print axioms LocalXII.Schedule.certify
#check @LocalXII.Schedule.certify_change
#print axioms LocalXII.Schedule.certify_change
#check @LocalXII.Schedule.combine
#print axioms LocalXII.Schedule.combine
#check @LocalXII.Schedule.first_mix
#print axioms LocalXII.Schedule.first_mix
#check @LocalXII.Schedule.first_short
#print axioms LocalXII.Schedule.first_short
#check @LocalXII.Schedule.front_eq
#print axioms LocalXII.Schedule.front_eq
#check @LocalXII.Schedule.halfRead_eq
#print axioms LocalXII.Schedule.halfRead_eq
#check @LocalXII.Schedule.input_eq
#print axioms LocalXII.Schedule.input_eq
#check @LocalXII.Schedule.issue_exists
#print axioms LocalXII.Schedule.issue_exists
#check @LocalXII.Schedule.issued_correct
#print axioms LocalXII.Schedule.issued_correct
#check @LocalXII.Schedule.left_prefix
#print axioms LocalXII.Schedule.left_prefix
#check @LocalXII.Schedule.local_explicit
#print axioms LocalXII.Schedule.local_explicit
#check @LocalXII.Schedule.on_range
#print axioms LocalXII.Schedule.on_range
#check @LocalXII.Schedule.plan_exists
#print axioms LocalXII.Schedule.plan_exists
#check @LocalXII.Schedule.planner_exists
#print axioms LocalXII.Schedule.planner_exists
#check @LocalXII.Schedule.readList_eq
#print axioms LocalXII.Schedule.readList_eq
#check @LocalXII.Schedule.readback
#print axioms LocalXII.Schedule.readback
#check @LocalXII.Schedule.record_exists
#print axioms LocalXII.Schedule.record_exists
#check @LocalXII.Schedule.reply_word
#print axioms LocalXII.Schedule.reply_word
#check @LocalXII.Schedule.rounds
#print axioms LocalXII.Schedule.rounds
#check @LocalXII.Schedule.same_cuts
#print axioms LocalXII.Schedule.same_cuts
#check @LocalXII.Schedule.same_gap
#print axioms LocalXII.Schedule.same_gap
#check @LocalXII.Schedule.same_top
#print axioms LocalXII.Schedule.same_top
#check @LocalXII.Schedule.short_change
#print axioms LocalXII.Schedule.short_change
#check @LocalXII.Schedule.storedR_eq
#print axioms LocalXII.Schedule.storedR_eq
#check @LocalXII.Schedule.storedZ_eq
#print axioms LocalXII.Schedule.storedZ_eq
#check @LocalXII.Schedule.ticket_value
#print axioms LocalXII.Schedule.ticket_value
#check @LocalXII.Schedule.tickets
#print axioms LocalXII.Schedule.tickets
#check @LocalXII.Schedule.tip_value
#print axioms LocalXII.Schedule.tip_value
#check @LocalXII.Sizes.posWidth
#print axioms LocalXII.Sizes.posWidth
#check @LocalXII.Sizes.rank
#print axioms LocalXII.Sizes.rank
#check @LocalXII.Slack.frame
#print axioms LocalXII.Slack.frame
#check @LocalXII.Spec.B_one
#print axioms LocalXII.Spec.B_one
#check @LocalXII.Spec.Decoder.accepts
#print axioms LocalXII.Spec.Decoder.accepts
#check @LocalXII.Spec.Decoder.at_code
#print axioms LocalXII.Spec.Decoder.at_code
#check @LocalXII.Spec.Decoder.build_eq
#print axioms LocalXII.Spec.Decoder.build_eq
#check @LocalXII.Spec.Decoder.fit
#print axioms LocalXII.Spec.Decoder.fit
#check @LocalXII.Spec.Decoder.parse
#print axioms LocalXII.Spec.Decoder.parse
#check @LocalXII.Spec.Decoder.rankSearch_eq
#print axioms LocalXII.Spec.Decoder.rankSearch_eq
#check @LocalXII.Spec.Decoder.read
#print axioms LocalXII.Spec.Decoder.read
#check @LocalXII.Spec.Decoder.read_off
#print axioms LocalXII.Spec.Decoder.read_off
#check @LocalXII.Spec.Decoder.signed_code
#print axioms LocalXII.Spec.Decoder.signed_code
#check @LocalXII.Spec.Decoder.table_eq
#print axioms LocalXII.Spec.Decoder.table_eq
#check @LocalXII.Spec.Decoder.work_le
#print axioms LocalXII.Spec.Decoder.work_le
#check @LocalXII.Spec.D₀_bound
#print axioms LocalXII.Spec.D₀_bound
#check @LocalXII.Spec.D₀_cover
#print axioms LocalXII.Spec.D₀_cover
#check @LocalXII.Spec.D₀_two
#print axioms LocalXII.Spec.D₀_two
#check @LocalXII.Spec.FirstStep.slack
#print axioms LocalXII.Spec.FirstStep.slack
#check @LocalXII.Spec.K_large
#print axioms LocalXII.Spec.K_large
#check @LocalXII.Spec.K_le_D₀
#print axioms LocalXII.Spec.K_le_D₀
#check @LocalXII.Spec.K_pos
#print axioms LocalXII.Spec.K_pos
#check @LocalXII.Spec.Relation.normal
#print axioms LocalXII.Spec.Relation.normal
#check @LocalXII.Spec.Relation.trim
#print axioms LocalXII.Spec.Relation.trim
#check @LocalXII.Spec.T_pos
#print axioms LocalXII.Spec.T_pos
#check @LocalXII.Spec.Z_max
#print axioms LocalXII.Spec.Z_max
#check @LocalXII.Spec.Z_one
#print axioms LocalXII.Spec.Z_one
#check @LocalXII.Spec.absent
#print axioms LocalXII.Spec.absent
#check @LocalXII.Spec.absorb
#print axioms LocalXII.Spec.absorb
#check @LocalXII.Spec.advice_bits
#print axioms LocalXII.Spec.advice_bits
#check @LocalXII.Spec.advice_coarse
#print axioms LocalXII.Spec.advice_coarse
#check @LocalXII.Spec.advice_for_all
#print axioms LocalXII.Spec.advice_for_all
#check @LocalXII.Spec.advice_plan
#print axioms LocalXII.Spec.advice_plan
#check @LocalXII.Spec.advice_room
#print axioms LocalXII.Spec.advice_room
#check @LocalXII.Spec.along_eq
#print axioms LocalXII.Spec.along_eq
#check @LocalXII.Spec.along_top
#print axioms LocalXII.Spec.along_top
#check @LocalXII.Spec.alternating_degree
#print axioms LocalXII.Spec.alternating_degree
#check @LocalXII.Spec.alternating_order
#print axioms LocalXII.Spec.alternating_order
#check @LocalXII.Spec.amount_bound
#print axioms LocalXII.Spec.amount_bound
#check @LocalXII.Spec.amount_eq
#print axioms LocalXII.Spec.amount_eq
#check @LocalXII.Spec.at_one_price
#print axioms LocalXII.Spec.at_one_price
#check @LocalXII.Spec.b_act
#print axioms LocalXII.Spec.b_act
#check @LocalXII.Spec.b_bound
#print axioms LocalXII.Spec.b_bound
#check @LocalXII.Spec.b_even
#print axioms LocalXII.Spec.b_even
#check @LocalXII.Spec.b_next
#print axioms LocalXII.Spec.b_next
#check @LocalXII.Spec.b_non
#print axioms LocalXII.Spec.b_non
#check @LocalXII.Spec.b_odd
#print axioms LocalXII.Spec.b_odd
#check @LocalXII.Spec.b_one
#print axioms LocalXII.Spec.b_one
#check @LocalXII.Spec.b_pp
#print axioms LocalXII.Spec.b_pp
#check @LocalXII.Spec.b_size
#print axioms LocalXII.Spec.b_size
#check @LocalXII.Spec.binary_frame
#print axioms LocalXII.Spec.binary_frame
#check @LocalXII.Spec.binary_limit
#print axioms LocalXII.Spec.binary_limit
#check @LocalXII.Spec.binary_target
#print axioms LocalXII.Spec.binary_target
#check @LocalXII.Spec.both
#print axioms LocalXII.Spec.both
#check @LocalXII.Spec.central_bound
#print axioms LocalXII.Spec.central_bound
#check @LocalXII.Spec.clear
#print axioms LocalXII.Spec.clear
#check @LocalXII.Spec.code_inj
#print axioms LocalXII.Spec.code_inj
#check @LocalXII.Spec.code_lt
#print axioms LocalXII.Spec.code_lt
#check @LocalXII.Spec.collision_bins
#print axioms LocalXII.Spec.collision_bins
#check @LocalXII.Spec.common_small
#print axioms LocalXII.Spec.common_small
#check @LocalXII.Spec.comparison_size
#print axioms LocalXII.Spec.comparison_size
#check @LocalXII.Spec.coprime_pp
#print axioms LocalXII.Spec.coprime_pp
#check @LocalXII.Spec.cost_identity
#print axioms LocalXII.Spec.cost_identity
#check @LocalXII.Spec.cost_one
#print axioms LocalXII.Spec.cost_one
#check @LocalXII.Spec.cost_other
#print axioms LocalXII.Spec.cost_other
#check @LocalXII.Spec.cost_prime
#print axioms LocalXII.Spec.cost_prime
#check @LocalXII.Spec.covered
#print axioms LocalXII.Spec.covered
#check @LocalXII.Spec.covered_by
#print axioms LocalXII.Spec.covered_by
#check @LocalXII.Spec.cross_ceiling
#print axioms LocalXII.Spec.cross_ceiling
#check @LocalXII.Spec.cross_flat
#print axioms LocalXII.Spec.cross_flat
#check @LocalXII.Spec.cut_break
#print axioms LocalXII.Spec.cut_break
#check @LocalXII.Spec.cut_decided
#print axioms LocalXII.Spec.cut_decided
#check @LocalXII.Spec.cut_first
#print axioms LocalXII.Spec.cut_first
#check @LocalXII.Spec.cut_pos
#print axioms LocalXII.Spec.cut_pos
#check @LocalXII.Spec.deployed
#print axioms LocalXII.Spec.deployed
#check @LocalXII.Spec.diff_two
#print axioms LocalXII.Spec.diff_two
#check @LocalXII.Spec.different
#print axioms LocalXII.Spec.different
#check @LocalXII.Spec.digits_le
#print axioms LocalXII.Spec.digits_le
#check @LocalXII.Spec.digits_lt
#print axioms LocalXII.Spec.digits_lt
#check @LocalXII.Spec.digits_pos
#print axioms LocalXII.Spec.digits_pos
#check @LocalXII.Spec.dominates
#print axioms LocalXII.Spec.dominates
#check @LocalXII.Spec.dyad_force
#print axioms LocalXII.Spec.dyad_force
#check @LocalXII.Spec.dyad_iff
#print axioms LocalXII.Spec.dyad_iff
#check @LocalXII.Spec.dyad_reduce
#print axioms LocalXII.Spec.dyad_reduce
#check @LocalXII.Spec.dyadic_room
#print axioms LocalXII.Spec.dyadic_room
#check @LocalXII.Spec.dyadic_size
#print axioms LocalXII.Spec.dyadic_size
#check @LocalXII.Spec.dyadic_small
#print axioms LocalXII.Spec.dyadic_small
#check @LocalXII.Spec.enclosed
#print axioms LocalXII.Spec.enclosed
#check @LocalXII.Spec.encode
#print axioms LocalXII.Spec.encode
#check @LocalXII.Spec.enough_pairs
#print axioms LocalXII.Spec.enough_pairs
#check @LocalXII.Spec.even_n
#print axioms LocalXII.Spec.even_n
#check @LocalXII.Spec.even_pp
#print axioms LocalXII.Spec.even_pp
#check @LocalXII.Spec.expansion
#print axioms LocalXII.Spec.expansion
#check @LocalXII.Spec.fee
#print axioms LocalXII.Spec.fee
#check @LocalXII.Spec.fee_majorant
#print axioms LocalXII.Spec.fee_majorant
#check @LocalXII.Spec.feedback_eq
#print axioms LocalXII.Spec.feedback_eq
#check @LocalXII.Spec.finite_raw
#print axioms LocalXII.Spec.finite_raw
#check @LocalXII.Spec.finite_signs
#print axioms LocalXII.Spec.finite_signs
#check @LocalXII.Spec.first_harmonic
#print axioms LocalXII.Spec.first_harmonic
#check @LocalXII.Spec.first_offer
#print axioms LocalXII.Spec.first_offer
#check @LocalXII.Spec.first_price
#print axioms LocalXII.Spec.first_price
#check @LocalXII.Spec.first_stage
#print axioms LocalXII.Spec.first_stage
#check @LocalXII.Spec.fixed_lower
#print axioms LocalXII.Spec.fixed_lower
#check @LocalXII.Spec.fixed_margin
#print axioms LocalXII.Spec.fixed_margin
#check @LocalXII.Spec.fixed_max
#print axioms LocalXII.Spec.fixed_max
#check @LocalXII.Spec.fixed_missing
#print axioms LocalXII.Spec.fixed_missing
#check @LocalXII.Spec.fixed_odd
#print axioms LocalXII.Spec.fixed_odd
#check @LocalXII.Spec.floor_decided
#print axioms LocalXII.Spec.floor_decided
#check @LocalXII.Spec.floor_le
#print axioms LocalXII.Spec.floor_le
#check @LocalXII.Spec.floor_one
#print axioms LocalXII.Spec.floor_one
#check @LocalXII.Spec.floor_pred
#print axioms LocalXII.Spec.floor_pred
#check @LocalXII.Spec.follow
#print axioms LocalXII.Spec.follow
#check @LocalXII.Spec.force
#print axioms LocalXII.Spec.force
#check @LocalXII.Spec.has_break
#print axioms LocalXII.Spec.has_break
#check @LocalXII.Spec.high_exact
#print axioms LocalXII.Spec.high_exact
#check @LocalXII.Spec.higher_sum
#print axioms LocalXII.Spec.higher_sum
#check @LocalXII.Spec.inflate
#print axioms LocalXII.Spec.inflate
#check @LocalXII.Spec.initial
#print axioms LocalXII.Spec.initial
#check @LocalXII.Spec.integer_test
#print axioms LocalXII.Spec.integer_test
#check @LocalXII.Spec.k_lt
#print axioms LocalXII.Spec.k_lt
#check @LocalXII.Spec.large_first
#print axioms LocalXII.Spec.large_first
#check @LocalXII.Spec.large_second
#print axioms LocalXII.Spec.large_second
#check @LocalXII.Spec.lastCut_eq
#print axioms LocalXII.Spec.lastCut_eq
#check @LocalXII.Spec.lastRoot_eq
#print axioms LocalXII.Spec.lastRoot_eq
#check @LocalXII.Spec.lastTwo_eq
#print axioms LocalXII.Spec.lastTwo_eq
#check @LocalXII.Spec.length_min
#print axioms LocalXII.Spec.length_min
#check @LocalXII.Spec.linear_small
#print axioms LocalXII.Spec.linear_small
#check @LocalXII.Spec.local_power
#print axioms LocalXII.Spec.local_power
#check @LocalXII.Spec.log_base
#print axioms LocalXII.Spec.log_base
#check @LocalXII.Spec.log_cost
#print axioms LocalXII.Spec.log_cost
#check @LocalXII.Spec.log_guard
#print axioms LocalXII.Spec.log_guard
#check @LocalXII.Spec.log_small
#print axioms LocalXII.Spec.log_small
#check @LocalXII.Spec.lowB
#print axioms LocalXII.Spec.lowB
#check @LocalXII.Spec.low_bound
#print axioms LocalXII.Spec.low_bound
#check @LocalXII.Spec.low_injective
#print axioms LocalXII.Spec.low_injective
#check @LocalXII.Spec.maps_to_divisor
#print axioms LocalXII.Spec.maps_to_divisor
#check @LocalXII.Spec.maxB
#print axioms LocalXII.Spec.maxB
#check @LocalXII.Spec.mem_dyads
#print axioms LocalXII.Spec.mem_dyads
#check @LocalXII.Spec.mem_rates
#print axioms LocalXII.Spec.mem_rates
#check @LocalXII.Spec.missB
#print axioms LocalXII.Spec.missB
#check @LocalXII.Spec.missing_pp
#print axioms LocalXII.Spec.missing_pp
#check @LocalXII.Spec.missing_score
#print axioms LocalXII.Spec.missing_score
#check @LocalXII.Spec.necessary
#print axioms LocalXII.Spec.necessary
#check @LocalXII.Spec.odd_force
#print axioms LocalXII.Spec.odd_force
#check @LocalXII.Spec.odd_quotient
#print axioms LocalXII.Spec.odd_quotient
#check @LocalXII.Spec.one_more
#print axioms LocalXII.Spec.one_more
#check @LocalXII.Spec.operate
#print axioms LocalXII.Spec.operate
#check @LocalXII.Spec.other_bound
#print axioms LocalXII.Spec.other_bound
#check @LocalXII.Spec.other_eq
#print axioms LocalXII.Spec.other_eq
#check @LocalXII.Spec.pair_fee
#print axioms LocalXII.Spec.pair_fee
#check @LocalXII.Spec.pay_zero
#print axioms LocalXII.Spec.pay_zero
#check @LocalXII.Spec.phi_bounds
#print axioms LocalXII.Spec.phi_bounds
#check @LocalXII.Spec.power_row
#print axioms LocalXII.Spec.power_row
#check @LocalXII.Spec.power_sum
#print axioms LocalXII.Spec.power_sum
#check @LocalXII.Spec.pp_factor
#print axioms LocalXII.Spec.pp_factor
#check @LocalXII.Spec.pp_rep
#print axioms LocalXII.Spec.pp_rep
#check @LocalXII.Spec.pp_through
#print axioms LocalXII.Spec.pp_through
#check @LocalXII.Spec.present
#print axioms LocalXII.Spec.present
#check @LocalXII.Spec.prime_parts
#print axioms LocalXII.Spec.prime_parts
#check @LocalXII.Spec.progression
#print axioms LocalXII.Spec.progression
#check @LocalXII.Spec.progression_ceiling
#print axioms LocalXII.Spec.progression_ceiling
#check @LocalXII.Spec.progression_plan
#print axioms LocalXII.Spec.progression_plan
#check @LocalXII.Spec.r_pos
#print axioms LocalXII.Spec.r_pos
#check @LocalXII.Spec.rank_le
#print axioms LocalXII.Spec.rank_le
#check @LocalXII.Spec.rank_ok
#print axioms LocalXII.Spec.rank_ok
#check @LocalXII.Spec.rank_pos
#print axioms LocalXII.Spec.rank_pos
#check @LocalXII.Spec.rank_size
#print axioms LocalXII.Spec.rank_size
#check @LocalXII.Spec.rate_one
#print axioms LocalXII.Spec.rate_one
#check @LocalXII.Spec.rate_pos
#print axioms LocalXII.Spec.rate_pos
#check @LocalXII.Spec.readB_eq
#print axioms LocalXII.Spec.readB_eq
#check @LocalXII.Spec.reduce_dyad
#print axioms LocalXII.Spec.reduce_dyad
#check @LocalXII.Spec.rho_bounds
#print axioms LocalXII.Spec.rho_bounds
#check @LocalXII.Spec.rootCost_le
#print axioms LocalXII.Spec.rootCost_le
#check @LocalXII.Spec.root_le
#print axioms LocalXII.Spec.root_le
#check @LocalXII.Spec.row_choice
#print axioms LocalXII.Spec.row_choice
#check @LocalXII.Spec.same_base
#print axioms LocalXII.Spec.same_base
#check @LocalXII.Spec.same_pp
#print axioms LocalXII.Spec.same_pp
#check @LocalXII.Spec.scale_on_progressions
#print axioms LocalXII.Spec.scale_on_progressions
#check @LocalXII.Spec.scaled
#print axioms LocalXII.Spec.scaled
#check @LocalXII.Spec.score_bound
#print axioms LocalXII.Spec.score_bound
#check @LocalXII.Spec.score_dyad
#print axioms LocalXII.Spec.score_dyad
#check @LocalXII.Spec.score_mul
#print axioms LocalXII.Spec.score_mul
#check @LocalXII.Spec.second_offer
#print axioms LocalXII.Spec.second_offer
#check @LocalXII.Spec.second_price
#print axioms LocalXII.Spec.second_price
#check @LocalXII.Spec.second_stage
#print axioms LocalXII.Spec.second_stage
#check @LocalXII.Spec.series_half
#print axioms LocalXII.Spec.series_half
#check @LocalXII.Spec.share_first
#print axioms LocalXII.Spec.share_first
#check @LocalXII.Spec.share_limit
#print axioms LocalXII.Spec.share_limit
#check @LocalXII.Spec.shield_shared
#print axioms LocalXII.Spec.shield_shared
#check @LocalXII.Spec.shield_size
#print axioms LocalXII.Spec.shield_size
#check @LocalXII.Spec.small_cost
#print axioms LocalXII.Spec.small_cost
#check @LocalXII.Spec.spend_ge
#print axioms LocalXII.Spec.spend_ge
#check @LocalXII.Spec.spend_size
#print axioms LocalXII.Spec.spend_size
#check @LocalXII.Spec.sqrt_rate
#print axioms LocalXII.Spec.sqrt_rate
#check @LocalXII.Spec.square_rate
#print axioms LocalXII.Spec.square_rate
#check @LocalXII.Spec.stated
#print axioms LocalXII.Spec.stated
#check @LocalXII.Spec.sublinear
#print axioms LocalXII.Spec.sublinear
#check @LocalXII.Spec.support_heavy
#print axioms LocalXII.Spec.support_heavy
#check @LocalXII.Spec.survive
#print axioms LocalXII.Spec.survive
#check @LocalXII.Spec.theorem_five
#print axioms LocalXII.Spec.theorem_five
#check @LocalXII.Spec.thin
#print axioms LocalXII.Spec.thin
#check @LocalXII.Spec.threshold_cost
#print axioms LocalXII.Spec.threshold_cost
#check @LocalXII.Spec.trial_cap
#print axioms LocalXII.Spec.trial_cap
#check @LocalXII.Spec.truncated
#print axioms LocalXII.Spec.truncated
#check @LocalXII.Spec.twoRate_pos
#print axioms LocalXII.Spec.twoRate_pos
#check @LocalXII.Spec.two_neighbors
#print axioms LocalXII.Spec.two_neighbors
#check @LocalXII.Spec.uniform_input
#print axioms LocalXII.Spec.uniform_input
#check @LocalXII.Spec.uniform_plan
#print axioms LocalXII.Spec.uniform_plan
#check @LocalXII.Spec.upper_fee
#print axioms LocalXII.Spec.upper_fee
#check @LocalXII.Spec.vandermonde
#print axioms LocalXII.Spec.vandermonde
#check @LocalXII.Spec.weight_bound
#print axioms LocalXII.Spec.weight_bound
#check @LocalXII.Spec.without_advice
#print axioms LocalXII.Spec.without_advice
#check @LocalXII.Spec.workB_le
#print axioms LocalXII.Spec.workB_le
#check @LocalXII.Spec.zero_correct
#print axioms LocalXII.Spec.zero_correct
#check @LocalXII.Spec.zero_plan
#print axioms LocalXII.Spec.zero_plan
#check @LocalXII.Staged.first
#print axioms LocalXII.Staged.first
#check @LocalXII.Staged.next
#print axioms LocalXII.Staged.next
#check @LocalXII.Sym.cast
#print axioms LocalXII.Sym.cast
#check @LocalXII.Sym.sub
#print axioms LocalXII.Sym.sub
#check @LocalXII.Twice.add
#print axioms LocalXII.Twice.add
#check @LocalXII.Twice.slide
#print axioms LocalXII.Twice.slide
#check @LocalXII.Twice.sub
#print axioms LocalXII.Twice.sub
#check @LocalXII.WidthTest.good
#print axioms LocalXII.WidthTest.good
#check @LocalXII.WindowOK.allow
#print axioms LocalXII.WindowOK.allow
#check @LocalXII.WindowOK.long
#print axioms LocalXII.WindowOK.long
#check @LocalXII.action_cast
#print axioms LocalXII.action_cast
#check @LocalXII.action_value
#print axioms LocalXII.action_value
#check @LocalXII.adjacent
#print axioms LocalXII.adjacent
#check @LocalXII.all_cuts
#print axioms LocalXII.all_cuts
#check @LocalXII.ask_bounds
#print axioms LocalXII.ask_bounds
#check @LocalXII.at_one_dvd
#print axioms LocalXII.at_one_dvd
#check @LocalXII.back
#print axioms LocalXII.back
#check @LocalXII.back_unit
#print axioms LocalXII.back_unit
#check @LocalXII.balance_end
#print axioms LocalXII.balance_end
#check @LocalXII.baseC
#print axioms LocalXII.baseC
#check @LocalXII.baseJ
#print axioms LocalXII.baseJ
#check @LocalXII.baseM
#print axioms LocalXII.baseM
#check @LocalXII.baseN
#print axioms LocalXII.baseN
#check @LocalXII.base_bounds
#print axioms LocalXII.base_bounds
#check @LocalXII.base_room
#print axioms LocalXII.base_room
#check @LocalXII.before_le
#print axioms LocalXII.before_le
#check @LocalXII.block_fit
#print axioms LocalXII.block_fit
#check @LocalXII.blocks_correct
#print axioms LocalXII.blocks_correct
#check @LocalXII.boundary_end
#print axioms LocalXII.boundary_end
#check @LocalXII.boundary_mid
#print axioms LocalXII.boundary_mid
#check @LocalXII.box_sum
#print axioms LocalXII.box_sum
#check @LocalXII.boxes_control
#print axioms LocalXII.boxes_control
#check @LocalXII.boxes_divide
#print axioms LocalXII.boxes_divide
#check @LocalXII.boxes_value
#print axioms LocalXII.boxes_value
#check @LocalXII.boxes_zero
#print axioms LocalXII.boxes_zero
#check @LocalXII.charge_cap
#print axioms LocalXII.charge_cap
#check @LocalXII.charge_gain
#print axioms LocalXII.charge_gain
#check @LocalXII.charge_nonneg
#print axioms LocalXII.charge_nonneg
#check @LocalXII.common_layers
#print axioms LocalXII.common_layers
#check @LocalXII.cross_growth
#print axioms LocalXII.cross_growth
#check @LocalXII.cubic_payment
#print axioms LocalXII.cubic_payment
#check @LocalXII.cut_big
#print axioms LocalXII.cut_big
#check @LocalXII.cut_end
#print axioms LocalXII.cut_end
#check @LocalXII.cut_le
#print axioms LocalXII.cut_le
#check @LocalXII.cut_step
#print axioms LocalXII.cut_step
#check @LocalXII.cut_zero
#print axioms LocalXII.cut_zero
#check @LocalXII.decreasing_retained
#print axioms LocalXII.decreasing_retained
#check @LocalXII.derivative_cost
#print axioms LocalXII.derivative_cost
#check @LocalXII.doubled_bits
#print axioms LocalXII.doubled_bits
#check @LocalXII.doubled_sym
#print axioms LocalXII.doubled_sym
#check @LocalXII.dyadic_choice
#print axioms LocalXII.dyadic_choice
#check @LocalXII.end_cost
#print axioms LocalXII.end_cost
#check @LocalXII.end_exclusion
#print axioms LocalXII.end_exclusion
#check @LocalXII.endpoint_log
#print axioms LocalXII.endpoint_log
#check @LocalXII.eval_flip
#print axioms LocalXII.eval_flip
#check @LocalXII.exact_at_target
#print axioms LocalXII.exact_at_target
#check @LocalXII.extend
#print axioms LocalXII.extend
#check @LocalXII.fee_cast
#print axioms LocalXII.fee_cast
#check @LocalXII.fee_pos
#print axioms LocalXII.fee_pos
#check @LocalXII.finish_exists
#print axioms LocalXII.finish_exists
#check @LocalXII.first_good
#print axioms LocalXII.first_good
#check @LocalXII.first_half
#print axioms LocalXII.first_half
#check @LocalXII.first_width
#print axioms LocalXII.first_width
#check @LocalXII.fits_wave
#print axioms LocalXII.fits_wave
#check @LocalXII.flip_coeff_abs
#print axioms LocalXII.flip_coeff_abs
#check @LocalXII.flip_linear
#print axioms LocalXII.flip_linear
#check @LocalXII.flip_sum
#print axioms LocalXII.flip_sum
#check @LocalXII.floor_bounds
#print axioms LocalXII.floor_bounds
#check @LocalXII.folded_correct
#print axioms LocalXII.folded_correct
#check @LocalXII.folded_obstruction
#print axioms LocalXII.folded_obstruction
#check @LocalXII.frame_word
#print axioms LocalXII.frame_word
#check @LocalXII.free_correct
#print axioms LocalXII.free_correct
#check @LocalXII.gain_small
#print axioms LocalXII.gain_small
#check @LocalXII.generator_cost
#print axioms LocalXII.generator_cost
#check @LocalXII.grid_round
#print axioms LocalXII.grid_round
#check @LocalXII.half_bound
#print axioms LocalXII.half_bound
#check @LocalXII.half_total
#print axioms LocalXII.half_total
#check @LocalXII.has_block
#print axioms LocalXII.has_block
#check @LocalXII.high_power
#print axioms LocalXII.high_power
#check @LocalXII.ico_eq
#print axioms LocalXII.ico_eq
#check @LocalXII.integral_step
#print axioms LocalXII.integral_step
#check @LocalXII.jet_C_mul
#print axioms LocalXII.jet_C_mul
#check @LocalXII.jet_add
#print axioms LocalXII.jet_add
#check @LocalXII.jet_factor
#print axioms LocalXII.jet_factor
#check @LocalXII.jet_flat
#print axioms LocalXII.jet_flat
#check @LocalXII.jet_mul
#print axioms LocalXII.jet_mul
#check @LocalXII.jet_mul_pow
#print axioms LocalXII.jet_mul_pow
#check @LocalXII.jet_raise
#print axioms LocalXII.jet_raise
#check @LocalXII.jet_sub
#print axioms LocalXII.jet_sub
#check @LocalXII.jet_sum
#print axioms LocalXII.jet_sum
#check @LocalXII.jet_two
#print axioms LocalXII.jet_two
#check @LocalXII.jump_exists
#print axioms LocalXII.jump_exists
#check @LocalXII.last_good
#print axioms LocalXII.last_good
#check @LocalXII.last_value
#print axioms LocalXII.last_value
#check @LocalXII.law.cancel
#print axioms LocalXII.law.cancel
#check @LocalXII.law.map
#print axioms LocalXII.law.map
#check @LocalXII.law.plus
#print axioms LocalXII.law.plus
#check @LocalXII.law.sub
#print axioms LocalXII.law.sub
#check @LocalXII.law_iff
#print axioms LocalXII.law_iff
#check @LocalXII.layer_bound
#print axioms LocalXII.layer_bound
#check @LocalXII.layer_count
#print axioms LocalXII.layer_count
#check @LocalXII.layer_jet
#print axioms LocalXII.layer_jet
#check @LocalXII.layer_one
#print axioms LocalXII.layer_one
#check @LocalXII.layer_parts
#print axioms LocalXII.layer_parts
#check @LocalXII.layer_raise
#print axioms LocalXII.layer_raise
#check @LocalXII.layer_rc
#print axioms LocalXII.layer_rc
#check @LocalXII.layer_rc_real
#print axioms LocalXII.layer_rc_real
#check @LocalXII.layer_size
#print axioms LocalXII.layer_size
#check @LocalXII.localFix_le
#print axioms LocalXII.localFix_le
#check @LocalXII.local_box
#print axioms LocalXII.local_box
#check @LocalXII.log_factor_ceiling
#print axioms LocalXII.log_factor_ceiling
#check @LocalXII.log_factor_growth
#print axioms LocalXII.log_factor_growth
#check @LocalXII.log_lower
#print axioms LocalXII.log_lower
#check @LocalXII.long_enough
#print axioms LocalXII.long_enough
#check @LocalXII.middle_rule
#print axioms LocalXII.middle_rule
#check @LocalXII.mirror_invol
#print axioms LocalXII.mirror_invol
#check @LocalXII.mirror_vec
#print axioms LocalXII.mirror_vec
#check @LocalXII.mix_deg
#print axioms LocalXII.mix_deg
#check @LocalXII.mix_fold
#print axioms LocalXII.mix_fold
#check @LocalXII.mix_jet_one
#print axioms LocalXII.mix_jet_one
#check @LocalXII.mix_map
#print axioms LocalXII.mix_map
#check @LocalXII.mix_member
#print axioms LocalXII.mix_member
#check @LocalXII.mix_scale
#print axioms LocalXII.mix_scale
#check @LocalXII.mix_sub
#print axioms LocalXII.mix_sub
#check @LocalXII.mix_two
#print axioms LocalXII.mix_two
#check @LocalXII.mixed_match
#print axioms LocalXII.mixed_match
#check @LocalXII.natural_log_cost
#print axioms LocalXII.natural_log_cost
#check @LocalXII.near_join
#print axioms LocalXII.near_join
#check @LocalXII.nearest_poly
#print axioms LocalXII.nearest_poly
#check @LocalXII.neq_order
#print axioms LocalXII.neq_order
#check @LocalXII.odd_initial
#print axioms LocalXII.odd_initial
#check @LocalXII.odd_segment
#print axioms LocalXII.odd_segment
#check @LocalXII.offer_all
#print axioms LocalXII.offer_all
#check @LocalXII.one_jump
#print axioms LocalXII.one_jump
#check @LocalXII.one_primitive
#print axioms LocalXII.one_primitive
#check @LocalXII.ordinary_good
#print axioms LocalXII.ordinary_good
#check @LocalXII.pack_cast
#print axioms LocalXII.pack_cast
#check @LocalXII.pack_sub
#print axioms LocalXII.pack_sub
#check @LocalXII.packed_at_one
#print axioms LocalXII.packed_at_one
#check @LocalXII.pair_replace
#print axioms LocalXII.pair_replace
#check @LocalXII.periodic_row
#print axioms LocalXII.periodic_row
#check @LocalXII.piece_correct
#print axioms LocalXII.piece_correct
#check @LocalXII.poly_bounds
#print axioms LocalXII.poly_bounds
#check @LocalXII.poly_guards
#print axioms LocalXII.poly_guards
#check @LocalXII.poly_rows
#print axioms LocalXII.poly_rows
#check @LocalXII.power_to_gcd
#print axioms LocalXII.power_to_gcd
#check @LocalXII.pref_add
#print axioms LocalXII.pref_add
#check @LocalXII.pref_cast
#print axioms LocalXII.pref_cast
#check @LocalXII.pref_cast_iff
#print axioms LocalXII.pref_cast_iff
#check @LocalXII.pref_eq_iff
#print axioms LocalXII.pref_eq_iff
#check @LocalXII.pref_sub
#print axioms LocalXII.pref_sub
#check @LocalXII.pref_zero_iff
#print axioms LocalXII.pref_zero_iff
#check @LocalXII.product_control
#print axioms LocalXII.product_control
#check @LocalXII.projection_mass
#print axioms LocalXII.projection_mass
#check @LocalXII.radius_map
#print axioms LocalXII.radius_map
#check @LocalXII.radius_pos
#print axioms LocalXII.radius_pos
#check @LocalXII.raise_copy
#print axioms LocalXII.raise_copy
#check @LocalXII.rate_nonneg
#print axioms LocalXII.rate_nonneg
#check @LocalXII.rate_raise
#print axioms LocalXII.rate_raise
#check @LocalXII.rate_succ
#print axioms LocalXII.rate_succ
#check @LocalXII.reflect_dvd
#print axioms LocalXII.reflect_dvd
#check @LocalXII.reflect_member
#print axioms LocalXII.reflect_member
#check @LocalXII.reflect_mult
#print axioms LocalXII.reflect_mult
#check @LocalXII.reflect_pack
#print axioms LocalXII.reflect_pack
#check @LocalXII.reflect_sum
#print axioms LocalXII.reflect_sum
#check @LocalXII.reflected_pref
#print axioms LocalXII.reflected_pref
#check @LocalXII.reserve_bound
#print axioms LocalXII.reserve_bound
#check @LocalXII.rev_dvd
#print axioms LocalXII.rev_dvd
#check @LocalXII.rev_gcd
#print axioms LocalXII.rev_gcd
#check @LocalXII.rev_mul_pow
#print axioms LocalXII.rev_mul_pow
#check @LocalXII.reverse_closed
#print axioms LocalXII.reverse_closed
#check @LocalXII.reversed_at_one
#print axioms LocalXII.reversed_at_one
#check @LocalXII.reversed_jet
#print axioms LocalXII.reversed_jet
#check @LocalXII.round_explicit
#print axioms LocalXII.round_explicit
#check @LocalXII.round_increment
#print axioms LocalXII.round_increment
#check @LocalXII.row_matches
#print axioms LocalXII.row_matches
#check @LocalXII.same_jets
#print axioms LocalXII.same_jets
#check @LocalXII.same_power
#print axioms LocalXII.same_power
#check @LocalXII.scaler_jet
#print axioms LocalXII.scaler_jet
#check @LocalXII.scaler_norm
#print axioms LocalXII.scaler_norm
#check @LocalXII.seg_bound
#print axioms LocalXII.seg_bound
#check @LocalXII.signal_control
#print axioms LocalXII.signal_control
#check @LocalXII.signal_in
#print axioms LocalXII.signal_in
#check @LocalXII.signal_match
#print axioms LocalXII.signal_match
#check @LocalXII.signal_value
#print axioms LocalXII.signal_value
#check @LocalXII.sizes_exist
#print axioms LocalXII.sizes_exist
#check @LocalXII.slideZ_add
#print axioms LocalXII.slideZ_add
#check @LocalXII.slide_add
#print axioms LocalXII.slide_add
#check @LocalXII.slide_center
#print axioms LocalXII.slide_center
#check @LocalXII.slide_col
#print axioms LocalXII.slide_col
#check @LocalXII.slide_left
#print axioms LocalXII.slide_left
#check @LocalXII.slide_onto
#print axioms LocalXII.slide_onto
#check @LocalXII.slide_seg
#print axioms LocalXII.slide_seg
#check @LocalXII.slide_smulZ
#print axioms LocalXII.slide_smulZ
#check @LocalXII.slide_sumZ
#print axioms LocalXII.slide_sumZ
#check @LocalXII.slide_vec
#print axioms LocalXII.slide_vec
#check @LocalXII.smear
#print axioms LocalXII.smear
#check @LocalXII.smooth_spec
#print axioms LocalXII.smooth_spec
#check @LocalXII.snapped_close
#print axioms LocalXII.snapped_close
#check @LocalXII.span_balance
#print axioms LocalXII.span_balance
#check @LocalXII.span_ok
#print axioms LocalXII.span_ok
#check @LocalXII.spectrum_dvd
#print axioms LocalXII.spectrum_dvd
#check @LocalXII.spectrum_eq
#print axioms LocalXII.spectrum_eq
#check @LocalXII.spread
#print axioms LocalXII.spread
#check @LocalXII.spread_border
#print axioms LocalXII.spread_border
#check @LocalXII.stage_all
#print axioms LocalXII.stage_all
#check @LocalXII.step_range
#print axioms LocalXII.step_range
#check @LocalXII.steps_big
#print axioms LocalXII.steps_big
#check @LocalXII.stitch_ok
#print axioms LocalXII.stitch_ok
#check @LocalXII.stitch_read
#print axioms LocalXII.stitch_read
#check @LocalXII.stride_bracket
#print axioms LocalXII.stride_bracket
#check @LocalXII.stride_loss
#print axioms LocalXII.stride_loss
#check @LocalXII.stride_pos
#print axioms LocalXII.stride_pos
#check @LocalXII.stride_room
#print axioms LocalXII.stride_room
#check @LocalXII.surplus_coprime
#print axioms LocalXII.surplus_coprime
#check @LocalXII.symmetric_sum
#print axioms LocalXII.symmetric_sum
#check @LocalXII.tail_balance
#print axioms LocalXII.tail_balance
#check @LocalXII.test_at
#print axioms LocalXII.test_at
#check @LocalXII.theorem_four
#print axioms LocalXII.theorem_four
#check @LocalXII.theorem_four_full
#print axioms LocalXII.theorem_four_full
#check @LocalXII.turn_cast
#print axioms LocalXII.turn_cast
#check @LocalXII.turn_sq
#print axioms LocalXII.turn_sq
#check @LocalXII.two_queries
#print axioms LocalXII.two_queries
#check @LocalXII.unit_back
#print axioms LocalXII.unit_back
#check @LocalXII.unshift_view
#print axioms LocalXII.unshift_view
#check @LocalXII.vec_start
#print axioms LocalXII.vec_start
#check @LocalXII.wave_control
#print axioms LocalXII.wave_control
#check @LocalXII.wave_dvd
#print axioms LocalXII.wave_dvd
#check @LocalXII.wave_jet
#print axioms LocalXII.wave_jet
#check @LocalXII.wave_out
#print axioms LocalXII.wave_out
#check @LocalXII.which_eq
#print axioms LocalXII.which_eq
#check @LocalXII.which_ok
#print axioms LocalXII.which_ok
#check @LocalXII.width_witness
#print axioms LocalXII.width_witness
#check @LocalXII.within_spectrum
#print axioms LocalXII.within_spectrum
#check @LocalXII.zero_border
#print axioms LocalXII.zero_border
