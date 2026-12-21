import Sw.Ranges

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve
set_option exponentiation.threshold 6000000

theorem large_binary : 2^5703028 ≤ large := by
  have lw : 2^5703028 ≤ lo largeBox := by decide +kernel
  exact le_trans lw largeProof.1

end
end Shortest.Frequency
