import Sw.Enclose

/-! Generated interval checks. Each segment is separately reduced by the kernel. -/
namespace Shortest.Sieve
set_option maxHeartbeats 32000000
set_option maxRecDepth 8000

theorem step120 : Covers (segment 3932160 21194) ⟨916127904594531472018248171379219058856987488,916127904594531472018248171379219058856987488+1,30460,10924860119⟩ :=
  confirm (h:=15) (z:=1987) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part15 : Covers (segment 3932160 21194) ⟨916127904594531472018248171379219058856987488,916127904594531472018248171379219058856987489,30460,10924860119⟩ := by
  have t := step120
  exact Covers.reduce t (by decide +kernel)

end Shortest.Sieve
