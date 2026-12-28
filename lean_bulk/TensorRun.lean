import Tensor
namespace Tensor
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem interpolation : invOK 4 inv4 den4 && invOK 5 inv5 den5 := by native_decide
#print axioms interpolation
theorem lower98 : threshold = 1211 := by native_decide
#print axioms lower98
theorem firstCap : check 24413481 68166071085649544176376 = 1363 := by native_decide
#print axioms firstCap
theorem secondCap : check 25000000 70416259115632666412461 = 1198 := by native_decide
#print axioms secondCap
theorem thirdCap : check 25100100 70788659946193603709293 = 1240 := by native_decide
#print axioms thirdCap
theorem fourthCap : check 25200400 71158549021956104554443 = 1202 := by native_decide
#print axioms fourthCap
end Tensor
