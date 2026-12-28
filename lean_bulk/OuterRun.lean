import OuterNat
namespace OuterNat
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem checked : visit 60 allBox = 179724 := by native_decide
#print axioms checked
end OuterNat
