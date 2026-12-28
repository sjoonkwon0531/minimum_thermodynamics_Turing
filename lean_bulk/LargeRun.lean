import Large
namespace Large
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem base : visit false 60 allBox = 243682 := by native_decide
#print axioms base
theorem extended : visit true 60 allBox = 648312 := by native_decide
#print axioms extended
end Large
