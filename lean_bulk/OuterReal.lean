import OuterSound
import OuterRun
namespace OuterNat
theorem covered {a b c : ℝ}
    (al : 1/200 ≤ a) (ah : a ≤ 14/100) (bl : 0 ≤ b) (bh : b ≤ 1)
    (cl : 0 ≤ c) (ch : c ≤ 1) :
    ∃ y, Inside y (B*a) (B*b) (B*c) ∧ verdict y ≠ 0 :=
  whole (ne_of_eq_of_ne checked (by decide)) al ah bl bh cl ch
#print axioms covered
end OuterNat
