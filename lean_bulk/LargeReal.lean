import LargeSound
import LargeRun
namespace Large
theorem covered (ext : Bool) {a b c : ℝ}
    (al : 1/200 ≤ a) (ah : a ≤ 14/100) (bl : 0 ≤ b) (bh : b ≤ 1)
    (cl : 0 ≤ c) (ch : c ≤ 1) :
    ∃ y, Inside y (B*a) (B*b) (B*c) ∧ verdict ext y ≠ 0 :=
  by
    apply whole ext _ al ah bl bh cl ch
    cases ext
    · exact ne_of_eq_of_ne base (by decide)
    · exact ne_of_eq_of_ne extended (by decide)
#print axioms covered
end Large
