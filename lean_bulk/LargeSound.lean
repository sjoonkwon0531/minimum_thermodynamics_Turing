import Large
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Large
set_option maxHeartbeats 1500000
-- Coordinates here are measured in units of 1/B.
def Inside (x : Box) (a b c : ℝ) : Prop :=
  (x.l:ℝ) ≤ a ∧ a ≤ x.h ∧ (x.b:ℝ) ≤ b ∧ b ≤ x.c ∧ (x.v:ℝ) ≤ c ∧ c ≤ x.w

theorem halves (x : Box) (a b c : ℝ) (h : Inside x a b c) :
    Inside (split x).1 a b c ∨ Inside (split x).2 a b c := by
  obtain ⟨l,r,d,e,f,g⟩ := h
  unfold split
  dsimp only
  split
  · rcases le_total a ((x.l+(x.h-x.l)/2:Nat):ℝ) with t|t
    · exact Or.inl ⟨l,t,d,e,f,g⟩
    · exact Or.inr ⟨t,r,d,e,f,g⟩
  · split
    · rcases le_total b ((x.b+(x.c-x.b)/2:Nat):ℝ) with t|t
      · exact Or.inl ⟨l,r,d,t,f,g⟩
      · exact Or.inr ⟨l,r,t,e,f,g⟩
    · rcases le_total c ((x.v+(x.w-x.v)/2:Nat):ℝ) with t|t
      · exact Or.inl ⟨l,r,d,e,f,t⟩
      · exact Or.inr ⟨l,r,d,e,t,g⟩

theorem complete (ext : Bool) (n : Nat) (x : Box) (a b c : ℝ) (h : Inside x a b c)
    (w : visit ext n x ≠ 0) : ∃ y, Inside y a b c ∧ verdict ext y ≠ 0 := by
  induction n generalizing x with
  | zero => exact (w rfl).elim
  | succ n ih =>
    by_cases g : verdict ext x = 0
    · simp only [visit,g,ne_eq, bne_self_eq_false, Bool.false_eq_true, if_false] at w
      have u : visit ext n (split x).1 ≠ 0 := by intro hu; simp [hu] at w
      have v : visit ext n (split x).2 ≠ 0 := by intro hv; simp [hv,u] at w
      rcases halves x a b c h with j|j
      · exact ih _ j u
      · exact ih _ j v
    · exact ⟨x,h,g⟩

theorem whole (ext : Bool) (w : visit ext 60 allBox ≠ 0) {a b c : ℝ}
    (al : 1/200 ≤ a) (ah : a ≤ 14/100) (bl : 0 ≤ b) (bh : b ≤ 1)
    (cl : 0 ≤ c) (ch : c ≤ 1) :
    ∃ y, Inside y (B*a) (B*b) (B*c) ∧ verdict ext y ≠ 0 := by
  apply complete ext 60 allBox _ _ _ _ w
  norm_num [Inside,allBox,B]
  exact ⟨by linarith, by linarith, bl, bh, cl, ch⟩

end Large
