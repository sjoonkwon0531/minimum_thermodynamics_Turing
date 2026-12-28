import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Projection
-- The discriminant constraint without extracting roots.
theorem capacity {E r f w j : ℝ} (he : 1 < E) (hr : 0 < r)
    (hw : 0 ≤ w) (hj : 0 ≤ j)
    (h : (j+r)*(w-r) ≤ E*r*(f-j-r)) :
    0 ≤ E*f-w-(E-1)*j ∧
    4*(E-1)*j*w ≤ (E*f-w-(E-1)*j)^2 := by
  let B := E*f-w-(E-1)*j
  have e := sub_pos.mpr he
  have a : 0 ≤ r*B-(E-1)*r^2-j*w := by unfold B; linarith
  have g := mul_nonneg e.le (sq_nonneg r)
  constructor
  · exact nonneg_of_mul_nonneg_right (show 0 ≤ r*B by linarith [mul_nonneg hj hw]) hr
  · change _ ≤ B^2
    linarith [sq_nonneg (B-2*(E-1)*r),mul_nonneg e.le a]

-- Improvement by using both oriented flux caps, with the loss charged only once.
theorem slack {C J m u t v P X : ℝ}
    (hc : C ≤ J) (h : X ≤ m)
    (hp : P+2*v ≤ m*C+u*J) (ht : t ≤ 2-m-u) (hj : 0 ≤ J) :
    J*t+2*v ≤ 2*J-P-(J-C)*X := by
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc),mul_le_mul_of_nonneg_left ht hj]

theorem contraction {j P G L L₀ K A : ℝ} (hj : P ≤ 2*j)
    (hk : 0 ≤ K) (ha : 0 ≤ A) (ht : 2*K*A < 1)
    (hl : L-L₀ ≤ A*(2*j-P)) (hg : j ≤ G+K*max 0 (L-L₀)) :
    P ≤ 2*G := by
  have e := sub_nonneg.mpr hj
  have b := max_le (mul_nonneg ha e) hl
  linarith [mul_le_mul_of_nonneg_left b hk,mul_nonneg (sub_nonneg.mpr ht.le) e]

theorem polynomial {E A B b V P s G : ℝ} (ha : 0 < A) (hb : 0 < B) (he : 1 < E)
    (hs : s*B=A) (hg : (E-1)*s*G=(E-s)*(b*s-V)) (hp : P ≤ 2*G) :
    P*(E-1)*A*B ≤ 2*(E*B-A)*(b*A-V*B) := by
  have g := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr he.le) ha.le) hb.le)
  rw [← hs] at g ⊢
  linarith [congrArg (fun x : ℝ => x*B^2) hg]

theorem construct {E j b V s r : ℝ} (_he : 1 < E) (hr : (E-s)*r=j*s)
    (hg : j*s*(E-1) ≤ (E-s)*(b*s-V)) (hs : s < E) :
    (j+r)*s=E*r ∧ V-r ≤ s*(b-j-r) := by
  constructor
  · linarith
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
    linarith [congrArg (fun x : ℝ => x*(s-1)) hr]
end Projection
