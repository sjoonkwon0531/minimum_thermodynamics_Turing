import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Matched
-- Real scalar consequences. The flux inequalities and the analytic tangent are inputs.
theorem other {h j d w u : ℝ} (hj : 0.63455 < j) (h0 : j ≤ h)
    (hd : d < 0.382) (hw : w + 2*h - d < 1.304) (hu : 2*u ≤ w+d) :
    u < 0.4 := by linarith

theorem exclude {h j m L : ℝ} (hj : 0.63455 < j) (h0 : j ≤ h)
    (hh : h < 0.652) (hm : 0 ≤ m) (hl : L < 1.174)
    (budget : (h-0.4)*m ≤ 2*(h-j)) (gain : 0.529 < L*m) :
    False := by
  have p := mul_le_mul_of_nonneg_right hl.le hm
  have q := mul_le_mul_of_nonneg_right (le_trans hj.le h0) hm
  linarith

theorem restrict {h j a b y L w : ℝ} (hj : 0.63455 < j) (h0 : j ≤ h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) (hl : L < 1.174)
    (budget : (h-0.4)*a + h*(b+y) ≤ 2*(h-j)) (matchJ : w ≤ 0.4*a + L*b + y) :
    w ≤ 4*(h-j) := by
  have p := mul_le_mul_of_nonneg_right hl.le hb
  have h1 := le_trans hj.le h0
  have u := mul_le_mul_of_nonneg_right h1 ha
  have v := mul_le_mul_of_nonneg_right h1 hb
  have t := mul_le_mul_of_nonneg_right h1 hy
  linarith

theorem rigid {h j w s s0 : ℝ} (h0 : j ≤ h) (hw : 0 ≤ w) (d : w ≤ 4*(h-j))
    (tangent : s0 + 7.8*(h-j) - 1.1*w ≤ s) (candidate : s ≤ s0) :
    h = j ∧ w = 0 ∧ s = s0 := by
  constructor
  · linarith
  constructor <;> linarith

theorem slope (j k q r : ℝ) :
    k^2*r*(j+r) - j^2*(q-r)*(k+q-r) =
    ((j+k)*r-j*q)*(j*(q-r)+k*r+j*k) := by ring

#print axioms other
#print axioms exclude
#print axioms restrict
#print axioms rigid
#print axioms slope
end Matched
