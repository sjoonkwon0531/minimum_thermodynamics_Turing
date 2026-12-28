import Rigidity
import Mathlib.Tactic.LinearCombination
namespace Leakage
open Finset
set_option maxHeartbeats 2000000

-- f and r are the TOTAL residual forward/reverse conversion fluxes.
-- Their unused parallel capacity is R=f-r/s.
theorem leftover {E j r b V s R G : ℝ} (hs : 0 < s)
    (ha : s*(j+r)=E*r) (hb : s*R=s*(b-j-r)-(V-r))
    (hg : (E-1)*s*G=(E-s)*(b*s-V)) :
    (E-s)*R=(E-1)*(G-j) := by
  apply mul_left_cancel₀ hs.ne'
  linear_combination (E-s)*hb - hg + (s-1)*ha

theorem absorb {E j b s R G m : ℝ} (he : 1 < E) (hr : 0 ≤ R) (hj : 0 < j)
    (hse : s ≤ E) (hb : j*(E-1) ≤ b*(E-s)) (hm : b*m ≤ 2*j) (hn : 0 ≤ m)
    (ht : (E-s)*R=(E-1)*(G-j)) : R*m ≤ 2*(G-j) := by
  have a := mul_le_mul_of_nonneg_right hb hn
  have k := hse
  have c := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr k)
  have g : (E-1)*m ≤ 2*(E-s) := by
    apply le_of_mul_le_mul_left _ hj
    linarith
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith [mul_le_mul_of_nonneg_right g hr]

theorem otherForward {y j d R : ℝ} (hy : y ≤ R) (hd : d ≤ j) :
    y ≤ j-d+R := by linarith

theorem otherReverse {y j d R : ℝ} (hy : d-j+y ≤ R) :
    y ≤ j-d+R := by linarith

-- c_i are the signed contributions to g(L-L0).
theorem turnover (P b V g L L₀ a u h t r : ℝ)
    (h₁ : g*(L+r)=a*(P-u-V+t)) (h₂ : g*L₀=b*(P-V))
    (h₃ : a=b+h) : g*(L-L₀) = -a*u+a*t+(P-V)*h-g*r := by
  linear_combination h₁ - h₂ + (P-V)*h₃

theorem shortfall {j P M : ℝ} (hp : 31/25 ≤ P) (hj : j ≤ 167/250)
    (hm : 2/25*M ≤ 2*j-P) : M ≤ 2*j := by linarith

theorem sumBound {ι : Type} (t : Finset ι) (w a c : ι → ℝ) {j d R G G₀ K g L L₀ P m : ℝ}
    (hn : ∀ i ∈ t, 0 ≤ w i)
    (hi : ∀ i ∈ t, a i+K*c i ≤ j-d+R)
    (hm : ∑ i ∈ t, w i = 2-m)
    (hp : m*j+(∑ i ∈ t, w i*a i)=P)
    (hl : ∑ i ∈ t, w i*c i=g*(L-L₀))
    (ha : R*(2-m) ≤ 2*(G-j))
    (hg : 2*G ≤ 2*G₀ + K*g*(L-L₀)) :
    d*(2-m) ≤ 2*G₀-P := by
  have h : ∑ i ∈ t, w i*(a i+K*c i) ≤ ∑ i ∈ t, w i*(j-d+R) :=
    sum_le_sum fun i h => mul_le_mul_of_nonneg_left (hi i h) (hn i h)
  have u (i : ι) : w i*(a i+K*c i)=w i*a i+K*(w i*c i) := by ring
  simp_rw [u] at h
  rw [sum_add_distrib, ← mul_sum, hl, ← sum_mul, hm] at h
  linarith

theorem projectedCost {d m P G S E b v A B : ℝ} (ha : 0 < A) (hb : 0 < B) (he : 1 < E)
    (hs : S*B=A) (hg : (E-1)*S*G=(E-S)*(b*S-v)) (hl : d*(2-m) ≤ 2*G-P) :
    d*(E-1)*A*B*(2-m) ≤ 2*(E*B-A)*(b*A-v*B)-P*(E-1)*A*B := by
  have q := mul_le_mul_of_nonneg_right hl
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr he.le) ha.le) hb.le)
  rw [← hs] at q ⊢
  linarith [congrArg (fun x : ℝ => x*B^2) hg]

theorem inverse {d G P η : ℝ} (h : d*η=2*G-P) : (2-η)*G-η*(d-G)=P := by linarith

end Leakage
