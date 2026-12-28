import Leakage
namespace EnvelopeReal
open Finset
set_option maxHeartbeats 1200000

-- The exact scalar test used at every Bernstein control point.
theorem quadratic {a u c y : ℝ} (h0 : 0 ≤ c) (h1 : u ≤ c+a)
    (h : a ≤ 0 ∨ u ≤ 0 ∨ 2*a ≤ u ∨ u^2 ≤ 4*c*a)
    (l : 0 ≤ y) (r : y ≤ 1) : 0 ≤ c-u*y+a*y^2 := by
  by_cases ha : a ≤ 0
  · have v := mul_nonneg (sub_nonneg.mpr r) h0
    have t := mul_nonneg (sub_nonneg.mpr h1) l
    have w := mul_nonneg (neg_nonneg.mpr ha) (mul_nonneg l (sub_nonneg.mpr r))
    linarith
  have p := lt_of_not_ge ha
  rcases h with f|f|f|f
  · contradiction
  · linarith [mul_nonpos_of_nonpos_of_nonneg f l,mul_nonneg p.le (sq_nonneg y)]
  · have v := mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr r)
    linarith [mul_nonneg p.le (sq_nonneg (1-y))]
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*a by linarith)
    linarith [sq_nonneg (2*a*y-u)]

theorem combine {ι : Type} (s : Finset ι) (w a u c : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ w i)
    (h0 : ∀ i ∈ s, 0 ≤ c i) (h1 : ∀ i ∈ s, u i ≤ c i+a i)
    (h : ∀ i ∈ s, a i ≤ 0 ∨ u i ≤ 0 ∨ 2*a i ≤ u i ∨ (u i)^2 ≤ 4*c i*a i)
    {y : ℝ} (l : 0 ≤ y) (r : y ≤ 1) :
    0 ≤ ∑ i ∈ s, w i * (c i-u i*y+a i*y^2) :=
  sum_nonneg fun i t => mul_nonneg (hn i t) (quadratic (h0 i t) (h1 i t) (h i t) l r)

theorem slopeExit {e E L C W m b : ℝ} (h : e ≤ E) (l : L ≤ e)
    (p : 0 ≤ C) (w : 0 ≤ W) (t : b+m*e ≤ 0) (u : m ≤ C*W*(L-1)) :
    b+m*E ≤ C*W*(E-1)*(E-e) := by
  have d := sub_nonneg.mpr h
  have g := mul_le_mul_of_nonneg_left (show L-1 ≤ E-1 by linarith) (mul_nonneg p w)
  linarith [mul_le_mul_of_nonneg_right (u.trans g) d]

theorem core {e E H L C W m b : ℝ} (h : E ≤ H) (l : L ≤ e)
    (p : 0 ≤ C) (w : 0 ≤ W) (u : C*W*(2*H-L-1) ≤ m)
    (t : b+m*H ≤ C*W*(H-1)*(H-e)) :
    b+m*E ≤ C*W*(E-1)*(E-e) := by
  have g := mul_le_mul_of_nonneg_left (show H+E-e-1 ≤ 2*H-L-1 by linarith) (mul_nonneg p w)
  linarith [mul_le_mul_of_nonneg_right (g.trans u) (sub_nonneg.mpr h)]

theorem uniform {e E C W m b η : ℝ} (h : 1 < E) (w : 0 < W)
    (n : W*(E-1)*η ≤ b+m*E) (u : b+m*E ≤ C*W*(E-1)*(E-e)) :
    η ≤ C*(E-e) := by
  apply le_of_mul_le_mul_left _ (mul_pos w (sub_pos.mpr h))
  linarith

theorem crossing {E H S k d P : ℝ} (p : 0 < 2*k-P-d/25)
    (t : H*(2*k-P-d/25)=2*S*k-P-d/25) :
    2*(E-S)*k-P*(E-1) ≤ d*(E-1)/25 ↔ E ≤ H := by
  constructor
  · intro g
    apply le_of_mul_le_mul_right _ p
    linarith
  · intro g
    linarith [mul_le_mul_of_nonneg_right g p.le]

theorem witness {E S b V j r : ℝ} (_hs : 0 < S) (hj : (E-1)*S*j=(E-S)*(b*S-V))
    (hr : S*(j+r)=E*r) (_he : 1 < E) (h : S < E) :
    S*(b-j-r) = V-r ∧ (j+r)*(V-r) = E*r*(b-j-r) := by
  have z : S*(b-j-r)=V-r := by
    apply mul_left_cancel₀ (sub_pos.mpr h).ne'
    linear_combination -hj + (S-1)*hr
  exact ⟨z, by rw [←z, ←hr]; ring⟩
end EnvelopeReal
