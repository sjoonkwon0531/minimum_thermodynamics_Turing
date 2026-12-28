import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The hyperbolic tangent as a rational function of `z = exp (F / 2)`
-/

namespace TuringDrive

lemma tanh_quarter (F : ℝ) :
    Real.tanh (F / 4) = (Real.exp (F / 2) - 1) / (Real.exp (F / 2) + 1) := by
  have h9 : Real.exp (F / 2) = Real.exp (F / 4) * Real.exp (F / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have h10 : Real.exp (F / 4) * Real.exp (-(F / 4)) = 1 := by rw [← Real.exp_add]; simp
  have h11 := Real.exp_pos (F / 4)
  have h12 := Real.exp_pos (-(F / 4))
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h9,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-Real.exp (F / 4)) * h10

lemma one_le_z {F : ℝ} (hF : 0 ≤ F) : 1 ≤ Real.exp (F / 2) :=
  Real.one_le_exp (by linarith)

lemma tanh_nonneg {F : ℝ} (hF : 0 ≤ F) : 0 ≤ Real.tanh (F / 4) := by
  rw [tanh_quarter]
  exact div_nonneg (by linarith [one_le_z hF]) (by linarith [Real.exp_pos (F / 2)])

lemma tanh_lt_one (F : ℝ) : Real.tanh (F / 4) < 1 := by
  rw [tanh_quarter, div_lt_one (by linarith [Real.exp_pos (F / 2)])]; linarith

lemma tanh_mono {F G : ℝ} (h : F ≤ G) : Real.tanh (F / 4) ≤ Real.tanh (G / 4) := by
  have h1 : Real.exp (F / 2) ≤ Real.exp (G / 2) := Real.exp_le_exp.2 (by linarith)
  have h2 := Real.exp_pos (F / 2)
  rw [tanh_quarter, tanh_quarter, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma tanh_strictMono {F G : ℝ} (h : F < G) : Real.tanh (F / 4) < Real.tanh (G / 4) := by
  have h1 : Real.exp (F / 2) < Real.exp (G / 2) := Real.exp_lt_exp.2 (by linarith)
  have h2 := Real.exp_pos (F / 2)
  rw [tanh_quarter, tanh_quarter, div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- The algebraic form `(r + b) l ≤ r b + 1` is the product form with hyperbolic tangents. -/
lemma tanh_product {L G F : ℝ}
    (h : (Real.exp (F / 2) + Real.exp (G / 2)) * Real.exp (L / 2)
      ≤ Real.exp (F / 2) * Real.exp (G / 2) + 1) :
    Real.tanh (L / 4) ≤ Real.tanh (G / 4) * Real.tanh (F / 4) := by
  have h1 := Real.exp_pos (F / 2)
  have h2 := Real.exp_pos (G / 2)
  have h3 := Real.exp_pos (L / 2)
  rw [tanh_quarter, tanh_quarter, tanh_quarter, div_mul_div_comm,
    div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- `1 < M tanh (F / 4)` is the strict bound on `F`. -/
lemma strict_threshold {M F : ℝ} (hM : 0 ≤ M) (h : 1 < M * Real.tanh (F / 4)) :
    1 < M ∧ 2 * Real.log ((M + 1) / (M - 1)) < F := by
  have hz := Real.exp_pos (F / 2)
  rw [tanh_quarter, mul_div_assoc', lt_div_iff₀ (by linarith)] at h
  have hM1 : 1 < M := by
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨hM1, ?_⟩
  have h2 : (M + 1) / (M - 1) < Real.exp (F / 2) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h3 : Real.log ((M + 1) / (M - 1)) < F / 2 := by
    rwa [Real.log_lt_iff_lt_exp (div_pos (by linarith) (by linarith))]
  linarith

lemma z_sq (F : ℝ) : Real.exp (F / 2) ^ 2 = Real.exp F := by
  rw [sq, ← Real.exp_add]; congr 1; ring

/-- `M tanh (F / 4) < 1` in terms of `z`. -/
lemma below_iff {M F : ℝ} : M * Real.tanh (F / 4) < 1 ↔
    M * (Real.exp (F / 2) - 1) < Real.exp (F / 2) + 1 := by
  have := Real.exp_pos (F / 2)
  rw [tanh_quarter, mul_div_assoc', div_lt_one (by positivity)]

/-- `F < 2 ln [(M + 1) / (M - 1)]` in terms of `z`. -/
lemma below_of_lt {M F : ℝ} (hM : 1 < M) (h : F < 2 * Real.log ((M + 1) / (M - 1))) :
    M * (Real.exp (F / 2) - 1) < Real.exp (F / 2) + 1 := by
  have h1 : 0 < (M + 1) / (M - 1) := div_pos (by linarith) (by linarith)
  have h2 : Real.exp (F / 2) < (M + 1) / (M - 1) := by
    rw [← Real.lt_log_iff_exp_lt h1]; linarith
  rw [lt_div_iff₀ (by linarith)] at h2
  linarith

/-- `F ≤ 2 ln [(M + 1) / (M - 1)]` in terms of `z`. -/
lemma below_of_le {M F : ℝ} (hM : 1 < M) (h : F ≤ 2 * Real.log ((M + 1) / (M - 1))) :
    M * (Real.exp (F / 2) - 1) ≤ Real.exp (F / 2) + 1 := by
  have h1 : 0 < (M + 1) / (M - 1) := div_pos (by linarith) (by linarith)
  have h2 : Real.exp (F / 2) ≤ (M + 1) / (M - 1) := by
    rw [← Real.le_log_iff_exp_le h1]; linarith
  rw [le_div_iff₀ (by linarith)] at h2
  linarith

/-- `M tanh (F / 4) ≤ 1` in terms of `z`. -/
lemma below_le_iff {M F : ℝ} : M * Real.tanh (F / 4) ≤ 1 ↔
    M * (Real.exp (F / 2) - 1) ≤ Real.exp (F / 2) + 1 := by
  have := Real.exp_pos (F / 2)
  rw [tanh_quarter, mul_div_assoc', div_le_one (by positivity)]

/-- An affinity of at most `F` as an inequality between products. -/
lemma of_affinity {a b F : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Real.log (a / b) ≤ F) :
    a ≤ Real.exp (F / 2) ^ 2 * b := by
  rw [Real.log_le_iff_le_exp (div_pos ha hb), div_le_iff₀ hb] at h
  rwa [z_sq]

end TuringDrive
