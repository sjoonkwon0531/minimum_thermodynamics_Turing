import TuringDrive.OrderWidth

/-!
# The onset bound is optimal for the Schnakenberg and Gray-Scott networks

Rates `R = x ^ M (r y - x)`, exchange `1 - r x` of `A` and `(b + r - 1) - b y` of `B`. The loop
through the catalyzed conversion and both exchange reactions has the affinity
`2 ln r + ln (1 + (r - 1) / b)`.
-/

namespace TuringDrive

/-- For every `M > 1` and `ε > 0` there are coefficients for which the loop affinity lies within `ε`
of the bound, the uniform state `(1, 1)` is stable at `K = 0`, and a growth rate vanishes at `K = 1`
only. The entries `a`, `r`, `-(r + a)`, `-Q` are the derivatives of the rates at `(1, 1)`. -/
theorem textbook_optimal {M : ℝ} (hM : 1 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ r a Q b dA dB : ℝ, 1 < r ∧ a = (M - 1) * r - (M + 1) ∧ Q = 3 * r * (r + a) / (4 * a) ∧
      b = Q - r ∧ 0 < b ∧ 0 < dA ∧ 0 < dB ∧
      2 * Real.log ((M + 1) / (M - 1)) < 2 * Real.log r + Real.log (1 + (r - 1) / b) ∧
      2 * Real.log r + Real.log (1 + (r - 1) / b) < 2 * Real.log ((M + 1) / (M - 1)) + ε ∧
      (∀ K, 0 ≤ K → (a - K * dA) + (-Q - K * dB) < 0) ∧
      (a - 1 * dA) * (-Q - 1 * dB) + r * (r + a) = 0 ∧
      (∀ K, 0 ≤ K → K ≠ 1 → 0 < (a - K * dA) * (-Q - K * dB) + r * (r + a)) := by
  have hM1 : 0 < M - 1 := by linarith
  set ρ := (M + 1) / (M - 1) with hρ
  have hρ1 : 1 < ρ := by rw [hρ, one_lt_div hM1]; linarith
  have hρM : ρ * (M - 1) = M + 1 := div_mul_cancel₀ _ hM1.ne'
  set η := 3 * ε / (4 * (ε + 4)) with hη
  have hη0 : 0 < η := by positivity
  set δ := min (ε / 8) (η / (M - 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  set r := ρ + δ with hr
  set a := (M - 1) * r - (M + 1) with ha
  have haδ : a = (M - 1) * δ := by rw [ha, hr]; linear_combination hρM
  have ha0 : 0 < a := by rw [haδ]; positivity
  have haη : a ≤ η := by
    rw [haδ]
    calc (M - 1) * δ ≤ (M - 1) * (η / (M - 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM1.le
      _ = η := by field_simp
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  set Q := 3 * r * (r + a) / (4 * a) with hQ
  have hQa : Q * (4 * a) = 3 * r * (r + a) := div_mul_cancel₀ _ (by positivity)
  have hQ0 : 0 < Q := by positivity
  -- `b` is large
  have hηε : η * (4 * (ε + 4)) = 3 * ε := div_mul_cancel₀ _ (by positivity)
  have hb : 4 * r ≤ ε * (Q - r) := by
    have h1 : a * (4 * (ε + 4)) ≤ 3 * ε := by
      rw [← hηε]; exact mul_le_mul_of_nonneg_right haη (by positivity)
    have h2 : (4 * r) * (4 * a) ≤ (ε * (Q - r)) * (4 * a) := by
      have h3 : (ε * (Q - r)) * (4 * a) = ε * (3 * r * (r + a)) - ε * r * (4 * a) := by
        rw [← hQa]; ring
      rw [h3]
      have h4 : r * (a * (4 * (ε + 4))) ≤ r * (3 * ε) := mul_le_mul_of_nonneg_left h1 hr0.le
      have h5 : ε * r * 1 ≤ ε * r * (r + a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hb0 : 0 < Q - r := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hε.le h; linarith
  have hq0 : 0 < (r - 1) / (Q - r) := div_pos (by linarith) hb0
  have hq1 : (r - 1) / (Q - r) ≤ ε / 4 := by
    rw [div_le_iff₀ hb0]; nlinarith
  have hl0 : 0 < Real.log (1 + (r - 1) / (Q - r)) := Real.log_pos (by linarith)
  have hl1 : Real.log (1 + (r - 1) / (Q - r)) ≤ ε / 4 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + (r - 1) / (Q - r) by linarith); linarith
  have hr2 : Real.log ρ < Real.log r := Real.log_lt_log (by linarith) (by linarith)
  have hr3 : Real.log r ≤ Real.log ρ + ε / 8 := by
    have h1 : r = ρ * (1 + δ / ρ) := by rw [hr]; field_simp
    have h2 : 0 < δ / ρ := by positivity
    rw [h1, Real.log_mul (by linarith) (by linarith)]
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + δ / ρ by linarith)
    have h4 : δ / ρ ≤ δ := div_le_self hδ0.le hρ1.le
    have h5 : δ ≤ ε / 8 := min_le_left _ _
    linarith
  have hη1 : η < 1 := by rw [hη, div_lt_one (by positivity)]; linarith
  have hQar : a < Q := by linarith
  have hdet : ∀ K : ℝ, (a - K * (a / 3)) * (-Q - K * Q) + r * (r + a)
      = r * (r + a) / 4 * (K - 1) ^ 2 := by
    intro K; linear_combination (-(1 - K / 3) * (1 + K) / 4) * hQa
  refine ⟨r, a, Q, Q - r, a / 3, Q, hr1, rfl, rfl, rfl, hb0, by positivity, hQ0, by linarith,
    by linarith, ?_, by rw [hdet]; ring, ?_⟩
  · intro K hK
    have h1 := mul_nonneg hK ha0.le
    have h2 := mul_nonneg hK hQ0.le
    linarith
  · intro K _ hK1
    rw [hdet]
    have h1 : 0 < (K - 1) ^ 2 := by
      have := sub_ne_zero.2 hK1
      positivity
    positivity

end TuringDrive
