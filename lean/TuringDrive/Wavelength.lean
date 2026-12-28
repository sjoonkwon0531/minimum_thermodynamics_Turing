import TuringDrive.Tanh

/-! Quantitative steps of the wavelength estimate. The inputs are the
row identity after the maximum principle, the interval estimate, and the
feedback equation restricted to active catalysts. -/
namespace TuringDrive

theorem damped_row {I : Type*} [Fintype I] (w t : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) {s d r B : ℝ} (hs : s = ∑ i, w i)
    (ht : ∀ i, |t i| ≤ B) (hp : 0 < s + d)
    (h : (s + d) * r = ∑ i, w i * t i) :
    |r| ≤ s / (s + d) * B := by
  have hh : (s+d)*|r| ≤ s * B := by
    calc (s+d)*|r| = |(s+d)*r| := by rw [abs_mul, abs_of_pos hp]
         _ = |∑ i, w i * t i| := congrArg _ h
         _ ≤ ∑ i, |w i * t i| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ => by
           rw [abs_mul, abs_of_nonneg (hw i)]
           exact mul_le_mul_of_nonneg_left (ht i) (hw i)
         _ = s * B := by rw [hs, Finset.sum_mul]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
  exact hh

theorem wavelength_feedback {I : Type*} [Fintype I] (r c m B : I → ℝ)
    {u χ : ℝ} (hu : 0 < |u|) (hx : 0 ≤ χ)
    (hm : ∀ i, 0 ≤ m i)
    (hr : ∀ i, (1 + χ) * |r i| ≤ B i)
    (hc : ∀ i, |c i| ≤ m i * |u|) (hf : u = ∑ i, r i * c i) :
    1 + χ ≤ ∑ i, m i * B i := by
  apply le_of_mul_le_mul_right _ hu
  calc (1+χ)*|u| = (1+χ)*|∑ i, r i * c i| := by rw [← hf]
       _ ≤ (1+χ)*∑ i, |r i * c i| :=
         mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith)
       _ ≤ (∑ i, m i * B i)*|u| := by
         rw [Finset.mul_sum, Finset.sum_mul]
         apply Finset.sum_le_sum
         intro i _
         rw [abs_mul, ← mul_assoc]
         calc _ ≤ (1+χ)*|r i| *(m i * |u|) :=
                mul_le_mul_of_nonneg_left (hc i) (by positivity)
              _ ≤ B i*(m i*|u|) :=
                mul_le_mul_of_nonneg_right (hr i) (mul_nonneg (hm i) hu.le)
              _ = _ := by ring

/-- Factorization, stability for all higher modes and nonzero crossing derivative. -/
theorem wavelength_determinant {a b g A D : ℝ}
    (hb : 0 < b) (hg : 0 < g) (hA : 0 < A) (hD : 0 < D)
    (h : (a-g-A)*D = (g+A)*b) (hl : g*b < A*D) :
    (∀ K : ℝ, (g+K*A-a)*(b+K*D)+a*b = (K-1)*(A*D*K-g*b)) ∧
    (∀ K : ℝ, 1 < K → 0 < (g+K*A-a)*(b+K*D)+a*b) ∧ g+A-a < 0 := by
  have h1 : ∀ K : ℝ, (g+K*A-a)*(b+K*D)+a*b = (K-1)*(A*D*K-g*b) := by
    intro K
    have q := congrArg (fun z : ℝ => z*K) h
    linarith only [q]
  refine ⟨h1, ?_, ?_⟩
  · intro K hK
    rw [h1 K]
    exact mul_pos (by linarith) (sub_pos.mpr (lt_trans hl (lt_mul_of_one_lt_right (by positivity) hK)))
  · have hp : 0 < (a-g-A)*D := h.symm ▸ (show 0 < (g+A)*b by positivity)
    have := pos_of_mul_pos_left hp hD.le
    linarith
end TuringDrive
