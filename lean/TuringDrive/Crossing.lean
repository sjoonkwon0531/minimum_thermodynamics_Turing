import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TuringDrive.Tanh

/-!
# Crossing lemmas

A differentiable function whose derivative is positive at every zero changes its sign at most once.
-/

namespace TuringDrive

open Set Filter Topology

/-- If `f' > 0` at every zero and `f a ≥ 0`, then `f b > 0` for `b > a`. -/
lemma cross_up {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Icc a b, f x = 0 → 0 < f' x) (ha : 0 ≤ f a) : 0 < f b := by
  have hnn : ∀ x ∈ Icc a b, 0 ≤ f x := by
    have hc : ContinuousOn (fun x => - f x) (Icc a b) :=
      fun x hx => (hd x hx).neg.continuousAt.continuousWithinAt
    have := image_le_of_deriv_right_lt_deriv_boundary (f := fun x => - f x)
      (f' := fun x => - f' x) hc
      (fun x hx => (hd x (Ico_subset_Icc_self hx)).neg.hasDerivWithinAt)
      (B := fun _ => 0) (B' := fun _ => 0) (by simpa using ha) (fun x => hasDerivAt_const x 0)
      (fun x hx h0 => by
        have h1 := h x (Ico_subset_Icc_self hx) (by linarith)
        linarith)
    intro x hx
    have := this hx
    linarith
  have hb : b ∈ Icc a b := ⟨hab.le, le_refl _⟩
  rcases (hnn b hb).lt_or_eq with h0 | h0
  · exact h0
  · exfalso
    have hpos := h b hb h0.symm
    have hs := (hasDerivAt_iff_tendsto_slope.1 (hd b hb)).eventually (lt_mem_nhds hpos)
    have hs' : ∀ᶠ x in 𝓝[<] b, 0 < slope f b x :=
      hs.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
    obtain ⟨x, hx1, hx2⟩ := (hs'.and (Ioo_mem_nhdsLT hab)).exists
    have hx3 := hnn x ⟨hx2.1.le, hx2.2.le⟩
    rw [slope_def_field, ← h0, sub_zero] at hx1
    have : f x / (x - b) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hx3 (by linarith [hx2.2])
    linarith

/-- If `f' < 0` at every zero and `f b ≥ 0`, then `f a > 0` for `a < b`. -/
lemma cross_left {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Icc a b, f x = 0 → f' x < 0) (hb : 0 ≤ f b) : 0 < f a := by
  have := cross_up (f := fun x => f (-x)) (f' := fun x => - f' (-x)) (a := -b) (b := -a)
    (by linarith)
    (fun x hx => by
      have h1 := (hd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x (hasDerivAt_neg x)
      exact h1.congr_deriv (by ring))
    (fun x hx h0 => by
      have := h (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ h0
      linarith) (by simpa using hb)
  simpa using this

/-- If `f' < 0` at every zero and `f a ≤ 0`, then `f b < 0` for `b > a`. -/
lemma cross_right {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Icc a b, f x = 0 → f' x < 0) (ha : f a ≤ 0) : f b < 0 := by
  have := cross_up (f := fun x => - f x) (f' := fun x => - f' x) hab
    (fun x hx => (hd x hx).neg)
    (fun x hx h0 => by have := h x hx (by linarith); linarith) (by linarith)
  linarith

/-- A rate factor with a nonnegative order does not decrease. -/
lemma factor_mono {g m : ℝ → ℝ} (hg : ∀ x, 0 < x → 0 < g x)
    (hd : ∀ x, 0 < x → HasDerivAt g (m x * g x / x) x) (hm : ∀ x, 0 < x → 0 ≤ m x)
    {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') : g x ≤ g x' := by
  have hmono : MonotoneOn g (Icc x x') := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hd s (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      exact (hd s (hx.trans hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have h0 := hx.trans hs.1
      rw [(hd s h0).deriv]
      exact div_nonneg (mul_nonneg (hm s h0) (hg s h0).le) h0.le
  exact hmono ⟨le_refl _, hxx⟩ ⟨hxx, le_refl _⟩ hxx

/-- A rate factor of order at most `M` grows at most like the power `M`. -/
lemma factor_growth {g m : ℝ → ℝ} {M : ℝ} (hg : ∀ x, 0 < x → 0 < g x)
    (hd : ∀ x, 0 < x → HasDerivAt g (m x * g x / x) x) (hm : ∀ x, 0 < x → m x ≤ M)
    {s t : ℝ} (hst : s ≤ t) : g (Real.exp t) ≤ Real.exp (M * (t - s)) * g (Real.exp s) := by
  have hder : ∀ r, HasDerivAt (fun r => g (Real.exp r) * Real.exp (-(M * r)))
      ((m (Real.exp r) - M) * (g (Real.exp r) * Real.exp (-(M * r)))) r := by
    intro r
    have hp := Real.exp_pos r
    have h1 := (hd _ hp).comp r (Real.hasDerivAt_exp r)
    have h2 : HasDerivAt (fun r => -(M * r)) (-(M * 1)) r := ((hasDerivAt_id r).const_mul M).neg
    have h3 := h1.mul h2.exp
    refine h3.congr_deriv ?_
    simp only [Function.comp]
    field_simp
    ring
  have hanti : Antitone fun r => g (Real.exp r) * Real.exp (-(M * r)) := by
    refine antitone_of_deriv_nonpos (fun r => (hder r).differentiableAt) (fun r => ?_)
    rw [(hder r).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hm _ (Real.exp_pos r)])
      (mul_pos (hg _ (Real.exp_pos r)) (Real.exp_pos _)).le
  have h1 := hanti hst
  simp only at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (M * t)).le
  have h3 : g (Real.exp t) * Real.exp (-(M * t)) * Real.exp (M * t) = g (Real.exp t) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have h4 : g (Real.exp s) * Real.exp (-(M * s)) * Real.exp (M * t)
      = Real.exp (M * (t - s)) * g (Real.exp s) := by
    rw [mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
  rwa [h3, h4] at h2

end TuringDrive
