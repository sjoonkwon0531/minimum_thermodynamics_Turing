import TuringDrive.Routes

/-!
# The contrast bound (Lemma 2 and the algebraic part of Theorems 4 and 5)
-/

namespace TuringDrive

open Finset

/-- The scalar form of Lemma 2, with `E = r ^ 2` and `B = b ^ 2`. -/
lemma lemma2_scalar {r b P W : ℝ} (hr : 1 ≤ r) (hb : 1 ≤ b) (hP0 : 0 ≤ P)
    (h : W * (1 - P) ≤ r ^ 2 * (P * (1 - W))) :
    (r + b) ^ 2 * (1 + (b ^ 2 - 1) * W) ≤ (r * b + 1) ^ 2 * (1 + (b ^ 2 - 1) * P) := by
  have h1 : 0 < 1 + P * (r ^ 2 - 1) := by nlinarith [mul_nonneg hP0 (by nlinarith : 0 ≤ r ^ 2 - 1)]
  have h2 : W * (1 + P * (r ^ 2 - 1)) ≤ r ^ 2 * P := by nlinarith
  have h3 : 0 ≤ b ^ 2 - 1 := by nlinarith
  have h4 : 0 ≤ r ^ 2 - 1 := by nlinarith
  have h5 : (1 + (b ^ 2 - 1) * W) * (1 + P * (r ^ 2 - 1)) ≤ 1 + P * (r ^ 2 * b ^ 2 - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have h6 : (r * b + 1) ^ 2 * ((1 + P * (b ^ 2 - 1)) * (1 + P * (r ^ 2 - 1)))
      - (r + b) ^ 2 * (1 + P * (r ^ 2 * b ^ 2 - 1))
      = (r ^ 2 - 1) * (b ^ 2 - 1) * (r * b * P - (1 - P)) ^ 2 := by ring
  have h7 : 0 ≤ (r ^ 2 - 1) * (b ^ 2 - 1) * (r * b * P - (1 - P)) ^ 2 :=
    mul_nonneg (mul_nonneg h4 h3) (sq_nonneg _)
  have h8 : (r + b) ^ 2 * ((1 + (b ^ 2 - 1) * W) * (1 + P * (r ^ 2 - 1)))
      ≤ (r + b) ^ 2 * (1 + P * (r ^ 2 * b ^ 2 - 1)) :=
    mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
  refine le_of_mul_le_mul_right ?_ h1
  calc (r + b) ^ 2 * (1 + (b ^ 2 - 1) * W) * (1 + P * (r ^ 2 - 1))
      = (r + b) ^ 2 * ((1 + (b ^ 2 - 1) * W) * (1 + P * (r ^ 2 - 1))) := by ring
    _ ≤ (r * b + 1) ^ 2 * ((1 + P * (b ^ 2 - 1)) * (1 + P * (r ^ 2 - 1))) := by linarith
    _ = _ := by ring

variable {R : Type*} [Fintype R]

/-- **Lemma 2 with the reduction of Step 3.** Two weighted means of the values `ζ`, with weights
`π` and `π c`. Only routes with `c ≠ 1` need to satisfy `ζ e ≤ r ^ 2 ζ e'`. -/
theorem ratio_of_means {π c ζ : R → ℝ} {r b : ℝ} (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hπ : ∀ e, 0 ≤ π e) (hπ1 : ∑ e, π e = 1) (hc1 : ∀ e, 1 ≤ c e) (hcb : ∀ e, c e ≤ b ^ 2)
    (hζ : ∀ e, 0 < ζ e) (h : ∀ e, c e ≠ 1 → ∀ e', ζ e ≤ r ^ 2 * ζ e') :
    (r + b) ^ 2 * ∑ e, π e * c e * ζ e
      ≤ (r * b + 1) ^ 2 * ((∑ e, π e * c e) * ∑ e, π e * ζ e) := by
  classical
  set Z := ∑ e, π e * ζ e with hZ
  have hZ0 : 0 < Z := by
    have : ∃ e, 0 < π e := by
      by_contra hcon; push Not at hcon
      have : ∑ e, π e ≤ 0 := Finset.sum_nonpos fun e _ => hcon e
      linarith
    obtain ⟨e, he⟩ := this
    exact Finset.sum_pos' (fun e _ => mul_nonneg (hπ e) (hζ e).le)
      ⟨e, Finset.mem_univ _, mul_pos he (hζ e)⟩
  set κ := (r * b + 1) ^ 2 / (r + b) ^ 2 with hκ
  have hrb : 0 < (r + b) ^ 2 := by positivity
  -- catalyzed routes far above the mean
  set S := univ.filter fun e => c e ≠ 1 ∧ κ * Z < ζ e with hS
  set P := ∑ e ∈ S, π e with hP
  set W' := ∑ e ∈ S, π e * ζ e with hW'
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun e _ => hπ e
  have hPc : ∑ e ∈ Sᶜ, π e = 1 - P := by rw [← hπ1, ← Finset.sum_add_sum_compl S]; ring
  have hWc : ∑ e ∈ Sᶜ, π e * ζ e = Z - W' := by rw [hZ, ← Finset.sum_add_sum_compl S]; ring
  have hcross : W' * (1 - P) ≤ r ^ 2 * (P * (Z - W')) := by
    rw [← hPc, ← hWc, hW', hP, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e' _ => ?_
    have h1 := h e (Finset.mem_filter.1 he).2.1 e'
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hπ e) (hπ e'))
    linarith
  have hsc := lemma2_scalar (W := W' / Z) hr hb hP0 (by
    have h1 : W' / Z * (1 - P) = W' * (1 - P) / Z := by ring
    have h2 : r ^ 2 * (P * (1 - W' / Z)) = r ^ 2 * (P * (Z - W')) / Z := by
      field_simp
    rw [h1, h2]; exact div_le_div_of_nonneg_right hcross hZ0.le)
  have hsc' : Z + (b ^ 2 - 1) * W' ≤ κ * (Z + (b ^ 2 - 1) * (P * Z)) := by
    have h1 : 1 + (b ^ 2 - 1) * (W' / Z) ≤ κ * (1 + (b ^ 2 - 1) * P) := by
      rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hrb]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hZ0.le
    have h3 : (1 + (b ^ 2 - 1) * (W' / Z)) * Z = Z + (b ^ 2 - 1) * W' := by field_simp
    rw [h3] at h2; linarith
  have hterm : ∑ e, π e * (c e - 1) * (ζ e - κ * Z) ≤ (b ^ 2 - 1) * (W' - κ * (P * Z)) := by
    have h1 : (b ^ 2 - 1) * (W' - κ * (P * Z))
        = ∑ e ∈ S, (b ^ 2 - 1) * (π e * (ζ e - κ * Z)) := by
      rw [← Finset.mul_sum, hW', hP]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [h1, hS, Finset.sum_filter]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with hc
    · have h2 : 0 ≤ π e * (ζ e - κ * Z) := mul_nonneg (hπ e) (by linarith [hc.2])
      have h3 := mul_le_mul_of_nonneg_right (by linarith [hcb e] : c e - 1 ≤ b ^ 2 - 1) h2
      linarith
    · by_cases h1 : c e = 1
      · simp [h1]
      · have h2 : ζ e ≤ κ * Z := by by_contra hh; exact hc ⟨h1, by linarith⟩
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (hπ e) (by linarith [hc1 e])) (by linarith)
  have hsplit : ∑ e, π e * c e * ζ e - κ * ((∑ e, π e * c e) * Z)
      = (Z - κ * Z) + ∑ e, π e * (c e - 1) * (ζ e - κ * Z) := by
    have h1 : Z - κ * Z = ∑ e, (π e * ζ e - π e * (κ * Z)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
    rw [h1, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hfin : ∑ e, π e * c e * ζ e ≤ κ * ((∑ e, π e * c e) * Z) := by linarith
  rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hrb] at hfin
  linarith

/-- Two stationarity conditions, written as weighted means of `ζ`, limit the ratio `l ^ 2` of the
extreme values `xM` and `xm`. -/
theorem contrast_core {w c ζ : R → ℝ} {r b l xM xm : ℝ} (hr : 1 ≤ r) (hb : 1 ≤ b) (hl : 0 < l)
    (hxm : 0 < xm) (hlx : l ^ 2 * xm = xM)
    (hw : ∀ e, 0 < w e) [Nonempty R] (hc1 : ∀ e, 1 ≤ c e) (hcb : ∀ e, c e ≤ b ^ 2)
    (hζ : ∀ e, 0 < ζ e) (h : ∀ e, c e ≠ 1 → ∀ e', ζ e ≤ r ^ 2 * ζ e')
    (h1 : xM * ∑ e, w e * c e ≤ ∑ e, w e * c e * ζ e) (h2 : ∑ e, w e * ζ e ≤ xm * ∑ e, w e) :
    (r + b) * l ≤ r * b + 1 := by
  set W := ∑ e, w e with hW
  have hW0 : 0 < W := Finset.sum_pos (fun e _ => hw e) Finset.univ_nonempty
  have hC0 : 0 < ∑ e, w e * c e :=
    Finset.sum_pos (fun e _ => mul_pos (hw e) (by linarith [hc1 e])) Finset.univ_nonempty
  have h3 := ratio_of_means (π := fun e => w e / W) hr hb (fun e => (div_pos (hw e) hW0).le)
    (by rw [← Finset.sum_div, ← hW, div_self hW0.ne']) hc1 hcb hζ h
  have e1 : ∑ e, w e / W * c e * ζ e = (∑ e, w e * c e * ζ e) / W := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun e _ => by ring
  have e2 : ∑ e, w e / W * c e = (∑ e, w e * c e) / W := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun e _ => by ring
  have e3 : ∑ e, w e / W * ζ e = (∑ e, w e * ζ e) / W := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [e1, e2, e3] at h3
  have h4 : (∑ e, w e * ζ e) / W ≤ xm := by rwa [div_le_iff₀ hW0]
  have h5 : xM * ((∑ e, w e * c e) / W) ≤ (∑ e, w e * c e * ζ e) / W := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h1 hW0.le
  have hCW : 0 < (∑ e, w e * c e) / W := div_pos hC0 hW0
  have h6 : ((r + b) ^ 2 * xM) * ((∑ e, w e * c e) / W)
      ≤ ((r * b + 1) ^ 2 * xm) * ((∑ e, w e * c e) / W) := by
    have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (r + b))
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hCW.le)
      (sq_nonneg (r * b + 1))
    linarith
  have h9 := le_of_mul_le_mul_right h6 hCW
  rw [← hlx] at h9
  have h10 : ((r + b) * l) ^ 2 ≤ (r * b + 1) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hxm
    linarith
  have hrb : 0 < r * b := mul_pos (by linarith) (by linarith)
  exact (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) hl.le) (by linarith) two_ne_zero).1 h10

end TuringDrive
