import TuringDrive.Contrast
import TuringDrive.BothExchanged
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorems 4 and 5: drive and contrast
-/

namespace TuringDrive

open Finset Set

/-- `tanh (q t) / q` decreases with `q`: if `tanh (m₀ L / 4) < T tanh (n L / 4)` with `T ≤ 1`, then
`m₀ < n T`. -/
lemma order_needed {m₀ n L T : ℝ} (hm : 0 < m₀) (hL : 0 < L) (hT : T < 1) (hT0 : 0 ≤ T)
    (h : Real.tanh (m₀ * L / 4) ≤ Real.tanh (n * L / 4) * T) : m₀ < n * T := by
  have h0 : 0 < Real.tanh (m₀ * L / 4) := by
    have := tanh_strictMono (mul_pos hm hL)
    simpa using this
  have hmn : m₀ < n := by
    by_contra hc
    push Not at hc
    have h1 := tanh_mono (mul_le_mul_of_nonneg_right hc hL.le)
    have h2 := mul_le_mul_of_nonneg_right h1 hT0
    nlinarith
  have hn : 0 < n := hm.trans hmn
  -- `n sinh (m₀ t) cosh (n t) - m₀ sinh (n t) cosh (m₀ t)` increases with `t`
  have key : m₀ * Real.tanh (n * L / 4) < n * Real.tanh (m₀ * L / 4) := by
    set f : ℝ → ℝ := fun t => n * (Real.sinh (m₀ * t) * Real.cosh (n * t))
      - m₀ * (Real.sinh (n * t) * Real.cosh (m₀ * t)) with hf
    have hd : ∀ t, HasDerivAt f ((n ^ 2 - m₀ ^ 2) * (Real.sinh (m₀ * t) * Real.sinh (n * t))) t := by
      intro t
      have a1 : HasDerivAt (fun t => m₀ * t) (m₀ * 1) t := (hasDerivAt_id t).const_mul m₀
      have a2 : HasDerivAt (fun t => n * t) (n * 1) t := (hasDerivAt_id t).const_mul n
      refine (((a1.sinh.mul a2.cosh).const_mul n).sub
        ((a2.sinh.mul a1.cosh).const_mul m₀)).congr_deriv ?_
      ring
    have hmono : StrictMonoOn f (Icc 0 (L / 4)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t ht => ?_)
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      exact mul_pos (by nlinarith) (mul_pos (Real.sinh_pos_iff.2 (mul_pos hm ht.1))
        (Real.sinh_pos_iff.2 (mul_pos hn ht.1)))
    have h1 := hmono ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith : (0:ℝ) < L / 4)
    simp only [hf, mul_zero, Real.sinh_zero, zero_mul, sub_zero] at h1
    have c1 := Real.cosh_pos (m₀ * (L / 4))
    have c2 := Real.cosh_pos (n * (L / 4))
    have e1 : n * L / 4 = n * (L / 4) := by ring
    have e2 : m₀ * L / 4 = m₀ * (L / 4) := by ring
    rw [e1, e2, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      ← mul_div_assoc m₀ (Real.sinh _), ← mul_div_assoc n (Real.sinh _), div_lt_div_iff₀ c2 c1]
    linarith
  have h3 : 0 < Real.tanh (n * L / 4) := by
    have := tanh_strictMono (mul_pos hn hL)
    simpa using this
  have h4 := mul_le_mul_of_nonneg_left h hn.le
  refine lt_of_mul_lt_mul_right (a := Real.tanh (n * L / 4)) ?_ h3.le
  linarith

namespace Conversions

variable {R : Type*} [Fintype R] (C : Conversions R)

omit [Fintype R] in
/-- The factors `c_e = g_e(x') / g_e(x)` lie between 1 and `(x' / x) ^ M`. -/
lemma ratio_bounds {M : ℝ} (hmM : ∀ e s, 0 < s → C.m e s ≤ M) (e : R) {x x' : ℝ} (hx : 0 < x)
    (hxx : x ≤ x') : 1 ≤ C.g e x' / C.g e x ∧
      C.g e x' / C.g e x ≤ Real.exp (M * Real.log (x' / x) / 2) ^ 2 := by
  have hx' := hx.trans_le hxx
  have hg := C.g_pos e x hx
  refine ⟨(one_le_div hg).2 (C.g_mono e hx hxx), ?_⟩
  rw [div_le_iff₀ hg, z_sq]
  have h1 := factor_growth (C.g_pos e) (C.deriv e) (hmM e) (Real.log_le_log hx hxx)
  rwa [Real.exp_log hx', Real.exp_log hx, ← Real.log_div hx'.ne' hx.ne'] at h1

omit [Fintype R] in
/-- Uncatalyzed reactions have `c_e = 1`. -/
lemma ratio_uncatalyzed (e : R) (he : ¬ C.Cat e) {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') :
    C.g e x' / C.g e x = 1 := by
  have h0 : ∀ s, 0 < s → C.m e s ≤ 0 := by
    intro s hs
    by_contra hc
    exact he ⟨s, hs, fun h => hc h.le⟩
  have hx' := hx.trans_le hxx
  have h1 := factor_growth (C.g_pos e) (C.deriv e) h0 (Real.log_le_log hx hxx)
  rw [Real.exp_log hx', Real.exp_log hx, zero_mul, Real.exp_zero, one_mul] at h1
  rw [div_eq_one_iff_eq (C.g_pos e x hx).ne']
  exact le_antisymm h1 (C.g_mono e hx hxx)

lemma exp_half_sq {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') :
    Real.exp (Real.log (x' / x) / 2) ^ 2 * x = x' := by
  rw [z_sq, Real.exp_log (div_pos hx' hx), div_mul_cancel₀ _ hx.ne']

/-- The contrast bound from the signs of the conversion rate at one value of `y`. -/
lemma contrast_conversions [Nonempty R] {xm xM y M F : ℝ} (hxm : 0 < xm) (hx : xm ≤ xM)
    (hy : 0 < y) (hM : 0 ≤ M) (hF : 0 ≤ F) (hmM : ∀ e s, 0 < s → C.m e s ≤ M)
    (haff : ∀ e, C.Cat e → ∀ e', C.q e * C.p e' ≤ Real.exp (F / 2) ^ 2 * (C.p e * C.q e'))
    (h1 : 0 ≤ C.rate xM y) (h2 : C.rate xm y ≤ 0) :
    Real.tanh (Real.log (xM / xm) / 4)
      ≤ Real.tanh (M * Real.log (xM / xm) / 4) * Real.tanh (F / 4) := by
  have hxM := hxm.trans_le hx
  have hL : 0 ≤ Real.log (xM / xm) := Real.log_nonneg ((one_le_div hxm).2 hx)
  refine tanh_product (contrast_core (R := R) (w := fun e => C.g e xm * C.p e)
    (c := fun e => C.g e xM / C.g e xm) (ζ := fun e => C.q e * y / C.p e) (xM := xM) (xm := xm)
    (one_le_z hF) (one_le_z (mul_nonneg hM hL)) (Real.exp_pos _) hxm (exp_half_sq hxm hxM)
    (fun e => mul_pos (C.g_pos e xm hxm) (C.p_pos e))
    (fun e => (C.ratio_bounds hmM e hxm hx).1) (fun e => (C.ratio_bounds hmM e hxm hx).2)
    (fun e => div_pos (mul_pos (C.q_pos e) hy) (C.p_pos e)) ?_ ?_ ?_)
  · intro e he e'
    have hc : C.Cat e := by
      by_contra hc; exact he (C.ratio_uncatalyzed e hc hxm hx)
    have p1 := C.p_pos e
    have p2 := C.p_pos e'
    rw [mul_div_assoc', div_le_div_iff₀ p1 p2]
    have := mul_le_mul_of_nonneg_right (haff e hc e') hy.le
    linarith
  · have : C.rate xM y = ∑ e, C.g e xm * C.p e * (C.g e xM / C.g e xm) * (C.q e * y / C.p e)
        - xM * ∑ e, C.g e xm * C.p e * (C.g e xM / C.g e xm) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have p1 := (C.p_pos e).ne'
      have p2 := (C.g_pos e xm hxm).ne'
      field_simp
    linarith
  · have : C.rate xm y = ∑ e, C.g e xm * C.p e * (C.q e * y / C.p e)
        - xm * ∑ e, C.g e xm * C.p e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have p1 := (C.p_pos e).ne'
      field_simp
    linarith

/-- The same with the exchange of `A` as an additional route. -/
lemma contrast_exchange {xm xM y M F X γA : ℝ} (hxm : 0 < xm) (hx : xm ≤ xM)
    (hy : 0 < y) (hM : 0 ≤ M) (hF : 0 ≤ F) (hγA : 0 < γA) (hX : 0 < X)
    (hmM : ∀ e s, 0 < s → C.m e s ≤ M)
    (haff : ∀ e, C.Cat e → ∀ e', C.q e * C.p e' ≤ Real.exp (F / 2) ^ 2 * (C.p e * C.q e'))
    (hext : ∀ e, C.Cat e → C.q e * y ≤ Real.exp (F / 2) ^ 2 * (C.p e * X))
    (h1 : 0 ≤ C.rate xM y + γA * (X - xM)) (h2 : C.rate xm y + γA * (X - xm) ≤ 0) :
    Real.tanh (Real.log (xM / xm) / 4)
      ≤ Real.tanh (M * Real.log (xM / xm) / 4) * Real.tanh (F / 4) := by
  have hxM := hxm.trans_le hx
  have hL : 0 ≤ Real.log (xM / xm) := Real.log_nonneg ((one_le_div hxm).2 hx)
  let w : Option R → ℝ := fun o => o.elim γA fun e => C.g e xm * C.p e
  let c : Option R → ℝ := fun o => o.elim 1 fun e => C.g e xM / C.g e xm
  let ζ : Option R → ℝ := fun o => o.elim X fun e => C.q e * y / C.p e
  refine tanh_product (contrast_core (R := Option R) (w := w) (c := c) (ζ := ζ)
    (xM := xM) (xm := xm) (one_le_z hF) (one_le_z (mul_nonneg hM hL)) (Real.exp_pos _) hxm
    (exp_half_sq hxm hxM) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro (_ | e)
    · exact hγA
    · exact mul_pos (C.g_pos e xm hxm) (C.p_pos e)
  · rintro (_ | e)
    · exact le_refl _
    · exact (C.ratio_bounds hmM e hxm hx).1
  · rintro (_ | e)
    · exact one_le_pow₀ (one_le_z (mul_nonneg hM hL))
    · exact (C.ratio_bounds hmM e hxm hx).2
  · rintro (_ | e)
    · exact hX
    · exact div_pos (mul_pos (C.q_pos e) hy) (C.p_pos e)
  · rintro (_ | e) he o'
    · exact absurd rfl he
    · have hc : C.Cat e := by
        by_contra hc; exact he (C.ratio_uncatalyzed e hc hxm hx)
      have p1 := C.p_pos e
      rcases o' with _ | e'
      · change C.q e * y / C.p e ≤ _ * X
        rw [div_le_iff₀ p1]
        have := hext e hc
        linarith
      · have p2 := C.p_pos e'
        change C.q e * y / C.p e ≤ _ * (C.q e' * y / C.p e')
        rw [mul_div_assoc', div_le_div_iff₀ p1 p2]
        have := mul_le_mul_of_nonneg_right (haff e hc e') hy.le
        linarith
  · have : C.rate xM y = ∑ e, C.g e xm * C.p e * (C.g e xM / C.g e xm) * (C.q e * y / C.p e)
        - xM * ∑ e, C.g e xm * C.p e * (C.g e xM / C.g e xm) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have p1 := (C.p_pos e).ne'
      have p2 := (C.g_pos e xm hxm).ne'
      field_simp
    rw [Fintype.sum_option, Fintype.sum_option]
    change xM * (γA * 1 + ∑ e, C.g e xm * C.p e * (C.g e xM / C.g e xm))
      ≤ γA * 1 * X + ∑ e, C.g e xm * C.p e * (C.g e xM / C.g e xm) * (C.q e * y / C.p e)
    linarith
  · have : C.rate xm y = ∑ e, C.g e xm * C.p e * (C.q e * y / C.p e)
        - xm * ∑ e, C.g e xm * C.p e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have p1 := (C.p_pos e).ne'
      field_simp
    rw [Fintype.sum_option, Fintype.sum_option]
    change γA * X + ∑ e, C.g e xm * C.p e * (C.q e * y / C.p e)
      ≤ xm * (γA + ∑ e, C.g e xm * C.p e)
    linarith

/-- **Theorem 4, common part.** The contrast bound for a stationary state in which `a_B` at the
maximum of `a_A` (at `PM`) does not exceed `a_B` at the minimum of `a_A` (at `Pm`). `γB = 0` is
admitted, and then the loop through the reservoirs is absent. -/
theorem contrast_of_order [Nonempty R] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (D : Diffusion Ω) (x y : D.dom) (hx0 : ∀ P, 0 < x.1 P) (hy0 : ∀ P, 0 < y.1 P)
    {dA dB γA γB X Y : ℝ} (hdA : 0 < dA) (hdB : 0 < dB) (hγA : 0 < γA) (hγB : 0 ≤ γB)
    (hX : 0 < X) (hY : 0 < Y)
    (statA : ∀ P, dA * D.L x P = C.rate (x.1 P) (y.1 P) + γA * (X - x.1 P))
    (statB : ∀ P, dB * D.L y P = -C.rate (x.1 P) (y.1 P) + γB * (Y - y.1 P))
    {M F : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F) (hmM : ∀ e s, 0 < s → C.m e s ≤ M)
    (haff : ∀ e, C.Cat e → ∀ e', Real.log ((C.q e * C.p e') / (C.p e * C.q e')) ≤ F)
    (hext : 0 < γB → ∀ e, C.Cat e → Real.log ((C.q e * Y) / (C.p e * X)) ≤ F)
    (PM Pm : Ω) (hPM : ∀ Q, x.1 Q ≤ x.1 PM) (hPm : ∀ Q, x.1 Pm ≤ x.1 Q)
    (hord : y.1 PM ≤ y.1 Pm) :
    Real.tanh (Real.log (x.1 PM / x.1 Pm) / 4)
      ≤ Real.tanh (M * Real.log (x.1 PM / x.1 Pm) / 4) * Real.tanh (F / 4) := by
  have haff' : ∀ e, C.Cat e → ∀ e', C.q e * C.p e'
      ≤ Real.exp (F / 2) ^ 2 * (C.p e * C.q e') := fun e he e' =>
    of_affinity (mul_pos (C.q_pos e) (C.p_pos e')) (mul_pos (C.p_pos e) (C.q_pos e'))
      (haff e he e')
  have hxmM : x.1 Pm ≤ x.1 PM := hPM Pm
  have sPM : 0 ≤ C.rate (x.1 PM) (y.1 PM) + γA * (X - x.1 PM) := by
    rw [← statA]; exact mul_nonneg hdA.le (D.at_max x PM hPM)
  have sPm : C.rate (x.1 Pm) (y.1 Pm) + γA * (X - x.1 Pm) ≤ 0 := by
    rw [← statA]; exact mul_nonpos_of_nonneg_of_nonpos hdA.le (D.at_min x Pm hPm)
  have sPm' : C.rate (x.1 Pm) (y.1 PM) + γA * (X - x.1 Pm) ≤ 0 := by
    linarith [C.rate_up_le (hx0 Pm) hord]
  have sPM' : 0 ≤ C.rate (x.1 PM) (y.1 Pm) + γA * (X - x.1 PM) := by
    linarith [C.rate_up_le (hx0 PM) hord]
  by_cases hI : x.1 Pm ≤ X ∧ X ≤ x.1 PM
  · -- Case I
    have h1 := mul_nonneg hγA.le (sub_nonneg.2 hI.1)
    have h2 := mul_nonneg hγA.le (sub_nonneg.2 hI.2)
    exact C.contrast_conversions (hx0 Pm) hxmM (hy0 PM) hM hF hmM haff' (by linarith) (by linarith)
  -- the exchange of `B` is present
  have hγB' : 0 < γB := by
    rcases hγB.lt_or_eq with h | h
    · exact h
    exfalso
    have i1 : D.int (dA • D.L x + dB • D.L y) = 0 := by
      rw [map_add, map_smul, map_smul, D.int_L, D.int_L]; simp
    have i2 : ∀ P, (dA • D.L x + dB • D.L y) P = γA * (X - x.1 P) := by
      intro P
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [statA, statB, ← h]; ring
    rcases not_and_or.1 hI with h3 | h3 <;> push Not at h3
    · have h4 : -(dA • D.L x + dB • D.L y) = 0 := D.int_faithful _ (fun P => by
        rw [ContinuousMap.neg_apply, i2]
        have := mul_nonneg hγA.le (sub_nonneg.2 (h3.le.trans (hPm P)))
        linarith) (by rw [map_neg, i1, neg_zero])
      have h5 := congrArg (fun f : C(Ω, ℝ) => f Pm) h4
      simp only [ContinuousMap.neg_apply, i2, ContinuousMap.zero_apply] at h5
      have := mul_pos hγA (sub_pos.2 h3)
      linarith
    · have h4 : (dA • D.L x + dB • D.L y) = 0 := D.int_faithful _ (fun P => by
        rw [i2]
        exact mul_nonneg hγA.le (sub_nonneg.2 ((hPM P).trans h3.le))) i1
      have h5 := congrArg (fun f : C(Ω, ℝ) => f PM) h4
      simp only [i2, ContinuousMap.zero_apply] at h5
      have := mul_pos hγA (sub_pos.2 h3)
      linarith
  have hext' : ∀ e, C.Cat e → C.q e * Y ≤ Real.exp (F / 2) ^ 2 * (C.p e * X) := fun e he =>
    of_affinity (mul_pos (C.q_pos e) hY) (mul_pos (C.p_pos e) hX) (hext hγB' e he)
  have : Nonempty Ω := ⟨PM⟩
  -- elimination of the rate
  set u : D.dom := x - ⟨_, D.const_mem X⟩ with hu
  set v : D.dom := y - ⟨_, D.const_mem Y⟩ with hv
  have hu1 : ∀ P, u.1 P = x.1 P - X := fun P => rfl
  have hv1 : ∀ P, v.1 P = y.1 P - Y := fun P => rfl
  have hLu : D.L u = D.L x := by rw [hu, map_sub, D.L_const, sub_zero]
  have hLv : D.L v = D.L y := by rw [hv, map_sub, D.L_const, sub_zero]
  have key := D.elimination u v (dA • D.L u + γA • u.1) (γA := γA) (γB := γB) hdB rfl (by
    ext P
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.neg_apply,
      smul_eq_mul, hLu, hLv, statA, statB, hu1, hv1]
    ring)
  set k := dA / dB with hk
  have hk0 : 0 < k := div_pos hdA hdB
  set n : D.dom := v + k • u with hn
  have hn1 : ∀ P, n.1 P = v.1 P + k * u.1 P := fun P => rfl
  have key' : ∀ P, dB * D.L n P + γB * n.1 P = (γB * k - γA) * u.1 P := fun P => by
    have := congrArg (fun f : C(Ω, ℝ) => f P) key
    simpa using this
  rcases not_and_or.1 hI with h3 | h3 <;> push Not at h3
  · -- Case II: `X < min x`
    obtain ⟨Q, hQ⟩ := isCompact_univ.exists_isMaxOn univ_nonempty n.1.continuous.continuousOn
    have hQ' : ∀ P, n.1 P ≤ n.1 Q := fun P => hQ.2 (mem_univ P)
    have h4 := key' Q
    have h5 := mul_nonneg hdB.le (D.at_max n Q hQ')
    have uQ0 : 0 ≤ u.1 Q := by rw [hu1]; linarith [hPm Q]
    have uQ1 : u.1 Q ≤ u.1 PM := by rw [hu1, hu1]; linarith [hPM Q]
    have h6 : γB * n.1 PM ≤ (γB * k - γA) * u.1 Q := by
      have := mul_le_mul_of_nonneg_left (hQ' PM) hγB'.le
      linarith
    have h7 : γB * v.1 PM ≤ 0 := by
      have h8 : γB * v.1 PM = γB * n.1 PM - γB * k * u.1 PM := by rw [hn1]; ring
      have h9 := mul_le_mul_of_nonneg_left uQ1 (mul_pos hγB' hk0).le
      have h10 := mul_nonneg hγA.le uQ0
      linarith
    have hyY : y.1 PM ≤ Y := by
      by_contra hc
      push Not at hc
      have := mul_pos hγB' (sub_pos.2 hc)
      rw [hv1] at h7; linarith
    exact C.contrast_exchange (hx0 Pm) hxmM (hy0 PM) hM hF hγA hX hmM haff'
      (fun e he => (mul_le_mul_of_nonneg_left hyY (C.q_pos e).le).trans (hext' e he)) sPM sPm'
  · -- Case III: `max x < X`
    obtain ⟨Q, hQ⟩ := isCompact_univ.exists_isMinOn univ_nonempty n.1.continuous.continuousOn
    have hQ' : ∀ P, n.1 Q ≤ n.1 P := fun P => hQ.2 (mem_univ P)
    have h4 := key' Q
    have h5 := mul_nonpos_of_nonneg_of_nonpos hdB.le (D.at_min n Q hQ')
    have uQ0 : u.1 Q ≤ 0 := by rw [hu1]; linarith [hPM Q]
    have uQ1 : u.1 Pm ≤ u.1 Q := by rw [hu1, hu1]; linarith [hPm Q]
    have h6 : (γB * k - γA) * u.1 Q ≤ γB * n.1 Pm := by
      have := mul_le_mul_of_nonneg_left (hQ' Pm) hγB'.le
      linarith
    have h7 : 0 ≤ γB * v.1 Pm := by
      have h8 : γB * v.1 Pm = γB * n.1 Pm - γB * k * u.1 Pm := by rw [hn1]; ring
      have h9 := mul_le_mul_of_nonneg_left uQ1 (mul_pos hγB' hk0).le
      have h10 := mul_nonneg hγA.le (neg_nonneg.2 uQ0)
      linarith
    have hyY : Y ≤ y.1 Pm := by
      by_contra hc
      push Not at hc
      have := mul_pos hγB' (sub_pos.2 hc)
      rw [hv1] at h7; linarith
    -- the maximum of `y`
    obtain ⟨S, hS⟩ := isCompact_univ.exists_isMaxOn univ_nonempty y.1.continuous.continuousOn
    have hS' : ∀ P, y.1 P ≤ y.1 S := fun P => hS.2 (mem_univ P)
    have h8 : 0 ≤ -C.rate (x.1 S) (y.1 S) + γB * (Y - y.1 S) := by
      rw [← statB]; exact mul_nonneg hdB.le (D.at_max y S hS')
    have h9 : C.rate (x.1 S) (y.1 S) ≤ 0 := by
      have := mul_nonneg hγB'.le (sub_nonneg.2 (hyY.trans (hS' Pm)))
      linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset R))
      (f := fun e => C.g e (x.1 S) * (C.q e * y.1 S - C.p e * x.1 S)) (g := fun _ => (0:ℝ))
      Finset.univ_nonempty (by simpa [rate] using h9)
    have h10 : C.q i * y.1 S ≤ C.p i * x.1 S := by
      by_contra hc
      push Not at hc
      have := mul_pos (C.g_pos i _ (hx0 S)) (sub_pos.2 hc)
      linarith
    have h11 : C.q i * y.1 Pm ≤ C.p i * X :=
      ((mul_le_mul_of_nonneg_left (hS' Pm) (C.q_pos i).le).trans h10).trans
        (mul_le_mul_of_nonneg_left ((hPM S).trans h3.le) (C.p_pos i).le)
    refine C.contrast_exchange (hx0 Pm) hxmM (hy0 Pm) hM hF hγA hX hmM haff' (fun e he => ?_)
      sPM' sPm
    have h12 := mul_le_mul_of_nonneg_right (haff' e he i) (hy0 Pm).le
    have h13 := mul_le_mul_of_nonneg_left h11
      (mul_pos (pow_pos (Real.exp_pos (F / 2)) 2) (C.p_pos e)).le
    refine le_of_mul_le_mul_right (a := C.p i) ?_ (C.p_pos i)
    linarith

/-- **Theorem 4 (b).** For `γA / dA ≤ 2 γB / dB` the contrast bound holds for every stationary
state. -/
theorem contrast_bound [Nonempty R] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (D : Diffusion Ω) (x y : D.dom) (hx0 : ∀ P, 0 < x.1 P) (hy0 : ∀ P, 0 < y.1 P)
    {dA dB γA γB X Y : ℝ} (hdA : 0 < dA) (hdB : 0 < dB) (hγA : 0 < γA) (hγB : 0 < γB)
    (hX : 0 < X) (hY : 0 < Y)
    (statA : ∀ P, dA * D.L x P = C.rate (x.1 P) (y.1 P) + γA * (X - x.1 P))
    (statB : ∀ P, dB * D.L y P = -C.rate (x.1 P) (y.1 P) + γB * (Y - y.1 P))
    {M F : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F) (hmM : ∀ e s, 0 < s → C.m e s ≤ M)
    (haff : ∀ e, C.Cat e → ∀ e', Real.log ((C.q e * C.p e') / (C.p e * C.q e')) ≤ F)
    (hext : ∀ e, C.Cat e → Real.log ((C.q e * Y) / (C.p e * X)) ≤ F)
    (hratio : γA / dA ≤ 2 * (γB / dB))
    (PM Pm : Ω) (hPM : ∀ Q, x.1 Q ≤ x.1 PM) (hPm : ∀ Q, x.1 Pm ≤ x.1 Q) :
    Real.tanh (Real.log (x.1 PM / x.1 Pm) / 4)
      ≤ Real.tanh (M * Real.log (x.1 PM / x.1 Pm) / 4) * Real.tanh (F / 4) := by
  refine C.contrast_of_order D x y hx0 hy0 hdA hdB hγA hγB.le hX hY statA statB hM hF hmM haff
    (fun _ => hext) PM Pm hPM hPm ?_
  have : Nonempty Ω := ⟨PM⟩
  set u : D.dom := x - ⟨_, D.const_mem X⟩ with hu
  set v : D.dom := y - ⟨_, D.const_mem Y⟩ with hv
  have hu1 : ∀ P, u.1 P = x.1 P - X := fun P => rfl
  have hv1 : ∀ P, v.1 P = y.1 P - Y := fun P => rfl
  have hLu : D.L u = D.L x := by rw [hu, map_sub, D.L_const, sub_zero]
  have hLv : D.L v = D.L y := by rw [hv, map_sub, D.L_const, sub_zero]
  have key := D.elimination u v (dA • D.L u + γA • u.1) (γA := γA) (γB := γB) hdB rfl (by
    ext P
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.neg_apply,
      smul_eq_mul, hLu, hLv, statA, statB, hu1, hv1]
    ring)
  set k := dA / dB with hk
  have hk0 : 0 < k := div_pos hdA hdB
  have hrk : γA ≤ 2 * (γB * k) := by
    rw [div_le_iff₀ hdA] at hratio
    have : 2 * (γB / dB) * dA = 2 * (γB * k) := by rw [hk]; ring
    linarith
  set n : D.dom := v + k • u with hn
  have hn1 : ∀ P, n.1 P = v.1 P + k * u.1 P := fun P => rfl
  have key' : ∀ P, dB * D.L n P + γB * n.1 P = (γB * k - γA) * u.1 P := fun P => by
    have := congrArg (fun f : C(Ω, ℝ) => f P) key
    simpa using this
  obtain ⟨Q, hQ⟩ := isCompact_univ.exists_isMaxOn univ_nonempty n.1.continuous.continuousOn
  obtain ⟨S, hS⟩ := isCompact_univ.exists_isMinOn univ_nonempty n.1.continuous.continuousOn
  have hQ' : ∀ P, n.1 P ≤ n.1 Q := fun P => hQ.2 (mem_univ P)
  have hS' : ∀ P, n.1 S ≤ n.1 P := fun P => hS.2 (mem_univ P)
  have a1 := key' Q
  have a2 := mul_nonneg hdB.le (D.at_max n Q hQ')
  have a3 := key' S
  have a4 := mul_nonpos_of_nonneg_of_nonpos hdB.le (D.at_min n S hS')
  have a5 := mul_le_mul_of_nonneg_left (hQ' PM) hγB.le
  have a6 := mul_le_mul_of_nonneg_left (hS' Pm) hγB.le
  set w := x.1 PM - x.1 Pm with hw
  have hw0 : 0 ≤ w := sub_nonneg.2 (hPM Pm)
  have b1 : u.1 Q - u.1 S ≤ w := by rw [hu1, hu1]; linarith [hPM Q, hPm S]
  have b2 : -w ≤ u.1 Q - u.1 S := by rw [hu1, hu1]; linarith [hPM S, hPm Q]
  have h1 : γB * (n.1 PM - n.1 Pm) ≤ (γB * k - γA) * (u.1 Q - u.1 S) := by linarith
  have h2 : (γB * k - γA) * (u.1 Q - u.1 S) ≤ γB * k * w := by
    rcases le_total 0 (γB * k - γA) with h | h
    · have := mul_le_mul_of_nonneg_left b1 h
      have := mul_nonneg hγA.le hw0
      linarith
    · have := mul_le_mul_of_nonpos_left b2 h
      have := mul_le_mul_of_nonneg_right hrk hw0
      linarith
  have h3 : γB * (y.1 PM - y.1 Pm) = γB * (n.1 PM - n.1 Pm) - γB * k * w := by
    rw [hn1, hn1, hv1, hv1, hu1, hu1, hw]; ring
  by_contra hc
  push Not at hc
  have := mul_pos hγB (sub_pos.2 hc)
  linarith

/-- **Corollary (i), (ii).** A nonuniform state requires `F > Λ` and
`F > 2 ln [(M + 1) / (M - 1)]`. -/
theorem contrast_corollary {L M F : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (h : Real.tanh (L / 4) ≤ Real.tanh (M * L / 4) * Real.tanh (F / 4)) :
    L < F ∧ 1 < M ∧ 2 * Real.log ((M + 1) / (M - 1)) < F := by
  have h1 : 1 < M * Real.tanh (F / 4) :=
    order_needed one_pos hL (tanh_lt_one F) (tanh_nonneg hF) (by rwa [one_mul])
  obtain ⟨h2, h3⟩ := strict_threshold hM h1
  refine ⟨?_, h2, h3⟩
  by_contra hc
  push Not at hc
  have h4 := tanh_mono hc
  have h5 := tanh_lt_one (M * L)
  have h6 : 0 < Real.tanh (F / 4) := by
    by_contra h7
    push Not at h7
    have := mul_nonpos_of_nonneg_of_nonpos hM h7
    linarith
  have := mul_lt_mul_of_pos_right h5 h6
  linarith

/-- Net rate of `m₀ A ← B` in a closed system. -/
noncomputable def closedRate (m₀ x y : ℝ) : ℝ := ∑ e, C.g e x * (C.q e * y - C.p e * x ^ m₀)

/-- **Theorem 5.** Closed systems with conversions `m₀ A ⇌ B`. The domain is connected: `L u = 0`
only for constant `u`. `Λ` and `Λ_B` are the logarithmic contrasts of `a_A` and `a_B`. -/
theorem closed_system [Nonempty R] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (D : Diffusion Ω) (hconn : ∀ u : D.dom, D.L u = 0 → ∀ P Q, u.1 P = u.1 Q)
    (x y : D.dom) (hx0 : ∀ P, 0 < x.1 P) (hy0 : ∀ P, 0 < y.1 P)
    {dA dB m₀ : ℝ} (hdA : 0 < dA) (hdB : 0 < dB) (hm₀ : 0 < m₀)
    (statA : ∀ P, dA * D.L x P = m₀ * C.closedRate m₀ (x.1 P) (y.1 P))
    (statB : ∀ P, dB * D.L y P = -C.closedRate m₀ (x.1 P) (y.1 P))
    {n F : ℝ} (hn : 0 ≤ n) (hF : 0 ≤ F) (hmn : ∀ e s, 0 < s → C.m e s ≤ n)
    (haff : ∀ e, C.Cat e → ∀ e', Real.log ((C.q e * C.p e') / (C.p e * C.q e')) ≤ F)
    (PM Pm QM Qm : Ω) (hPM : ∀ Q, x.1 Q ≤ x.1 PM) (hPm : ∀ Q, x.1 Pm ≤ x.1 Q)
    (hQM : ∀ Q, y.1 Q ≤ y.1 QM) (hQm : ∀ Q, y.1 Qm ≤ y.1 Q) :
    let Λ := Real.log (x.1 PM / x.1 Pm)
    let ΛB := Real.log (y.1 QM / y.1 Qm)
    Real.tanh ((m₀ * Λ + ΛB) / 4) ≤ Real.tanh (n * Λ / 4) * Real.tanh (F / 4) ∧
      (x.1 Pm < x.1 PM → Real.tanh (m₀ * Λ / 4) < Real.tanh (n * Λ / 4) * Real.tanh (F / 4) ∧
        m₀ < n ∧ 2 * Real.log ((n + m₀) / (n - m₀)) < F) := by
  intro Λ ΛB
  have hxmM : x.1 Pm ≤ x.1 PM := hPM Pm
  have hxm := hx0 Pm
  have hxM := hx0 PM
  have hL : 0 ≤ Λ := Real.log_nonneg ((one_le_div hxm).2 hxmM)
  -- `d_A x + m₀ d_B y` is constant
  have hc := hconn (dA • x + (m₀ * dB) • y) (by
    rw [map_add, map_smul, map_smul]
    ext P
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.zero_apply]
    rw [mul_assoc, statA, statB]; ring)
  have hc' : ∀ P Q, dA * x.1 P + m₀ * dB * y.1 P = dA * x.1 Q + m₀ * dB * y.1 Q := fun P Q => hc P Q
  have hmd : 0 < m₀ * dB := mul_pos hm₀ hdB
  have hanti : ∀ P Q, x.1 P ≤ x.1 Q → y.1 Q ≤ y.1 P := by
    intro P Q h
    have h1 := mul_le_mul_of_nonneg_left h hdA.le
    exact le_of_mul_le_mul_left (by linarith [hc' P Q]) hmd
  have e1 : y.1 QM = y.1 Pm := le_antisymm (hanti Pm QM (hPm QM)) (hQM Pm)
  have e2 : y.1 Qm = y.1 PM := le_antisymm (hQm PM) (hanti Qm PM (hPM Qm))
  have hy1 := hy0 PM
  have hy2 := hy0 Pm
  have sPM : 0 ≤ C.closedRate m₀ (x.1 PM) (y.1 PM) := by
    have := mul_nonneg hdA.le (D.at_max x PM hPM)
    rw [statA] at this
    exact nonneg_of_mul_nonneg_right this hm₀
  have sPm : C.closedRate m₀ (x.1 Pm) (y.1 Pm) ≤ 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos hdA.le (D.at_min x Pm hPm)
    rw [statA] at this
    by_contra hcon
    push Not at hcon
    have := mul_pos hm₀ hcon
    linarith
  have haff' : ∀ e, C.Cat e → ∀ e', C.q e * C.p e'
      ≤ Real.exp (F / 2) ^ 2 * (C.p e * C.q e') := fun e he e' =>
    of_affinity (mul_pos (C.q_pos e) (C.p_pos e')) (mul_pos (C.p_pos e) (C.q_pos e'))
      (haff e he e')
  set qM := (x.1 PM) ^ m₀ with hqM
  set qm := (x.1 Pm) ^ m₀ with hqm
  have hqM0 : 0 < qM := Real.rpow_pos_of_pos hxM _
  have hqm0 : 0 < qm := Real.rpow_pos_of_pos hxm _
  have hfirst : Real.tanh ((m₀ * Λ + ΛB) / 4) ≤ Real.tanh (n * Λ / 4) * Real.tanh (F / 4) := by
    refine tanh_product (contrast_core (R := R) (w := fun e => C.g e (x.1 Pm) * C.p e)
      (c := fun e => C.g e (x.1 PM) / C.g e (x.1 Pm)) (ζ := fun e => C.q e / C.p e)
      (xM := qM / y.1 PM) (xm := qm / y.1 Pm)
      (one_le_z hF) (one_le_z (mul_nonneg hn hL)) (Real.exp_pos _) (div_pos hqm0 hy2) ?_
      (fun e => mul_pos (C.g_pos e _ hxm) (C.p_pos e))
      (fun e => (C.ratio_bounds hmn e hxm hxmM).1) (fun e => (C.ratio_bounds hmn e hxm hxmM).2)
      (fun e => div_pos (C.q_pos e) (C.p_pos e)) ?_ ?_ ?_)
    · have h1 : Real.exp (m₀ * Λ) = qM / qm := by
        rw [hqM, hqm, ← Real.div_rpow hxM.le hxm.le, Real.rpow_def_of_pos (div_pos hxM hxm),
          mul_comm]
      have h2 : Real.exp ΛB = y.1 Pm / y.1 PM := by
        change Real.exp (Real.log (y.1 QM / y.1 Qm)) = _
        rw [e1, e2, Real.exp_log (div_pos hy2 hy1)]
      rw [z_sq, Real.exp_add, h1, h2]
      field_simp
    · intro e he e'
      have hcat : C.Cat e := by
        by_contra hcat; exact he (C.ratio_uncatalyzed e hcat hxm hxmM)
      rw [mul_div_assoc', div_le_div_iff₀ (C.p_pos e) (C.p_pos e')]
      have := haff' e hcat e'
      linarith
    · have : C.closedRate m₀ (x.1 PM) (y.1 PM)
          = y.1 PM * ∑ e, C.g e (x.1 Pm) * C.p e * (C.g e (x.1 PM) / C.g e (x.1 Pm))
              * (C.q e / C.p e)
            - qM * ∑ e, C.g e (x.1 Pm) * C.p e * (C.g e (x.1 PM) / C.g e (x.1 Pm)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        have p1 := (C.p_pos e).ne'
        have p2 := (C.g_pos e _ hxm).ne'
        field_simp
        rw [hqM]
      rw [div_mul_eq_mul_div, div_le_iff₀ hy1]
      linarith
    · have : C.closedRate m₀ (x.1 Pm) (y.1 Pm)
          = y.1 Pm * ∑ e, C.g e (x.1 Pm) * C.p e * (C.q e / C.p e)
            - qm * ∑ e, C.g e (x.1 Pm) * C.p e := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        have p1 := (C.p_pos e).ne'
        field_simp
        rw [hqm]
      rw [div_mul_eq_mul_div, le_div_iff₀ hy2]
      linarith
  refine ⟨hfirst, fun hlt => ?_⟩
  have hL0 : 0 < Λ := Real.log_pos ((one_lt_div hxm).2 hlt)
  have hylt : y.1 PM < y.1 Pm := by
    have h1 := mul_lt_mul_of_pos_left hlt hdA
    exact lt_of_mul_lt_mul_left (by linarith [hc' PM Pm]) hmd.le
  have hLB : 0 < ΛB := by
    change 0 < Real.log (y.1 QM / y.1 Qm)
    rw [e1, e2]; exact Real.log_pos ((one_lt_div hy1).2 hylt)
  have hsecond := (tanh_strictMono (by linarith : m₀ * Λ < m₀ * Λ + ΛB)).trans_le hfirst
  have h1 := order_needed hm₀ hL0 (tanh_lt_one F) (tanh_nonneg hF) hsecond.le
  have h2 : 1 < n / m₀ * Real.tanh (F / 4) := by
    rw [div_mul_eq_mul_div, one_lt_div hm₀]; exact h1
  obtain ⟨h3, h4⟩ := strict_threshold (div_nonneg hn hm₀.le) h2
  have h5 : m₀ < n := (one_lt_div hm₀).1 h3
  refine ⟨hsecond, h5, ?_⟩
  have h6 : (n / m₀ + 1) / (n / m₀ - 1) = (n + m₀) / (n - m₀) := by
    have h7 : n - m₀ ≠ 0 := (sub_pos.2 h5).ne'
    have h8 : n / m₀ - 1 ≠ 0 := (sub_pos.2 h3).ne'
    rw [div_eq_div_iff h8 h7]; field_simp
  rwa [h6] at h4

end Conversions
end TuringDrive
