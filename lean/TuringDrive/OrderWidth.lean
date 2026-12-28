import TuringDrive.ContrastBound

/-!
# Orders of both signs in closed systems, and the optimality of the onset bound
-/

namespace TuringDrive

open Finset Set

/-- Two weighted means when all pairs of routes with a catalyzed member satisfy the affinity bound.
The orders may have both signs: only the ratio `cM / cm ≤ b ^ 2` of the factors matters, and all
uncatalyzed routes share the factor `c₀`. -/
theorem contrast_core_width {R : Type*} [Fintype R] [Nonempty R] {w c ζ : R → ℝ} {U : R → Prop}
    {r b l xM xm c₀ cm : ℝ} (hr : 1 ≤ r) (hb : 1 ≤ b) (hl : 0 < l) (hxm : 0 < xm)
    (hlx : l ^ 2 * xm = xM) (hw : ∀ e, 0 < w e) (hcm : 0 < cm) (hc1 : ∀ e, cm ≤ c e)
    (hcb : ∀ e, c e ≤ b ^ 2 * cm) (hζ : ∀ e, 0 < ζ e) (hU : ∀ e, U e → c e = c₀)
    (h : ∀ e e', ¬ (U e ∧ U e') → ζ e ≤ r ^ 2 * ζ e')
    (h1 : xM * ∑ e, w e * c e ≤ ∑ e, w e * c e * ζ e) (h2 : ∑ e, w e * ζ e ≤ xm * ∑ e, w e) :
    (r + b) * l ≤ r * b + 1 := by
  classical
  set S := univ.filter U with hS
  set A := ∑ e ∈ S, w e with hA
  set Z := ∑ e ∈ S, w e * ζ e with hZ
  -- the uncatalyzed routes are replaced by their mean
  let η : R → ℝ := fun e => if U e then Z / A else ζ e
  have hApos : ∀ e, U e → 0 < A := fun e he =>
    Finset.sum_pos (fun i _ => hw i) ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  have hη : ∀ f : R → ℝ, (∀ e, U e → f e = 1) →
      ∑ e, w e * f e * η e = ∑ e, w e * f e * ζ e := by
    intro f hf
    rw [← Finset.sum_filter_add_sum_filter_not univ U, ← Finset.sum_filter_add_sum_filter_not
      (s := univ) (p := U) (f := fun e => w e * f e * ζ e)]
    congr 1
    · have e1 : ∑ e ∈ univ.filter U, w e * f e * η e = ∑ e ∈ S, w e * (Z / A) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hu := (Finset.mem_filter.1 he).2
        simp only [η, hu, if_true, hf e hu, mul_one]
      have e2 : ∑ e ∈ univ.filter U, w e * f e * ζ e = Z := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [hf e (Finset.mem_filter.1 he).2, mul_one]
      rw [e1, e2, ← Finset.sum_mul]
      by_cases hex : ∃ e, U e
      · obtain ⟨e, he⟩ := hex
        exact mul_div_cancel₀ _ (hApos e he).ne'
      · have : S = ∅ := Finset.filter_eq_empty_iff.2 fun e _ he => hex ⟨e, he⟩
        simp [hZ, this]
    · refine Finset.sum_congr rfl fun e he => ?_
      simp only [η, (Finset.mem_filter.1 he).2, if_false]
  have hZpos : ∀ e, U e → 0 < Z := fun e he =>
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hζ i))
      ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hηpos : ∀ e, 0 < η e := by
    intro e
    by_cases he : U e
    · simp only [η, he, if_true]; exact div_pos (hZpos e he) (hApos e he)
    · simp only [η, he, if_false]; exact hζ e
  have hηr : ∀ e e', η e ≤ r ^ 2 * η e' := by
    intro e e'
    by_cases he : U e <;> by_cases he' : U e'
    · simp only [η, he, he', if_true]
      have := div_pos (hZpos e he) (hApos e he)
      nlinarith
    · simp only [η, he, he', if_true, if_false]
      rw [div_le_iff₀ (hApos e he), hA, hZ, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (h i e' fun hh => he' hh.2) (hw i).le
      linarith
    · simp only [η, he, he', if_true, if_false]
      rw [mul_div_assoc', le_div_iff₀ (hApos e' he'), hA, hZ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (h e i fun hh => he hh.1) (hw i).le
      linarith
    · simp only [η, he, he', if_false]; exact h e e' fun hh => he hh.1
  -- scaled factors
  have hscale : ∀ v : R → ℝ, ∑ e, w e * (c e / cm) * v e = (∑ e, w e * c e * v e) / cm := by
    intro v; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun e _ => by ring
  have hscale1 : ∑ e, w e * (c e / cm) = (∑ e, w e * c e) / cm := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun e _ => by ring
  have hcη : ∑ e, w e * c e * η e = ∑ e, w e * c e * ζ e := by
    by_cases hex : ∃ e, U e
    · obtain ⟨i, hi⟩ := hex
      have hc₀ : c₀ ≠ 0 := by rw [← hU i hi]; exact (hcm.trans_le (hc1 i)).ne'
      have := hη (fun e => c e / c₀) fun e he => by rw [hU e he, div_self hc₀]
      have e3 : ∀ v : R → ℝ, ∑ e, w e * (c e / c₀) * v e = (∑ e, w e * c e * v e) / c₀ := by
        intro v; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun e _ => by ring
      rw [e3, e3] at this
      exact (div_left_inj' hc₀).1 this
    · refine Finset.sum_congr rfl fun e _ => ?_
      have he : ¬ U e := fun he => hex ⟨e, he⟩
      simp only [η, he, if_false]
  have h2' : ∑ e, w e * η e = ∑ e, w e * ζ e := by
    have := hη (fun _ => 1) fun _ _ => rfl
    simpa using this
  refine contrast_core (R := R) (w := w) (c := fun e => c e / cm) (ζ := η) hr hb hl hxm hlx hw
    (fun e => (one_le_div hcm).2 (hc1 e)) (fun e => (div_le_iff₀ hcm).2 (hcb e)) hηpos
    (fun e _ e' => hηr e e') ?_ ?_
  · rw [hscale, hscale1, hcη, mul_div_assoc']
    exact div_le_div_of_nonneg_right h1 hcm.le
  · rw [h2']; exact h2

/-- Conversions `m₀ A ⇌ B` with catalysis by `A` of either sign: the orders of all reactions lie
between `m₁` and `m₂`. -/
structure SignedConversions (R : Type*) where
  g : R → ℝ → ℝ
  m : R → ℝ → ℝ
  p : R → ℝ
  q : R → ℝ
  g_pos : ∀ e x, 0 < x → 0 < g e x
  p_pos : ∀ e, 0 < p e
  q_pos : ∀ e, 0 < q e
  deriv : ∀ e x, 0 < x → HasDerivAt (g e) (m e x * g e x / x) x

namespace SignedConversions

variable {R : Type*} (C : SignedConversions R)

/-- A reaction is catalyzed if its order does not vanish identically. -/
def Cat (e : R) : Prop := ∃ x, 0 < x ∧ C.m e x ≠ 0

lemma upper {M : ℝ} (e : R) (hm : ∀ x, 0 < x → C.m e x ≤ M) {x x' : ℝ} (hx : 0 < x)
    (hxx : x ≤ x') : C.g e x' ≤ Real.exp (M * Real.log (x' / x)) * C.g e x := by
  have hx' := hx.trans_le hxx
  have h1 := factor_growth (C.g_pos e) (C.deriv e) hm (Real.log_le_log hx hxx)
  rwa [Real.exp_log hx', Real.exp_log hx, ← Real.log_div hx'.ne' hx.ne'] at h1

lemma lower {M : ℝ} (e : R) (hm : ∀ x, 0 < x → M ≤ C.m e x) {x x' : ℝ} (hx : 0 < x)
    (hxx : x ≤ x') : Real.exp (M * Real.log (x' / x)) * C.g e x ≤ C.g e x' := by
  have hx' := hx.trans_le hxx
  have h1 := factor_growth (g := fun s => (C.g e s)⁻¹) (m := fun s => - C.m e s) (M := -M)
    (fun s hs => inv_pos.2 (C.g_pos e s hs)) (fun s hs => by
      have := (C.deriv e s hs).inv (C.g_pos e s hs).ne'
      refine this.congr_deriv ?_
      have h2 := (C.g_pos e s hs).ne'
      field_simp) (fun s hs => by linarith [hm s hs]) (Real.log_le_log hx hxx)
  rw [Real.exp_log hx', Real.exp_log hx, ← Real.log_div hx'.ne' hx.ne'] at h1
  have g1 := C.g_pos e x hx
  have g2 := C.g_pos e x' hx'
  have e1 : Real.exp (-M * Real.log (x' / x)) = (Real.exp (M * Real.log (x' / x)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [e1, ← mul_inv] at h1
  exact (inv_le_inv₀ g2 (mul_pos (Real.exp_pos _) g1)).1 h1

variable [Fintype R]

/-- Net rate of `m₀ A ← B` in a closed system. -/
noncomputable def closedRate (m₀ x y : ℝ) : ℝ := ∑ e, C.g e x * (C.q e * y - C.p e * x ^ m₀)

/-- **Theorem 5 for orders of either sign.** The largest order `n` is replaced by the width
`m₂ - m₁` of an interval that contains the orders of all reactions, uncatalyzed ones included. -/
theorem closed_system_width [Nonempty R] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (D : Diffusion Ω) (hconn : ∀ u : D.dom, D.L u = 0 → ∀ P Q, u.1 P = u.1 Q)
    (x y : D.dom) (hx0 : ∀ P, 0 < x.1 P) (hy0 : ∀ P, 0 < y.1 P)
    {dA dB m₀ : ℝ} (hdA : 0 < dA) (hdB : 0 < dB) (hm₀ : 0 < m₀)
    (statA : ∀ P, dA * D.L x P = m₀ * C.closedRate m₀ (x.1 P) (y.1 P))
    (statB : ∀ P, dB * D.L y P = -C.closedRate m₀ (x.1 P) (y.1 P))
    {m₁ m₂ F : ℝ} (hF : 0 ≤ F) (hm12 : m₁ ≤ m₂) (hm1 : ∀ e s, 0 < s → m₁ ≤ C.m e s)
    (hm2 : ∀ e s, 0 < s → C.m e s ≤ m₂)
    (haff : ∀ e, C.Cat e → ∀ e', |Real.log ((C.q e * C.p e') / (C.p e * C.q e'))| ≤ F)
    (PM Pm QM Qm : Ω) (hPM : ∀ Q, x.1 Q ≤ x.1 PM) (hPm : ∀ Q, x.1 Pm ≤ x.1 Q)
    (hQM : ∀ Q, y.1 Q ≤ y.1 QM) (hQm : ∀ Q, y.1 Qm ≤ y.1 Q) :
    let Λ := Real.log (x.1 PM / x.1 Pm)
    let ΛB := Real.log (y.1 QM / y.1 Qm)
    Real.tanh ((m₀ * Λ + ΛB) / 4) ≤ Real.tanh ((m₂ - m₁) * Λ / 4) * Real.tanh (F / 4) ∧
      (x.1 Pm < x.1 PM →
        Real.tanh (m₀ * Λ / 4) < Real.tanh ((m₂ - m₁) * Λ / 4) * Real.tanh (F / 4) ∧
        m₀ < m₂ - m₁) := by
  intro Λ ΛB
  have hxmM : x.1 Pm ≤ x.1 PM := hPM Pm
  have hxm := hx0 Pm
  have hxM := hx0 PM
  have hL : 0 ≤ Λ := Real.log_nonneg ((one_le_div hxm).2 hxmM)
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
  set z := Real.exp (F / 2) with hz
  have a1 : ∀ e, C.Cat e → ∀ e', C.q e * C.p e' ≤ z ^ 2 * (C.p e * C.q e') := fun e he e' =>
    of_affinity (mul_pos (C.q_pos e) (C.p_pos e')) (mul_pos (C.p_pos e) (C.q_pos e'))
      (abs_le.1 (haff e he e')).2
  have a2 : ∀ e, C.Cat e → ∀ e', C.p e * C.q e' ≤ z ^ 2 * (C.q e * C.p e') := fun e he e' => by
    refine of_affinity (mul_pos (C.p_pos e) (C.q_pos e')) (mul_pos (C.q_pos e) (C.p_pos e')) ?_
    have := (abs_le.1 (haff e he e')).1
    rw [← inv_div, Real.log_inv]; linarith
  set qM := (x.1 PM) ^ m₀ with hqM
  set qm := (x.1 Pm) ^ m₀ with hqm
  have hqM0 : 0 < qM := Real.rpow_pos_of_pos hxM _
  have hqm0 : 0 < qm := Real.rpow_pos_of_pos hxm _
  have hfirst : Real.tanh ((m₀ * Λ + ΛB) / 4)
      ≤ Real.tanh ((m₂ - m₁) * Λ / 4) * Real.tanh (F / 4) := by
    refine tanh_product (contrast_core_width (R := R) (U := fun e => ¬ C.Cat e)
      (w := fun e => C.g e (x.1 Pm) * C.p e)
      (c := fun e => C.g e (x.1 PM) / C.g e (x.1 Pm)) (ζ := fun e => C.q e / C.p e)
      (xM := qM / y.1 PM) (xm := qm / y.1 Pm) (c₀ := 1) (cm := Real.exp (m₁ * Λ))
      (one_le_z hF) (one_le_z (mul_nonneg (by linarith) hL)) (Real.exp_pos _)
      (div_pos hqm0 hy2) ?_ (fun e => mul_pos (C.g_pos e _ hxm) (C.p_pos e)) (Real.exp_pos _)
      (fun e => ?_) (fun e => ?_) (fun e => div_pos (C.q_pos e) (C.p_pos e)) (fun e he => ?_)
      (fun e e' hee => ?_) ?_ ?_)
    · have h1 : Real.exp (m₀ * Λ) = qM / qm := by
        rw [hqM, hqm, ← Real.div_rpow hxM.le hxm.le, Real.rpow_def_of_pos (div_pos hxM hxm),
          mul_comm]
      have h2 : Real.exp ΛB = y.1 Pm / y.1 PM := by
        change Real.exp (Real.log (y.1 QM / y.1 Qm)) = _
        rw [e1, e2, Real.exp_log (div_pos hy2 hy1)]
      rw [z_sq, Real.exp_add, h1, h2]
      field_simp
    · rw [le_div_iff₀ (C.g_pos e _ hxm)]
      exact C.lower e (hm1 e) hxm hxmM
    · rw [div_le_iff₀ (C.g_pos e _ hxm), z_sq, ← Real.exp_add]
      have : (m₂ - m₁) * Λ + m₁ * Λ = m₂ * Λ := by ring
      rw [this]
      exact C.upper e (hm2 e) hxm hxmM
    · have h0 : ∀ s, 0 < s → C.m e s = 0 := fun s hs => by
        by_contra hh; exact he ⟨s, hs, hh⟩
      have u1 := C.upper e (M := 0) (fun s hs => (h0 s hs).le) hxm hxmM
      have u2 := C.lower e (M := 0) (fun s hs => (h0 s hs).ge) hxm hxmM
      rw [zero_mul, Real.exp_zero, one_mul] at u1 u2
      rw [div_eq_one_iff_eq (C.g_pos e _ hxm).ne']
      exact le_antisymm u1 u2
    · rw [mul_div_assoc', div_le_div_iff₀ (C.p_pos e) (C.p_pos e')]
      by_cases hcat : C.Cat e
      · have := a1 e hcat e'; linarith
      · have hcat' : C.Cat e' := by
          by_contra hh; exact hee ⟨hcat, hh⟩
        have := a2 e' hcat' e; linarith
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
  refine ⟨hsecond, h1.trans_le ?_⟩
  have := mul_le_mul_of_nonneg_left (tanh_lt_one F).le (by linarith : 0 ≤ m₂ - m₁)
  linarith

end SignedConversions

/-- Force ratios `r` just above the bound, for which the derivative `a = M (r - 1) - (1 + r)` of the
conversion rate is positive and smaller than `b = 1 + r`. -/
lemma optimal_ratio {M : ℝ} (hM : 1 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ 2 * Real.log ((M + 1) / (M - 1)) < 2 * Real.log r ∧
      2 * Real.log r < 2 * Real.log ((M + 1) / (M - 1)) + ε ∧
      0 < M * (r - 1) - (1 + r) ∧ M * (r - 1) - (1 + r) < 1 + r := by
  have hM1 : 0 < M - 1 := by linarith
  set ρ := (M + 1) / (M - 1) with hρ
  have hρ1 : 1 < ρ := by rw [hρ, one_lt_div hM1]; linarith
  have hρM : ρ * (M - 1) = M + 1 := div_mul_cancel₀ _ hM1.ne'
  set δ := min (Real.exp (ε / 4)) (1 + 1 / M) with hδ
  have hM0 : 0 < M := by linarith
  have hδ1 : 1 < δ := lt_min (by rw [Real.one_lt_exp_iff]; linarith)
    (by have : 0 < 1 / M := by positivity
        linarith)
  set r := ρ * δ with hr
  have hr1 : ρ < r := by rw [hr]; nlinarith
  have hr0 : 0 < r := by linarith
  set a := M * (r - 1) - (1 + r) with ha
  have ha0 : 0 < a := by rw [ha]; nlinarith
  have hab : a < 1 + r := by
    have h1 : a = (M + 1) * (δ - 1) := by
      rw [ha, hr]; linear_combination δ * hρM
    have h2 : δ - 1 ≤ 1 / M := by have := min_le_right (Real.exp (ε / 4)) (1 + 1 / M); linarith
    have h3 : (M + 1) * (δ - 1) ≤ (M + 1) * (1 / M) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : (M + 1) * (1 / M) = 1 + 1 / M := by field_simp
    have h5 : 1 / M < 1 := (div_lt_one hM0).2 hM
    linarith
  refine ⟨r, hr0, ?_, ?_, ha0, hab⟩
  · have := Real.log_lt_log (by linarith) hr1; linarith
  · have h1 : Real.log r = Real.log ρ + Real.log δ :=
      Real.log_mul (by linarith) (by linarith)
    have h2 : Real.log δ ≤ ε / 4 := by
      rw [Real.log_le_iff_le_exp (by linarith)]; exact min_le_left _ _
    linarith

/-- **Optimality of the onset bound.** The reactions `R = (y - r x) + x ^ M (r y - x)` have the path
force `F = 2 ln r` and the order `M`. With exchange of `A` only at the rate `γA (1 - x)`, the uniform
state `(1, 1)` is stable without diffusion and has a zero growth rate at `K = 1` and at no other `K`,
for forces `F` arbitrarily close to the bound. `a` and `b` are the derivatives of `R` at `(1, 1)`. -/
theorem onset_bound_optimal {M : ℝ} (hM : 1 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ r a b γA γB dA dB : ℝ, 0 < r ∧ 2 * Real.log ((M + 1) / (M - 1)) < 2 * Real.log r ∧
      2 * Real.log r < 2 * Real.log ((M + 1) / (M - 1)) + ε ∧
      a = M * (r - 1) - (1 + r) ∧ b = 1 + r ∧ 0 < γA ∧ γB = 0 ∧ 0 < dA ∧ 0 < dB ∧
      (∀ K, 0 ≤ K → (a - γA - K * dA) + (-b - γB - K * dB) < 0) ∧
      (a - γA - 1 * dA) * (-b - γB - 1 * dB) + a * b = 0 ∧
      (∀ K, 0 ≤ K → K ≠ 1 → 0 < (a - γA - K * dA) * (-b - γB - K * dB) + a * b) := by
  obtain ⟨r, hr0, h1, h2, ha0, hab⟩ := optimal_ratio hM hε
  set a := M * (r - 1) - (1 + r) with ha
  have hb0 : 0 < 1 + r := by linarith
  refine ⟨r, a, 1 + r, a / 4, 0, a / 4, 1 + r, hr0, h1, h2, rfl, rfl, by positivity,
    rfl, by positivity, by positivity, ?_, by ring, ?_⟩
  · intro K hK
    have h1 := mul_nonneg hK ha0.le
    have h2 := mul_nonneg hK hb0.le
    linarith
  · intro K hK hK1
    have : (a - a / 4 - K * (a / 4)) * (-(1 + r) - 0 - K * (1 + r)) + a * (1 + r)
        = a * (1 + r) * (K - 1) ^ 2 * (1 / 4) := by ring
    rw [this]
    have h1 : 0 < (K - 1) ^ 2 := by
      have := sub_ne_zero.2 hK1
      positivity
    positivity

/-- The same with both species exchanged, at the rates `γA (1 - x)` and `γB (1 - y)`. -/
theorem onset_bound_optimal_both {M : ℝ} (hM : 1 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ r a b γA γB dA dB : ℝ, 0 < r ∧ 2 * Real.log ((M + 1) / (M - 1)) < 2 * Real.log r ∧
      2 * Real.log r < 2 * Real.log ((M + 1) / (M - 1)) + ε ∧
      a = M * (r - 1) - (1 + r) ∧ b = 1 + r ∧ 0 < γA ∧ 0 < γB ∧ 0 < dA ∧ 0 < dB ∧
      (∀ K, 0 ≤ K → (a - γA - K * dA) + (-b - γB - K * dB) < 0) ∧
      (a - γA - 1 * dA) * (-b - γB - 1 * dB) + a * b = 0 ∧
      (∀ K, 0 ≤ K → K ≠ 1 → 0 < (a - γA - K * dA) * (-b - γB - K * dB) + a * b) := by
  obtain ⟨r, hr0, h1, h2, ha0, hab⟩ := optimal_ratio hM hε
  set a := M * (r - 1) - (1 + r) with ha
  have hb0 : 0 < 1 + r := by linarith
  refine ⟨r, a, 1 + r, 3 * a / 10, (1 + r) / 5, a / 5, 4 * (1 + r) / 5, hr0, h1, h2, rfl, rfl, by positivity,
    by positivity, by positivity, by positivity, ?_, by ring, ?_⟩
  · intro K hK
    have h1 := mul_nonneg hK ha0.le
    have h2 := mul_nonneg hK hb0.le
    linarith
  · intro K hK hK1
    have : (a - 3 * a / 10 - K * (a / 5)) * (-(1 + r) - (1 + r) / 5 - K * (4 * (1 + r) / 5)) + a * (1 + r)
        = a * (1 + r) * (K - 1) ^ 2 * (4 / 25) := by ring
    rw [this]
    have h1 : 0 < (K - 1) ^ 2 := by
      have := sub_ne_zero.2 hK1
      positivity
    positivity

end TuringDrive
