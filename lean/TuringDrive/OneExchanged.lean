import TuringDrive.Crossing
import TuringDrive.Routes

/-!
# Theorem 2: two species, one of them exchanged
-/

namespace TuringDrive

open Finset Set

/-- Conversions `A ⇌ B` with rate factors that depend on both activities. `p e` is the rate
constant of `A → B`, `q e` that of `B → A`, and `mA`, `mB` are the orders of catalysis. -/
structure Conversions2 (R : Type*) where
  g : R → ℝ → ℝ → ℝ
  mA : R → ℝ → ℝ → ℝ
  mB : R → ℝ → ℝ → ℝ
  p : R → ℝ
  q : R → ℝ
  g_pos : ∀ e x y, 0 < x → 0 < y → 0 < g e x y
  p_pos : ∀ e, 0 < p e
  q_pos : ∀ e, 0 < q e
  derivA : ∀ e x y, 0 < x → 0 < y → HasDerivAt (fun s => g e s y) (mA e x y * g e x y / x) x
  derivB : ∀ e x y, 0 < x → 0 < y → HasDerivAt (fun s => g e x s) (mB e x y * g e x y / y) y

namespace Conversions2

variable {R : Type*} [Fintype R] (C : Conversions2 R)

/-- Net rate of `B → A`. -/
def rate (x y : ℝ) : ℝ := ∑ e, C.g e x y * (C.q e * y - C.p e * x)

/-- A reaction is catalyzed if one of its orders does not vanish identically. -/
def Cat (e : R) : Prop := ∃ x y, 0 < x ∧ 0 < y ∧ (C.mA e x y ≠ 0 ∨ C.mB e x y ≠ 0)

/-- Catalysis cannot change the sign of the slope of the net rate at a zero. -/
lemma catalysis_small {M z : ℝ} (hz : 1 ≤ z) (hMz : M * (z - 1) < z + 1)
    (h1 : ∀ e, C.Cat e → ∀ e', C.q e * C.p e' ≤ z ^ 2 * (C.p e * C.q e'))
    (h2 : ∀ e, C.Cat e → ∀ e', C.p e * C.q e' ≤ z ^ 2 * (C.q e * C.p e'))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : C.rate x y = 0) [Nonempty R] (m : R → ℝ)
    (hm : ∀ e, m e ≠ 0 → C.Cat e) (hmM : ∑ e, |m e| ≤ M) :
    |∑ e, m e * (C.g e x y * (C.q e * y - C.p e * x))| < ∑ e, C.g e x y * (C.p e * x) := by
  set I : R → ℝ := fun e => C.g e x y * (C.q e * y)
  set O : R → ℝ := fun e => C.g e x y * (C.p e * x)
  have hgp : ∀ e, 0 < C.g e x y := fun e => C.g_pos e x y hx hy
  have hI : ∀ e, 0 ≤ I e := fun e => (mul_pos (hgp e) (mul_pos (C.q_pos e) hy)).le
  have hO : ∀ e, 0 < O e := fun e => mul_pos (hgp e) (mul_pos (C.p_pos e) hx)
  have hG : 0 < ∑ e, O e := Finset.sum_pos (fun e _ => hO e) Finset.univ_nonempty
  have hIG : ∑ e, I e = ∑ e, O e := by
    have h3 : C.rate x y = ∑ e, I e - ∑ e, O e := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by simp only [I, O]; ring
    linarith
  have hsh : ∀ e, C.Cat e → |I e - O e| * (z + 1) ≤ (z - 1) * ∑ e, O e := by
    intro e he
    refine single_share hI (fun e => (hO e).le) hG hIG rfl hz e (fun e' => ?_) (fun e' => ?_)
    · have := mul_le_mul_of_nonneg_left (h1 e he e')
        (mul_pos (mul_pos (hgp e) (hgp e')) (mul_pos hx hy)).le
      simp only [I, O]; linarith
    · have := mul_le_mul_of_nonneg_left (h2 e he e')
        (mul_pos (mul_pos (hgp e) (hgp e')) (mul_pos hx hy)).le
      simp only [I, O]; linarith
  have hsum : |∑ e, m e * (C.g e x y * (C.q e * y - C.p e * x))| * (z + 1)
      ≤ (∑ e, |m e|) * ((z - 1) * ∑ e, O e) := by
    calc _ ≤ (∑ e, |m e * (C.g e x y * (C.q e * y - C.p e * x))|) * (z + 1) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by linarith)
      _ = ∑ e, |m e| * (|I e - O e| * (z + 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [abs_mul, mul_assoc]; congr 3; simp only [I, O]; ring_nf
      _ ≤ ∑ e, |m e| * ((z - 1) * ∑ e, O e) := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases he : m e = 0
          · simp [he]
          · exact mul_le_mul_of_nonneg_left (hsh e (hm e he)) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have h4 : (∑ e, |m e|) * ((z - 1) * ∑ e, O e) ≤ M * ((z - 1) * ∑ e, O e) :=
    mul_le_mul_of_nonneg_right hmM (mul_nonneg (by linarith) hG.le)
  have h5 : M * (z - 1) * ∑ e, O e < (z + 1) * ∑ e, O e := mul_lt_mul_of_pos_right hMz hG
  refine lt_of_mul_lt_mul_right (a := z + 1) ?_ (by linarith)
  linarith

lemma deriv_rate_A {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun s => C.rate s y) ((∑ e, C.mA e x y * (C.g e x y * (C.q e * y - C.p e * x))
      - ∑ e, C.g e x y * (C.p e * x)) / x) x := by
  have h : ∀ e ∈ (Finset.univ : Finset R),
      HasDerivAt (fun s => C.g e s y * (C.q e * y - C.p e * s))
      (C.mA e x y * C.g e x y / x * (C.q e * y - C.p e * x) + C.g e x y * (- (C.p e * 1))) x := by
    intro e _
    exact (C.derivA e x y hx hy).mul (((hasDerivAt_id x).const_mul (C.p e)).const_sub (C.q e * y))
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => by field_simp; ring

lemma deriv_rate_B {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun s => C.rate x s) ((∑ e, C.mB e x y * (C.g e x y * (C.q e * y - C.p e * x))
      + ∑ e, C.g e x y * (C.q e * y)) / y) y := by
  have h : ∀ e ∈ (Finset.univ : Finset R),
      HasDerivAt (fun s => C.g e x s * (C.q e * s - C.p e * x))
      (C.mB e x y * C.g e x y / y * (C.q e * y - C.p e * x) + C.g e x y * (C.q e * 1)) y := by
    intro e _
    exact (C.derivB e x y hx hy).mul (((hasDerivAt_id y).const_mul (C.q e)).sub_const (C.p e * x))
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => by field_simp

/-- **Theorem 2 with a condition on the nullcline only.** The orders of catalysis have to be bounded
only at compositions at which the net conversion vanishes, and the bound may vary from point to
point. -/
theorem one_exchanged_at_zeros [Nonempty R] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    (a b divA divB : Ω → ℝ) (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ P, 0 < a P) (hb0 : ∀ P, 0 < b P) (W : ℝ → ℝ → ℝ) (astar : ℝ)
    (hW1 : ∀ x y, 0 < x → 0 < y → x < astar → 0 < W x y)
    (hW2 : ∀ x y, 0 < x → 0 < y → astar < x → W x y < 0)
    (statA : ∀ P, divA P + C.rate (a P) (b P) + W (a P) (b P) = 0)
    (statB : ∀ P, divB P - C.rate (a P) (b P) = 0)
    (maxA : ∀ P, (∀ Q, a Q ≤ a P) → divA P ≤ 0) (minA : ∀ P, (∀ Q, a P ≤ a Q) → 0 ≤ divA P)
    (maxB : ∀ P, (∀ Q, b Q ≤ b P) → divB P ≤ 0) (minB : ∀ P, (∀ Q, b P ≤ b Q) → 0 ≤ divB P)
    {F : ℝ} (hF : 0 ≤ F)
    (haff : ∀ e, C.Cat e → ∀ e', |Real.log ((C.q e * C.p e') / (C.p e * C.q e'))| ≤ F)
    (hMF : ∀ x y, 0 < x → 0 < y → C.rate x y = 0 →
      (∑ e, (|C.mA e x y| + |C.mB e x y|)) * Real.tanh (F / 4) < 1) :
    ∃ bstar, ∀ P, a P = astar ∧ b P = bstar := by
  set z := Real.exp (F / 2) with hzdef
  have hz : 1 ≤ z := one_le_z hF
  have h1 : ∀ e, C.Cat e → ∀ e', C.q e * C.p e' ≤ z ^ 2 * (C.p e * C.q e') := fun e he e' =>
    of_affinity (mul_pos (C.q_pos e) (C.p_pos e')) (mul_pos (C.p_pos e) (C.q_pos e'))
      (abs_le.1 (haff e he e')).2
  have h2 : ∀ e, C.Cat e → ∀ e', C.p e * C.q e' ≤ z ^ 2 * (C.q e * C.p e') := fun e he e' => by
    refine of_affinity (mul_pos (C.p_pos e) (C.q_pos e')) (mul_pos (C.q_pos e) (C.p_pos e')) ?_
    have := (abs_le.1 (haff e he e')).1
    rw [← inv_div, Real.log_inv]; linarith
  have sumA : ∀ x y, ∑ e, |C.mA e x y| ≤ ∑ e, (|C.mA e x y| + |C.mB e x y|) := fun x y =>
    Finset.sum_le_sum fun e _ => by linarith [abs_nonneg (C.mB e x y)]
  have sumB : ∀ x y, ∑ e, |C.mB e x y| ≤ ∑ e, (|C.mA e x y| + |C.mB e x y|) := fun x y =>
    Finset.sum_le_sum fun e _ => by linarith [abs_nonneg (C.mA e x y)]
  -- slopes at zeros
  have slopeA : ∀ x y, 0 < x → 0 < y → C.rate x y = 0 →
      (∑ e, C.mA e x y * (C.g e x y * (C.q e * y - C.p e * x))
        - ∑ e, C.g e x y * (C.p e * x)) / x < 0 := by
    intro x y hx hy h0
    have := C.catalysis_small hz (below_iff.1 (hMF x y hx hy h0)) h1 h2 hx hy h0 (fun e => C.mA e x y)
      (fun e he => ⟨x, y, hx, hy, Or.inl he⟩) (sumA x y)
    exact div_neg_of_neg_of_pos (by linarith [(abs_lt.1 this).2]) hx
  have slopeB : ∀ x y, 0 < x → 0 < y → C.rate x y = 0 →
      0 < (∑ e, C.mB e x y * (C.g e x y * (C.q e * y - C.p e * x))
        + ∑ e, C.g e x y * (C.q e * y)) / y := by
    intro x y hx hy h0
    have := C.catalysis_small hz (below_iff.1 (hMF x y hx hy h0)) h1 h2 hx hy h0 (fun e => C.mB e x y)
      (fun e he => ⟨x, y, hx, hy, Or.inr he⟩) (sumB x y)
    have h3 : ∑ e, C.g e x y * (C.q e * y) = ∑ e, C.g e x y * (C.p e * x) := by
      have : C.rate x y = ∑ e, C.g e x y * (C.q e * y) - ∑ e, C.g e x y * (C.p e * x) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
      linarith
    exact div_pos (by rw [h3]; linarith [(abs_lt.1 this).1]) hy
  -- monotonicity of the sign
  have left : ∀ x x' y, 0 < x' → 0 < y → x' ≤ x → 0 < C.rate x y → 0 < C.rate x' y := by
    intro x x' y hx' hy hxx h
    rcases hxx.lt_or_eq with hlt | heq
    · exact cross_left (f := fun s => C.rate s y) hlt (fun s hs => C.deriv_rate_A (hx'.trans_le hs.1) hy)
        (fun s hs h0 => slopeA s y (hx'.trans_le hs.1) hy h0) h.le
    · rwa [heq]
  have right : ∀ x x' y, 0 < x → 0 < y → x ≤ x' → C.rate x y < 0 → C.rate x' y < 0 := by
    intro x x' y hx hy hxx h
    rcases hxx.lt_or_eq with hlt | heq
    · exact cross_right (f := fun s => C.rate s y) hlt (fun s hs => C.deriv_rate_A (hx.trans_le hs.1) hy)
        (fun s hs h0 => slopeA s y (hx.trans_le hs.1) hy h0) h.le
    · rwa [← heq]
  have up : ∀ x y y', 0 < x → 0 < y → y < y' → 0 ≤ C.rate x y → 0 < C.rate x y' :=
    fun x y y' hx hy hyy h => cross_up (f := fun s => C.rate x s) hyy (fun s hs => C.deriv_rate_B hx (hy.trans_le hs.1))
      (fun s hs h0 => slopeB x s hx (hy.trans_le hs.1) h0) h
  obtain ⟨PM, hPM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty ha.continuousOn
  obtain ⟨Pm, hPm⟩ := isCompact_univ.exists_isMinOn univ_nonempty ha.continuousOn
  obtain ⟨QM, hQM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hb.continuousOn
  obtain ⟨Qm, hQm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hb.continuousOn
  have hPM' : ∀ Q, a Q ≤ a PM := fun Q => hPM.2 (mem_univ Q)
  have hPm' : ∀ Q, a Pm ≤ a Q := fun Q => hPm.2 (mem_univ Q)
  have hQM' : ∀ Q, b Q ≤ b QM := fun Q => hQM.2 (mem_univ Q)
  have hQm' : ∀ Q, b Qm ≤ b Q := fun Q => hQm.2 (mem_univ Q)
  have rQM : C.rate (a QM) (b QM) ≤ 0 := by linarith [statB QM, maxB QM hQM']
  have rQm : 0 ≤ C.rate (a Qm) (b Qm) := by linarith [statB Qm, minB Qm hQm']
  have hle : a PM ≤ astar := by
    by_contra hcon
    push Not at hcon
    have h3 := hW2 _ _ (ha0 PM) (hb0 PM) hcon
    have h4 : 0 < C.rate (a PM) (b PM) := by linarith [statA PM, maxA PM hPM']
    have h5 : 0 < C.rate (a PM) (b QM) := by
      rcases (hQM' PM).lt_or_eq with hlt | heq
      · exact up _ _ _ (ha0 PM) (hb0 PM) hlt h4.le
      · rwa [← heq]
    have h6 := left _ _ _ (ha0 QM) (hb0 QM) (hPM' QM) h5
    linarith
  have hge : astar ≤ a Pm := by
    by_contra hcon
    push Not at hcon
    have h3 := hW1 _ _ (ha0 Pm) (hb0 Pm) hcon
    have h4 : C.rate (a Pm) (b Pm) < 0 := by linarith [statA Pm, minA Pm hPm']
    have h5 : C.rate (a Pm) (b Qm) < 0 := by
      by_contra hc
      push Not at hc
      rcases (hQm' Pm).lt_or_eq with hlt | heq
      · have := up _ _ _ (ha0 Pm) (hb0 Qm) hlt hc
        linarith
      · rw [heq] at hc; linarith
    have h6 := right _ _ _ (ha0 Pm) (hb0 Qm) (hPm' Qm) h5
    linarith
  have hconst : ∀ P, a P = astar := fun P =>
    le_antisymm ((hPM' P).trans hle) (hge.trans (hPm' P))
  have hbb : b QM ≤ b Qm := by
    by_contra hcon
    push Not at hcon
    rw [hconst] at rQM rQm
    have := up _ _ _ (by rw [← hconst PM]; exact ha0 PM) (hb0 Qm) hcon rQm
    linarith
  exact ⟨b Qm, fun P => ⟨hconst P, le_antisymm ((hQM' P).trans hbb) (hQm' P)⟩⟩

/-- **Theorem 2.** `a` and `b` are the activities of a stationary state on a compact domain `Ω`,
`W` is the exchange rate of `A`, and `divA`, `divB` are the divergences `∇·(D φ ∇μ)`. The
hypotheses `maxA` to `minB` are the maximum principle: the divergence is not positive where the
activity is largest and not negative where it is smallest. -/
theorem one_exchanged [Nonempty R] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    (a b divA divB : Ω → ℝ) (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ P, 0 < a P) (hb0 : ∀ P, 0 < b P) (W : ℝ → ℝ → ℝ) (astar : ℝ)
    (hW1 : ∀ x y, 0 < x → 0 < y → x < astar → 0 < W x y)
    (hW2 : ∀ x y, 0 < x → 0 < y → astar < x → W x y < 0)
    (statA : ∀ P, divA P + C.rate (a P) (b P) + W (a P) (b P) = 0)
    (statB : ∀ P, divB P - C.rate (a P) (b P) = 0)
    (maxA : ∀ P, (∀ Q, a Q ≤ a P) → divA P ≤ 0) (minA : ∀ P, (∀ Q, a P ≤ a Q) → 0 ≤ divA P)
    (maxB : ∀ P, (∀ Q, b Q ≤ b P) → divB P ≤ 0) (minB : ∀ P, (∀ Q, b P ≤ b Q) → 0 ≤ divB P)
    {M F : ℝ} (hF : 0 ≤ F)
    (hM : ∀ x y, 0 < x → 0 < y → ∑ e, (|C.mA e x y| + |C.mB e x y|) ≤ M)
    (haff : ∀ e, C.Cat e → ∀ e', |Real.log ((C.q e * C.p e') / (C.p e * C.q e'))| ≤ F)
    (hMF : M * Real.tanh (F / 4) < 1) :
    ∃ bstar, ∀ P, a P = astar ∧ b P = bstar := by
  refine C.one_exchanged_at_zeros a b divA divB ha hb ha0 hb0 W astar hW1 hW2 statA statB maxA minA
    maxB minB hF haff fun x y hx hy _ => ?_
  exact (mul_le_mul_of_nonneg_right (hM x y hx hy) (tanh_nonneg hF)).trans_lt hMF

end Conversions2
end TuringDrive
