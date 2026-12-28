import TuringDrive.Crossing
import Mathlib.Analysis.Calculus.Deriv.Inv
import TuringDrive.Routes
import TuringDrive.Diffusion

/-!
# Theorem 3: two species, both exchanged with reservoirs
-/

namespace TuringDrive

open Finset Set

/-- Conversions `A ⇌ B` catalyzed by `A` only. `p e` is the rate constant of `A → B`, `q e` that of
`B → A`, and `m e` is the order of catalysis `d ln g_e / d ln a_A`. -/
structure Conversions (R : Type*) where
  g : R → ℝ → ℝ
  m : R → ℝ → ℝ
  p : R → ℝ
  q : R → ℝ
  g_pos : ∀ e x, 0 < x → 0 < g e x
  p_pos : ∀ e, 0 < p e
  q_pos : ∀ e, 0 < q e
  m_nonneg : ∀ e x, 0 < x → 0 ≤ m e x
  deriv : ∀ e x, 0 < x → HasDerivAt (g e) (m e x * g e x / x) x

namespace Conversions

variable {R : Type*} [Fintype R] (C : Conversions R)

/-- Net rate of `B → A`. -/
def rate (x y : ℝ) : ℝ := ∑ e, C.g e x * (C.q e * y - C.p e * x)

/-- A reaction is catalyzed if its order does not vanish identically. -/
def Cat (e : R) : Prop := ∃ x, 0 < x ∧ C.m e x ≠ 0

/-- the coefficient `a(x)` of `y` in the net rate -/
def coefB (x : ℝ) : ℝ := ∑ e, C.g e x * C.q e

/-- the slope of the net rate, multiplied by `x` -/
def slope (x y : ℝ) : ℝ := ∑ e, C.m e x * (C.g e x * (C.q e * y - C.p e * x))
  - ∑ e, C.g e x * (C.p e * x)

lemma rate_diff (x y y' : ℝ) : C.rate x y' = C.rate x y + C.coefB x * (y' - y) := by
  unfold rate coefB
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

lemma hasDeriv {x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun s => C.rate s y) (C.slope x y / x) x := by
  have h : ∀ e ∈ (Finset.univ : Finset R), HasDerivAt (fun s => C.g e s * (C.q e * y - C.p e * s))
      (C.m e x * C.g e x / x * (C.q e * y - C.p e * x) + C.g e x * (- (C.p e * 1))) x := by
    intro e _
    exact (C.deriv e x hx).mul (((hasDerivAt_id x).const_mul (C.p e)).const_sub (C.q e * y))
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  unfold slope
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => by field_simp; ring

omit [Fintype R] in
lemma g_mono (e : R) {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') : C.g e x ≤ C.g e x' :=
  factor_mono (C.g_pos e) (C.deriv e) (C.m_nonneg e) hx hxx

lemma coefB_mono {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') : C.coefB x ≤ C.coefB x' :=
  Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (C.g_mono e hx hxx) (C.q_pos e).le

lemma coefB_pos [Nonempty R] {x : ℝ} (hx : 0 < x) : 0 < C.coefB x :=
  Finset.sum_pos (fun e _ => mul_pos (C.g_pos e x hx) (C.q_pos e)) Finset.univ_nonempty

omit [Fintype R] in
lemma g_cont (e : R) : ContinuousOn (C.g e) (Ioi 0) :=
  fun x hx => (C.deriv e x hx).continuousAt.continuousWithinAt

lemma coefB_cont : ContinuousOn C.coefB (Ioi 0) :=
  continuousOn_finsetSum _ fun e _ => (C.g_cont e).mul continuousOn_const

lemma rate_cont (y : ℝ) : ContinuousOn (fun x => C.rate x y) (Ioi 0) :=
  fun _ hx => (C.hasDeriv hx y).continuousAt.continuousWithinAt

section bound

variable {M z : ℝ} (hz : 1 ≤ z) (hM : 0 ≤ M) (hMz : M * (z - 1) < z + 1)
  (hmM : ∀ e x, 0 < x → C.m e x ≤ M)
  (haff : ∀ e, C.Cat e → ∀ e', C.q e * C.p e' ≤ z ^ 2 * (C.p e * C.q e'))

include hz hM hMz hmM haff in
/-- The slope of the net rate is negative at its zeros. -/
lemma slope_neg [Nonempty R] {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : C.rate x y = 0) :
    C.slope x y < 0 := by
  have hgp : ∀ e, 0 < C.g e x := fun e => C.g_pos e x hx
  have hO : ∀ e, 0 < C.g e x * (C.p e * x) := fun e => mul_pos (hgp e) (mul_pos (C.p_pos e) hx)
  have hIG : ∑ e, C.g e x * (C.q e * y) = ∑ e, C.g e x * (C.p e * x) := by
    have h3 : C.rate x y = ∑ e, C.g e x * (C.q e * y) - ∑ e, C.g e x * (C.p e * x) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
    linarith
  have := lump (I := fun e => C.g e x * (C.q e * y)) (O := fun e => C.g e x * (C.p e * x))
    (m := fun e => C.m e x)
    (fun e => (mul_pos (hgp e) (mul_pos (C.q_pos e) hy)).le) (fun e => (hO e).le)
    (Finset.sum_pos (fun e _ => hO e) Finset.univ_nonempty) hIG rfl hz hM hMz
    (fun e => C.m_nonneg e x hx) (fun e => hmM e x hx) (fun e he e' => by
      have := mul_le_mul_of_nonneg_left (haff e ⟨x, hx, he⟩ e')
        (mul_pos (mul_pos (hgp e) (hgp e')) (mul_pos hx hy)).le
      linarith)
  unfold slope
  have h4 : ∑ e, C.m e x * (C.g e x * (C.q e * y - C.p e * x))
      = ∑ e, C.m e x * (C.g e x * (C.q e * y) - C.g e x * (C.p e * x)) :=
    Finset.sum_congr rfl fun e _ => by ring
  rw [h4]; linarith

include hz hM hMz hmM haff in
lemma rate_left [Nonempty R] {x x' y : ℝ} (hx : 0 < x') (hy : 0 < y) (hxx : x' < x)
    (h : 0 ≤ C.rate x y) : 0 < C.rate x' y :=
  cross_left (f := fun s => C.rate s y) hxx (fun _ hs => C.hasDeriv (hx.trans_le hs.1) y)
    (fun _ hs h0 => div_neg_of_neg_of_pos
      (C.slope_neg hz hM hMz hmM haff (hx.trans_le hs.1) hy h0) (hx.trans_le hs.1)) h

include hz hM hMz hmM haff in
lemma rate_right [Nonempty R] {x x' y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxx : x < x')
    (h : C.rate x y ≤ 0) : C.rate x' y < 0 :=
  cross_right (f := fun s => C.rate s y) hxx (fun _ hs => C.hasDeriv (hx.trans_le hs.1) y)
    (fun _ hs h0 => div_neg_of_neg_of_pos
      (C.slope_neg hz hM hMz hmM haff (hx.trans_le hs.1) hy h0) (hx.trans_le hs.1)) h

omit hMz in
include hz hM hmM haff in
/-- At and below the threshold the net rate, as a function of `x`, passes zero from above only. -/
lemma rate_sign [Nonempty R] (hMz' : M * (z - 1) ≤ z + 1) {x x' y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxx : x ≤ x') : (0 ≤ C.rate x' y → 0 ≤ C.rate x y) ∧ (0 < C.rate x' y → 0 < C.rate x y) := by
  have hgp : ∀ e s, 0 < s → 0 < C.g e s := fun e s hs => C.g_pos e s hs
  have := sign_antitone (I := fun e s => C.g e s * (C.q e * y)) (O := fun e s => C.g e s * (C.p e * s))
    (m := C.m) hz hM hMz' hx hxx
    (fun e s hs => mul_pos (hgp e s hs) (mul_pos (C.q_pos e) hy))
    (fun e s hs => mul_pos (hgp e s hs) (mul_pos (C.p_pos e) hs))
    (fun e s hs => ((C.deriv e s hs).mul_const (C.q e * y)).congr_deriv (by ring))
    (fun e s hs => ((C.deriv e s hs).mul ((hasDerivAt_id s).const_mul (C.p e))).congr_deriv
      (by simp only [id]; field_simp))
    (fun e s hs => C.m_nonneg e s hs) hmM (fun e s hs he e' => by
      have := mul_le_mul_of_nonneg_left (haff e ⟨s, hs, he⟩ e')
        (mul_pos (mul_pos (hgp e s hs) (hgp e' s hs)) (mul_pos hs hy)).le
      linarith)
  have h3 : ∀ s, C.rate s y = ∑ e, C.g e s * (C.q e * y) - ∑ e, C.g e s * (C.p e * s) := by
    intro s; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [h3, h3]; exact this

lemma rate_up [Nonempty R] {x y y' : ℝ} (hx : 0 < x) (hyy : y < y') :
    C.rate x y < C.rate x y' := by
  rw [C.rate_diff x y y']
  have := mul_pos (C.coefB_pos hx) (sub_pos.2 hyy)
  linarith

lemma rate_up_le [Nonempty R] {x y y' : ℝ} (hx : 0 < x) (hyy : y ≤ y') :
    C.rate x y ≤ C.rate x y' := by
  rcases hyy.lt_or_eq with h | h
  · exact (C.rate_up hx h).le
  · rw [h]

/-- A uniform stationary state exists. -/
lemma exists_uniform [Nonempty R] {X Y γA γB : ℝ} (hX : 0 < X) (hY : 0 < Y) (hγA : 0 < γA)
    (hγB : 0 < γB) : ∃ xs ys, 0 < xs ∧ 0 < ys ∧ C.rate xs ys + γA * (X - xs) = 0 ∧
      -C.rate xs ys + γB * (Y - ys) = 0 := by
  set yl : ℝ → ℝ := fun x => Y - γA * (x - X) / γB with hyl
  set B := ∑ e, C.g e 1 * C.p e with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun e _ => (mul_pos (C.g_pos e 1 one_pos) (C.p_pos e)).le
  set x1 := X + γB * Y / γA with hx1
  have hx1X : X < x1 := by rw [hx1]; have : 0 < γB * Y / γA := by positivity
                           linarith
  set x0 := min (min 1 (X / 2)) (γA * X / (2 * (B + γA))) with hx0
  have hx00 : 0 < x0 := lt_min (lt_min one_pos (by linarith)) (by positivity)
  have hx01 : x0 ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hx0X : x0 ≤ X / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hx0B : x0 * (2 * (B + γA)) ≤ γA * X := by
    have := min_le_right (min 1 (X / 2)) (γA * X / (2 * (B + γA)))
    rwa [← hx0, le_div_iff₀ (by positivity)] at this
  set f : ℝ → ℝ := fun x => C.rate x (yl x) + γA * (X - x) with hf
  have hfc : ContinuousOn f (Icc x0 x1) := by
    have hs : Icc x0 x1 ⊆ Ioi 0 := fun x hx => hx00.trans_le hx.1
    have h1 : ContinuousOn (fun x => C.rate x 0 + C.coefB x * (yl x - 0) + γA * (X - x))
        (Icc x0 x1) := by
      refine (((C.rate_cont 0).mono hs).add ((C.coefB_cont.mono hs).mul ?_)).add ?_
      · exact (by simp only [hyl]; fun_prop : Continuous fun x => yl x - 0).continuousOn
      · exact (by fun_prop : Continuous fun x : ℝ => γA * (X - x)).continuousOn
    exact h1.congr fun x _ => by simp only [hf]; rw [C.rate_diff x 0 (yl x)]
  have hf0 : 0 ≤ f x0 := by
    have hy0 : 0 ≤ yl x0 := by
      simp only [hyl]
      have : γA * (x0 - X) / γB ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγA.le (by linarith)) hγB.le
      linarith
    have h1 : C.rate x0 0 ≤ C.rate x0 (yl x0) := C.rate_up_le hx00 hy0
    have h2 : -(B * x0) ≤ C.rate x0 0 := by
      unfold rate
      rw [hB, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have := mul_le_mul_of_nonneg_right (C.g_mono e hx00 hx01)
        (mul_pos (C.p_pos e) hx00).le
      linarith
    simp only [hf]
    nlinarith [mul_pos hγA hX, mul_nonneg hB0 hx00.le, mul_pos hγA hx00]
  have hyx1 : yl x1 = 0 := by
    simp only [hyl, hx1]; field_simp; ring
  have hf1 : f x1 < 0 := by
    have h1 : C.rate x1 0 ≤ 0 := Finset.sum_nonpos fun e _ => by
      have := mul_pos (C.g_pos e x1 (hX.trans hx1X)) (mul_pos (C.p_pos e) (hX.trans hx1X))
      linarith
    simp only [hf, hyx1]
    have := mul_pos hγA (sub_pos.2 hx1X)
    linarith
  obtain ⟨xs, hxs, hfx⟩ := intermediate_value_Icc' (by linarith : x0 ≤ x1) hfc ⟨hf1.le, hf0⟩
  have hxs0 : 0 < xs := hx00.trans_le hxs.1
  have hlt : xs < x1 := by
    rcases hxs.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hfx; linarith
  have hγ : γB * (Y - yl xs) = γA * (xs - X) := by simp only [hyl]; field_simp; ring
  refine ⟨xs, yl xs, hxs0, ?_, hfx, ?_⟩
  · have h3 : γA * (xs - X) < γB * Y := by
      have : γA * (x1 - X) = γB * Y := by rw [hx1]; field_simp; ring
      have := mul_lt_mul_of_pos_left hlt hγA
      linarith
    have h4 : 0 < γB * yl xs := by linarith
    exact (pos_iff_pos_of_mul_pos h4).1 hγB
  · rw [hγ]; simp only [hf] at hfx; linarith

end bound

/-- monotone continuous extension of a function from an interval -/
lemma clip_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) :
    Monotone fun s => f (max a (min s b)) := by
  intro s t hst
  refine hf ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ ?_
  exact max_le_max (le_refl _) (min_le_min hst (le_refl _))

lemma clip_cont {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Continuous fun s => f (max a (min s b)) :=
  hf.comp_continuous (by fun_prop) fun s => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

/-- **Theorem 3.** Two ideal species, both exchanged with reservoirs, and catalysis by `A` with
orders between 0 and `M`. If the affinity `F` of the loops with a catalyzed reaction does not exceed
`2 ln [(M + 1) / (M - 1)]`, every stationary state is uniform. The threshold itself is included. -/
theorem both_exchanged_le [Nonempty R] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    (D : Diffusion Ω) (x y : D.dom) (hx0 : ∀ P, 0 < x.1 P) (hy0 : ∀ P, 0 < y.1 P)
    {dA dB γA γB X Y : ℝ} (hdA : 0 < dA) (hdB : 0 < dB) (hγA : 0 < γA) (hγB : 0 < γB)
    (hX : 0 < X) (hY : 0 < Y)
    (statA : ∀ P, dA * D.L x P = C.rate (x.1 P) (y.1 P) + γA * (X - x.1 P))
    (statB : ∀ P, dB * D.L y P = -C.rate (x.1 P) (y.1 P) + γB * (Y - y.1 P))
    {M F : ℝ} (hM : 1 < M) (hF : 0 ≤ F) (hmM : ∀ e s, 0 < s → C.m e s ≤ M)
    (haff : ∀ e, C.Cat e → ∀ e', Real.log ((C.q e * C.p e') / (C.p e * C.q e')) ≤ F)
    (hext : ∀ e, C.Cat e → Real.log ((C.q e * Y) / (C.p e * X)) ≤ F)
    (hle : F ≤ 2 * Real.log ((M + 1) / (M - 1))) :
    ∃ xs ys, ∀ P, x.1 P = xs ∧ y.1 P = ys := by
  set z := Real.exp (F / 2) with hzdef
  have hz : 1 ≤ z := one_le_z hF
  have hM0 : 0 ≤ M := by linarith
  have hMz : M * (z - 1) ≤ z + 1 := below_of_le hM hle
  have haff' : ∀ e, C.Cat e → ∀ e', C.q e * C.p e' ≤ z ^ 2 * (C.p e * C.q e') := fun e he e' =>
    of_affinity (mul_pos (C.q_pos e) (C.p_pos e')) (mul_pos (C.p_pos e) (C.q_pos e'))
      (haff e he e')
  have hext' : ∀ e, C.Cat e → C.q e * Y ≤ z ^ 2 * (C.p e * X) := fun e he =>
    of_affinity (mul_pos (C.q_pos e) hY) (mul_pos (C.p_pos e) hX) (hext e he)
  obtain ⟨xs, ys, hxs, hys, eA, eB⟩ := C.exists_uniform hX hY hγA hγB
  refine ⟨xs, ys, ?_⟩
  -- extrema
  obtain ⟨PM, hPM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty x.1.continuous.continuousOn
  obtain ⟨Pm, hPm⟩ := isCompact_univ.exists_isMinOn univ_nonempty x.1.continuous.continuousOn
  obtain ⟨QM, hQM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty y.1.continuous.continuousOn
  obtain ⟨Qm, hQm⟩ := isCompact_univ.exists_isMinOn univ_nonempty y.1.continuous.continuousOn
  have hPM' : ∀ Q, x.1 Q ≤ x.1 PM := fun Q => hPM.2 (mem_univ Q)
  have hPm' : ∀ Q, x.1 Pm ≤ x.1 Q := fun Q => hPm.2 (mem_univ Q)
  have hQM' : ∀ Q, y.1 Q ≤ y.1 QM := fun Q => hQM.2 (mem_univ Q)
  have hQm' : ∀ Q, y.1 Qm ≤ y.1 Q := fun Q => hQm.2 (mem_univ Q)
  have sPM : 0 ≤ C.rate (x.1 PM) (y.1 PM) + γA * (X - x.1 PM) := by
    rw [← statA]; exact mul_nonneg hdA.le (D.at_max x PM hPM')
  have sPm : C.rate (x.1 Pm) (y.1 Pm) + γA * (X - x.1 Pm) ≤ 0 := by
    rw [← statA]; exact mul_nonpos_of_nonneg_of_nonpos hdA.le (D.at_min x Pm hPm')
  have sQM : 0 ≤ -C.rate (x.1 QM) (y.1 QM) + γB * (Y - y.1 QM) := by
    rw [← statB]; exact mul_nonneg hdB.le (D.at_max y QM hQM')
  have sQm : -C.rate (x.1 Qm) (y.1 Qm) + γB * (Y - y.1 Qm) ≤ 0 := by
    rw [← statB]; exact mul_nonpos_of_nonneg_of_nonpos hdB.le (D.at_min y Qm hQm')
  set Rs := C.rate xs ys with hRs
  rcases le_or_gt Rs 0 with hcase | hcase
  · -- Case 1: the conversion runs from `A` to `B`
    set ℓ : ℝ → ℝ := fun s => (Rs - C.rate s 0) / C.coefB s with hℓ
    have hℓR : ∀ s, 0 < s → ∀ t, C.rate s t - Rs = C.coefB s * (t - ℓ s) := by
      intro s hs t
      have := (C.coefB_pos hs).ne'
      rw [C.rate_diff s 0 t]; simp only [hℓ]; field_simp; ring
    have hℓs : ℓ xs = ys := by
      have h1 := hℓR xs hxs ys
      rw [← hRs, sub_self] at h1
      have := (mul_eq_zero.1 h1.symm).resolve_left (C.coefB_pos hxs).ne'
      linarith
    -- the zero of the rate
    set h : ℝ → ℝ := fun s => (0 - C.rate s 0) / C.coefB s with hh
    have hhR : ∀ s, 0 < s → C.rate s (h s) = 0 := by
      intro s hs
      have := (C.coefB_pos hs).ne'
      rw [C.rate_diff s 0 (h s)]; simp only [hh]; field_simp; ring
    have hhpos : ∀ s, 0 < s → 0 < h s := by
      intro s hs
      refine div_pos ?_ (C.coefB_pos hs)
      have : C.rate s 0 < 0 := by
        unfold rate
        refine Finset.sum_neg (fun e _ => ?_) Finset.univ_nonempty
        have := mul_pos (C.g_pos e s hs) (mul_pos (C.p_pos e) hs)
        linarith
      linarith
    have hhmono : ∀ s t, 0 < s → s < t → h s ≤ h t := by
      intro s t hs hst
      by_contra hc
      push Not at hc
      have h2 := C.rate_up (hs.trans hst) hc
      rw [hhR t (hs.trans hst)] at h2
      have h1 := (C.rate_sign hz hM0 hmM haff' hMz hs (hhpos s hs) hst.le).2 h2
      rw [hhR s hs] at h1
      exact lt_irrefl _ h1
    have hℓmono : ∀ s t, 0 < s → s < t → ℓ s ≤ ℓ t := by
      intro s t hs hst
      have h1 : ∀ r, ℓ r = h r + Rs / C.coefB r := fun r => by simp only [hℓ, hh]; ring
      rw [h1, h1]
      have h2 : Rs / C.coefB s ≤ Rs / C.coefB t := by
        have h3 := one_div_le_one_div_of_le (C.coefB_pos hs) (C.coefB_mono hs hst.le)
        have h4 := mul_le_mul_of_nonpos_left h3 hcase
        rw [mul_one_div, mul_one_div] at h4
        exact h4
      linarith [hhmono s t hs hst]
    have hℓc : ContinuousOn ℓ (Ioi 0) :=
      (continuousOn_const.sub (C.rate_cont 0)).div C.coefB_cont fun s hs => (C.coefB_pos hs).ne'
    set c := x.1 Pm with hc
    have hc0 : 0 < c := hx0 Pm
    set d := x.1 PM with hd
    have hcd : c ≤ d := hPm' PM
    let φ : C(ℝ, ℝ) := ⟨fun s => ℓ (max c (min s d)) - ys,
      (clip_cont hcd (hℓc.mono fun s hs => hc0.trans_le hs.1)).sub continuous_const⟩
    have hφm : Monotone φ := by
      intro s t hst
      have := clip_mono hcd (f := ℓ) (by
        intro a ha b _ hab
        rcases hab.lt_or_eq with h | h
        · exact hℓmono a b (hc0.trans_le ha.1) h
        · rw [h]) hst
      exact sub_le_sub_right this ys
    let ψ : C(ℝ, ℝ) := ⟨fun t => t - ys, by fun_prop⟩
    have hψm : Monotone ψ := fun s t hst => sub_le_sub_right hst ys
    have i1 := mul_nonneg hdA.le (D.by_parts x φ hφm)
    have i2 := mul_nonneg hdB.le (D.by_parts y ψ hψm)
    have hφx : ∀ P, φ (x.1 P) = ℓ (x.1 P) - ys := by
      intro P
      change ℓ (max c (min (x.1 P) d)) - ys = _
      rw [min_eq_left (hPM' P), max_eq_right (hPm' P)]
    set T : C(Ω, ℝ) := dA • (φ.comp x.1 * D.L x) + dB • (ψ.comp y.1 * D.L y) with hT
    have hTint : 0 ≤ D.int T := by
      rw [hT, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; linarith
    have hsign : ∀ P, 0 ≤ (x.1 P - xs) * (ℓ (x.1 P) - ys) := by
      intro P
      rcases lt_trichotomy (x.1 P) xs with h1 | h1 | h1
      · have := hℓmono _ _ (hx0 P) h1
        rw [hℓs] at this
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · rw [h1]; simp
      · have := hℓmono _ _ hxs h1
        rw [hℓs] at this
        exact mul_nonneg (by linarith) (by linarith)
    have hTval : ∀ P, T P = -(C.coefB (x.1 P) * (y.1 P - ℓ (x.1 P)) ^ 2)
        - γA * ((x.1 P - xs) * (ℓ (x.1 P) - ys)) - γB * (y.1 P - ys) ^ 2 := by
      intro P
      have h1 : T P = (φ (x.1 P)) * (dA * D.L x P) + (y.1 P - ys) * (dB * D.L y P) := by
        rw [hT]
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
          ContinuousMap.comp_apply, smul_eq_mul]
        change dA * (φ (x.1 P) * D.L x P) + dB * ((y.1 P - ys) * D.L y P) = _
        ring
      rw [h1, hφx, statA, statB]
      have h2 := hℓR _ (hx0 P) (y.1 P)
      have h3 : C.rate (x.1 P) (y.1 P)
          = Rs + C.coefB (x.1 P) * (y.1 P - ℓ (x.1 P)) := by linarith
      rw [h3]
      have h4 : γA * (X - x.1 P) = -Rs - γA * (x.1 P - xs) := by linarith
      have h5 : γB * (Y - y.1 P) = Rs - γB * (y.1 P - ys) := by linarith
      rw [h4, h5]; ring
    have t1 : ∀ P, 0 ≤ C.coefB (x.1 P) * (y.1 P - ℓ (x.1 P)) ^ 2 := fun P =>
      mul_nonneg (C.coefB_pos (hx0 P)).le (sq_nonneg _)
    have t2 : ∀ P, 0 ≤ γA * ((x.1 P - xs) * (ℓ (x.1 P) - ys)) := fun P =>
      mul_nonneg hγA.le (hsign P)
    have t3 : ∀ P, 0 ≤ γB * (y.1 P - ys) ^ 2 := fun P => mul_nonneg hγB.le (sq_nonneg _)
    have hT0 : -T = 0 := by
      have h1 : ∀ P, 0 ≤ (-T) P := fun P => by
        rw [ContinuousMap.neg_apply, hTval]; linarith [t1 P, t2 P, t3 P]
      refine D.int_faithful _ h1 (le_antisymm ?_ (D.int_nonneg _ h1))
      rw [map_neg]; linarith
    intro P
    have hy1 : ∀ P, y.1 P = ys := by
      intro P
      have h1 : T P = 0 := by
        have := congrArg (fun f : C(Ω, ℝ) => f P) hT0
        simpa using this
      rw [hTval] at h1
      have h2 : γB * (y.1 P - ys) ^ 2 = 0 := by linarith [t1 P, t2 P, t3 P]
      have := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h2).resolve_left hγB.ne')
      linarith
    have hr1 : ∀ P, C.rate (x.1 P) (y.1 P) = Rs := by
      intro P
      have h1 : T P = 0 := by
        have := congrArg (fun f : C(Ω, ℝ) => f P) hT0
        simpa using this
      rw [hTval] at h1
      have h2 : C.coefB (x.1 P) * (y.1 P - ℓ (x.1 P)) ^ 2 = 0 := by linarith [t1 P, t2 P, t3 P]
      have h3 := pow_eq_zero_iff (two_ne_zero) |>.1
        ((mul_eq_zero.1 h2).resolve_left (C.coefB_pos (hx0 P)).ne')
      have h4 := hℓR _ (hx0 P) (y.1 P)
      rw [h3, mul_zero] at h4
      linarith
    rw [hr1] at sPM sPm
    have hup : x.1 PM ≤ xs := le_of_mul_le_mul_left (by linarith) hγA
    have hlo : xs ≤ x.1 Pm := le_of_mul_le_mul_left (by linarith) hγA
    exact ⟨le_antisymm ((hPM' P).trans hup) (hlo.trans (hPm' P)), hy1 P⟩
  · -- Case 2: the conversion runs from `B` to `A`
    have hXxs : X < xs := by
      by_contra hc
      push Not at hc
      have := mul_nonneg hγA.le (sub_nonneg.2 hc)
      linarith
    have hysY : ys < Y := by
      by_contra hc
      push Not at hc
      have := mul_nonneg hγB.le (sub_nonneg.2 hc)
      linarith
    have rs := fun {x x' y : ℝ} => C.rate_sign hz hM0 hmM haff' hMz (x := x) (x' := x') (y := y)
    have hRXY : 0 < C.rate X Y :=
      ((rs hX hys hXxs.le).2 hcase).trans (C.rate_up hX hysY)
    -- range of the activities
    have hyY : ∀ P, y.1 P ≤ Y := by
      refine fun P => (hQM' P).trans ?_
      by_contra hc
      push Not at hc
      have h1 : C.rate (x.1 QM) (y.1 QM) < 0 := by
        have := mul_pos hγB (sub_pos.2 hc)
        linarith
      have h2 : ∀ s, x.1 QM ≤ s → C.rate s (y.1 QM) < 0 := by
        intro s hs
        by_contra hc'
        push Not at hc'
        have := (rs (hx0 QM) (hy0 QM) hs).1 hc'
        linarith
      rcases le_or_gt (x.1 PM) X with h3 | h3
      · have h4 := h2 X ((hPM' QM).trans h3)
        have h5 := C.rate_up hX hc
        linarith
      · have h4 := h2 (x.1 PM) (hPM' QM)
        have h5 := C.rate_up_le (hx0 PM) (hQM' PM)
        have := mul_pos hγA (sub_pos.2 h3)
        linarith
    have hXx : ∀ P, X ≤ x.1 P := by
      refine fun P => le_trans ?_ (hPm' P)
      by_contra hc
      push Not at hc
      have h1 : C.rate (x.1 Pm) (y.1 Pm) < 0 := by
        have := mul_pos hγA (sub_pos.2 hc)
        linarith
      have h2 := C.rate_up_le (hx0 Pm) (hQm' Pm)
      have h3 : 0 ≤ C.rate (x.1 Qm) (y.1 Qm) := by
        have := mul_nonneg hγB.le (sub_nonneg.2 (hyY Qm))
        linarith
      have := (rs (hx0 Pm) (hy0 Qm) (hPm' Qm)).1 h3
      linarith
    -- the production rate of `A`
    set RA : ℝ → ℝ → ℝ := fun s t => C.rate s t + γA * (X - s) with hRA
    set RA' : ℝ → ℝ → ℝ := fun s t => C.slope s t / s - γA with hRA'
    have dRA : ∀ s t, 0 < s → HasDerivAt (fun r => RA r t) (RA' s t) s := by
      intro s t hs
      have h1 := (C.hasDeriv hs t).add (((hasDerivAt_id s).const_sub X).const_mul γA)
      refine h1.congr_deriv ?_
      simp only [hRA']; ring
    -- all routes, with the exchange as the route `none`
    let I : ℝ → ℝ → Option R → ℝ := fun s t o => o.elim (γA * X) fun e => C.g e s * (C.q e * t)
    let O : ℝ → Option R → ℝ := fun s o => o.elim (γA * s) fun e => C.g e s * (C.p e * s)
    let mo : ℝ → Option R → ℝ := fun s o => o.elim 0 fun e => C.m e s
    have hI : ∀ s t, 0 < s → 0 < t → ∀ o, 0 < I s t o := by
      rintro s t hs ht (_ | e)
      · exact mul_pos hγA hX
      · exact mul_pos (C.g_pos e s hs) (mul_pos (C.q_pos e) ht)
    have hO : ∀ s, 0 < s → ∀ o, 0 < O s o := by
      rintro s hs (_ | e)
      · exact mul_pos hγA hs
      · exact mul_pos (C.g_pos e s hs) (mul_pos (C.p_pos e) hs)
    have hmo0 : ∀ s, 0 < s → ∀ o, 0 ≤ mo s o := by
      rintro s hs (_ | e)
      · exact le_refl _
      · exact C.m_nonneg e s hs
    have hmoM : ∀ s, 0 < s → ∀ o, mo s o ≤ M := by
      rintro s hs (_ | e)
      · exact hM0
      · exact hmM e s hs
    have hroute : ∀ s t, 0 < s → 0 < t → t ≤ Y → ∀ o, mo s o ≠ 0 → ∀ o',
        I s t o * O s o' ≤ z ^ 2 * (I s t o' * O s o) := by
      rintro s t hs ht htY (_ | e) ho o'
      · exact absurd rfl ho
      · have hcat : C.Cat e := ⟨s, hs, ho⟩
        rcases o' with _ | e'
        · have h1 : C.q e * t ≤ z ^ 2 * (C.p e * X) :=
            (mul_le_mul_of_nonneg_left htY (C.q_pos e).le).trans (hext' e hcat)
          have := mul_le_mul_of_nonneg_left h1 (mul_pos (mul_pos (C.g_pos e s hs) hγA) hs).le
          change C.g e s * (C.q e * t) * (γA * s) ≤ z ^ 2 * (γA * X * (C.g e s * (C.p e * s)))
          linarith
        · have := mul_le_mul_of_nonneg_left (haff' e hcat e')
            (mul_pos (mul_pos (C.g_pos e s hs) (C.g_pos e' s hs)) (mul_pos hs ht)).le
          change C.g e s * (C.q e * t) * (C.g e' s * (C.p e' * s))
            ≤ z ^ 2 * (C.g e' s * (C.q e' * t) * (C.g e s * (C.p e * s)))
          linarith
    have hRAsum : ∀ s t, RA s t = ∑ o, I s t o - ∑ o, O s o := by
      intro s t
      rw [Fintype.sum_option, Fintype.sum_option]
      change C.rate s t + γA * (X - s) = γA * X + ∑ e, C.g e s * (C.q e * t)
        - (γA * s + ∑ e, C.g e s * (C.p e * s))
      have : C.rate s t = ∑ e, C.g e s * (C.q e * t) - ∑ e, C.g e s * (C.p e * s) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
      rw [this]; ring
    have hRA'sum : ∀ s t, 0 < s → s * RA' s t = ∑ o, mo s o * (I s t o - O s o) - ∑ o, O s o := by
      intro s t hs
      rw [Fintype.sum_option, Fintype.sum_option]
      change s * (C.slope s t / s - γA)
        = 0 * (γA * X - γA * s) + ∑ e, C.m e s * (C.g e s * (C.q e * t) - C.g e s * (C.p e * s))
        - (γA * s + ∑ e, C.g e s * (C.p e * s))
      have h1 : ∑ e, C.m e s * (C.g e s * (C.q e * t) - C.g e s * (C.p e * s))
          = ∑ e, C.m e s * (C.g e s * (C.q e * t - C.p e * s)) :=
        Finset.sum_congr rfl fun e _ => by ring
      rw [h1]; unfold slope
      generalize ∑ e, C.m e s * (C.g e s * (C.q e * t - C.p e * s)) = S1
      generalize ∑ e, C.g e s * (C.p e * s) = S2
      field_simp; ring
    -- the sign of `R_A` along `x`: the curve `U` does not decrease
    have dI : ∀ t s, 0 < s → ∀ o, HasDerivAt (fun r => I r t o) (mo s o * I s t o / s) s := by
      rintro t s hs (_ | e)
      · change HasDerivAt (fun _ => γA * X) (0 * (γA * X) / s) s
        simpa using hasDerivAt_const s (γA * X)
      · exact ((C.deriv e s hs).mul_const (C.q e * t)).congr_deriv (by
          change _ = C.m e s * (C.g e s * (C.q e * t)) / s
          ring)
    have dO : ∀ s, 0 < s → ∀ o, HasDerivAt (fun r => O r o) ((mo s o + 1) * O s o / s) s := by
      rintro s hs (_ | e)
      · refine ((hasDerivAt_id s).const_mul γA).congr_deriv ?_
        change γA * 1 = (0 + 1) * (γA * s) / s
        field_simp; ring
      · refine ((C.deriv e s hs).mul ((hasDerivAt_id s).const_mul (C.p e))).congr_deriv ?_
        change _ = (C.m e s + 1) * (C.g e s * (C.p e * s)) / s
        simp only [id]; field_simp
    have As : ∀ s s' t, 0 < s' → 0 < t → t ≤ Y → s' ≤ s → (0 ≤ RA s t → 0 ≤ RA s' t) := by
      intro s s' t hs' ht htY hss
      rw [hRAsum, hRAsum]
      exact (sign_antitone (I := fun o r => I r t o) (O := fun o r => O r o) (m := fun o r => mo r o)
        hz hM0 hMz hs' hss (fun o r hr => hI r t hr ht o) (fun o r hr => hO r hr o)
        (fun o r hr => dI t r hr o) (fun o r hr => dO r hr o) (fun o r hr => hmo0 r hr o)
        (fun o r hr => hmoM r hr o) (fun o r hr ho o' => hroute r t hr ht htY o ho o')).1
    have As' : ∀ s s' t, 0 < s' → 0 < t → t ≤ Y → s' ≤ s → (0 < RA s t → 0 < RA s' t) := by
      intro s s' t hs' ht htY hss
      rw [hRAsum, hRAsum]
      exact (sign_antitone (I := fun o r => I r t o) (O := fun o r => O r o) (m := fun o r => mo r o)
        hz hM0 hMz hs' hss (fun o r hr => hI r t hr ht o) (fun o r hr => hO r hr o)
        (fun o r hr => dI t r hr o) (fun o r hr => dO r hr o) (fun o r hr => hmo0 r hr o)
        (fun o r hr => hmoM r hr o) (fun o r hr ho o' => hroute r t hr ht htY o ho o')).2
    have hRA0 : RA xs ys = 0 := eA
    have hRAy : ∀ s t t', RA s t' = RA s t + C.coefB s * (t' - t) := by
      intro s t t'; simp only [hRA]; rw [C.rate_diff s t t']; ring
    set Δ := Y - ys with hΔ
    have hΔ0 : 0 < Δ := sub_pos.2 hysY
    set xM := max xs (x.1 PM) with hxM
    have hxMs : xs ≤ xM := le_max_left _ _
    have hRAY : ∀ s, xs ≤ s → s < xM → 0 ≤ RA s Y := by
      intro s hs hsM
      have h1 : s < x.1 PM := by
        rcases lt_max_iff.1 hsM with h | h
        · linarith
        · exact h
      refine As _ _ _ (hxs.trans_le hs) hY (le_refl _) h1.le ?_
      have h2 := hRAy (x.1 PM) (y.1 PM) Y
      have h3 := mul_nonneg (C.coefB_pos (hx0 PM)).le (sub_nonneg.2 (hyY PM))
      have h4 : 0 ≤ RA (x.1 PM) (y.1 PM) := sPM
      linarith
    have hRAYs : 0 < RA xs Y := by
      rw [hRAy xs ys Y, hRA0]
      have := mul_pos (C.coefB_pos hxs) hΔ0
      linarith
    set K := xM / C.coefB xs with hK
    have hK0 : 0 < K := div_pos (hxs.trans_le hxMs) (C.coefB_pos hxs)
    set den : ℝ → ℝ := fun s => max (RA s Y) (Δ * (s - xs) / K) with hden
    have hden0 : ∀ s, xs ≤ s → 0 < den s := by
      intro s hs
      rcases hs.lt_or_eq with h | h
      · exact lt_max_of_lt_right (div_pos (mul_pos hΔ0 (sub_pos.2 h)) hK0)
      · rw [← h]; exact lt_max_of_lt_left hRAYs
    set φ1 : ℝ → ℝ := fun s => (s - xs) / C.coefB s with hφ1
    set φ2 : ℝ → ℝ := fun s => Δ * (s - xs) / den s with hφ2
    have hRAc : ContinuousOn (fun s => RA s Y) (Ioi 0) :=
      fun s hs => (dRA s Y hs).continuousAt.continuousWithinAt
    have hφ1c : ContinuousOn φ1 (Icc X xs) :=
      ((continuous_id.sub continuous_const).continuousOn).div
        (C.coefB_cont.mono fun s hs => hX.trans_le hs.1)
        fun s hs => (C.coefB_pos (hX.trans_le hs.1)).ne'
    have hφ2c : ContinuousOn φ2 (Icc xs xM) := by
      refine ContinuousOn.div (by fun_prop) ?_ fun s hs => (hden0 s hs.1).ne'
      exact continuous_max.comp_continuousOn
        ((hRAc.mono fun s hs => hxs.trans_le hs.1).prodMk (by fun_prop))
    have hφ1m : MonotoneOn φ1 (Icc X xs) := by
      intro s hs t ht hst
      simp only [hφ1]
      have hs0 := hX.trans_le hs.1
      rw [div_le_div_iff₀ (C.coefB_pos hs0) (C.coefB_pos (hs0.trans_le hst))]
      have h1 := C.coefB_mono hs0 hst
      have h2 := C.coefB_pos hs0
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hs.2),
        mul_nonneg (sub_nonneg.2 hst) h2.le]
    -- the quotient `R_A(s, Y) / (s - xs)` does not increase: the inequality `T ≥ 0`
    have hT : ∀ s, xs < s → s < xM → (s - xs) * RA' s Y ≤ RA s Y := by
      intro s hs hsM
      have hs0 := hxs.trans hs
      have hpos := hRAY s hs.le hsM
      set lam := 1 - xs / s with hlam
      have hxss : xs / s < 1 := (div_lt_one hs0).2 hs
      have hT := T_nonneg (I := I s Y) (O := O s) (m := mo s) (M := M) (z := z) (lam := lam)
        (fun o => (hI s Y hs0 hY o).le) (fun o => (hO s hs0 o).le) hz hMz
        (hmo0 s hs0) (hmoM s hs0) (by linarith) (by have := div_pos hxs hs0; linarith)
        (hroute s Y hs0 hY (le_refl _)) (by
          rintro (_ | e) ho
          · exact absurd rfl ho
          · have h1 := hext' e ⟨s, hs0, ho⟩
            have h2 : z ^ 2 * (C.p e * X) ≤ z ^ 2 * (C.p e * xs) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXxs.le (C.p_pos e).le)
                (sq_nonneg _)
            have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (C.g_pos e s hs0).le
            change C.g e s * (C.q e * Y) ≤ z ^ 2 * (1 - lam) * (C.g e s * (C.p e * s))
            have h4 : z ^ 2 * (1 - lam) * (C.g e s * (C.p e * s))
                = C.g e s * (z ^ 2 * (C.p e * xs)) := by rw [hlam]; field_simp; ring
            rw [h4]; exact h3)
        ⟨none, mul_pos hγA hX, mul_le_mul_of_nonneg_left (by linarith) hγA.le⟩
        (by have := hRAsum s Y; linarith)
      have h5 : ∑ o, ((1 - lam * mo s o) * (I s Y o - O s o) + lam * O s o)
          = RA s Y - lam * (s * RA' s Y) := by
        rw [hRAsum, hRA'sum s Y hs0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun o _ => by ring
      rw [h5] at hT
      have h6 : lam * (s * RA' s Y) = (s - xs) * RA' s Y := by rw [hlam]; field_simp
      linarith
    have hquot : ∀ s t, xs < s → s < t → t ≤ xM →
        RA t Y * (s - xs) ≤ RA s Y * (t - xs) := by
      intro s t hs hst ht
      have hanti : AntitoneOn (fun r => RA r Y / (r - xs)) (Icc s t) := by
        have hd : ∀ r ∈ Icc s t, HasDerivAt (fun r => RA r Y / (r - xs))
            ((RA' r Y * (r - xs) - RA r Y * 1) / (r - xs) ^ 2) r := fun r hr =>
          (dRA r Y (hxs.trans (hs.trans_le hr.1))).div ((hasDerivAt_id r).sub_const xs)
            (sub_pos.2 (hs.trans_le hr.1)).ne'
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun r hr => (hd r hr).continuousAt.continuousWithinAt) (fun r hr => ?_) (fun r hr => ?_)
        · rw [interior_Icc] at hr
          exact (hd r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hr
          rw [(hd r (Ioo_subset_Icc_self hr)).deriv]
          have := hT r (hs.trans hr.1) (hr.2.trans_le ht)
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have := hanti ⟨le_refl _, hst.le⟩ ⟨hst.le, le_refl _⟩ hst.le
      simp only at this
      rwa [div_le_div_iff₀ (sub_pos.2 (hs.trans hst)) (sub_pos.2 hs)] at this
    have hφ2m : MonotoneOn φ2 (Icc xs xM) := by
      intro s hs t ht hst
      rcases hst.lt_or_eq with hst | hst
      swap
      · rw [hst]
      have hdt := hden0 t ht.1
      have hds := hden0 s hs.1
      rcases hs.1.lt_or_eq with h | h
      swap
      · simp only [hφ2]; rw [← h, sub_self, mul_zero, zero_div]
        exact div_nonneg (mul_nonneg hΔ0.le (by linarith)) hdt.le
      simp only [hφ2]
      rw [div_le_div_iff₀ hds hdt]
      have h1 : (s - xs) * den t ≤ (t - xs) * den s := by
        simp only [hden]
        rw [mul_max_of_nonneg _ _ (sub_pos.2 h).le]
        refine max_le ?_ ?_
        · have h2 := hquot s t h hst ht.2
          have h3 := mul_le_mul_of_nonneg_left (le_max_left (RA s Y) (Δ * (s - xs) / K))
            (sub_pos.2 (h.trans hst)).le
          linarith
        · have h3 := mul_le_mul_of_nonneg_left (le_max_right (RA s Y) (Δ * (s - xs) / K))
            (sub_pos.2 (h.trans hst)).le
          have h4 : (s - xs) * (Δ * (t - xs) / K) = (t - xs) * (Δ * (s - xs) / K) := by ring
          linarith
      have := mul_le_mul_of_nonneg_left h1 hΔ0.le
      linarith
    let φ : C(ℝ, ℝ) := ⟨fun s => φ1 (max X (min s xs)) + φ2 (max xs (min s xM)),
      (clip_cont hXxs.le hφ1c).add (clip_cont hxMs hφ2c)⟩
    have hφm : Monotone φ := fun s t hst =>
      add_le_add (clip_mono hXxs.le hφ1m hst) (clip_mono hxMs hφ2m hst)
    have i1 := mul_nonneg hdA.le (D.by_parts x φ hφm)
    have z1 : φ1 xs = 0 := by simp only [hφ1]; rw [sub_self, zero_div]
    have z2 : φ2 xs = 0 := by simp only [hφ2]; rw [sub_self, mul_zero, zero_div]
    -- the pointwise inequality
    have hΦ : ∀ P, φ (x.1 P) * RA (x.1 P) (y.1 P) ≤ (x.1 P - xs) * (y.1 P - ys) := by
      intro P
      set s := x.1 P with hs
      set t := y.1 P with ht
      have hs0 : 0 < s := hx0 P
      have hca := C.coefB_pos hs0
      change (φ1 (max X (min s xs)) + φ2 (max xs (min s xM))) * RA s t ≤ _
      rcases le_or_gt s xs with h1 | h1
      · rw [min_eq_left h1, max_eq_right (hXx P), min_eq_left (h1.trans hxMs), max_eq_left h1, z2,
          add_zero]
        have h2 : 0 ≤ RA s ys := by
          exact As _ _ _ hs0 hys hysY.le h1 hRA0.ge
        have h3 : φ1 s * RA s t = (s - xs) * (t - ys) + (s - xs) * (RA s ys / C.coefB s) := by
          rw [hRAy s ys t]; simp only [hφ1]; field_simp; ring
        rw [h3]
        have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (div_nonneg h2 hca.le)
        linarith
      · have hsM : s ≤ xM := (hPM' P).trans (le_max_right _ _)
        rw [min_eq_right h1.le, max_eq_right hXxs.le, z1, zero_add, min_eq_left hsM,
          max_eq_right h1.le]
        have hsx : 0 < s - xs := sub_pos.2 h1
        have hd := hden0 s h1.le
        have h2 : RA s ys ≤ 0 := by
          by_contra hc
          push Not at hc
          have := As' _ _ _ hxs hys hysY.le h1.le hc
          rw [hRA0] at this
          exact lt_irrefl _ this
        have hφ0 : 0 ≤ φ2 s := div_nonneg (mul_nonneg hΔ0.le hsx.le) hd.le
        rcases le_or_gt t ys with h3 | h3
        · -- below `ys`
          have h4 : s - xs ≤ φ2 s * C.coefB s := by
            simp only [hφ2]
            rw [div_mul_eq_mul_div, le_div_iff₀ hd]
            have h5 : den s ≤ Δ * C.coefB s := by
              refine max_le ?_ ?_
              · rw [hRAy s ys Y]; linarith
              · rw [div_le_iff₀ hK0]
                have h6 : s - xs ≤ C.coefB s * K := by
                  have h7 : C.coefB xs * K = xM := by
                    have h9 := (C.coefB_pos hxs).ne'
                    rw [hK]; field_simp
                  have h8 := mul_le_mul_of_nonneg_right (C.coefB_mono hxs h1.le) hK0.le
                  linarith
                have := mul_le_mul_of_nonneg_left h6 hΔ0.le
                linarith
            have := mul_le_mul_of_nonneg_left h5 hsx.le
            linarith
          rw [hRAy s ys t]
          have h5 := mul_nonneg hφ0 (neg_nonneg.2 h2)
          have h6 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 h3)
          linarith
        · -- between `ys` and `Y`: linear in `t`
          have h4 : φ2 s * RA s Y ≤ (s - xs) * Δ := by
            simp only [hφ2]
            rw [div_mul_eq_mul_div, div_le_iff₀ hd]
            have := mul_le_mul_of_nonneg_left (le_max_left (RA s Y) (Δ * (s - xs) / K))
              (mul_pos hsx hΔ0).le
            linarith
          have h5 : RA s t * Δ = RA s ys * (Y - t) + RA s Y * (t - ys) := by
            rw [hRAy s ys t, hRAy s ys Y, hΔ]; ring
          have h6 : φ2 s * RA s t * Δ ≤ (s - xs) * (t - ys) * Δ := by
            have h7 := mul_nonneg hφ0 (mul_nonneg (neg_nonneg.2 h2) (sub_nonneg.2 (hyY P)))
            have h8 := mul_le_mul_of_nonneg_right h4 (sub_pos.2 h3).le
            calc φ2 s * RA s t * Δ = φ2 s * (RA s t * Δ) := by ring
              _ = φ2 s * RA s ys * (Y - t) + φ2 s * RA s Y * (t - ys) := by rw [h5]; ring
              _ ≤ _ := by linarith
          exact le_of_mul_le_mul_right h6 hΔ0
    -- the integral conditions
    set u : D.dom := x - ⟨_, D.const_mem xs⟩ with hu
    set v : D.dom := y - ⟨_, D.const_mem ys⟩ with hv
    have hu1 : ∀ P, u.1 P = x.1 P - xs := fun P => rfl
    have hv1 : ∀ P, v.1 P = y.1 P - ys := fun P => rfl
    have hLu : D.L u = D.L x := by rw [hu, map_sub, D.L_const, sub_zero]
    have hLv : D.L v = D.L y := by rw [hv, map_sub, D.L_const, sub_zero]
    obtain ⟨c1, c2⟩ := D.correlation u v (dA • D.L u + γA • u.1) hdA hdB hγA hγB rfl (by
      ext P
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.neg_apply,
        smul_eq_mul, hLu, hLv, statA, statB, hu1, hv1]
      linarith)
    have c3 : dA * D.int (φ.comp x.1 * D.L x) ≤ D.int (u.1 * v.1) := by
      rw [← smul_eq_mul, ← map_smul]
      refine D.int_mono fun P => ?_
      have := hΦ P
      simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
        smul_eq_mul, hu1, hv1]
      have h2 : RA (x.1 P) (y.1 P) = dA * D.L x P := (statA P).symm
      rw [h2] at this
      linarith
    obtain ⟨u0, v0⟩ := c2 (le_antisymm c1 (i1.trans c3))
    intro P
    have h1 := congrArg (fun f : C(Ω, ℝ) => f P) u0
    have h2 := congrArg (fun f : C(Ω, ℝ) => f P) v0
    simp only [hu1, hv1, ContinuousMap.zero_apply] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-- **Theorem 3** with the strict inequality of the text. -/
theorem both_exchanged [Nonempty R] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    (D : Diffusion Ω) (x y : D.dom) (hx0 : ∀ P, 0 < x.1 P) (hy0 : ∀ P, 0 < y.1 P)
    {dA dB γA γB X Y : ℝ} (hdA : 0 < dA) (hdB : 0 < dB) (hγA : 0 < γA) (hγB : 0 < γB)
    (hX : 0 < X) (hY : 0 < Y)
    (statA : ∀ P, dA * D.L x P = C.rate (x.1 P) (y.1 P) + γA * (X - x.1 P))
    (statB : ∀ P, dB * D.L y P = -C.rate (x.1 P) (y.1 P) + γB * (Y - y.1 P))
    {M F : ℝ} (hM : 1 < M) (hF : 0 ≤ F) (hmM : ∀ e s, 0 < s → C.m e s ≤ M)
    (haff : ∀ e, C.Cat e → ∀ e', Real.log ((C.q e * C.p e') / (C.p e * C.q e')) ≤ F)
    (hext : ∀ e, C.Cat e → Real.log ((C.q e * Y) / (C.p e * X)) ≤ F)
    (hlt : F < 2 * Real.log ((M + 1) / (M - 1))) :
    ∃ xs ys, ∀ P, x.1 P = xs ∧ y.1 P = ys :=
  C.both_exchanged_le D x y hx0 hy0 hdA hdB hγA hγB hX hY statA statB hM hF hmM haff hext hlt.le

/-- **Theorem 3 for compartments.** Here nothing about diffusion is assumed: finitely many
compartments exchange `A` and `B` with symmetric coefficients `w i j ≥ 0`. -/
theorem both_exchanged_compartments [Nonempty R] {V : Type*} [Fintype V] [Nonempty V]
    (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (x y : V → ℝ) (hx0 : ∀ i, 0 < x i) (hy0 : ∀ i, 0 < y i)
    {dA dB γA γB X Y : ℝ} (hdA : 0 < dA) (hdB : 0 < dB) (hγA : 0 < γA) (hγB : 0 < γB)
    (hX : 0 < X) (hY : 0 < Y)
    (statA : ∀ i, dA * ∑ j, w i j * (x i - x j) = C.rate (x i) (y i) + γA * (X - x i))
    (statB : ∀ i, dB * ∑ j, w i j * (y i - y j) = -C.rate (x i) (y i) + γB * (Y - y i))
    {M F : ℝ} (hM : 1 < M) (hF : 0 ≤ F) (hmM : ∀ e s, 0 < s → C.m e s ≤ M)
    (haff : ∀ e, C.Cat e → ∀ e', Real.log ((C.q e * C.p e') / (C.p e * C.q e')) ≤ F)
    (hext : ∀ e, C.Cat e → Real.log ((C.q e * Y) / (C.p e * X)) ≤ F)
    (hlt : F ≤ 2 * Real.log ((M + 1) / (M - 1))) :
    ∃ xs ys, ∀ i, x i = xs ∧ y i = ys := by
  let _ : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  exact C.both_exchanged_le (Diffusion.graph V w hw hs)
    ⟨⟨x, continuous_of_discreteTopology⟩, trivial⟩ ⟨⟨y, continuous_of_discreteTopology⟩, trivial⟩
    hx0 hy0 hdA hdB hγA hγB hX hY statA statB hM hF hmM haff hext hlt

end Conversions
end TuringDrive
