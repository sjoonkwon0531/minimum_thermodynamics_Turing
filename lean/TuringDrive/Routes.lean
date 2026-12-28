import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Inequalities for parallel routes

Finite-dimensional inequalities behind Theorems 2 to 5. A route `e` has an influx `I e` and an
efflux `O e` of the species `A`. The number `z` stands for `exp (F_c / 2)`.
-/

namespace TuringDrive

open Finset

/-- Two routes: a bound `z ^ 2` on the ratio of ratios limits the difference of the shares. -/
lemma two_route {a b G z : ℝ} (hG : 0 < G) (hb : 0 ≤ b) (ha : a ≤ G) (hz : 1 ≤ z)
    (h : a * (G - b) ≤ z ^ 2 * (b * (G - a))) : (a - b) * (z + 1) ≤ (z - 1) * G := by
  by_cases hab : a ≤ b
  · have h1 : (a - b) * (z + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (z - 1) * G := mul_nonneg (by linarith) hG.le
    linarith
  push Not at hab
  have h3 : 0 < a * (G - b) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < b * (G - a) := by
    by_contra hc
    push Not at hc
    have : z ^ 2 * (b * (G - a)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  by_contra hcon
  push Not at hcon
  have h5 : z * (G - (a - b)) < G + (a - b) := by linarith
  have h6 : 0 ≤ G - (a - b) := by linarith
  have h7 : (z * (G - (a - b))) ^ 2 < (G + (a - b)) ^ 2 :=
    pow_lt_pow_left₀ h5 (mul_nonneg (by linarith) h6) (by norm_num)
  have h8 := mul_le_mul_of_nonneg_right h (sq_nonneg (G - (a - b)))
  have h9 := mul_lt_mul_of_pos_right h7 h4
  have h10 : a * (G - b) * (G - (a - b)) ^ 2 - b * (G - a) * (G + (a - b)) ^ 2
      = G * (a - b) * (a + b - G) ^ 2 := by ring
  have h11 : 0 ≤ G * (a - b) * (a + b - G) ^ 2 :=
    mul_nonneg (mul_nonneg hG.le (by linarith)) (sq_nonneg _)
  nlinarith

variable {R : Type*} [Fintype R]

/-- Shares of a set of routes. -/
lemma set_share [DecidableEq R] {I O : R → ℝ} {G z : ℝ} (hI : ∀ e, 0 ≤ I e) (hO : ∀ e, 0 ≤ O e)
    (hG : 0 < G) (hIG : ∑ e, I e = G) (hOG : ∑ e, O e = G) (hz : 1 ≤ z) (C : Finset R)
    (h : ∀ e ∈ C, ∀ e' ∉ C, I e * O e' ≤ z ^ 2 * (I e' * O e)) :
    ((∑ e ∈ C, I e) - ∑ e ∈ C, O e) * (z + 1) ≤ (z - 1) * G := by
  have h1 : ∑ e ∈ Cᶜ, I e = G - ∑ e ∈ C, I e := by
    rw [← hIG, ← Finset.sum_add_sum_compl C]; ring
  have h2 : ∑ e ∈ Cᶜ, O e = G - ∑ e ∈ C, O e := by
    rw [← hOG, ← Finset.sum_add_sum_compl C]; ring
  have h3 : 0 ≤ ∑ e ∈ Cᶜ, I e := Finset.sum_nonneg fun e _ => hI e
  refine two_route hG (Finset.sum_nonneg fun e _ => hO e) (by linarith) hz ?_
  rw [← h1, ← h2, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e he => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e' he' => ?_
  have := h e he e' (Finset.mem_compl.1 he')
  linarith

/-- **Lemma 1.** If the ratios `P / Q` of two distributions differ by factors of at most `z ^ 2`,
then `(1/2) ∑ |P - Q| ≤ (z - 1) / (z + 1)`, which is `tanh (F / 4)` for `z = exp (F / 2)`. -/
theorem total_variation {P Q : R → ℝ} {z : ℝ} (hP : ∀ e, 0 ≤ P e) (hQ : ∀ e, 0 ≤ Q e)
    (hP1 : ∑ e, P e = 1) (hQ1 : ∑ e, Q e = 1) (hz : 1 ≤ z)
    (h : ∀ e e', P e * Q e' ≤ z ^ 2 * (P e' * Q e)) :
    (1 / 2) * ∑ e, |P e - Q e| ≤ (z - 1) / (z + 1) := by
  classical
  have h1 := set_share hP hQ one_pos hP1 hQ1 hz (univ.filter fun e => Q e < P e)
    (fun e _ e' _ => h e e')
  have h2 : ∑ e, |P e - Q e| = 2 * ((∑ e ∈ univ.filter (fun e => Q e < P e), P e)
      - ∑ e ∈ univ.filter (fun e => Q e < P e), Q e) := by
    have h3 : ∀ e, |P e - Q e| = 2 * (if Q e < P e then P e - Q e else 0) - (P e - Q e) := by
      intro e; split_ifs with hc
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith)]; ring
    simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, hP1, hQ1, ← Finset.sum_filter]
    ring
  rw [h2, le_div_iff₀ (by linarith)]
  linarith

/-- Lumped routes: catalysis with orders between 0 and `M` cannot outweigh the efflux. -/
lemma lump {I O m : R → ℝ} {G M z : ℝ} (hI : ∀ e, 0 ≤ I e) (hO : ∀ e, 0 ≤ O e) (hG : 0 < G)
    (hIG : ∑ e, I e = G) (hOG : ∑ e, O e = G) (hz : 1 ≤ z) (hM : 0 ≤ M)
    (hMz : M * (z - 1) < z + 1) (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M)
    (h : ∀ e, m e ≠ 0 → ∀ e', I e * O e' ≤ z ^ 2 * (I e' * O e)) :
    ∑ e, m e * (I e - O e) < G := by
  classical
  set C := univ.filter fun e => m e ≠ 0 ∧ O e < I e with hC
  have h1 := set_share hI hO hG hIG hOG hz C
    (fun e he e' _ => h e (Finset.mem_filter.1 he).2.1 e')
  have h2 : ∑ e, m e * (I e - O e) ≤ M * ((∑ e ∈ C, I e) - ∑ e ∈ C, O e) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, hC, Finset.sum_filter]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_right (hmM e) (by linarith [hc.2])
    · by_cases h0 : m e = 0
      · simp [h0]
      · have : I e ≤ O e := by by_contra hh; exact hc ⟨h0, by linarith⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hm e) (by linarith)
  set D := (∑ e ∈ C, I e) - ∑ e ∈ C, O e with hD
  by_cases hD0 : D ≤ 0
  · have : M * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM hD0
    linarith
  · push Not at hD0
    have h3 : M * D * (z + 1) < G * (z + 1) := by
      calc M * D * (z + 1) = M * (D * (z + 1)) := by ring
        _ ≤ M * ((z - 1) * G) := mul_le_mul_of_nonneg_left h1 hM
        _ = M * (z - 1) * G := by ring
        _ < (z + 1) * G := mul_lt_mul_of_pos_right hMz hG
        _ = _ := by ring
    have h4 := lt_of_mul_lt_mul_right h3 (by linarith)
    linarith

/-- The estimate of `lump` at and below the threshold. -/
lemma lump_le {I O m : R → ℝ} {G M z : ℝ} (hI : ∀ e, 0 ≤ I e) (hO : ∀ e, 0 ≤ O e) (hG : 0 < G)
    (hIG : ∑ e, I e = G) (hOG : ∑ e, O e = G) (hz : 1 ≤ z) (hM : 0 ≤ M)
    (hMz : M * (z - 1) ≤ z + 1) (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M)
    (h : ∀ e, m e ≠ 0 → ∀ e', I e * O e' ≤ z ^ 2 * (I e' * O e)) :
    ∑ e, m e * (I e - O e) ≤ G := by
  classical
  set C := univ.filter fun e => m e ≠ 0 ∧ O e < I e with hC
  have h1 := set_share hI hO hG hIG hOG hz C
    (fun e he e' _ => h e (Finset.mem_filter.1 he).2.1 e')
  have h2 : ∑ e, m e * (I e - O e) ≤ M * ((∑ e ∈ C, I e) - ∑ e ∈ C, O e) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ
      (fun e => m e ≠ 0 ∧ O e < I e) (fun e => m e * (I e - O e)), ← hC]
    have h3 : ∑ e ∈ C, m e * (I e - O e) ≤ ∑ e ∈ C, M * (I e - O e) :=
      Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hmM e)
        (sub_nonneg.2 (Finset.mem_filter.1 he).2.2.le)
    have h4 : ∑ e ∈ univ.filter (fun e => ¬(m e ≠ 0 ∧ O e < I e)), m e * (I e - O e) ≤ 0 := by
      refine Finset.sum_nonpos fun e he => ?_
      have h5 := (Finset.mem_filter.1 he).2
      by_cases h6 : m e = 0
      · rw [h6, zero_mul]
      · have h7 : I e ≤ O e := by
          by_contra hc
          exact h5 ⟨h6, not_le.1 hc⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hm e) (by linarith)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 hM
  have h6 := mul_le_mul_of_nonneg_right hMz hG.le
  have h7 : 0 < z + 1 := by linarith
  refine le_of_mul_le_mul_right (a := z + 1) ?_ h7
  have h8 := mul_le_mul_of_nonneg_right h2 h7.le
  linarith

/-- Fluxes `I e s` into and `O e s` out of a species, with orders `m e s` and `m e s + 1` in the
activity `s`. Under the bound on the drive the ratio of the total fluxes does not increase with `s`,
and the difference of the total fluxes can only pass zero from above. -/
lemma sign_antitone [Nonempty R] {I O m : R → ℝ → ℝ} {M z : ℝ} (hz : 1 ≤ z) (hM : 0 ≤ M)
    (hMz : M * (z - 1) ≤ z + 1) {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x')
    (hI : ∀ e s, 0 < s → 0 < I e s) (hO : ∀ e s, 0 < s → 0 < O e s)
    (dI : ∀ e s, 0 < s → HasDerivAt (I e) (m e s * I e s / s) s)
    (dO : ∀ e s, 0 < s → HasDerivAt (O e) ((m e s + 1) * O e s / s) s)
    (hm : ∀ e s, 0 < s → 0 ≤ m e s) (hmM : ∀ e s, 0 < s → m e s ≤ M)
    (h : ∀ e s, 0 < s → m e s ≠ 0 → ∀ e', I e s * O e' s ≤ z ^ 2 * (I e' s * O e s)) :
    (0 ≤ ∑ e, I e x' - ∑ e, O e x' → 0 ≤ ∑ e, I e x - ∑ e, O e x) ∧
    (0 < ∑ e, I e x' - ∑ e, O e x' → 0 < ∑ e, I e x - ∑ e, O e x) := by
  have sI : ∀ s, 0 < s → 0 < ∑ e, I e s := fun s hs =>
    Finset.sum_pos (fun e _ => hI e s hs) Finset.univ_nonempty
  have sO : ∀ s, 0 < s → 0 < ∑ e, O e s := fun s hs =>
    Finset.sum_pos (fun e _ => hO e s hs) Finset.univ_nonempty
  have hd : ∀ s, 0 < s → HasDerivAt (fun s => (∑ e, I e s) / ∑ e, O e s)
      (((∑ e, m e s * I e s / s) * (∑ e, O e s) - (∑ e, I e s) * ∑ e, (m e s + 1) * O e s / s)
        / (∑ e, O e s) ^ 2) s := fun s hs =>
    (HasDerivAt.fun_sum fun e _ => dI e s hs).div (HasDerivAt.fun_sum fun e _ => dO e s hs)
      (sO s hs).ne'
  have hneg : ∀ s, 0 < s → ((∑ e, m e s * I e s / s) * (∑ e, O e s)
      - (∑ e, I e s) * ∑ e, (m e s + 1) * O e s / s) ≤ 0 := by
    intro s hs
    have h1 := sI s hs; have h2 := sO s hs
    have h3 := lump_le (I := fun e => I e s / ∑ e, I e s) (O := fun e => O e s / ∑ e, O e s)
      (m := fun e => m e s) (G := 1) (M := M) (z := z)
      (fun e => (div_pos (hI e s hs) h1).le) (fun e => (div_pos (hO e s hs) h2).le) one_pos
      (by rw [← Finset.sum_div, div_self h1.ne']) (by rw [← Finset.sum_div, div_self h2.ne'])
      hz hM hMz (fun e => hm e s hs) (fun e => hmM e s hs) (fun e he e' => by
        have := div_le_div_of_nonneg_right (h e s hs he e') (mul_pos h1 h2).le
        calc _ = I e s * O e' s / ((∑ e, I e s) * ∑ e, O e s) := by rw [div_mul_div_comm]
          _ ≤ _ := this
          _ = _ := by rw [div_mul_div_comm]; ring)
    have h4 : ∑ e, m e s * (I e s / (∑ e, I e s) - O e s / ∑ e, O e s)
        = (∑ e, m e s * I e s) / (∑ e, I e s) - (∑ e, m e s * O e s) / ∑ e, O e s := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    simp only [h4] at h3
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_one (mul_pos h1 h2)] at h3
    have h5 : ∑ e, (m e s + 1) * O e s / s = ((∑ e, m e s * O e s) + ∑ e, O e s) / s := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [h5, ← Finset.sum_div]
    have h6 : (∑ e, m e s * I e s) / s * (∑ e, O e s)
        - (∑ e, I e s) * (((∑ e, m e s * O e s) + ∑ e, O e s) / s)
        = ((∑ e, m e s * I e s) * (∑ e, O e s) - (∑ e, I e s) * (∑ e, m e s * O e s)
          - (∑ e, I e s) * ∑ e, O e s) / s := by ring
    rw [h6]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
  have hanti : AntitoneOn (fun s => (∑ e, I e s) / ∑ e, O e s) (Set.Icc x x') := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hd s (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      exact (hd s (hx.trans hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hd s (hx.trans hs.1)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (hneg s (hx.trans hs.1)) (sq_nonneg _)
  have h1 := hanti ⟨le_refl _, hxx⟩ ⟨hxx, le_refl _⟩ hxx
  have p1 := sO x hx; have p2 := sO x' (hx.trans_le hxx)
  simp only at h1
  constructor
  · intro h0
    have h2 : 1 ≤ (∑ e, I e x') / ∑ e, O e x' := by rw [le_div_iff₀ p2]; linarith
    have h3 := h2.trans h1
    rw [le_div_iff₀ p1] at h3; linarith
  · intro h0
    have h2 : 1 < (∑ e, I e x') / ∑ e, O e x' := by rw [lt_div_iff₀ p2]; linarith
    have h3 := h2.trans_le h1
    rw [lt_div_iff₀ p1] at h3; linarith

/-- A single catalyzed route, with either sign of the order. -/
lemma single_share {I O : R → ℝ} {G z : ℝ} (hI : ∀ e, 0 ≤ I e) (hO : ∀ e, 0 ≤ O e)
    (hG : 0 < G) (hIG : ∑ e, I e = G) (hOG : ∑ e, O e = G) (hz : 1 ≤ z) (e : R)
    (h1 : ∀ e', I e * O e' ≤ z ^ 2 * (I e' * O e)) (h2 : ∀ e', O e * I e' ≤ z ^ 2 * (O e' * I e)) :
    |I e - O e| * (z + 1) ≤ (z - 1) * G := by
  classical
  have h3 := set_share hI hO hG hIG hOG hz {e} (fun a ha e' _ => by
    rw [Finset.mem_singleton.1 ha]; exact h1 e')
  have h4 := set_share hO hI hG hOG hIG hz {e} (fun a ha e' _ => by
    rw [Finset.mem_singleton.1 ha]; exact h2 e')
  simp only [Finset.sum_singleton] at h3 h4
  rcases abs_cases (I e - O e) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- The scalar inequality at the heart of Theorem 3. It holds exactly up to
`z = (M + 1) / (M - 1)`. -/
lemma heart {I O m M z ω : ℝ} (hO : 0 ≤ O) (hIO : O ≤ I) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hz : 1 ≤ z) (hm : 0 ≤ m) (hmM : m ≤ M) (hMz : M * (z - 1) ≤ z + 1)
    (hI : I ≤ z ^ 2 * ω * O) : 0 ≤ I - ω * O - m * (1 - ω) * (I - O) := by
  have hM : 0 ≤ M := hm.trans hmM
  have h1 : m * ((1 - ω) * (I - O)) ≤ M * ((1 - ω) * (I - O)) :=
    mul_le_mul_of_nonneg_right hmM (mul_nonneg (by linarith) (by linarith))
  suffices h : 0 ≤ I - ω * O - M * (1 - ω) * (I - O) by nlinarith
  by_cases hc : 0 ≤ 1 - M * (1 - ω)
  · have h2 : 0 ≤ (1 - M * (1 - ω)) * (I - O) := mul_nonneg hc (by linarith)
    have h3 : 0 ≤ (1 - ω) * O := mul_nonneg (by linarith) hO
    nlinarith
  · push Not at hc
    have h2 : (1 - M * (1 - ω)) * (z ^ 2 * ω * O) ≤ (1 - M * (1 - ω)) * I :=
      mul_le_mul_of_nonpos_left hI hc.le
    have h3 : 0 ≤ O * (M * (z * ω - 1) ^ 2 + ω * (z - 1) * ((z + 1) - M * (z - 1))) := by
      refine mul_nonneg hO (add_nonneg (mul_nonneg hM (sq_nonneg _)) ?_)
      exact mul_nonneg (mul_nonneg hω0.le (by linarith)) (by linarith)
    nlinarith

/-- The inequality `T ≥ 0` of the proof of Theorem 3. -/
lemma T_nonneg {I O m : R → ℝ} {M z lam : ℝ} (hI : ∀ e, 0 ≤ I e) (hO : ∀ e, 0 ≤ O e)
    (hz : 1 ≤ z) (hMz : M * (z - 1) ≤ z + 1) (hm : ∀ e, 0 ≤ m e) (hmM : ∀ e, m e ≤ M)
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (h1 : ∀ e, m e ≠ 0 → ∀ e', I e * O e' ≤ z ^ 2 * (I e' * O e))
    (h2 : ∀ e, m e ≠ 0 → I e ≤ z ^ 2 * (1 - lam) * O e)
    (hS : ∃ e, 0 < I e ∧ I e ≤ O e) (hsum : ∑ e, O e ≤ ∑ e, I e) :
    0 ≤ ∑ e, ((1 - lam * m e) * (I e - O e) + lam * O e) := by
  classical
  set S := univ.filter fun e => I e ≤ O e with hSdef
  set A := ∑ e ∈ S, O e with hA
  set W := ∑ e ∈ S, I e with hW
  obtain ⟨e₀, he0, he1⟩ := hS
  have hmem : e₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, he1⟩
  have hW0 : 0 < W := Finset.sum_pos' (fun e _ => hI e) ⟨e₀, hmem, he0⟩
  have hWA : W ≤ A := Finset.sum_le_sum fun e he => (Finset.mem_filter.1 he).2
  have hA0 : 0 < A := hW0.trans_le hWA
  set ω := min (W / A) (1 - lam) with hω
  have hω0 : 0 < ω := lt_min (div_pos hW0 hA0) (by linarith)
  have hω1 : ω ≤ 1 - lam := min_le_right _ _
  have hωA : ω * A ≤ W := by
    have := mul_le_mul_of_nonneg_right (min_le_left (W / A) (1 - lam)) hA0.le
    rwa [div_mul_cancel₀ _ hA0.ne'] at this
  set β := lam / (1 - ω) with hβ
  have h1ω : 0 < 1 - ω := by linarith
  have hβ0 : 0 < β := div_pos hl0 h1ω
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one h1ω]; linarith
  have hβω : β * (1 - ω) = lam := div_mul_cancel₀ _ h1ω.ne'
  -- each term of the remaining sum
  have term : ∀ e, e ∉ S → 0 ≤ (β - lam * m e) * (I e - O e) + lam * O e := by
    intro e he
    have hgt : O e < I e := by
      by_contra hc; exact he (Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩)
    have hh : 0 ≤ I e - ω * O e - m e * (1 - ω) * (I e - O e) := by
      by_cases h0 : m e = 0
      · rw [h0]; have := mul_nonneg h1ω.le (hO e); linarith
      · refine heart (hO e) hgt.le hω0 (by linarith) hz (hm e) (hmM e) hMz ?_
        have h3 : I e * A ≤ z ^ 2 * (W * O e) := by
          rw [hA, hW, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_le_sum fun e' _ => h1 e h0 e'
        have h4 : I e ≤ z ^ 2 * (W / A) * O e := by
          have : z ^ 2 * (W / A) * O e = z ^ 2 * (W * O e) / A := by ring
          rw [this, le_div_iff₀ hA0]; exact h3
        rcases min_choice (W / A) (1 - lam) with hc | hc <;> rw [hω, hc]
        · exact h4
        · exact h2 e h0
    have h5 : (β - lam * m e) * (I e - O e) + lam * O e
        = β * (I e - ω * O e - m e * (1 - ω) * (I e - O e)) := by
      rw [← hβω]; ring
    rw [h5]; exact mul_nonneg hβ0.le hh
  have hSpart : 0 ≤ ∑ e ∈ S, ((β - lam * m e) * (I e - O e) + lam * O e) := by
    have h6 : β * (W - A) + lam * A ≤ ∑ e ∈ S, ((β - lam * m e) * (I e - O e) + lam * O e) := by
      rw [hW, hA, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have h7 : I e ≤ O e := (Finset.mem_filter.1 he).2
      have h8 : 0 ≤ lam * m e * (O e - I e) :=
        mul_nonneg (mul_nonneg hl0.le (hm e)) (by linarith)
      nlinarith
    have h9 : 0 ≤ β * (W - A) + lam * A := by
      have : β * (W - A) + lam * A = β * (W - ω * A) := by rw [← hβω]; ring
      rw [this]; exact mul_nonneg hβ0.le (by linarith)
    linarith
  have hall : 0 ≤ ∑ e, ((β - lam * m e) * (I e - O e) + lam * O e) := by
    rw [← Finset.sum_add_sum_compl S]
    refine add_nonneg hSpart (Finset.sum_nonneg fun e he => term e (Finset.mem_compl.1 he))
  have h10 : ∑ e, ((1 - lam * m e) * (I e - O e) + lam * O e)
      = (1 - β) * (∑ e, I e - ∑ e, O e) + ∑ e, ((β - lam * m e) * (I e - O e) + lam * O e) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h10]
  exact add_nonneg (mul_nonneg (by linarith) (by linarith)) hall

end TuringDrive
