import TuringDrive.Response
import TuringDrive.Tanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Theorem 1: the minimum drive for the onset of a stationary instability
-/

namespace TuringDrive

open Finset Net

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- The perturbation, continued by zero to the reservoir `none`. -/
def ext0 (u : n → ℝ) : Option n → ℝ
  | none => 0
  | some i => u i

omit [Fintype n] [DecidableEq n] in
lemma ext0_none (u : n → ℝ) : ext0 u none = 0 := rfl

omit [Fintype n] [DecidableEq n] in
lemma ext0_some (u : n → ℝ) (i : n) : ext0 u (some i) = u i := rfl

/-- The reaction network with one additional exchange edge for each species. The edge of species
`i` has equal one-way fluxes `κ i = K D_i φ_i` and therefore carries no thermodynamic force. -/
def withDiffusion (N : Net (Option n) ι) (κ : n → ℝ) (hκ : ∀ i, 0 < κ i) :
    Net (Option n) (ι ⊕ n) where
  src := Sum.elim N.src (fun _ => none)
  tgt := Sum.elim N.tgt some
  fwd := Sum.elim N.fwd κ
  bwd := Sum.elim N.bwd κ
  fwd_pos := by rintro (e | i); exacts [N.fwd_pos e, hκ i]
  bwd_pos := by rintro (e | i); exacts [N.bwd_pos e, hκ i]
  ne := by rintro (e | i); exacts [N.ne e, by simp]

variable (N : Net (Option n) ι) (κ : n → ℝ) (hκ : ∀ i, 0 < κ i)

omit [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- A diffusion edge has the force `ln 1 = 0`. -/
lemma diffusion_force (i : n) : Real.log
    ((withDiffusion N κ hκ).fwd (Sum.inr i) / (withDiffusion N κ hκ).bwd (Sum.inr i)) = 0 := by
  simp [withDiffusion, div_self (hκ i).ne']

omit [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- With diffusion the network stays connected if any reaction is removed. -/
lemma conn (e : ι) : (withDiffusion N κ hκ).ConnWithout (Sum.inl e) := by
  rintro C ⟨a, ha⟩ ⟨b, hb⟩
  by_cases h0 : (none : Option n) ∈ C
  · cases b with
    | none => exact absurd h0 hb
    | some i => exact ⟨Sum.inr i, by simp, Or.inl ⟨h0, hb⟩⟩
  · cases a with
    | none => exact absurd ha h0
    | some i => exact ⟨Sum.inr i, by simp, Or.inr ⟨h0, ha⟩⟩

omit [Fintype n] [DecidableEq ι] in
lemma inflow_split (f : ι ⊕ n → ℝ) [Fintype n] (i : n) :
    (withDiffusion N κ hκ).inflow f (some i) = N.inflow (fun e => f (Sum.inl e)) (some i)
      + f (Sum.inr i) := by
  unfold inflow withDiffusion
  rw [Fintype.sum_sum_type]
  simp
  congr!

/-- The linear operator `-(K D - J₀)` of the network with diffusion. -/
def op : (n → ℝ) →ₗ[ℝ] (n → ℝ) where
  toFun r := fun i => N.inflow (N.lin (ext0 r)) (some i) - κ i * r i
  map_add' r s := by
    funext i
    have h1 : N.lin (ext0 (r + s)) = fun e => N.lin (ext0 r) e + N.lin (ext0 s) e := by
      funext e
      have h2 : ∀ v, ext0 (r + s) v = ext0 r v + ext0 s v := by
        intro v; cases v <;> simp [ext0]
      unfold lin; rw [h2, h2]; ring
    simp only [h1, inflow_add, Pi.add_apply]; ring
  map_smul' c r := by
    funext i
    have h1 : N.lin (ext0 (c • r)) = fun e => c * N.lin (ext0 r) e := by
      funext e
      have h2 : ∀ v, ext0 (c • r) v = c * ext0 r v := by
        intro v; cases v <;> simp [ext0]
      unfold lin; rw [h2, h2]; ring
    simp only [h1, inflow_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [DecidableEq ι] in
include hκ in
/-- `K D - J₀` is invertible for `K > 0`. -/
lemma op_injective : Function.Injective (op N κ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro r hr
  -- the largest value of `c * r` cannot be positive
  have key : ∀ c : ℝ, ∀ i, c * r i ≤ 0 := by
    intro c
    by_contra hcon
    push Not at hcon
    have hs := N.sum_mul_inflow (N.lin (ext0 (fun i => c * r i)))
      (fun v => if ext0 (fun i => c * r i) v ≤ 0 then 0 else 1)
    have hz : ∀ i, N.inflow (N.lin (ext0 (fun i => c * r i))) (some i) = κ i * (c * r i) := by
      intro i
      have h1 := congrFun (hr ▸ (op N κ).map_smul c r) i
      have h2 : op N κ (c • r) i = 0 := by rw [map_smul, hr]; simp
      have h3 : (c • r) = fun i => c * r i := by funext i; simp
      rw [h3] at h2
      simp only [op, LinearMap.coe_mk, AddHom.coe_mk] at h2
      linarith
    rw [Fintype.sum_option] at hs
    simp only [ext0_none, ext0_some, le_refl, if_true, zero_mul, zero_add] at hs
    have hl : 0 < ∑ i, (if c * r i ≤ 0 then (0:ℝ) else 1)
        * N.inflow (N.lin (ext0 (fun i => c * r i))) (some i) := by
      obtain ⟨i, hi⟩ := hcon
      refine Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · rw [hz]; split_ifs with h
        · simp
        · push Not at h; have := mul_pos (hκ k) h; linarith
      · rw [hz, if_neg (not_le.2 hi)]; have := mul_pos (hκ i) hi; linarith
    have hrhs : ∑ e, ((if ext0 (fun i => c * r i) (N.tgt e) ≤ 0 then (0:ℝ) else 1)
        - (if ext0 (fun i => c * r i) (N.src e) ≤ 0 then 0 else 1))
        * N.lin (ext0 (fun i => c * r i)) e ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => ?_
      have h1 := N.fwd_pos k; have h2 := N.bwd_pos k
      by_cases ha : ext0 (fun i => c * r i) (N.tgt k) ≤ 0 <;>
        by_cases hb : ext0 (fun i => c * r i) (N.src k) ≤ 0 <;>
        simp only [ha, hb, if_true, if_false, sub_self, zero_mul, le_refl, sub_zero, one_mul,
          zero_sub, lin] <;> push Not at * <;> nlinarith
    refine lt_irrefl (0:ℝ) (hl.trans_le ((le_of_eq ?_).trans (hs.le.trans
      ((le_of_eq ?_).trans hrhs))))
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
  funext i
  have h1 := key 1 i; have h2 := key (-1) i
  simp only [Pi.zero_apply]; linarith

omit [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- The linearization used in Theorem 1 is the derivative of the mass-action flux. The logarithms
of the activities change as `t u`, and the rate factor `G` (with `G 0 = 1`) has the logarithmic
derivative `μ = ∑ k, m e k * u k`. -/
lemma flux_derivative (e : ι) (u : n → ℝ) (G : ℝ → ℝ) (μ : ℝ) (h0 : G 0 = 1)
    (hG : HasDerivAt G μ 0) :
    HasDerivAt (fun t => G t * (N.fwd e * Real.exp (t * ext0 u (N.src e))
        - N.bwd e * Real.exp (t * ext0 u (N.tgt e))))
      (N.lin (ext0 u) e + N.j e * μ) 0 := by
  have h1 : ∀ c : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t * c)) c 0 := by
    intro c
    have := ((hasDerivAt_id (0:ℝ)).mul_const c).exp
    simpa using this
  refine (hG.mul (((h1 _).const_mul (N.fwd e)).sub ((h1 _).const_mul (N.bwd e)))).congr_deriv ?_
  simp only [h0, Pi.sub_apply, zero_mul, Real.exp_zero, lin, j]
  ring

/-- **Theorem 1 (network form).** Let the uniform state be stationary. Let `u ≠ 0` solve the
linearized equation at zero growth rate and wavenumber `k`,
`K D_i φ_i u_i = ∑_e S_ie (j_e⁺ u_s - j_e⁻ u_t + j_e ∑_k m_ek u_k)`, with `κ i = K D_i φ_i > 0`.
Let `F` be at least the force of every simple cycle, with the diffusion edges included, that
contains a catalyzed reaction. Then `1 ≤ M tanh (F / 4)`. -/
theorem onset_bound
    (hst : ∀ i, N.inflow N.j (some i) = 0) (m : ι → n → ℝ) (u : n → ℝ) (hu0 : u ≠ 0)
    (hu : ∀ i, κ i * u i
      = N.inflow (fun e => N.lin (ext0 u) e + N.j e * ∑ k, m e k * u k) (some i))
    (F : ℝ) (hF : ∀ e, (∃ k, m e k ≠ 0) → (withDiffusion N κ hκ).CycleForceLE (Sum.inl e) F) :
    1 ≤ (∑ e, ∑ k, |m e k|) * Real.tanh (F / 4) := by
  classical
  set P := withDiffusion N κ hκ with hP
  have hsurj : Function.Surjective (op N κ) :=
    LinearMap.injective_iff_surjective.1 (op_injective N κ hκ)
  -- the response to each reaction
  let b : ι → n → ℝ := fun e i => N.inflow (fun i' => if i' = e then N.j e else 0) (some i)
  choose r hr using fun e => hsurj (fun i => - b e i)
  -- stationarity of the network with diffusion
  have hPst : ∀ v, P.inflow P.j v = 0 := by
    refine P.inflow_last _ none ?_
    rintro (_ | i) hv
    · exact absurd rfl hv
    · rw [hP, inflow_split]
      have h1 : (fun e => (withDiffusion N κ hκ).j (Sum.inl e)) = N.j := by
        funext e; simp [j, withDiffusion]
      rw [h1, hst]; simp [j, withDiffusion]
  have hPr : ∀ e v, P.inflow (fun i => P.lin (ext0 (r e)) i
      + if i = Sum.inl e then P.j (Sum.inl e) else 0) v = 0 := by
    intro e
    refine P.inflow_last _ none ?_
    rintro (_ | i) hv
    · exact absurd rfl hv
    · rw [hP, inflow_split]
      have h1 := congrFun (hr e) i
      simp only [op, LinearMap.coe_mk, AddHom.coe_mk, b] at h1
      have h2 : (fun e' => (withDiffusion N κ hκ).lin (ext0 (r e)) (Sum.inl e')
          + if (Sum.inl e' : ι ⊕ n) = Sum.inl e then (withDiffusion N κ hκ).j (Sum.inl e) else 0)
          = fun e' => N.lin (ext0 (r e)) e' + (if e' = e then N.j e else 0) := by
        funext e'; simp [lin, j, withDiffusion]
      rw [h2, inflow_add]
      simp only [lin, withDiffusion, Sum.elim_inr, reduceCtorEq, if_false, add_zero, ext0]
      linarith
  have hbound : ∀ e, (∃ k, m e k ≠ 0) → ∀ i, |r e i| ≤ Real.tanh (F / 4) := by
    intro e he i
    exact P.response_bound (Sum.inl e) (conn N κ hκ e) hPst (ext0 (r e)) (hPr e) none rfl F
      (hF e he) (some i)
  -- `u` is a superposition of the responses
  let c : ι → ℝ := fun e => ∑ k, m e k * u k
  have hsup : u = ∑ e, c e • r e := by
    apply op_injective N κ hκ
    rw [map_sum]
    funext i
    simp only [map_smul, hr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hu i
    rw [inflow_add] at h1
    have h2 : N.inflow (fun e => N.j e * ∑ k, m e k * u k) (some i) = ∑ e, c e * b e i := by
      simp only [b, c, inflow]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single e (by intro b' _ hb'; simp [hb']) (by simp)]
      simp only [if_true]
      split_ifs <;> ring
    simp only [op, LinearMap.coe_mk, AddHom.coe_mk]
    have h3 : ∑ e, c e * - b e i = - ∑ e, c e * b e i := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h3, ← h2]
    linarith
  -- take the species with the largest `|u i|`
  have : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hu0 (funext fun i => (h.false i).elim)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |u i|
  have hui : 0 < |u i| := by
    rcases (abs_nonneg (u i)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hu0; funext k
      have := hi k
      rw [← h] at this
      simpa using this
  have h5 : |u i| ≤ (∑ e, ∑ k, |m e k|) * Real.tanh (F / 4) * |u i| := by
    calc |u i| = |∑ e, c e * r e i| := by
          conv_lhs => rw [hsup]
          simp [Finset.sum_apply]
      _ ≤ ∑ e, |c e * r e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e, (∑ k, |m e k|) * |u i| * Real.tanh (F / 4) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hce : |c e| ≤ (∑ k, |m e k|) * |u i| := by
            calc |c e| ≤ ∑ k, |m e k * u k| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k, |m e k| * |u i| := Finset.sum_le_sum fun k _ => by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi k) (abs_nonneg _)
              _ = _ := (Finset.sum_mul _ _ _).symm
          by_cases he : ∃ k, m e k ≠ 0
          · rw [abs_mul]
            exact mul_le_mul hce (hbound e he i) (abs_nonneg _) ((abs_nonneg _).trans hce)
          · push Not at he
            simp [c, he]
      _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  exact le_of_mul_le_mul_right (by linarith) hui

/-- `M tanh (F / 4) ≥ 1` is the bound `F ≥ 2 ln [(M + 1) / (M - 1)]`, and no `F` is
sufficient for `M ≤ 1`. -/
theorem threshold {M F : ℝ} (hM : 0 ≤ M) (h : 1 ≤ M * Real.tanh (F / 4)) :
    1 < M ∧ 2 * Real.log ((M + 1) / (M - 1)) ≤ F := by
  set z := Real.exp (F / 2) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have h8 : Real.tanh (F / 4) = (z - 1) / (z + 1) := tanh_quarter F
  rw [h8, mul_div_assoc', le_div_iff₀ (by positivity)] at h
  have hM1 : 1 < M := by
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨hM1, ?_⟩
  have h2 : (M + 1) / (M - 1) ≤ z := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : Real.log ((M + 1) / (M - 1)) ≤ F / 2 := by
    rw [Real.log_le_iff_le_exp (div_pos (by linarith) (by linarith))]; exact h2
  linarith

/-- **Theorem 1.** The bound in the form of the paper: at a zero growth rate at finite wavenumber,
`M > 1` and `F ≥ 2 ln [(M + 1) / (M - 1)]`. -/
theorem minimum_drive
    (hst : ∀ i, N.inflow N.j (some i) = 0) (m : ι → n → ℝ) (u : n → ℝ) (hu0 : u ≠ 0)
    (hu : ∀ i, κ i * u i
      = N.inflow (fun e => N.lin (ext0 u) e + N.j e * ∑ k, m e k * u k) (some i))
    (F : ℝ) (hF : ∀ e, (∃ k, m e k ≠ 0) → (withDiffusion N κ hκ).CycleForceLE (Sum.inl e) F) :
    1 < (∑ e, ∑ k, |m e k|) ∧
      2 * Real.log (((∑ e, ∑ k, |m e k|) + 1) / ((∑ e, ∑ k, |m e k|) - 1)) ≤ F :=
  threshold (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (onset_bound N κ hκ hst m u hu0 hu F hF)

omit [DecidableEq n] in
/-- Interactions drop out: if `(J - K D) (H + κ K)` has a nontrivial kernel and the free energy is
stable (`H + κ K` positive definite), then `J - K D` has a nontrivial kernel. -/
theorem interactions_drop_out (A B : Matrix n n ℝ) (hB : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ B.mulVec v)
    (v : n → ℝ) (hv : v ≠ 0) (h : (A * B).mulVec v = 0) :
    ∃ u, u ≠ 0 ∧ A.mulVec u = 0 := by
  refine ⟨B.mulVec v, ?_, by rw [Matrix.mulVec_mulVec, h]⟩
  intro h0
  have := hB v hv
  rw [h0] at this
  simp at this

end TuringDrive
