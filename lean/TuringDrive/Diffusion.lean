import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Diffusion with impermeable or periodic boundaries

`Diffusion Ω` lists the properties of `L = -∇²` that the proofs of Theorems 3 to 5 use. For the
Laplacian on a smooth bounded domain or a box these properties are standard facts of analysis (the
maximum principle and integration by parts); they are assumptions here. `Diffusion.graph` below
shows that they are consistent, because diffusion between finitely many compartments has them.
-/

namespace TuringDrive

/-- An abstract operator `L = -∇²` with a domain `dom` of smooth functions that obey the boundary
conditions, and the integral `int` over the domain. -/
structure Diffusion (Ω : Type*) [TopologicalSpace Ω] where
  /-- the integral over the domain -/
  int : C(Ω, ℝ) →ₗ[ℝ] ℝ
  int_nonneg : ∀ f, (∀ P, 0 ≤ f P) → 0 ≤ int f
  int_faithful : ∀ f, (∀ P, 0 ≤ f P) → int f = 0 → f = 0
  /-- admissible functions -/
  dom : Submodule ℝ C(Ω, ℝ)
  /-- the operator `-∇²` -/
  L : dom →ₗ[ℝ] C(Ω, ℝ)
  const_mem : ∀ c : ℝ, ContinuousMap.const Ω c ∈ dom
  L_const : ∀ c : ℝ, L ⟨ContinuousMap.const Ω c, const_mem c⟩ = 0
  /-- maximum principle: `-∇² u ≥ 0` where `u` is largest -/
  at_max : ∀ (u : dom) (P : Ω), (∀ Q, u.1 Q ≤ u.1 P) → 0 ≤ L u P
  /-- integration by parts: `∫ φ(u) (-∇² u) = ∫ φ'(u) |∇u|² ≥ 0` for nondecreasing `φ` -/
  by_parts : ∀ (u : dom) (φ : C(ℝ, ℝ)), Monotone φ → 0 ≤ int (φ.comp u.1 * L u)

namespace Diffusion

variable {Ω : Type*} [TopologicalSpace Ω] (D : Diffusion Ω)

lemma at_min (u : D.dom) (P : Ω) (h : ∀ Q, u.1 P ≤ u.1 Q) : D.L u P ≤ 0 := by
  have h1 := D.at_max (-u) P (fun Q => by simpa using h Q)
  rw [map_neg] at h1
  simpa using h1

lemma int_mono {f g : C(Ω, ℝ)} (h : ∀ P, f P ≤ g P) : D.int f ≤ D.int g := by
  have h1 := D.int_nonneg (g - f) (fun P => by simpa using h P)
  rw [map_sub] at h1
  linarith

/-- the quadratic form `∫ w (-∇² w)` is not negative -/
lemma energy (w : D.dom) : 0 ≤ D.int (w.1 * D.L w) :=
  D.by_parts w (ContinuousMap.id ℝ) monotone_id

/-- `∫ (-∇² u) = 0` -/
lemma int_L (u : D.dom) : D.int (D.L u) = 0 := by
  have h1 := D.by_parts u (ContinuousMap.const ℝ 1) monotone_const
  have h2 := D.by_parts u (ContinuousMap.const ℝ (-1)) monotone_const
  have e1 : (ContinuousMap.const ℝ (1:ℝ)).comp u.1 * D.L u = D.L u := by ext P; simp
  have e2 : (ContinuousMap.const ℝ (-1:ℝ)).comp u.1 * D.L u = - D.L u := by ext P; simp
  rw [e1] at h1
  rw [e2, map_neg] at h2
  linarith

/-- Elimination of the reaction rate (Eq. (C6)): `n = v + (d_A / d_B) u` obeys
`(-d_B ∇² + γ_B) n = χ u` with `χ = γ_B d_A / d_B - γ_A`. -/
lemma elimination (u v : D.dom) (ρ : C(Ω, ℝ)) {dA dB γA γB : ℝ} (hdB : 0 < dB)
    (hu : dA • D.L u + γA • u.1 = ρ) (hv : dB • D.L v + γB • v.1 = -ρ) :
    dB • D.L (v + (dA / dB) • u) + γB • (v + (dA / dB) • u).1
      = (γB * (dA / dB) - γA) • u.1 := by
  have hkd : dA / dB * dB = dA := div_mul_cancel₀ _ hdB.ne'
  have hn1 : (v + (dA / dB) • u).1 = v.1 + (dA / dB) • u.1 := rfl
  rw [map_add, map_smul, hn1]
  ext P
  have h1 := congrArg (fun f : C(Ω, ℝ) => f P) hu
  have h2 := congrArg (fun f : C(Ω, ℝ) => f P) hv
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.neg_apply,
    smul_eq_mul] at h1 h2 ⊢
  have h3 : dB * (dA / dB * D.L u P) = dA * D.L u P := by rw [← mul_assoc, mul_comm dB, hkd]
  linear_combination h1 + h2 + h3

/-- The correlation inequality `∫ u v ≤ 0` of the proof of Theorem 3, with equality only for
`u = v = 0`. The paper derives it from eigenfunctions of `-∇²`; this proof needs only that
`∫ w (-∇² w) ≥ 0`. -/
theorem correlation (u v : D.dom) (ρ : C(Ω, ℝ)) {dA dB γA γB : ℝ} (hdA : 0 < dA) (hdB : 0 < dB)
    (hγA : 0 < γA) (hγB : 0 < γB) (hu : dA • D.L u + γA • u.1 = ρ)
    (hv : dB • D.L v + γB • v.1 = -ρ) :
    D.int (u.1 * v.1) ≤ 0 ∧ (D.int (u.1 * v.1) = 0 → u.1 = 0 ∧ v.1 = 0) := by
  set k := dA / dB with hk
  have hk0 : 0 < k := div_pos hdA hdB
  set χ := γB * k - γA with hχ
  set n : D.dom := v + k • u with hn
  have hn1 : n.1 = v.1 + k • u.1 := rfl
  have key : dB • D.L n + γB • n.1 = χ • u.1 := D.elimination u v ρ hdB hu hv
  have sq0 : ∀ f : C(Ω, ℝ), 0 ≤ D.int (f * f) := fun f =>
    D.int_nonneg _ fun P => mul_self_nonneg (f P)
  have sq1 : ∀ f : C(Ω, ℝ), D.int (f * f) = 0 → f = 0 := by
    intro f h
    have h1 := D.int_faithful _ (fun P => mul_self_nonneg (f P)) h
    ext P
    have h2 := congrArg (fun f : C(Ω, ℝ) => f P) h1
    simpa using h2
  have hen := D.energy n
  have hnn := sq0 n.1
  have hLL := sq0 (D.L n)
  have hv1 : v.1 = n.1 - k • u.1 := by rw [hn1]; simp
  have huv : D.int (u.1 * v.1) = D.int (u.1 * n.1) - k * D.int (u.1 * u.1) := by
    rw [hv1, mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul]
  -- the moments of `χ u`
  have m1 : χ * D.int (u.1 * n.1) = dB * D.int (n.1 * D.L n) + γB * D.int (n.1 * n.1) := by
    have : χ • (u.1 * n.1) = dB • (n.1 * D.L n) + γB • (n.1 * n.1) := by
      rw [← smul_mul_assoc, ← key, add_mul, smul_mul_assoc, smul_mul_assoc, mul_comm (D.L n)]
    have h1 := congrArg D.int this
    simpa only [map_add, map_smul, smul_eq_mul] using h1
  have m2 : χ ^ 2 * D.int (u.1 * u.1) = dB ^ 2 * D.int (D.L n * D.L n)
      + 2 * dB * γB * D.int (n.1 * D.L n) + γB ^ 2 * D.int (n.1 * n.1) := by
    have : (χ ^ 2) • (u.1 * u.1) = (dB ^ 2) • (D.L n * D.L n) + (2 * dB * γB) • (n.1 * D.L n)
        + (γB ^ 2) • (n.1 * n.1) := by
      ext P
      have h1 := congrArg (fun f : C(Ω, ℝ) => f P) key
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
        smul_eq_mul] at h1 ⊢
      calc χ ^ 2 * (u.1 P * u.1 P) = (χ * u.1 P) ^ 2 := by ring
        _ = _ := by rw [← h1]; ring
    have h1 := congrArg D.int this
    simpa only [map_add, map_smul, smul_eq_mul] using h1
  have hz : ∀ w : C(Ω, ℝ), w = 0 → D.int (w * w) = 0 := by intro w h; simp [h]
  rcases eq_or_ne χ 0 with h0 | h0
  · -- `v` is proportional to `-u`
    have hn0 : n.1 = 0 := by
      apply sq1
      rw [h0, zero_mul] at m1
      have h1 := mul_nonneg hdB.le hen
      have h2 := mul_nonneg hγB.le hnn
      have : γB * D.int (n.1 * n.1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hγB.ne'
    rw [huv, hn0, mul_zero, map_zero, zero_sub]
    refine ⟨by nlinarith [mul_nonneg hk0.le (sq0 u.1)], fun h => ?_⟩
    have hu0 : u.1 = 0 := sq1 _ ((mul_eq_zero.1 (neg_eq_zero.1 h)).resolve_left hk0.ne')
    exact ⟨hu0, by rw [hv1, hn0, hu0]; simp⟩
  · have h2 : 0 < χ ^ 2 := by positivity
    have hs : χ ^ 2 * D.int (u.1 * v.1) = -(k * dB * (dB * D.int (D.L n * D.L n)
        + γB * D.int (n.1 * D.L n)) + γA * (dB * D.int (n.1 * D.L n)
        + γB * D.int (n.1 * n.1))) := by
      rw [huv]
      have : χ ^ 2 * (D.int (u.1 * n.1) - k * D.int (u.1 * u.1))
          = χ * (χ * D.int (u.1 * n.1)) - k * (χ ^ 2 * D.int (u.1 * u.1)) := by ring
      rw [this, m1, m2, hχ]; ring
    have p1 : 0 ≤ k * dB * (dB * D.int (D.L n * D.L n) + γB * D.int (n.1 * D.L n)) :=
      mul_nonneg (mul_nonneg hk0.le hdB.le)
        (add_nonneg (mul_nonneg hdB.le hLL) (mul_nonneg hγB.le hen))
    have p2 : 0 ≤ γA * (dB * D.int (n.1 * D.L n)) :=
      mul_nonneg hγA.le (mul_nonneg hdB.le hen)
    have p3 : 0 ≤ γA * (γB * D.int (n.1 * n.1)) :=
      mul_nonneg hγA.le (mul_nonneg hγB.le hnn)
    refine ⟨?_, fun h => ?_⟩
    · by_contra hc
      push Not at hc
      have := mul_pos h2 hc
      nlinarith
    · rw [h, mul_zero] at hs
      have h3 : γA * (γB * D.int (n.1 * n.1)) = 0 := by nlinarith
      have hn0 : n.1 = 0 := sq1 _ ((mul_eq_zero.1
        ((mul_eq_zero.1 h3).resolve_left hγA.ne')).resolve_left hγB.ne')
      have hu0 : u.1 = 0 := by
        rw [huv, hn0, mul_zero, map_zero, zero_sub] at h
        exact sq1 _ ((mul_eq_zero.1 (neg_eq_zero.1 h)).resolve_left hk0.ne')
      exact ⟨hu0, by rw [hv1, hn0, hu0]; simp⟩

/-- Diffusion between finitely many compartments with symmetric exchange coefficients. -/
noncomputable def graph (V : Type*) [Fintype V] [TopologicalSpace V] [DiscreteTopology V]
    (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i) : Diffusion V where
  int := { toFun := fun f => ∑ i, f i
           map_add' := fun f g => by simp [Finset.sum_add_distrib]
           map_smul' := fun c f => by simp [Finset.mul_sum] }
  int_nonneg := fun f h => Finset.sum_nonneg fun i _ => h i
  int_faithful := fun f h h0 => by
    ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i).1 h0 i (Finset.mem_univ i)
  dom := ⊤
  L := { toFun := fun u => ⟨fun i => ∑ j, w i j * (u.1 i - u.1 j), continuous_of_discreteTopology⟩
         map_add' := fun u v => by
           ext i
           simp only [Submodule.coe_add, ContinuousMap.add_apply, ContinuousMap.coe_mk,
             ← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun j _ => by ring
         map_smul' := fun c u => by
           ext i
           simp only [Submodule.coe_smul, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
             smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
           exact Finset.sum_congr rfl fun j _ => by ring }
  const_mem := fun _ => trivial
  L_const := fun c => by ext i; simp
  at_max := fun u P h => Finset.sum_nonneg fun j _ => mul_nonneg (hw P j) (by linarith [h j])
  by_parts := fun u φ hφ => by
    change 0 ≤ ∑ i, φ (u.1 i) * ∑ j, w i j * (u.1 i - u.1 j)
    have h1 : ∑ i, φ (u.1 i) * ∑ j, w i j * (u.1 i - u.1 j)
        = ∑ i, ∑ j, φ (u.1 i) * (w i j * (u.1 i - u.1 j)) := by simp only [Finset.mul_sum]
    have h2 : ∑ i, ∑ j, φ (u.1 i) * (w i j * (u.1 i - u.1 j))
        = ∑ i, ∑ j, φ (u.1 j) * (w i j * (u.1 j - u.1 i)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
    have h3 : 0 ≤ ∑ i, ∑ j, (φ (u.1 i) * (w i j * (u.1 i - u.1 j))
        + φ (u.1 j) * (w i j * (u.1 j - u.1 i))) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      have : φ (u.1 i) * (w i j * (u.1 i - u.1 j)) + φ (u.1 j) * (w i j * (u.1 j - u.1 i))
          = w i j * ((φ (u.1 i) - φ (u.1 j)) * (u.1 i - u.1 j)) := by ring
      rw [this]
      refine mul_nonneg (hw i j) ?_
      rcases le_total (u.1 i) (u.1 j) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hφ h]) (by linarith)
      · exact mul_nonneg (by linarith [hφ h]) (by linarith)
    simp only [Finset.sum_add_distrib] at h3
    rw [h1]; linarith

end Diffusion
end TuringDrive
