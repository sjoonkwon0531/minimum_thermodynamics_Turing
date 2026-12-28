import TuringDrive.Chemical
import TuringDrive.Wavelength

/-! A quantitative version of the chemical graph proof for Eq. (7).
The component normalization and superposition arguments follow Chemical.lean.
κ is K times the diagonal mobility. χ may be any common lower bound on
κ divided by turnover on the active catalysts. -/
namespace TuringDrive
open Finset Net
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] [Fintype n] in
def incoming (N : Net (Option n) ι) (i : n) (f : ι) : ℝ :=
  (if N.tgt f = some i then N.fwd f else 0) + (if N.src f = some i then N.bwd f else 0)

omit [DecidableEq ι] [Fintype n] in
def turnover (N : Net (Option n) ι) (i : n) : ℝ := ∑ f, incoming N i f

theorem response_turnover (N : Net (Option n) ι) (κ : n → ℝ) (hκ : ∀ i, 0 < κ i)
    (hst : ∀ v, N.inflow N.j v = 0) (e : ι) (hj : N.j e ≠ 0) (r : n → ℝ)
    (hr : ∀ i, κ i * r i
      = N.inflow (fun f => N.lin (ext0 r) f + if f = e then N.j e else 0) (some i))
    (F : ℝ) (hF : N.CycleForceLE e F) (i : n) :
    |r i| ≤ turnover N i / (turnover N i + κ i) * Real.tanh (F / 4) := by
  classical
  obtain ⟨v, hv⟩ := N.exists_response hst e
  have hpair := N.pair_bound hst e hj v hv F hF
  have hU := N.comp_closed e
  have hse := N.src_mem_comp e
  -- normalize the response and continue it by zero
  set c : ℝ := if none ∈ N.comp e then v none else v (N.src e) with hc
  set w : Option n → ℝ := fun u => if u ∈ N.comp e then v u - c else 0 with hw
  have hw0 : w none = 0 := by
    simp only [hw, hc]; split_ifs <;> simp
  have hzero : ∃ a ∈ N.comp e, w a = 0 := by
    by_cases h : none ∈ N.comp e
    · exact ⟨none, h, hw0⟩
    · exact ⟨N.src e, hse, by simp only [hw, hc, if_neg h, if_pos hse, sub_self]⟩
  have hin : ∀ a ∈ N.comp e, ∀ b ∈ N.comp e, |w a - w b| ≤ Real.tanh (F / 4) := by
    intro a ha b hb
    have := hpair a b ha hb
    simp only [hw, if_pos ha, if_pos hb]
    rwa [show v a - c - (v b - c) = v a - v b by ring]
  have hosc : ∀ a b, |w a - w b| ≤ Real.tanh (F / 4) := by
    obtain ⟨a0, ha0, h0⟩ := hzero
    intro a b
    by_cases ha : a ∈ N.comp e <;> by_cases hb : b ∈ N.comp e
    · exact hin a ha b hb
    · have := hin a ha a0 ha0
      rw [h0] at this; rwa [show w b = 0 by simp only [hw, if_neg hb]]
    · have := hin a0 ha0 b hb
      rw [h0] at this; rwa [show w a = 0 by simp only [hw, if_neg ha]]
    · rw [show w a = 0 by simp only [hw, if_neg ha], show w b = 0 by simp only [hw, if_neg hb]]
      have := hin a0 ha0 a0 ha0
      rwa [h0] at this
  have hwsol : ∀ u, N.inflow (fun f => N.lin w f + if f = e then N.j e else 0) u = 0 := by
    intro u
    by_cases hu : u ∈ N.comp e
    · have h1 : N.inflow (fun f => N.lin w f + if f = e then N.j e else 0) u
          = N.inflow (fun f => (N.lin v f + if f = e then N.j e else 0) + (-c) * N.j f) u := by
        unfold inflow
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : N.src f ∈ N.comp e
        · have hf' := (hU f).1 hf
          have : N.lin w f = N.lin v f + (-c) * N.j f := by
            simp only [lin, hw, if_pos hf, if_pos hf', j]; ring
          dsimp only; rw [this]; split_ifs <;> ring
        · have hf' : N.tgt f ∉ N.comp e := fun h => hf ((hU f).2 h)
          rw [if_neg (fun h : N.tgt f = u => hf' (h ▸ hu)), if_neg (fun h : N.src f = u => hf (h ▸ hu)),
            if_neg (fun h : N.tgt f = u => hf' (h ▸ hu)), if_neg (fun h : N.src f = u => hf (h ▸ hu))]
      rw [h1, inflow_add, inflow_smul, hv, hst, mul_zero, add_zero]
    · unfold inflow
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases hf : N.src f ∈ N.comp e
      · have hf' := (hU f).1 hf
        rw [if_neg (fun h : N.tgt f = u => hu (h ▸ hf')), if_neg (fun h : N.src f = u => hu (h ▸ hf))]
        simp
      · have hf' : N.tgt f ∉ N.comp e := fun h => hf ((hU f).2 h)
        have hfe : f ≠ e := by rintro rfl; exact hf hse
        have : N.lin w f = 0 := by simp only [lin, hw, if_neg hf, if_neg hf']; ring
        simp [this, hfe]
  -- the difference `z` of the two responses stays within the range of `w`
  set z : Option n → ℝ := fun u => w u - ext0 r u with hz
  have hLz : ∀ k, N.inflow (N.lin z) (some k) = - (κ k * r k) := by
    intro k
    have h1 : N.lin z = fun f => (N.lin w f + if f = e then N.j e else 0)
        + (-1) * (N.lin (ext0 r) f + if f = e then N.j e else 0) := by
      funext f; simp only [hz, lin]; split_ifs <;> ring
    rw [h1, inflow_add, inflow_smul, hwsol, ← hr k]; ring
  obtain ⟨a, ha⟩ := Finite.exists_max z
  obtain ⟨b, hb⟩ := Finite.exists_min z
  have h1 : z a ≤ w a := by
    cases a with
    | none => simp [hz, ext0]
    | some k =>
      have := N.inflow_at_max hst z _ ha
      rw [hLz] at this
      have : 0 ≤ r k := by
        by_contra hk; push Not at hk
        have := mul_neg_of_pos_of_neg (hκ k) hk; linarith
      simp only [hz, ext0]; linarith
  have h2 : w b ≤ z b := by
    cases b with
    | none => simp [hz, ext0]
    | some k =>
      have := N.inflow_at_min hst z _ hb
      rw [hLz] at this
      have : r k ≤ 0 := by
        by_contra hk; push Not at hk
        have := mul_pos (hκ k) hk; linarith
      simp only [hz, ext0]; linarith
  let nb : ι → Option n := fun f => if N.tgt f = some i then N.src f else N.tgt f
  have hi : ∀ f, 0 ≤ incoming N i f := by
    intro f
    unfold incoming
    split_ifs <;> linarith [N.fwd_pos f, N.bwd_pos f]
  have ht : 0 ≤ turnover N i := Finset.sum_nonneg fun f _ => hi f
  apply damped_row (incoming N i) (fun f => w (some i) - z (nb f)) hi (show turnover N i = _ from rfl) _
    (add_pos_of_nonneg_of_pos ht (hκ i))
  · have hlin : N.lin z = fun f => N.lin (fun u => z u - z (some i)) f + z (some i) * N.j f := by
      funext f
      unfold lin j
      ring
    have hz' := hLz i
    rw [hlin, inflow_add, inflow_smul, hst, mul_zero, add_zero] at hz'
    have he : (turnover N i + κ i) * r i =
        turnover N i * r i - N.inflow (N.lin (fun u => z u - z (some i))) (some i) := by
      rw [hz']
      ring
    rw [he, turnover, Finset.sum_mul, inflow, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    have hrw : w (some i) = z (some i) + r i := by simp [hz, ext0]
    rw [hrw]
    have hne := N.ne f
    by_cases hs : N.src f = some i <;> by_cases ht' : N.tgt f = some i
    · exact False.elim (hne (hs.trans ht'.symm))
    all_goals simp [incoming, lin, nb, hs, ht'] <;> ring
  · intro f
    have h5 := abs_le.1 (hosc (some i) a)
    have h6 := abs_le.1 (hosc (some i) b)
    rw [abs_le]
    constructor <;> linarith [ha (nb f), hb (nb f)]

theorem finite_mode_bound (N : Net (Option n) ι) (κ : n → ℝ) (hκ : ∀ i, 0 < κ i)
    (hst : ∀ i, N.inflow N.j (some i) = 0) (m : ι → n → ℝ) (u : n → ℝ) (hu0 : u ≠ 0)
    (hu : ∀ i, κ i * u i
      = N.inflow (fun e => N.lin (ext0 u) e + N.j e * ∑ k, m e k * u k) (some i))
    (F : ι → ℝ) (hF0 : ∀ e, 0 ≤ F e) (hF : ∀ e, (∃ k, m e k ≠ 0) → N.CycleForceLE e (F e))
    (χ : ℝ) (hχ : 0 ≤ χ) (hl : ∀ i, (∃ e, m e i ≠ 0) → χ * turnover N i ≤ κ i) :
    1 + χ ≤ ∑ e, (∑ k, |m e k|) * Real.tanh (F e / 4) := by
  classical
  have hst' : ∀ v, N.inflow N.j v = 0 := N.inflow_last _ none fun v hv => by
    cases v with
    | none => exact absurd rfl hv
    | some i => exact hst i
  have hsurj : Function.Surjective (op N κ) :=
    LinearMap.injective_iff_surjective.1 (op_injective N κ hκ)
  let b : ι → n → ℝ := fun e i => N.inflow (fun i' => if i' = e then N.j e else 0) (some i)
  choose r hr using fun e => hsurj (fun i => - b e i)
  have hr' : ∀ e i, κ i * r e i
      = N.inflow (fun f => N.lin (ext0 (r e)) f + if f = e then N.j e else 0) (some i) := by
    intro e i
    have h1 := congrFun (hr e) i
    simp only [op, LinearMap.coe_mk, AddHom.coe_mk, b] at h1
    rw [inflow_add]; linarith
  have hzero : ∀ e, N.j e = 0 → r e = 0 := by
    intro e hj
    apply op_injective N κ hκ
    rw [hr, map_zero]
    funext i
    simp [b, hj, inflow]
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
  have : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hu0 (funext fun i => (h.false i).elim)
  let active := fun i => ∃ e, m e i ≠ 0
  obtain ⟨i, hi⟩ := Finite.exists_max fun k => if active k then |u k| else 0
  have hp : 0 < (if active i then |u i| else 0) := by
    by_contra! h
    have hc : ∀ e, c e = 0 := by
      intro e
      apply Finset.sum_eq_zero
      intro k _
      by_cases hmk : m e k = 0
      · rw [hmk, zero_mul]
      have hz := (hi k).trans h
      rw [if_pos (show active k from ⟨e,hmk⟩)] at hz
      rw [abs_nonpos_iff.mp hz, mul_zero]
    exact hu0 (by simpa [hc] using hsup)
  have hact : active i := by
    by_contra hn
    simp [hn] at hp
  rw [if_pos hact] at hp
  let R : ι → ℝ := fun e => if ∃ k, m e k ≠ 0 then r e i else 0
  refine wavelength_feedback R c (fun e => ∑ k, |m e k|) (fun e => Real.tanh (F e/4))
    hp hχ (fun e => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_ ?_ ?_
  · intro e
    have hb := tanh_nonneg (hF0 e)
    dsimp [R]
    split_ifs with ha
    · by_cases hj : N.j e = 0
      · simpa [hzero e hj] using hb
      have hrb := response_turnover N κ hκ hst' e hj (r e) (hr' e) (F e) (hF e ha) i
      have ht : 0 ≤ turnover N i := by
        apply Finset.sum_nonneg
        intro f _
        unfold incoming
        split_ifs <;> linarith [N.fwd_pos f, N.bwd_pos f]
      have hpos := add_pos_of_nonneg_of_pos ht (hκ i)
      have hd : (1+χ)*(turnover N i / (turnover N i + κ i)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hpos]
        linarith [hl i hact]
      calc (1+χ)*|r e i| ≤ _ := mul_le_mul_of_nonneg_left hrb (by linarith : 0 ≤ 1+χ)
           _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left hb hd
    · simpa using hb
  · intro e
    calc |c e| ≤ ∑ k, |m e k * u k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |m e k| * |u i| := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        by_cases hk : m e k = 0
        · simp [hk]
        have hki := hi k
        rw [if_pos (show active k from ⟨e,hk⟩), if_pos hact] at hki
        exact mul_le_mul_of_nonneg_left hki (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  · conv_lhs => rw [hsup]
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Pi.smul_apply, smul_eq_mul, R]
    split_ifs with h
    · ring
    · push Not at h
      simp [c,h]

omit [DecidableEq n] in
theorem neutral_kernel (A H : Matrix n n ℝ) (hA : ∀ u, A.mulVec u = 0 → u = 0) (v : n → ℝ) :
    (A * H).mulVec v = 0 ↔ H.mulVec v = 0 := by
  rw [← Matrix.mulVec_mulVec]
  exact ⟨hA _, fun h => by rw [h, Matrix.mulVec_zero]⟩
end TuringDrive
