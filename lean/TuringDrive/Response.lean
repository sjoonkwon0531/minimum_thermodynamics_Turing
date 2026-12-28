import TuringDrive.Tanh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Thermodynamic bound on the response of a linear network

Edges carry one-way fluxes `fwd`, `bwd` in a stationary state in which all activities are 1.
The main result `response_bound` is the bound of Owen, Gingrich, and Horowitz (2020),
`|∂ ln a_i / ∂ ln g_e| ≤ tanh (F_e / 4)`, proved here from first principles.
-/

namespace TuringDrive

open Finset

/-- A finite network with positive one-way fluxes on every edge. Parallel edges are allowed. -/
structure Net (V ι : Type*) where
  src : ι → V
  tgt : ι → V
  fwd : ι → ℝ
  bwd : ι → ℝ
  fwd_pos : ∀ e, 0 < fwd e
  bwd_pos : ∀ e, 0 < bwd e
  ne : ∀ e, src e ≠ tgt e

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

namespace Net

/-- Net flux through an edge. -/
def j (N : Net V ι) (e : ι) : ℝ := N.fwd e - N.bwd e

/-- Change of the net flux if the logarithms of the activities change by `x`. -/
def lin (N : Net V ι) (x : V → ℝ) (e : ι) : ℝ := N.fwd e * x (N.src e) - N.bwd e * x (N.tgt e)

/-- Total inflow into the node `v` for a given flux `f` on the edges. -/
def inflow (N : Net V ι) (f : ι → ℝ) (v : V) : ℝ :=
  ∑ e, ((if N.tgt e = v then f e else 0) - (if N.src e = v then f e else 0))

omit [DecidableEq ι] in
lemma sum_mul_inflow (N : Net V ι) (f : ι → ℝ) (c : V → ℝ) :
    ∑ v, c v * N.inflow f v = ∑ e, (c (N.tgt e) - c (N.src e)) * f e := by
  unfold inflow
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [mul_sub, Finset.sum_sub_distrib, sub_mul]

omit [Fintype V] [DecidableEq ι] in
lemma inflow_add (N : Net V ι) (f g : ι → ℝ) (v : V) :
    N.inflow (fun e => f e + g e) v = N.inflow f v + N.inflow g v := by
  unfold inflow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

omit [Fintype V] [DecidableEq ι] in
lemma inflow_smul (N : Net V ι) (c : ℝ) (f : ι → ℝ) (v : V) :
    N.inflow (fun e => c * f e) v = c * N.inflow f v := by
  unfold inflow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

omit [DecidableEq ι] in
/-- If the inflow vanishes at all nodes but one, it vanishes there as well. -/
lemma inflow_last (N : Net V ι) (f : ι → ℝ) (z : V) (h : ∀ v, v ≠ z → N.inflow f v = 0) (v : V) :
    N.inflow f v = 0 := by
  by_cases hv : v = z
  · subst hv
    have h1 := N.sum_mul_inflow f (fun _ => 1)
    simp only [sub_self, zero_mul, Finset.sum_const_zero, one_mul] at h1
    rwa [Finset.sum_eq_single v (fun b _ hb => h b hb) (by simp)] at h1
  · exact h v hv

/-- `SPath N e l v w L`: a simple path from `v` to `w` that does not use the edge `e`, with
the list `l` of its nodes and the sum `L` of `ln (forward flux / backward flux)`. -/
inductive SPath (N : Net V ι) (e : ι) : List V → V → V → ℝ → Prop
  | nil (v : V) : SPath N e [v] v v 0
  | forward (f : ι) (hf : f ≠ e) (l : List V) (w : V) (L : ℝ) (h : SPath N e l (N.tgt f) w L)
      (hn : N.src f ∉ l) :
      SPath N e (N.src f :: l) (N.src f) w (Real.log (N.fwd f / N.bwd f) + L)
  | backward (f : ι) (hf : f ≠ e) (l : List V) (w : V) (L : ℝ) (h : SPath N e l (N.src f) w L)
      (hn : N.tgt f ∉ l) :
      SPath N e (N.tgt f :: l) (N.tgt f) w (Real.log (N.bwd f / N.fwd f) + L)

/-- `F` is at least the force of every simple cycle that contains the edge `e`,
in either direction. The least such `F` is `F_e` of the paper. -/
def CycleForceLE (N : Net V ι) (e : ι) (F : ℝ) : Prop :=
  (∀ l L, N.SPath e l (N.tgt e) (N.src e) L → Real.log (N.fwd e / N.bwd e) + L ≤ F) ∧
  (∀ l L, N.SPath e l (N.src e) (N.tgt e) L → Real.log (N.bwd e / N.fwd e) + L ≤ F)

/-- The network stays connected if the edge `e` is removed. -/
def ConnWithout (N : Net V ι) (e : ι) : Prop :=
  ∀ C : Set V, (∃ v, v ∈ C) → (∃ v, v ∉ C) →
    ∃ f, f ≠ e ∧ ((N.src f ∈ C ∧ N.tgt f ∉ C) ∨ (N.src f ∉ C ∧ N.tgt f ∈ C))

/-- A path along which the flux in the state `x` never runs backward. -/
inductive GPath (N : Net V ι) (e : ι) (x : V → ℝ) (w : V) : List V → V → ℝ → Prop
  | nil : GPath N e x w [w] w 0
  | forward (f : ι) (hf : f ≠ e) (l : List V) (L : ℝ) (h : GPath N e x w l (N.tgt f) L)
      (hn : N.src f ∉ l) (hx : N.bwd f * x (N.tgt f) ≤ N.fwd f * x (N.src f)) :
      GPath N e x w (N.src f :: l) (N.src f) (Real.log (N.fwd f / N.bwd f) + L)
  | backward (f : ι) (hf : f ≠ e) (l : List V) (L : ℝ) (h : GPath N e x w l (N.src f) L)
      (hn : N.tgt f ∉ l) (hx : N.fwd f * x (N.src f) ≤ N.bwd f * x (N.tgt f)) :
      GPath N e x w (N.tgt f :: l) (N.tgt f) (Real.log (N.bwd f / N.fwd f) + L)

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma GPath.toSPath {N : Net V ι} {e : ι} {x : V → ℝ} {w : V} {l : List V} {v : V} {L : ℝ}
    (h : N.GPath e x w l v L) : N.SPath e l v w L := by
  induction h with
  | nil => exact .nil _
  | forward f hf l L _ hn _ ih => exact .forward f hf l _ L ih hn
  | backward f hf l L _ hn _ ih => exact .backward f hf l _ L ih hn

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma GPath.log_le {N : Net V ι} {e : ι} {x : V → ℝ} (hx : ∀ v, 0 < x v) {w : V} {l : List V}
    {v : V} {L : ℝ} (h : N.GPath e x w l v L) : Real.log (x w) - Real.log (x v) ≤ L := by
  induction h with
  | nil => simp
  | forward f hf l L _ hn hle ih =>
    have h1 := Real.log_le_log (mul_pos (N.bwd_pos f) (hx _)) hle
    rw [Real.log_mul (N.bwd_pos f).ne' (hx _).ne', Real.log_mul (N.fwd_pos f).ne' (hx _).ne'] at h1
    rw [Real.log_div (N.fwd_pos f).ne' (N.bwd_pos f).ne']
    linarith
  | backward f hf l L _ hn hle ih =>
    have h1 := Real.log_le_log (mul_pos (N.fwd_pos f) (hx _)) hle
    rw [Real.log_mul (N.bwd_pos f).ne' (hx _).ne', Real.log_mul (N.fwd_pos f).ne' (hx _).ne'] at h1
    rw [Real.log_div (N.bwd_pos f).ne' (N.fwd_pos f).ne']
    linarith

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma GPath.of_mem {N : Net V ι} {e : ι} {x : V → ℝ} {w : V} {l : List V} {v : V} {L : ℝ}
    (h : N.GPath e x w l v L) : ∀ u ∈ l, ∃ l' L', N.GPath e x w l' u L' := by
  induction h with
  | nil => intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact ⟨_, _, .nil⟩
  | forward f hf l L h hn hle ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨_, _, .forward f hf l L h hn hle⟩
    · exact ih u hu
  | backward f hf l L h hn hle ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨_, _, .backward f hf l L h hn hle⟩
    · exact ih u hu

/-- The flux `f` on all edges other than `e`. -/
def off (e : ι) (f : ι → ℝ) (i : ι) : ℝ := if i = e then 0 else f i

/-- If every edge other than `e` that crosses the boundary of `C` carries a flux into `C`, the total
inflow into `C` is positive. -/
lemma cut_pos (N : Net V ι) (e : ι) (hc : N.ConnWithout e) (f : ι → ℝ)
    (C : Set V) [DecidablePred (· ∈ C)] (h1 : ∃ v, v ∈ C) (h2 : ∃ v, v ∉ C)
    (hin : ∀ i, i ≠ e → N.src i ∉ C → N.tgt i ∈ C → 0 < f i)
    (hout : ∀ i, i ≠ e → N.src i ∈ C → N.tgt i ∉ C → f i < 0) :
    0 < ∑ v, (if v ∈ C then (1:ℝ) else 0) * N.inflow (off e f) v := by
  rw [N.sum_mul_inflow (off e f) (fun v => if v ∈ C then 1 else 0)]
  obtain ⟨i, hi, hcr⟩ := hc C h1 h2
  refine Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · by_cases hk : k = e
    · simp [off, hk]
    · by_cases ha : N.tgt k ∈ C <;> by_cases hb : N.src k ∈ C <;> simp only [ha, hb, off, hk,
        if_true, if_false, sub_self, zero_mul, le_refl, sub_zero, one_mul, zero_sub]
      · exact (hin k hk hb ha).le
      · have := hout k hk hb ha; linarith
  · rcases hcr with ⟨hb, ha⟩ | ⟨hb, ha⟩ <;> simp only [ha, hb, off, hi, if_true, if_false,
      sub_zero, one_mul, zero_sub]
    · have := hout i hi hb ha; linarith
    · exact hin i hi hb ha

/-- No cut of a stationary state is crossed in one direction only. -/
lemma no_oneway_cut (N : Net V ι) (e : ι) (hc : N.ConnWithout e) (f : ι → ℝ)
    (hf : ∀ v, N.inflow (off e f) v = 0) (C : Set V) (h1 : ∃ v, v ∈ C) (h2 : ∃ v, v ∉ C)
    (hin : ∀ i, i ≠ e → N.src i ∉ C → N.tgt i ∈ C → 0 < f i)
    (hout : ∀ i, i ≠ e → N.src i ∈ C → N.tgt i ∉ C → f i < 0) : False := by
  classical
  have h := N.cut_pos e hc f C h1 h2 hin hout
  simp [hf] at h

/-- A stationary state of the network without `e` is positive or nowhere positive. -/
lemma one_sign (N : Net V ι) (e : ι) (hc : N.ConnWithout e) (x : V → ℝ)
    (hx : ∀ v, N.inflow (off e (N.lin x)) v = 0) : (∀ v, 0 < x v) ∨ ∀ v, x v ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
  refine N.no_oneway_cut e hc (N.lin x) hx {v | x v ≤ 0} ⟨a, ha⟩ ⟨b, by simpa using hb⟩ ?_ ?_
  · intro i _ hs ht
    simp only [Set.mem_ofPred_eq, not_le] at hs ht
    have h1 := mul_pos (N.fwd_pos i) hs
    have h2 := mul_nonneg (N.bwd_pos i).le (neg_nonneg.2 ht)
    unfold lin; linarith
  · intro i _ hs ht
    simp only [Set.mem_ofPred_eq, not_le] at hs ht
    have h1 := mul_pos (N.bwd_pos i) ht
    have h2 := mul_nonneg (N.fwd_pos i).le (neg_nonneg.2 hs)
    unfold lin; linarith

/-- In a positive stationary state some simple path carries at least the force `ln (x w / x v)`. -/
lemma exists_path (N : Net V ι) (e : ι) (hc : N.ConnWithout e) (x : V → ℝ) (hpos : ∀ v, 0 < x v)
    (hx : ∀ v, N.inflow (off e (N.lin x)) v = 0) (v w : V) :
    ∃ l L, N.SPath e l v w L ∧ Real.log (x w) - Real.log (x v) ≤ L := by
  suffices h : ∃ l L, N.GPath e x w l v L by
    obtain ⟨l, L, h⟩ := h
    exact ⟨l, L, h.toSPath, h.log_le hpos⟩
  by_contra hv
  refine N.no_oneway_cut e hc (fun i => - N.lin x i) ?_ {u | ∃ l L, N.GPath e x w l u L}
    ⟨w, _, _, .nil⟩ ⟨v, hv⟩ ?_ ?_
  · intro u
    have h1 : off e (fun i => - N.lin x i) = fun i => (-1) * off e (N.lin x) i := by
      funext i; unfold off; split_ifs <;> simp
    rw [h1, inflow_smul, hx u, mul_zero]
  · intro i hi hs ⟨l, L, hl⟩
    by_contra hle
    apply hs
    have hle' : N.bwd i * x (N.tgt i) ≤ N.fwd i * x (N.src i) := by unfold lin at hle; linarith
    by_cases hm : N.src i ∈ l
    · exact hl.of_mem _ hm
    · exact ⟨_, _, .forward i hi l L hl hm hle'⟩
  · intro i hi ⟨l, L, hl⟩ ht
    by_contra hle
    apply ht
    have hle' : N.fwd i * x (N.src i) ≤ N.bwd i * x (N.tgt i) := by unfold lin at hle; linarith
    by_cases hm : N.tgt i ∈ l
    · exact hl.of_mem _ hm
    · exact ⟨_, _, .backward i hi l L hl hm hle'⟩

end Net

/-- The scalar step: a cycle ratio bounds the difference of the responses at the two ends. -/
lemma scalar_step {p q T F : ℝ} (hq : 0 < q) (hpq : q < p) (hT : 0 ≤ T) (hTp : p * T < p - q)
    (h : Real.log (p / q) + (Real.log (p - q - q * T) - Real.log (p - q - p * T)) ≤ F) :
    T ≤ Real.tanh (F / 4) := by
  have hp : 0 < p := hq.trans hpq
  have h1 : 0 < p - q - p * T := by linarith
  have h2 : 0 < p - q - q * T := by nlinarith
  have hT1 : T < 1 := by nlinarith
  set z := Real.exp (F / 2) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have hE : p * (p - q - q * T) ≤ z ^ 2 * (q * (p - q - p * T)) := by
    rw [← Real.log_div h2.ne' h1.ne', ← Real.log_mul (by positivity) (by positivity)] at h
    have h3 := (Real.log_le_iff_le_exp (by positivity)).1 h
    have h4 : Real.exp F = z ^ 2 := by rw [hz, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h4, div_mul_div_comm, div_le_iff₀ (by positivity)] at h3
    exact h3
  have key : 1 + T ≤ z * (1 - T) := by
    by_contra hcon
    push Not at hcon
    have h5 : (z * (1 - T)) ^ 2 < (1 + T) ^ 2 := by
      have : 0 ≤ z * (1 - T) := mul_nonneg hz0.le (by linarith)
      exact pow_lt_pow_left₀ hcon this (by norm_num)
    have h6 : p * (p - q - q * T) * (1 - T) ^ 2 ≤ (z * (1 - T)) ^ 2 * (q * (p - q - p * T)) := by
      have := mul_le_mul_of_nonneg_right hE (sq_nonneg (1 - T))
      nlinarith
    have h7 : (z * (1 - T)) ^ 2 * (q * (p - q - p * T)) < (1 + T) ^ 2 * (q * (p - q - p * T)) :=
      mul_lt_mul_of_pos_right h5 (by positivity)
    nlinarith [sq_nonneg ((1 - T) * p - (1 + T) * q)]
  have h8 : Real.tanh (F / 4) = (z - 1) / (z + 1) := by
    have h9 : z = Real.exp (F / 4) * Real.exp (F / 4) := by rw [hz, ← Real.exp_add]; congr 1; ring
    have h10 : Real.exp (F / 4) * Real.exp (-(F / 4)) = 1 := by rw [← Real.exp_add]; simp
    have h11 := Real.exp_pos (F / 4)
    have h12 := Real.exp_pos (-(F / 4))
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h9, div_eq_div_iff (by positivity)
      (by positivity)]
    nlinarith
  rw [h8, le_div_iff₀ (by positivity)]
  linarith

namespace Net

/-- Weighted sum of the inflow over a set of nodes, for an inflow located at `s` and `t`. -/
lemma sum_two (C : Set V) [DecidablePred (· ∈ C)] (a : ℝ) (s t : V) :
    ∑ v, (if v ∈ C then (1:ℝ) else 0) * (a * ((if v = s then 1 else 0) - (if v = t then 1 else 0)))
      = a * ((if s ∈ C then 1 else 0) - (if t ∈ C then 1 else 0)) := by
  have : ∀ v, (if v ∈ C then (1:ℝ) else 0) *
      (a * ((if v = s then 1 else 0) - (if v = t then 1 else 0)))
      = (if v = s then a * (if v ∈ C then 1 else 0) else 0)
        - (if v = t then a * (if v ∈ C then 1 else 0) else 0) := by
    intro v; split_ifs <;> ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Extremum principle: a nonnegative state `x` that is stationary without `e` is largest at `s`
and smallest at `t`, if without `e` the uniform state has an inflow at `s` and an outflow at `t`. -/
lemma extremum (N : Net V ι) (e : ι) (hc : N.ConnWithout e) (s t : V) (c : ℝ) (hcpos : 0 < c)
    (hb : ∀ v, N.inflow (off e N.j) v = c * ((if v = s then 1 else 0) - (if v = t then 1 else 0)))
    (x : V → ℝ) (h0 : ∀ v, 0 ≤ x v) (hx : ∀ v, N.inflow (off e (N.lin x)) v = 0) :
    (∀ v, x v ≤ x s) ∧ (∀ v, x t ≤ x v) := by
  classical
  have comb : ∀ a b : ℝ, ∀ v, N.inflow (off e (N.lin fun u => a + b * x u)) v
      = a * c * ((if v = s then 1 else 0) - (if v = t then 1 else 0)) := by
    intro a b v
    have h1 : off e (N.lin fun u => a + b * x u)
        = fun i => a * off e N.j i + b * off e (N.lin x) i := by
      funext i; unfold off lin j; split_ifs <;> ring
    rw [h1, inflow_add, inflow_smul, inflow_smul, hx, hb]; ring
  have : Nonempty V := ⟨s⟩
  constructor
  · obtain ⟨a, ha⟩ := Finite.exists_max x
    suffices h : x s = x a by intro v; rw [h]; exact ha v
    by_contra hs
    have h := N.cut_pos e hc (N.lin fun u => x a + (-1) * x u) {v | x v = x a} ⟨a, rfl⟩ ⟨s, hs⟩
      (by
        intro i _ h1 h2
        simp only [Set.mem_ofPred_eq] at h1 h2
        have h3 : 0 < x a - x (N.src i) := sub_pos.2 (lt_of_le_of_ne (ha _) h1)
        have := mul_pos (N.fwd_pos i) h3
        simp only [lin, h2]; linarith)
      (by
        intro i _ h1 h2
        simp only [Set.mem_ofPred_eq] at h1 h2
        have h3 : 0 < x a - x (N.tgt i) := sub_pos.2 (lt_of_le_of_ne (ha _) h2)
        have := mul_pos (N.bwd_pos i) h3
        simp only [lin, h1]; linarith)
    simp only [comb] at h
    rw [sum_two] at h
    have h4 : 0 ≤ x a * c := mul_nonneg (h0 a) hcpos.le
    simp only [Set.mem_ofPred_eq, hs, if_false] at h
    split_ifs at h <;> linarith
  · obtain ⟨a, ha⟩ := Finite.exists_min x
    suffices h : x t = x a by intro v; rw [h]; exact ha v
    by_contra ht
    have h := N.cut_pos e hc (N.lin fun u => -x a + 1 * x u) {v | x v = x a} ⟨a, rfl⟩ ⟨t, ht⟩
      (by
        intro i _ h1 h2
        simp only [Set.mem_ofPred_eq] at h1 h2
        have h3 : 0 < x (N.src i) - x a := sub_pos.2 (lt_of_le_of_ne (ha _) (Ne.symm h1))
        have := mul_pos (N.fwd_pos i) h3
        simp only [lin, h2]; linarith)
      (by
        intro i _ h1 h2
        simp only [Set.mem_ofPred_eq] at h1 h2
        have h3 : 0 < x (N.tgt i) - x a := sub_pos.2 (lt_of_le_of_ne (ha _) (Ne.symm h2))
        have := mul_pos (N.bwd_pos i) h3
        simp only [lin, h1]; linarith)
    simp only [comb] at h
    rw [sum_two] at h
    have h4 : 0 ≤ x a * c := mul_nonneg (h0 a) hcpos.le
    simp only [Set.mem_ofPred_eq, ht, if_false] at h
    split_ifs at h <;> nlinarith

/-- Core estimate for an edge with a positive net flux `p - q` from `s` to `t`. -/
lemma core (N : Net V ι) (e : ι) (hc : N.ConnWithout e) (s t : V) (p q : ℝ) (hq : 0 < q)
    (hpq : q < p) (r : V → ℝ) (z : V) (hz : r z = 0)
    (hb : ∀ v, N.inflow (off e N.j) v
      = (p - q) * ((if v = s then 1 else 0) - (if v = t then 1 else 0)))
    (hr : ∀ v, N.inflow (off e (N.lin r)) v
      = (p * r s - q * r t + (p - q)) * ((if v = s then 1 else 0) - (if v = t then 1 else 0)))
    (F : ℝ) (hF : ∀ l L, N.SPath e l t s L → Real.log (p / q) + L ≤ F) :
    ∀ i, |r i| ≤ Real.tanh (F / 4) := by
  have hj : 0 < p - q := sub_pos.2 hpq
  have hp : 0 < p := hq.trans hpq
  set δ := p * r s - q * r t + (p - q) with hδ
  have stat : ∀ a : ℝ, ∀ v, N.inflow (off e (N.lin fun u => a * (δ - (p - q) * r u))) v = 0 := by
    intro a v
    have h1 : off e (N.lin fun u => a * (δ - (p - q) * r u))
        = fun i => (a * δ) * off e N.j i + (- (a * (p - q))) * off e (N.lin r) i := by
      funext i; unfold off lin j; split_ifs <;> ring
    rw [h1, inflow_add, inflow_smul, inflow_smul, hr, hb]; ring
  have stat1 := stat 1
  simp only [one_mul] at stat1
  rcases N.one_sign e hc _ stat1 with hpos | hneg
  · obtain ⟨hmax, hmin⟩ := N.extremum e hc s t (p - q) hj hb _ (fun v => (hpos v).le) stat1
    have hs : ∀ v, r s ≤ r v := fun v => by
      have := hmax v
      exact le_of_mul_le_mul_left (by linarith) hj
    have ht : ∀ v, r v ≤ r t := fun v => by
      have := hmin v
      exact le_of_mul_le_mul_left (by linarith) hj
    have hxt : δ - (p - q) * r t = p - q - p * (r t - r s) := by rw [hδ]; ring
    have hxs : δ - (p - q) * r s = p - q - q * (r t - r s) := by rw [hδ]; ring
    obtain ⟨l, L, hl, hL⟩ := N.exists_path e hc _ hpos stat1 t s
    simp only [hxt, hxs] at hL
    have hpt := hpos t
    simp only [hxt] at hpt
    have hT := scalar_step (F := F) hq hpq (sub_nonneg.2 (hs t)) (by linarith)
      (by have := hF l L hl; linarith)
    intro i
    have h1 := hs i; have h2 := ht i; have h3 := hs z; have h4 := ht z
    rw [abs_le]; constructor <;> linarith
  · exfalso
    obtain ⟨hmax, -⟩ := N.extremum e hc s t (p - q) hj hb
      (fun u => (-1) * (δ - (p - q) * r u)) (fun v => by have := hneg v; linarith) (stat (-1))
    have h1 := hmax t
    have h2 := hneg t
    have h3 : (p - q) * r t ≤ (p - q) * r s := by linarith
    have h4 := le_of_mul_le_mul_left h3 hj
    have hxt : δ - (p - q) * r t = p - q - p * (r t - r s) := by rw [hδ]; ring
    rw [hxt] at h2
    nlinarith

/-- **Response bound.** Let all nodes be stationary, let `r` be the change of the logarithms of the
activities caused by a change of `ln g_e`, and let one node (the reservoir) be held fixed.
Then `|r i| ≤ tanh (F_e / 4)`. -/
theorem response_bound (N : Net V ι) (e : ι) (hc : N.ConnWithout e)
    (hst : ∀ v, N.inflow N.j v = 0) (r : V → ℝ)
    (hr : ∀ v, N.inflow (fun i => N.lin r i + if i = e then N.j e else 0) v = 0)
    (z : V) (hz : r z = 0) (F : ℝ) (hF : N.CycleForceLE e F) :
    ∀ i, |r i| ≤ Real.tanh (F / 4) := by
  -- inflow caused by the edge `e` alone
  have single : ∀ (a : ℝ) v, N.inflow (fun i => if i = e then a else 0) v
      = - a * ((if v = N.src e then 1 else 0) - (if v = N.tgt e then 1 else 0)) := by
    intro a v
    unfold inflow
    rw [Finset.sum_eq_single e (by intro b _ hb; simp [hb]) (by simp)]
    simp only [if_true, eq_comm (a := v)]
    split_ifs <;> ring
  have split : ∀ (f : ι → ℝ) v, N.inflow (off e f) v
      = N.inflow f v - N.inflow (fun i => if i = e then f e else 0) v := by
    intro f v
    have h1 : off e f = fun i => f i + (-1) * (if i = e then f e else 0) := by
      funext i; unfold off; split_ifs with h
      · subst h; ring
      · ring
    rw [h1, inflow_add, inflow_smul]; ring
  have hb : ∀ v, N.inflow (off e N.j) v
      = (N.fwd e - N.bwd e) * ((if v = N.src e then 1 else 0) - (if v = N.tgt e then 1 else 0)) := by
    intro v; rw [split, hst, single]; unfold j; ring
  have hr' : ∀ v, N.inflow (off e (N.lin r)) v
      = (N.fwd e * r (N.src e) - N.bwd e * r (N.tgt e) + (N.fwd e - N.bwd e))
        * ((if v = N.src e then 1 else 0) - (if v = N.tgt e then 1 else 0)) := by
    intro v
    have h1 := hr v
    rw [inflow_add, single] at h1
    rw [split, single]; unfold lin j at *; linarith
  rcases lt_trichotomy (N.bwd e) (N.fwd e) with hlt | heq | hgt
  · exact N.core e hc (N.src e) (N.tgt e) _ _ (N.bwd_pos e) hlt r z hz hb hr' F hF.1
  · -- no net flux: the response vanishes
    have hr0 : ∀ a : ℝ, ∀ v, N.inflow (fun i => N.lin (fun u => a * r u) i) v = 0 := by
      intro a v
      have h1 : (fun i => N.lin (fun u => a * r u) i)
          = fun i => a * (N.lin r i + if i = e then N.j e else 0) := by
        funext i; unfold lin j; rw [heq]; split_ifs <;> ring
      rw [h1, inflow_smul, hr, mul_zero]
    have nonpos : ∀ a : ℝ, ∀ v, a * r v ≤ 0 := by
      intro a
      by_contra hcon
      push Not at hcon
      obtain ⟨b, hb'⟩ := hcon
      classical
      have h := N.sum_mul_inflow (fun i => N.lin (fun u => a * r u) i)
        (fun v => if a * r v ≤ 0 then 1 else 0)
      simp only [hr0, mul_zero, Finset.sum_const_zero] at h
      obtain ⟨i, _, hcr⟩ := hc {v | a * r v ≤ 0} ⟨z, by simp [hz]⟩ ⟨b, by simpa using hb'⟩
      have hterm : ∀ k, 0 ≤ ((if a * r (N.tgt k) ≤ 0 then (1:ℝ) else 0)
          - (if a * r (N.src k) ≤ 0 then 1 else 0)) * N.lin (fun u => a * r u) k := by
        intro k
        have h1 := N.fwd_pos k; have h2 := N.bwd_pos k
        by_cases ha : a * r (N.tgt k) ≤ 0 <;> by_cases hb : a * r (N.src k) ≤ 0 <;>
          simp only [ha, hb, if_true, if_false, sub_self, zero_mul, le_refl, sub_zero, one_mul,
            zero_sub, lin] <;> push Not at * <;> nlinarith
      have hpos : 0 < ∑ k, ((if a * r (N.tgt k) ≤ 0 then (1:ℝ) else 0)
          - (if a * r (N.src k) ≤ 0 then 1 else 0)) * N.lin (fun u => a * r u) k := by
        refine Finset.sum_pos' (fun k _ => hterm k) ⟨i, Finset.mem_univ _, ?_⟩
        have h1 := N.fwd_pos i; have h2 := N.bwd_pos i
        simp only [Set.mem_ofPred_eq] at hcr
        rcases hcr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [ha, hb, if_true, if_false, sub_zero,
          one_mul, zero_sub, lin] <;> push Not at * <;> nlinarith
      linarith
    have hr1 : ∀ v, r v = 0 := fun v => le_antisymm (by simpa using nonpos 1 v)
      (by have := nonpos (-1) v; linarith)
    have hF0 : 0 ≤ F := by
      have h1 : ∀ v, N.inflow (off e (N.lin fun _ => 1)) v = 0 := by
        intro v
        have : off e (N.lin fun _ => (1:ℝ)) = off e N.j := by
          funext i; unfold off lin j; simp
        rw [this, hb, heq]; ring
      obtain ⟨l, L, hl, hL⟩ := N.exists_path e hc (fun _ => 1) (fun _ => one_pos) h1
        (N.tgt e) (N.src e)
      have h2 := hF.1 l L hl
      rw [heq, div_self (N.fwd_pos e).ne', Real.log_one] at h2
      simp only [sub_self] at hL
      linarith
    intro i
    rw [hr1 i, abs_zero]
    exact tanh_nonneg hF0
  · refine N.core e hc (N.tgt e) (N.src e) _ _ (N.fwd_pos e) hgt r z hz ?_ ?_ F hF.2
    · intro v; rw [hb]; ring
    · intro v; rw [hr']; ring

end Net
end TuringDrive
