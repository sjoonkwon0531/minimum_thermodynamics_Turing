import TuringDrive.Endpoint
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Theorem 1 in terms of loops of reactions

The force in the onset bound can be taken from the simple cycles of the reaction network itself,
without the edges of diffusion. The network need not be connected. If a single reaction is driven,
the bound holds for its affinity, for any number of species.
-/

namespace TuringDrive

open Finset

section chemical
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

namespace Net

/-- A set of nodes that no edge leaves. -/
def Closed (N : Net V ι) (C : Set V) : Prop := ∀ f, N.src f ∈ C ↔ N.tgt f ∈ C

/-- The connected component of the edge `e`. -/
def comp (N : Net V ι) (e : ι) : Set V := {v | ∀ C, N.Closed C → N.src e ∈ C → v ∈ C}

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma comp_closed (N : Net V ι) (e : ι) : N.Closed (N.comp e) := fun f =>
  ⟨fun h C hC hs => (hC f).1 (h C hC hs), fun h C hC hs => (hC f).2 (h C hC hs)⟩

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma src_mem_comp (N : Net V ι) (e : ι) : N.src e ∈ N.comp e := fun _ _ h => h

/-- The part of the network inside a set of nodes. -/
def restrict (N : Net V ι) (U : Set V) : Net U {f : ι // N.src f ∈ U ∧ N.tgt f ∈ U} where
  src f := ⟨N.src f.1, f.2.1⟩
  tgt f := ⟨N.tgt f.1, f.2.2⟩
  fwd f := N.fwd f.1
  bwd f := N.bwd f.1
  fwd_pos f := N.fwd_pos f.1
  bwd_pos f := N.bwd_pos f.1
  ne f h := N.ne f.1 (congrArg Subtype.val h)

open Classical in
omit [Fintype V] [DecidableEq ι] in
lemma inflow_restrict (N : Net V ι) (U : Set V) (hU : N.Closed U) (f : ι → ℝ) (v : U) :
    (N.restrict U).inflow (fun i => f i.1) v = N.inflow f v.1 := by
  unfold inflow
  have h1 : ∀ i : {f : ι // N.src f ∈ U ∧ N.tgt f ∈ U},
      ((if (N.restrict U).tgt i = v then f i.1 else 0)
        - (if (N.restrict U).src i = v then f i.1 else 0))
      = (fun i => (if N.tgt i = v.1 then f i else 0) - (if N.src i = v.1 then f i else 0)) i.1 := by
    intro i; simp [restrict, Subtype.ext_iff]
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  rw [← Finset.sum_subtype (Finset.univ.filter fun f => N.src f ∈ U ∧ N.tgt f ∈ U) (by simp)
    (fun i => (if N.tgt i = v.1 then f i else 0) - (if N.src i = v.1 then f i else 0))]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi
  have h2 : N.tgt i ≠ v.1 := fun h => hi ((hU i).2 (h ▸ v.2)) (h ▸ v.2)
  have h3 : N.src i ≠ v.1 := fun h => hi (h ▸ v.2) ((hU i).1 (h ▸ v.2))
  simp [h2, h3]

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma SPath.of_restrict {N : Net V ι} {U : Set V} {e : {f : ι // N.src f ∈ U ∧ N.tgt f ∈ U}}
    {l : List U} {v w : U} {L : ℝ} (h : (N.restrict U).SPath e l v w L) :
    N.SPath e.1 (l.map Subtype.val) v.1 w.1 L := by
  induction h with
  | nil v => exact .nil _
  | forward f hf l w L _ hn ih =>
    refine .forward f.1 (fun h => hf (Subtype.ext h)) _ _ L ih ?_
    intro h
    obtain ⟨a, ha, h2⟩ := List.mem_map.1 h
    exact hn (by rwa [show (N.restrict U).src f = a from Subtype.ext h2.symm])
  | backward f hf l w L _ hn ih =>
    refine .backward f.1 (fun h => hf (Subtype.ext h)) _ _ L ih ?_
    intro h
    obtain ⟨a, ha, h2⟩ := List.mem_map.1 h
    exact hn (by rwa [show (N.restrict U).tgt f = a from Subtype.ext h2.symm])

omit [DecidableEq ι] in
/-- An edge with a net flux in a stationary state is not a bridge of its component. -/
lemma comp_conn (N : Net V ι) (hst : ∀ v, N.inflow N.j v = 0) (e : ι) (hj : N.j e ≠ 0) :
    (N.restrict (N.comp e)).ConnWithout
      ⟨e, N.src_mem_comp e, (N.comp_closed e e).1 (N.src_mem_comp e)⟩ := by
  classical
  intro C ⟨a, ha⟩ ⟨b, hb⟩
  by_contra hcon
  push Not at hcon
  set C' : Set V := {v | ∃ h : v ∈ N.comp e, (⟨v, h⟩ : N.comp e) ∈ C} with hC'
  -- no edge other than `e` crosses the boundary of `C'`
  have hcr : ∀ f, f ≠ e → (N.src f ∈ C' ↔ N.tgt f ∈ C') := by
    intro f hf
    by_cases hU : N.src f ∈ N.comp e
    · have hU' := (N.comp_closed e f).1 hU
      have h := hcon ⟨f, hU, hU'⟩ (fun h => hf (congrArg Subtype.val h))
      constructor
      · rintro ⟨_, h1⟩; exact ⟨hU', by_contra fun h2 => h2 (h.1 h1)⟩
      · rintro ⟨_, h1⟩; exact ⟨hU, by_contra fun h2 => h.2 h2 h1⟩
    · have hU' : N.tgt f ∉ N.comp e := fun h => hU ((N.comp_closed e f).2 h)
      exact ⟨fun ⟨h, _⟩ => absurd h hU, fun ⟨h, _⟩ => absurd h hU'⟩
  by_cases he : N.src e ∈ C' ↔ N.tgt e ∈ C'
  · have hcl : N.Closed C' := fun f => by
      by_cases hf : f = e
      · subst hf; exact he
      · exact hcr f hf
    by_cases hs : N.src e ∈ C'
    · obtain ⟨_, h⟩ := b.2 C' hcl hs; exact hb h
    · exact a.2 C'ᶜ (fun f => not_congr (hcl f)) hs ⟨a.2, ha⟩
  · have h := N.sum_mul_inflow N.j (fun v => if v ∈ C' then (1:ℝ) else 0)
    simp only [hst, mul_zero, Finset.sum_const_zero] at h
    rw [Finset.sum_eq_single e (fun f _ hf => by
      by_cases h1 : N.src f ∈ C'
      · simp [h1, (hcr f hf).1 h1]
      · have h2 : N.tgt f ∉ C' := fun h => h1 ((hcr f hf).2 h)
        simp [h1, h2]) (by simp)] at h
    by_cases h1 : N.src e ∈ C' <;> by_cases h2 : N.tgt e ∈ C'
    · exact he ⟨fun _ => h2, fun _ => h1⟩
    · rw [if_neg h2, if_pos h1] at h; exact hj (by linarith)
    · rw [if_pos h2, if_neg h1] at h; exact hj (by linarith)
    · exact he ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- In a stationary state the response of the reaction network to a change of `ln g_e` exists,
whether or not the network is connected or has a reservoir. -/
lemma exists_response (N : Net V ι) (hst : ∀ v, N.inflow N.j v = 0) (e : ι) :
    ∃ v : V → ℝ, ∀ u, N.inflow (fun i => N.lin v i + if i = e then N.j e else 0) u = 0 := by
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x u => N.inflow (N.lin x) u
      map_add' := by
        intro x y; funext u
        have : N.lin (x + y) = fun i => N.lin x i + N.lin y i := by
          funext i; simp only [lin, Pi.add_apply]; ring
        simp only [this, inflow_add, Pi.add_apply]
      map_smul' := by
        intro c x; funext u
        have : N.lin (c • x) = fun i => c * N.lin x i := by
          funext i; simp only [lin, Pi.smul_apply, smul_eq_mul]; ring
        simp only [this, inflow_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  let b : V → ℝ := fun u => N.inflow (fun i => if i = e then N.j e else 0) u
  by_cases hb : -b ∈ LinearMap.range T
  · obtain ⟨v, hv⟩ := hb
    refine ⟨v, fun u => ?_⟩
    have h := congrFun hv u
    rw [inflow_add]
    change N.inflow (N.lin v) u = - b u at h
    rw [h]; simp [b]
  · exfalso
    obtain ⟨f, hf, hf2⟩ := Submodule.exists_le_ker_of_notMem hb
    set y : V → ℝ := fun u => f (Pi.single u 1) with hy
    have hfy : ∀ g : V → ℝ, f g = ∑ u, y u * g u := by
      intro g
      rw [LinearMap.pi_apply_eq_sum_univ f g]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      funext k; simp [Pi.single_apply, eq_comm]
    have h0 : f (T y) = 0 := LinearMap.mem_ker.1 (hf2 ⟨y, rfl⟩)
    have h1 := N.sum_mul_inflow (N.lin y) y
    have h2 := N.sum_mul_inflow N.j (fun u => y u ^ 2)
    simp only [hst, mul_zero, Finset.sum_const_zero] at h2
    rw [hfy] at h0
    change ∑ u, y u * N.inflow (N.lin y) u = 0 at h0
    rw [h0] at h1
    have h3 : ∑ i, (N.fwd i + N.bwd i) * (y (N.tgt i) - y (N.src i)) ^ 2 = 0 := by
      have h4 : ∀ i, (N.fwd i + N.bwd i) * (y (N.tgt i) - y (N.src i)) ^ 2
          = (y (N.tgt i) ^ 2 - y (N.src i) ^ 2) * N.j i
            - 2 * ((y (N.tgt i) - y (N.src i)) * N.lin y i) := by
        intro i; unfold j lin; ring
      rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1,
        ← h2]; ring
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg
      (add_pos (N.fwd_pos i) (N.bwd_pos i)).le (sq_nonneg _)).1 h3 e (Finset.mem_univ _)
    have h6 : y (N.tgt e) - y (N.src e) = 0 := by
      rcases mul_eq_zero.1 h5 with h | h
      · exact absurd h (add_pos (N.fwd_pos e) (N.bwd_pos e)).ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    apply hf
    rw [map_neg, hfy]
    change -(∑ u, y u * N.inflow (fun i => if i = e then N.j e else 0) u) = 0
    rw [N.sum_mul_inflow, Finset.sum_eq_single e (fun i _ hi => by simp [hi]) (by simp), h6]
    simp

/-- **Difference of two responses.** Within the component of `e`, the responses of two nodes differ
by at most `tanh (F_e / 4)`, where `F_e` refers to cycles of the network itself. -/
theorem pair_bound (N : Net V ι) (hst : ∀ v, N.inflow N.j v = 0) (e : ι) (hj : N.j e ≠ 0)
    (v : V → ℝ) (hv : ∀ u, N.inflow (fun i => N.lin v i + if i = e then N.j e else 0) u = 0)
    (F : ℝ) (hF : N.CycleForceLE e F) (a b : V) (ha : a ∈ N.comp e) (hb : b ∈ N.comp e) :
    |v a - v b| ≤ Real.tanh (F / 4) := by
  classical
  have hU := N.comp_closed e
  have h := (N.restrict (N.comp e)).response_bound _ (N.comp_conn hst e hj)
    (fun u => by
      have := N.inflow_restrict _ hU N.j u
      rw [hst] at this; exact this)
    (fun u => v u.1 - v b)
    (fun u => by
      have h1 := N.inflow_restrict _ hU
        (fun i => (N.lin v i + if i = e then N.j e else 0) + (-v b) * N.j i) u
      have h2 : N.inflow (fun i => (N.lin v i + if i = e then N.j e else 0) + (-v b) * N.j i) u.1
          = 0 := by rw [inflow_add, inflow_smul, hv, hst, mul_zero, add_zero]
      refine Eq.trans ?_ (h1.trans h2)
      congr 1
      funext i
      simp only [lin, j, restrict, Subtype.ext_iff]
      ring)
    ⟨b, hb⟩ (sub_self _) F
    ⟨fun l L hl => hF.1 _ L hl.of_restrict, fun l L hl => hF.2 _ L hl.of_restrict⟩ ⟨a, ha⟩
  exact h

omit [Fintype V] [DecidableEq ι] in
/-- At a maximum of `x` the inflow caused by `x` is not positive. -/
lemma inflow_at_max (N : Net V ι) (hst : ∀ v, N.inflow N.j v = 0) (x : V → ℝ) (a : V)
    (ha : ∀ v, x v ≤ x a) : N.inflow (N.lin x) a ≤ 0 := by
  have h1 : N.lin x = fun i => N.lin (fun u => x u - x a) i + x a * N.j i := by
    funext i; unfold lin j; ring
  rw [h1, inflow_add, inflow_smul, hst, mul_zero, add_zero]
  unfold inflow
  refine Finset.sum_nonpos fun i _ => ?_
  have h2 := mul_nonneg (N.fwd_pos i).le (sub_nonneg.2 (ha (N.src i)))
  have h3 := mul_nonneg (N.bwd_pos i).le (sub_nonneg.2 (ha (N.tgt i)))
  by_cases h4 : N.tgt i = a <;> by_cases h5 : N.src i = a <;>
    simp only [h4, h5, lin, if_true, if_false, sub_self, mul_zero] <;> linarith

omit [Fintype V] [DecidableEq ι] in
lemma inflow_at_min (N : Net V ι) (hst : ∀ v, N.inflow N.j v = 0) (x : V → ℝ) (a : V)
    (ha : ∀ v, x a ≤ x v) : 0 ≤ N.inflow (N.lin x) a := by
  have h := N.inflow_at_max hst (fun v => (-1) * x v) a (fun v => by linarith [ha v])
  have h1 : N.lin (fun v => (-1) * x v) = fun i => (-1) * N.lin x i := by
    funext i; unfold lin; ring
  rw [h1, inflow_smul] at h
  linarith

end Net

variable {n : Type*} [Fintype n] [DecidableEq n]
open Net

/-- **Diffusion does not extend the range of the response.** The response `r` with diffusion is
bounded by cycles of the reaction network alone, and strictly so if it does not vanish. -/
theorem chemical_response (N : Net (Option n) ι) (κ : n → ℝ) (hκ : ∀ i, 0 < κ i)
    (hst : ∀ v, N.inflow N.j v = 0) (e : ι) (hj : N.j e ≠ 0) (r : n → ℝ)
    (hr : ∀ i, κ i * r i
      = N.inflow (fun f => N.lin (ext0 r) f + if f = e then N.j e else 0) (some i))
    (F : ℝ) (hF : N.CycleForceLE e F) (i : n) :
    |r i| ≤ Real.tanh (F / 4) ∧ (r i ≠ 0 → |r i| < Real.tanh (F / 4)) := by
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
  have h3 := ha (some i); have h4 := hb (some i)
  have h5 := abs_le.1 (hosc (some i) a); have h6 := abs_le.1 (hosc (some i) b)
  have hri : r i = w (some i) - z (some i) := by simp [hz, ext0]
  have hle : |r i| ≤ Real.tanh (F / 4) := by
    rw [abs_le, hri]; constructor <;> linarith
  refine ⟨hle, fun hne => lt_of_le_of_ne hle fun heq => ?_⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [abs_of_neg hneg, hri] at heq
    have h7 : z (some i) = z a := le_antisymm h3 (by linarith)
    have := N.inflow_at_max hst z (some i) (fun u => h7 ▸ ha u)
    rw [hLz] at this
    have := mul_neg_of_pos_of_neg (hκ i) hneg; linarith
  · rw [abs_of_pos hpos, hri] at heq
    have h7 : z (some i) = z b := le_antisymm (by linarith) h4
    have := N.inflow_at_min hst z (some i) (fun u => h7 ▸ hb u)
    rw [hLz] at this
    have := mul_pos (hκ i) hpos; linarith

/-- **Theorem 1.** Let the uniform state be stationary, and let `u ≠ 0` solve the linearized
equation at zero growth rate and nonzero wavenumber, with `κ i = K D_i φ_i > 0`. For every catalyzed
reaction `e` let `F e ≥ 0` be at least the affinity of every simple cycle of reactions through `e`.
Then `1 < ∑ e, (∑ k, |m e k|) tanh (F e / 4)`. -/
theorem chemical_onset_weighted (N : Net (Option n) ι) (κ : n → ℝ) (hκ : ∀ i, 0 < κ i)
    (hst : ∀ i, N.inflow N.j (some i) = 0) (m : ι → n → ℝ) (u : n → ℝ) (hu0 : u ≠ 0)
    (hu : ∀ i, κ i * u i
      = N.inflow (fun e => N.lin (ext0 u) e + N.j e * ∑ k, m e k * u k) (some i))
    (F : ι → ℝ) (hF0 : ∀ e, 0 ≤ F e) (hF : ∀ e, (∃ k, m e k ≠ 0) → N.CycleForceLE e (F e)) :
    1 < ∑ e, (∑ k, |m e k|) * Real.tanh (F e / 4) := by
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
  have hbound : ∀ e, (∃ k, m e k ≠ 0) → ∀ i, |r e i| ≤ Real.tanh (F e / 4) ∧
      (r e i ≠ 0 → |r e i| < Real.tanh (F e / 4)) := by
    intro e he i
    by_cases hj : N.j e = 0
    · simp only [hzero e hj, Pi.zero_apply, abs_zero, ne_eq, not_true_eq_false, false_implies,
        and_true]
      exact tanh_nonneg (hF0 e)
    · exact chemical_response N κ hκ hst' e hj (r e) (hr' e) (F e) (hF e he) i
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
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |u i|
  have hui : 0 < |u i| := by
    rcases (abs_nonneg (u i)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hu0; funext k
      have := hi k
      rw [← h] at this
      simpa using this
  have hce : ∀ e, |c e| ≤ (∑ k, |m e k|) * |u i| := fun e => by
    calc |c e| ≤ ∑ k, |m e k * u k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |m e k| * |u i| := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi k) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hui2 : u i = ∑ e, c e * r e i := by
    conv_lhs => rw [hsup]
    simp [Finset.sum_apply]
  obtain ⟨e0, -, he0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun e => c e * r e i) (by rw [← hui2]; exact abs_pos.1 hui)
  have hc0 : c e0 ≠ 0 := left_ne_zero_of_mul he0
  have hm0 : ∃ k, m e0 k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc0 (by simp [c, hcon])
  have h5 : |u i| < (∑ e, (∑ k, |m e k|) * Real.tanh (F e / 4)) * |u i| := by
    calc |u i| = |∑ e, c e * r e i| := by rw [← hui2]
      _ ≤ ∑ e, |c e * r e i| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ e, (∑ k, |m e k|) * |u i| * Real.tanh (F e / 4) := by
          refine Finset.sum_lt_sum (fun e _ => ?_) ⟨e0, Finset.mem_univ _, ?_⟩
          · by_cases he : ∃ k, m e k ≠ 0
            · rw [abs_mul]
              exact mul_le_mul (hce e) (hbound e he i).1 (abs_nonneg _) ((abs_nonneg _).trans (hce e))
            · push Not at he
              simp [c, he]
          · rw [abs_mul]
            have h6 := mul_lt_mul_of_pos_left ((hbound e0 hm0 i).2 (right_ne_zero_of_mul he0))
              (abs_pos.2 hc0)
            exact h6.trans_le (mul_le_mul_of_nonneg_right (hce e0) (tanh_nonneg (hF0 e0)))
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  exact lt_of_mul_lt_mul_right (by linarith) hui.le

/-- **Theorem 1, form of the paper.** If `F_c` is at least the affinity of every loop of reactions
that contains a catalyzed reaction, then `M > 1` and `F_c > 2 ln [(M + 1) / (M - 1)]`. -/
theorem chemical_minimum_drive (N : Net (Option n) ι) (κ : n → ℝ) (hκ : ∀ i, 0 < κ i)
    (hst : ∀ i, N.inflow N.j (some i) = 0) (m : ι → n → ℝ) (u : n → ℝ) (hu0 : u ≠ 0)
    (hu : ∀ i, κ i * u i
      = N.inflow (fun e => N.lin (ext0 u) e + N.j e * ∑ k, m e k * u k) (some i))
    (Fc : ℝ) (hF0 : 0 ≤ Fc) (hF : ∀ e, (∃ k, m e k ≠ 0) → N.CycleForceLE e Fc) :
    1 < (∑ e, ∑ k, |m e k|) ∧
      2 * Real.log (((∑ e, ∑ k, |m e k|) + 1) / ((∑ e, ∑ k, |m e k|) - 1)) < Fc := by
  have h := chemical_onset_weighted N κ hκ hst m u hu0 hu (fun _ => Fc) (fun _ => hF0) hF
  rw [← Finset.sum_mul] at h
  exact strict_threshold (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) h

namespace Net

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
/-- If only the reaction `f₀` is driven, by `Δ`, a simple path collects a difference of potentials
and at most one times `± Δ`. -/
lemma SPath.driven {N : Net V ι} (ψ : V → ℝ) (f₀ : ι) (Δ : ℝ)
    (h0 : ∀ f, f ≠ f₀ → Real.log (N.fwd f / N.bwd f) = ψ (N.src f) - ψ (N.tgt f))
    (h1 : Real.log (N.fwd f₀ / N.bwd f₀) = ψ (N.src f₀) - ψ (N.tgt f₀) + Δ)
    {e : ι} {l : List V} {v w : V} {L : ℝ} (h : N.SPath e l v w L) :
    v ∈ l ∧ (L = ψ v - ψ w ∨ (e ≠ f₀ ∧ N.src f₀ ∈ l ∧ N.tgt f₀ ∈ l ∧
      (L = ψ v - ψ w + Δ ∨ L = ψ v - ψ w - Δ))) := by
  have neg : ∀ f, Real.log (N.bwd f / N.fwd f) = - Real.log (N.fwd f / N.bwd f) := fun f => by
    rw [← Real.log_inv, inv_div]
  induction h with
  | nil v => simp
  | forward f hf l w L _ hn ih =>
    refine ⟨List.mem_cons_self, ?_⟩
    by_cases hff : f = f₀
    · subst hff
      rcases ih.2 with h | ⟨_, h, _⟩
      · exact Or.inr ⟨hf.symm, List.mem_cons_self, List.mem_cons_of_mem _ ih.1,
          Or.inl (by rw [h1, h]; ring)⟩
      · exact absurd h hn
    · rw [h0 f hff]
      rcases ih.2 with h | ⟨h2, h3, h4, h | h⟩
      · exact Or.inl (by rw [h]; ring)
      · exact Or.inr ⟨h2, List.mem_cons_of_mem _ h3, List.mem_cons_of_mem _ h4,
          Or.inl (by rw [h]; ring)⟩
      · exact Or.inr ⟨h2, List.mem_cons_of_mem _ h3, List.mem_cons_of_mem _ h4,
          Or.inr (by rw [h]; ring)⟩
  | backward f hf l w L _ hn ih =>
    refine ⟨List.mem_cons_self, ?_⟩
    rw [neg]
    by_cases hff : f = f₀
    · subst hff
      rcases ih.2 with h | ⟨_, _, h, _⟩
      · exact Or.inr ⟨hf.symm, List.mem_cons_of_mem _ ih.1, List.mem_cons_self,
          Or.inr (by rw [h1, h]; ring)⟩
      · exact absurd h hn
    · rw [h0 f hff]
      rcases ih.2 with h | ⟨h2, h3, h4, h | h⟩
      · exact Or.inl (by rw [h]; ring)
      · exact Or.inr ⟨h2, List.mem_cons_of_mem _ h3, List.mem_cons_of_mem _ h4,
          Or.inl (by rw [h]; ring)⟩
      · exact Or.inr ⟨h2, List.mem_cons_of_mem _ h3, List.mem_cons_of_mem _ h4,
          Or.inr (by rw [h]; ring)⟩

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
/-- If only one reaction is driven, no loop has an affinity above `|Δ|`. -/
theorem cycleForce_driven (N : Net V ι) (ψ : V → ℝ) (f₀ : ι) (Δ : ℝ)
    (h0 : ∀ f, f ≠ f₀ → Real.log (N.fwd f / N.bwd f) = ψ (N.src f) - ψ (N.tgt f))
    (h1 : Real.log (N.fwd f₀ / N.bwd f₀) = ψ (N.src f₀) - ψ (N.tgt f₀) + Δ) (e : ι) :
    N.CycleForceLE e |Δ| := by
  have neg : ∀ f, Real.log (N.bwd f / N.fwd f) = - Real.log (N.fwd f / N.bwd f) := fun f => by
    rw [← Real.log_inv, inv_div]
  have a1 := le_abs_self Δ; have a2 := neg_abs_le Δ
  constructor <;> intro l L hl <;> have h := (hl.driven ψ f₀ Δ h0 h1).2
  · by_cases he : e = f₀
    · subst he
      rcases h with h | ⟨h, _⟩
      · rw [h1, h]; linarith
      · exact absurd rfl h
    · rw [h0 e he]; rcases h with h | ⟨_, _, _, h | h⟩ <;> rw [h] <;> linarith
  · rw [neg]
    by_cases he : e = f₀
    · subst he
      rcases h with h | ⟨h, _⟩
      · rw [h1, h]; linarith
      · exact absurd rfl h
    · rw [h0 e he]; rcases h with h | ⟨_, _, _, h | h⟩ <;> rw [h] <;> linarith

end Net

/-- **One driven reaction.** If detailed balance holds for all reactions but one, whose affinity is
`Δ`, a stationary onset at nonzero wavenumber requires `|Δ| > 2 ln [(M + 1) / (M - 1)]`, for any
number of species. -/
theorem fuel_bound (N : Net (Option n) ι) (κ : n → ℝ) (hκ : ∀ i, 0 < κ i)
    (hst : ∀ i, N.inflow N.j (some i) = 0) (m : ι → n → ℝ) (u : n → ℝ) (hu0 : u ≠ 0)
    (hu : ∀ i, κ i * u i
      = N.inflow (fun e => N.lin (ext0 u) e + N.j e * ∑ k, m e k * u k) (some i))
    (ψ : Option n → ℝ) (f₀ : ι) (Δ : ℝ)
    (h0 : ∀ f, f ≠ f₀ → Real.log (N.fwd f / N.bwd f) = ψ (N.src f) - ψ (N.tgt f))
    (h1 : Real.log (N.fwd f₀ / N.bwd f₀) = ψ (N.src f₀) - ψ (N.tgt f₀) + Δ) :
    1 < (∑ e, ∑ k, |m e k|) ∧
      2 * Real.log (((∑ e, ∑ k, |m e k|) + 1) / ((∑ e, ∑ k, |m e k|) - 1)) < |Δ| :=
  chemical_minimum_drive N κ hκ hst m u hu0 hu |Δ| (abs_nonneg _)
    fun e _ => N.cycleForce_driven ψ f₀ Δ h0 h1 e

end chemical
end TuringDrive
