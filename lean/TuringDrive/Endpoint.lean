import TuringDrive.OneExchanged
import TuringDrive.BothExchanged
import TuringDrive.Onset

/-!
# The threshold itself

At a nonzero wavenumber the bound of Theorem 1 is strict. Theorem 2 also holds if the bound on the
orders is attained, provided that it is imposed at every composition. The corresponding form of
Theorem 3 is `Conversions.both_exchanged_le`.
-/

namespace TuringDrive

open Finset Set

section response
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

namespace Net

/-- A path along which the flux in the state `x` runs forward on every edge. -/
inductive StrictPath (N : Net V ι) (e : ι) (x : V → ℝ) (w : V) : List V → V → ℝ → Prop
  | nil : StrictPath N e x w [w] w 0
  | forward (f : ι) (hf : f ≠ e) (l : List V) (L : ℝ) (h : StrictPath N e x w l (N.tgt f) L)
      (hn : N.src f ∉ l) (hx : N.bwd f * x (N.tgt f) < N.fwd f * x (N.src f)) :
      StrictPath N e x w (N.src f :: l) (N.src f) (Real.log (N.fwd f / N.bwd f) + L)
  | backward (f : ι) (hf : f ≠ e) (l : List V) (L : ℝ) (h : StrictPath N e x w l (N.src f) L)
      (hn : N.tgt f ∉ l) (hx : N.fwd f * x (N.src f) < N.bwd f * x (N.tgt f)) :
      StrictPath N e x w (N.tgt f :: l) (N.tgt f) (Real.log (N.bwd f / N.fwd f) + L)

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma StrictPath.toSPath {N : Net V ι} {e : ι} {x : V → ℝ} {w : V} {l : List V} {v : V} {L : ℝ}
    (h : N.StrictPath e x w l v L) : N.SPath e l v w L := by
  induction h with
  | nil => exact .nil _
  | forward f hf l L _ hn _ ih => exact .forward f hf l _ L ih hn
  | backward f hf l L _ hn _ ih => exact .backward f hf l _ L ih hn

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma StrictPath.log_le {N : Net V ι} {e : ι} {x : V → ℝ} (hx : ∀ v, 0 < x v) {w : V} {l : List V}
    {v : V} {L : ℝ} (h : N.StrictPath e x w l v L) :
    Real.log (x w) - Real.log (x v) ≤ L ∧ (v ≠ w → Real.log (x w) - Real.log (x v) < L) := by
  induction h with
  | nil => simp
  | forward f hf l L _ hn hle ih =>
    have h1 := Real.log_lt_log (mul_pos (N.bwd_pos f) (hx _)) hle
    rw [Real.log_mul (N.bwd_pos f).ne' (hx _).ne', Real.log_mul (N.fwd_pos f).ne' (hx _).ne'] at h1
    rw [Real.log_div (N.fwd_pos f).ne' (N.bwd_pos f).ne']
    exact ⟨by linarith [ih.1], fun _ => by linarith [ih.1]⟩
  | backward f hf l L _ hn hle ih =>
    have h1 := Real.log_lt_log (mul_pos (N.fwd_pos f) (hx _)) hle
    rw [Real.log_mul (N.bwd_pos f).ne' (hx _).ne', Real.log_mul (N.fwd_pos f).ne' (hx _).ne'] at h1
    rw [Real.log_div (N.bwd_pos f).ne' (N.fwd_pos f).ne']
    exact ⟨by linarith [ih.1], fun _ => by linarith [ih.1]⟩

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma StrictPath.of_mem {N : Net V ι} {e : ι} {x : V → ℝ} {w : V} {l : List V} {v : V} {L : ℝ}
    (h : N.StrictPath e x w l v L) : ∀ u ∈ l, ∃ l' L', N.StrictPath e x w l' u L' := by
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

/-- The node `z` is joined to every other node by an edge without force, as in Theorem 1, where `z`
is the reservoir and the edges are those of diffusion. -/
def Hub (N : Net V ι) (e : ι) (z : V) : Prop :=
  ∀ v, v ≠ z → ∃ f, f ≠ e ∧ N.src f = z ∧ N.tgt f = v ∧ N.fwd f = N.bwd f

/-- If all fluxes out of a set vanish or run inward, they all vanish. -/
lemma cut_zero (N : Net V ι) (e : ι) (f : ι → ℝ)
    (hf : ∀ v, N.inflow (off e f) v = 0) (C : Set V)
    (hin : ∀ i, i ≠ e → N.src i ∉ C → N.tgt i ∈ C → 0 ≤ f i)
    (hout : ∀ i, i ≠ e → N.src i ∈ C → N.tgt i ∉ C → f i ≤ 0) :
    ∀ i, i ≠ e → ((N.src i ∉ C ∧ N.tgt i ∈ C) ∨ (N.src i ∈ C ∧ N.tgt i ∉ C)) → f i = 0 := by
  classical
  have h := N.sum_mul_inflow (off e f) (fun v => if v ∈ C then (1:ℝ) else 0)
  simp only [hf, mul_zero, Finset.sum_const_zero] at h
  have hterm : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ ((if N.tgt k ∈ C then (1:ℝ) else 0)
      - (if N.src k ∈ C then 1 else 0)) * off e f k := by
    intro k _
    by_cases hk : k = e
    · simp [off, hk]
    · by_cases ha : N.tgt k ∈ C <;> by_cases hb : N.src k ∈ C <;> simp only [ha, hb, off, hk,
        if_true, if_false, sub_self, zero_mul, le_refl, sub_zero, one_mul, zero_sub]
      · exact hin k hk hb ha
      · have := hout k hk hb ha; linarith
  intro i hi hcr
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h.symm i (Finset.mem_univ _)
  rcases hcr with ⟨hb, ha⟩ | ⟨hb, ha⟩ <;> simp only [ha, hb, off, hi, if_true, if_false,
    sub_zero, one_mul, zero_sub] at h0 <;> linarith

/-- The strict form of `core`. -/
lemma core_strict (N : Net V ι) (e : ι) (hc : N.ConnWithout e) (s t : V) (p q : ℝ) (hq : 0 < q)
    (hpq : q < p) (r : V → ℝ) (z : V) (hz : r z = 0) (hub : N.Hub e z)
    (hb : ∀ v, N.inflow (off e N.j) v
      = (p - q) * ((if v = s then 1 else 0) - (if v = t then 1 else 0)))
    (hr : ∀ v, N.inflow (off e (N.lin r)) v
      = (p * r s - q * r t + (p - q)) * ((if v = s then 1 else 0) - (if v = t then 1 else 0)))
    (F : ℝ) (hF : ∀ l L, N.SPath e l t s L → Real.log (p / q) + L ≤ F) :
    ∀ i, |r i| < Real.tanh (F / 4) := by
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
    have hpt := hpos t
    simp only [hxt] at hpt
    have habs : ∀ i, |r i| ≤ r t - r s := by
      intro i
      have h1 := hs i; have h2 := ht i; have h3 := hs z; have h4 := ht z
      rw [abs_le]; constructor <;> linarith
    rcases (hs t).lt_or_eq with hlt | heq
    · -- different responses at the two ends: a strict path exists
      set x : V → ℝ := fun u => δ - (p - q) * r u with hx
      have hxlt : x t < x s := by
        have := mul_lt_mul_of_pos_left hlt hj
        simp only [hx]; linarith
      have hts : t ≠ s := by rintro rfl; exact lt_irrefl _ hlt
      -- the reservoir lies strictly between the two ends unless it is one of them
      have hzmid : (z ≠ s → x z < x s) ∧ (z ≠ t → x t < x z) := by
        have hnode : ∀ c : ℝ, ∀ v, v ≠ s → v ≠ t →
            N.inflow (off e (N.lin fun u => x u - c)) v = 0 := by
          intro c v h1 h2
          have h3 : off e (N.lin fun u => x u - c)
              = fun i => 1 * off e (N.lin x) i + (-c) * off e N.j i := by
            funext i; unfold off lin j; split_ifs <;> ring
          rw [h3, inflow_add, inflow_smul, inflow_smul, stat1, hb, if_neg h1, if_neg h2]; ring
        have hterm : ∀ (y : V → ℝ), (∀ v, 0 ≤ y v) → y z = 0 → (∃ v, v ≠ z ∧ 0 < y v) →
            0 < N.inflow (off e (N.lin y)) z := by
          intro y hy hyz ⟨v, hvz, hv⟩
          obtain ⟨f, hf, h1, h2, h3⟩ := hub v hvz
          unfold inflow
          have key : ∀ k, 0 ≤ (if N.tgt k = z then off e (N.lin y) k else 0)
              - (if N.src k = z then off e (N.lin y) k else 0) := by
            intro k
            by_cases hk : k = e
            · simp [off, hk]
            · have a1 := mul_nonneg (N.fwd_pos k).le (hy (N.src k))
              have a2 := mul_nonneg (N.bwd_pos k).le (hy (N.tgt k))
              by_cases ha : N.tgt k = z <;> by_cases hb' : N.src k = z <;>
                simp only [ha, hb', off, hk, lin, if_true, if_false, hyz, mul_zero, sub_zero,
                  zero_sub, sub_self, le_refl, neg_neg]
              · exact a1
              · exact a2
          refine Finset.sum_pos' (fun k _ => key k) ⟨f, Finset.mem_univ _, ?_⟩
          have a2 := mul_pos (N.bwd_pos f) (show 0 < y (N.tgt f) by rw [h2]; exact hv)
          simp only [h1, h2, hvz, off, hf, lin, if_true, if_false, hyz, mul_zero, zero_sub, neg_neg]
          rwa [h2] at a2
        constructor
        · intro hzs
          by_cases hzt : z = t
          · rw [hzt]; exact hxlt
          · refine lt_of_le_of_ne (hmax z) fun h => ?_
            have h1 := hterm (fun u => x s - x u) (fun v => sub_nonneg.2 (hmax v)) (by simp [h])
              ⟨t, Ne.symm hzt, sub_pos.2 hxlt⟩
            have h2 := hnode (x s) z hzs hzt
            have h3 : off e (N.lin fun u => x s - x u)
                = fun i => (-1) * off e (N.lin fun u => x u - x s) i := by
              funext i; unfold off lin; split_ifs <;> ring
            rw [h3, inflow_smul, h2, mul_zero] at h1
            exact lt_irrefl _ h1
        · intro hzt
          by_cases hzs : z = s
          · rw [hzs]; exact hxlt
          · refine lt_of_le_of_ne (hmin z) fun h => ?_
            have h1 := hterm (fun u => x u - x t) (fun v => sub_nonneg.2 (hmin v)) (by simp [← h])
              ⟨s, Ne.symm hzs, sub_pos.2 hxlt⟩
            rw [hnode (x t) z hzs hzt] at h1
            exact lt_irrefl _ h1
      have hpath : ∃ l L, N.StrictPath e x s l t L := by
        by_contra hv
        have h0 := N.cut_zero e (N.lin x) stat1 {u | ¬ ∃ l L, N.StrictPath e x s l u L} ?_ ?_
        · by_cases hzC : ∃ l L, N.StrictPath e x s l z L
          · have hzt : t ≠ z := by rintro rfl; exact hv hzC
            obtain ⟨f, hf, h1, h2, h3⟩ := hub t hzt
            have h4 := h0 f hf (Or.inl ⟨by rw [h1]; exact not_not.2 hzC, by rw [h2]; exact hv⟩)
            unfold lin at h4
            rw [h1, h2, h3] at h4
            have := mul_lt_mul_of_pos_left (hzmid.2 (Ne.symm hzt)) (N.bwd_pos f)
            linarith
          · have hzs : s ≠ z := by rintro rfl; exact hzC ⟨_, _, .nil⟩
            obtain ⟨f, hf, h1, h2, h3⟩ := hub s hzs
            have h4 := h0 f hf (Or.inr ⟨by rw [h1]; exact hzC, by
              rw [h2]; exact not_not.2 ⟨_, _, .nil⟩⟩)
            unfold lin at h4
            rw [h1, h2, h3] at h4
            have := mul_lt_mul_of_pos_left (hzmid.1 (Ne.symm hzs)) (N.bwd_pos f)
            linarith
        · intro i hi hsi hti
          by_contra hle
          simp only [Set.mem_ofPred_eq, not_not] at hsi hti
          obtain ⟨l, L, hl⟩ := hsi
          have hle' : N.fwd i * x (N.src i) < N.bwd i * x (N.tgt i) := by
            unfold lin at hle; linarith
          apply hti
          by_cases hm : N.tgt i ∈ l
          · exact hl.of_mem _ hm
          · exact ⟨_, _, .backward i hi l L hl hm hle'⟩
        · intro i hi hsi hti
          by_contra hle
          simp only [Set.mem_ofPred_eq, not_not] at hsi hti
          obtain ⟨l, L, hl⟩ := hti
          have hle' : N.bwd i * x (N.tgt i) < N.fwd i * x (N.src i) := by
            unfold lin at hle; linarith
          apply hsi
          by_cases hm : N.src i ∈ l
          · exact hl.of_mem _ hm
          · exact ⟨_, _, .forward i hi l L hl hm hle'⟩
      obtain ⟨l, L, hl⟩ := hpath
      have hL := (hl.log_le hpos).2 hts
      simp only [hxt, hxs] at hL
      have hFl := hF l L hl.toSPath
      have hT := scalar_step (F := Real.log (p / q) + (Real.log (p - q - q * (r t - r s))
          - Real.log (p - q - p * (r t - r s)))) hq hpq (sub_nonneg.2 (hs t)) (by linarith) le_rfl
      intro i
      exact ((habs i).trans hT).trans_lt (tanh_strictMono (by linarith))
    · -- equal responses at the two ends: the response vanishes, and the force is positive
      obtain ⟨l, L, hl, hL⟩ := N.exists_path e hc _ hpos stat1 t s
      simp only [heq, sub_self] at hL
      have hFl := hF l L hl
      have hlog : 0 < Real.log (p / q) := Real.log_pos (by rwa [lt_div_iff₀ hq, one_mul])
      have h0 : 0 < Real.tanh (F / 4) := by
        have := tanh_strictMono (F := 0) (G := F) (by linarith)
        simpa using this
      intro i
      have := habs i
      rw [heq, sub_self] at this
      exact this.trans_lt h0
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

/-- **Strict response bound.** If the node held fixed is joined to every other node by an edge
without force, the response bound is strict for every edge with a net flux. -/
theorem response_bound_strict (N : Net V ι) (e : ι) (hc : N.ConnWithout e)
    (hst : ∀ v, N.inflow N.j v = 0) (r : V → ℝ)
    (hr : ∀ v, N.inflow (fun i => N.lin r i + if i = e then N.j e else 0) v = 0)
    (z : V) (hz : r z = 0) (hub : N.Hub e z) (hne : N.j e ≠ 0) (F : ℝ) (hF : N.CycleForceLE e F) :
    ∀ i, |r i| < Real.tanh (F / 4) := by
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
  · exact N.core_strict e hc (N.src e) (N.tgt e) _ _ (N.bwd_pos e) hlt r z hz hub hb hr' F hF.1
  · exact absurd (by unfold j; rw [heq, sub_self]) hne
  · refine N.core_strict e hc (N.tgt e) (N.src e) _ _ (N.fwd_pos e) hgt r z hz hub ?_ ?_ F hF.2
    · intro v; rw [hb]; ring
    · intro v; rw [hr']; ring

end Net
end response

section onset
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
open Net

/-- **Theorem 1 with the strict inequality.** At a nonzero wavenumber the bound on the drive is not
attained: `1 < M tanh (F / 4)`. The hypotheses are those of `onset_bound`. -/
theorem onset_bound_strict (N : Net (Option n) ι) (κ : n → ℝ) (hκ : ∀ i, 0 < κ i)
    (hst : ∀ i, N.inflow N.j (some i) = 0) (m : ι → n → ℝ) (u : n → ℝ) (hu0 : u ≠ 0)
    (hu : ∀ i, κ i * u i
      = N.inflow (fun e => N.lin (ext0 u) e + N.j e * ∑ k, m e k * u k) (some i))
    (F : ℝ) (hF : ∀ e, (∃ k, m e k ≠ 0) → (withDiffusion N κ hκ).CycleForceLE (Sum.inl e) F) :
    1 < (∑ e, ∑ k, |m e k|) * Real.tanh (F / 4) := by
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
  have hub : ∀ e, P.Hub (Sum.inl e) none := by
    rintro e (_ | v) hv
    · exact absurd rfl hv
    · exact ⟨Sum.inr v, by simp, rfl, rfl, rfl⟩
  have hstrict : ∀ e, (∃ k, m e k ≠ 0) → N.j e ≠ 0 → ∀ i, |r e i| < Real.tanh (F / 4) := by
    intro e he hj i
    exact P.response_bound_strict (Sum.inl e) (conn N κ hκ e) hPst (ext0 (r e)) (hPr e) none rfl
      (hub e) (by simpa [hP, j, withDiffusion] using hj) F (hF e he) (some i)
  have hzero : ∀ e, N.j e = 0 → r e = 0 := by
    intro e hj
    apply op_injective N κ hκ
    rw [hr, map_zero]
    funext i
    simp [b, hj, inflow]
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
  have hce : ∀ e, |c e| ≤ (∑ k, |m e k|) * |u i| := fun e => by
    calc |c e| ≤ ∑ k, |m e k * u k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |m e k| * |u i| := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi k) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hui2 : u i = ∑ e, c e * r e i := by
    conv_lhs => rw [hsup]
    simp [Finset.sum_apply]
  -- some reaction contributes, and its response is strictly below the bound
  obtain ⟨e0, -, he0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun e => c e * r e i) (by rw [← hui2]; exact abs_pos.1 hui)
  have hc0 : c e0 ≠ 0 := left_ne_zero_of_mul he0
  have hm0 : ∃ k, m e0 k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc0 (by simp [c, hcon])
  have hj0 : N.j e0 ≠ 0 := fun h => he0 (by simp [hzero e0 h])
  have h5 : |u i| < (∑ e, ∑ k, |m e k|) * Real.tanh (F / 4) * |u i| := by
    calc |u i| = |∑ e, c e * r e i| := by rw [← hui2]
      _ ≤ ∑ e, |c e * r e i| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ e, (∑ k, |m e k|) * |u i| * Real.tanh (F / 4) := by
          refine Finset.sum_lt_sum (fun e _ => ?_) ⟨e0, Finset.mem_univ _, ?_⟩
          · by_cases he : ∃ k, m e k ≠ 0
            · rw [abs_mul]
              exact mul_le_mul (hce e) (hbound e he i) (abs_nonneg _) ((abs_nonneg _).trans (hce e))
            · push Not at he
              simp [c, he]
          · rw [abs_mul]
            have h6 := mul_lt_mul_of_pos_left (hstrict e0 hm0 hj0 i) (abs_pos.2 hc0)
            have h7 : 0 ≤ Real.tanh (F / 4) := (abs_nonneg _).trans (hbound e0 hm0 i)
            exact h6.trans_le (mul_le_mul_of_nonneg_right (hce e0) h7)
      _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  exact lt_of_mul_lt_mul_right (by linarith) hui.le

/-- **Theorem 1, strict form.** At a zero growth rate at finite wavenumber, `M > 1` and
`F > 2 ln [(M + 1) / (M - 1)]`. -/
theorem minimum_drive_strict (N : Net (Option n) ι) (κ : n → ℝ) (hκ : ∀ i, 0 < κ i)
    (hst : ∀ i, N.inflow N.j (some i) = 0) (m : ι → n → ℝ) (u : n → ℝ) (hu0 : u ≠ 0)
    (hu : ∀ i, κ i * u i
      = N.inflow (fun e => N.lin (ext0 u) e + N.j e * ∑ k, m e k * u k) (some i))
    (F : ℝ) (hF : ∀ e, (∃ k, m e k ≠ 0) → (withDiffusion N κ hκ).CycleForceLE (Sum.inl e) F) :
    1 < (∑ e, ∑ k, |m e k|) ∧
      2 * Real.log (((∑ e, ∑ k, |m e k|) + 1) / ((∑ e, ∑ k, |m e k|) - 1)) < F :=
  strict_threshold (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (onset_bound_strict N κ hκ hst m u hu0 hu F hF)

end onset

namespace Conversions2

variable {R : Type*} [Fintype R] (C : Conversions2 R)

/-- **Theorem 2 at the threshold.** The total order may satisfy `M(a_A, a_B) tanh (F_c / 4) ≤ 1`
if this holds at every positive composition. The exchange rate vanishes at `a_A = astar`, and
`harm` states that a flux without divergence belongs to a uniform activity (connected domain). -/
theorem one_exchanged_le [Nonempty R] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    (a b divA divB : Ω → ℝ) (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ P, 0 < a P) (hb0 : ∀ P, 0 < b P) (W : ℝ → ℝ → ℝ) (astar : ℝ)
    (hW0 : ∀ y, 0 < y → W astar y = 0)
    (hW1 : ∀ x y, 0 < x → 0 < y → x < astar → 0 < W x y)
    (hW2 : ∀ x y, 0 < x → 0 < y → astar < x → W x y < 0)
    (statA : ∀ P, divA P + C.rate (a P) (b P) + W (a P) (b P) = 0)
    (statB : ∀ P, divB P - C.rate (a P) (b P) = 0)
    (maxA : ∀ P, (∀ Q, a Q ≤ a P) → divA P ≤ 0) (minA : ∀ P, (∀ Q, a P ≤ a Q) → 0 ≤ divA P)
    (maxB : ∀ P, (∀ Q, b Q ≤ b P) → divB P ≤ 0) (minB : ∀ P, (∀ Q, b P ≤ b Q) → 0 ≤ divB P)
    (constA : (∀ P Q, a P = a Q) → ∀ P, divA P = 0)
    (harm : (∀ P, divB P = 0) → ∀ P Q, b P = b Q)
    {F : ℝ} (hF : 0 ≤ F)
    (haff : ∀ e, C.Cat e → ∀ e', |Real.log ((C.q e * C.p e') / (C.p e * C.q e'))| ≤ F)
    (hMF : ∀ x y, 0 < x → 0 < y →
      (∑ e, (|C.mA e x y| + |C.mB e x y|)) * Real.tanh (F / 4) ≤ 1) :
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
  -- total fluxes and shares
  set I : R → ℝ → ℝ → ℝ := fun e x y => C.g e x y * (C.q e * y) with hI
  set O : R → ℝ → ℝ → ℝ := fun e x y => C.g e x y * (C.p e * x) with hO
  have pI : ∀ e x y, 0 < x → 0 < y → 0 < I e x y := fun e x y hx hy =>
    mul_pos (C.g_pos e x y hx hy) (mul_pos (C.q_pos e) hy)
  have pO : ∀ e x y, 0 < x → 0 < y → 0 < O e x y := fun e x y hx hy =>
    mul_pos (C.g_pos e x y hx hy) (mul_pos (C.p_pos e) hx)
  have sI : ∀ x y, 0 < x → 0 < y → 0 < ∑ e, I e x y := fun x y hx hy =>
    Finset.sum_pos (fun e _ => pI e x y hx hy) Finset.univ_nonempty
  have sO : ∀ x y, 0 < x → 0 < y → 0 < ∑ e, O e x y := fun x y hx hy =>
    Finset.sum_pos (fun e _ => pO e x y hx hy) Finset.univ_nonempty
  have hrate : ∀ x y, C.rate x y = ∑ e, I e x y - ∑ e, O e x y := by
    intro x y; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by
      simp only [hI, hO]; ring
  have small : ∀ x y, 0 < x → 0 < y → ∀ m : R → ℝ, (∀ e, m e ≠ 0 → C.Cat e) →
      (∑ e, |m e|) ≤ ∑ e, (|C.mA e x y| + |C.mB e x y|) →
      |∑ e, m e * (I e x y / (∑ e, I e x y) - O e x y / ∑ e, O e x y)| ≤ 1 := by
    intro x y hx hy m hm hmM
    have a1 := sI x y hx hy; have a2 := sO x y hx hy
    have hsh : ∀ e, C.Cat e → |I e x y / (∑ e, I e x y) - O e x y / ∑ e, O e x y| * (z + 1)
        ≤ (z - 1) * 1 := by
      intro e he
      refine single_share (I := fun e => I e x y / ∑ e, I e x y)
        (O := fun e => O e x y / ∑ e, O e x y)
        (fun e => (div_pos (pI e x y hx hy) a1).le) (fun e => (div_pos (pO e x y hx hy) a2).le)
        one_pos (by rw [← Finset.sum_div, div_self a1.ne']) (by rw [← Finset.sum_div, div_self a2.ne'])
        hz e (fun e' => ?_) (fun e' => ?_)
      · have := mul_le_mul_of_nonneg_left (h1 e he e')
          (mul_pos (mul_pos (C.g_pos e x y hx hy) (C.g_pos e' x y hx hy)) (mul_pos hx hy)).le
        have h3 : I e x y * O e' x y ≤ z ^ 2 * (I e' x y * O e x y) := by
          simp only [hI, hO]; linarith
        have h4 := div_le_div_of_nonneg_right h3 (mul_pos a1 a2).le
        calc _ = I e x y * O e' x y / ((∑ e, I e x y) * ∑ e, O e x y) := by rw [div_mul_div_comm]
          _ ≤ _ := h4
          _ = _ := by rw [div_mul_div_comm]; ring
      · have := mul_le_mul_of_nonneg_left (h2 e he e')
          (mul_pos (mul_pos (C.g_pos e x y hx hy) (C.g_pos e' x y hx hy)) (mul_pos hx hy)).le
        have h3 : O e x y * I e' x y ≤ z ^ 2 * (O e' x y * I e x y) := by
          simp only [hI, hO]; linarith
        have h4 := div_le_div_of_nonneg_right h3 (mul_pos a2 a1).le
        calc _ = O e x y * I e' x y / ((∑ e, O e x y) * ∑ e, I e x y) := by rw [div_mul_div_comm]
          _ ≤ _ := h4
          _ = _ := by rw [div_mul_div_comm]; ring
    have hsum : |∑ e, m e * (I e x y / (∑ e, I e x y) - O e x y / ∑ e, O e x y)| * (z + 1)
        ≤ (∑ e, |m e|) * (z - 1) := by
      calc _ ≤ (∑ e, |m e * (I e x y / (∑ e, I e x y) - O e x y / ∑ e, O e x y)|) * (z + 1) :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by linarith)
        _ = ∑ e, |m e| * (|I e x y / (∑ e, I e x y) - O e x y / ∑ e, O e x y| * (z + 1)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun e _ => by rw [abs_mul, mul_assoc]
        _ ≤ ∑ e, |m e| * (z - 1) := by
            refine Finset.sum_le_sum fun e _ => ?_
            by_cases he : m e = 0
            · simp [he]
            · have := hsh e (hm e he)
              rw [mul_one] at this
              exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have h3 := mul_le_mul_of_nonneg_right hmM (sub_nonneg.2 hz)
    have h4 := below_le_iff.1 (hMF x y hx hy)
    refine le_of_mul_le_mul_right (a := z + 1) ?_ (by linarith)
    linarith
  -- the ratio of influx and efflux is monotonic in both activities
  have dIA : ∀ e x y, 0 < x → 0 < y → HasDerivAt (fun s => I e s y) (C.mA e x y * I e x y / x) x :=
    fun e x y hx hy => ((C.derivA e x y hx hy).mul_const _).congr_deriv (by simp only [hI]; ring)
  have dOA : ∀ e x y, 0 < x → 0 < y →
      HasDerivAt (fun s => O e s y) ((C.mA e x y + 1) * O e x y / x) x := fun e x y hx hy =>
    ((C.derivA e x y hx hy).mul ((hasDerivAt_id x).const_mul (C.p e))).congr_deriv (by
      simp only [hO, id]; field_simp)
  have dIB : ∀ e x y, 0 < x → 0 < y →
      HasDerivAt (fun s => I e x s) ((C.mB e x y + 1) * I e x y / y) y := fun e x y hx hy =>
    ((C.derivB e x y hx hy).mul ((hasDerivAt_id y).const_mul (C.q e))).congr_deriv (by
      simp only [hI, id]; field_simp)
  have dOB : ∀ e x y, 0 < x → 0 < y → HasDerivAt (fun s => O e x s) (C.mB e x y * O e x y / y) y :=
    fun e x y hx hy => ((C.derivB e x y hx hy).mul_const _).congr_deriv (by simp only [hO]; ring)
  have expand : ∀ x y, 0 < x → 0 < y → ∀ m : R → ℝ,
      ∑ e, m e * (I e x y / (∑ e, I e x y) - O e x y / ∑ e, O e x y)
      = ((∑ e, m e * I e x y) * (∑ e, O e x y) - (∑ e, I e x y) * ∑ e, m e * O e x y)
        / ((∑ e, I e x y) * ∑ e, O e x y) := by
    intro x y hx hy m
    rw [← div_sub_div _ _ (sI x y hx hy).ne' (sO x y hx hy).ne', Finset.sum_div, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have antiA : ∀ x x' y, 0 < x → 0 < y → x ≤ x' →
      (∑ e, I e x' y) / (∑ e, O e x' y) ≤ (∑ e, I e x y) / ∑ e, O e x y := by
    intro x x' y hx hy hxx
    have hd : ∀ s, 0 < s → HasDerivAt (fun s => (∑ e, I e s y) / ∑ e, O e s y)
        (((∑ e, C.mA e s y * I e s y / s) * (∑ e, O e s y)
          - (∑ e, I e s y) * ∑ e, (C.mA e s y + 1) * O e s y / s) / (∑ e, O e s y) ^ 2) s :=
      fun s hs => (HasDerivAt.fun_sum fun e _ => dIA e s y hs hy).div
        (HasDerivAt.fun_sum fun e _ => dOA e s y hs hy) (sO s y hs hy).ne'
    have hneg : ∀ s, 0 < s → ((∑ e, C.mA e s y * I e s y / s) * (∑ e, O e s y)
          - (∑ e, I e s y) * ∑ e, (C.mA e s y + 1) * O e s y / s) ≤ 0 := by
      intro s hs
      have h3 := (abs_le.1 (small s y hs hy (fun e => C.mA e s y)
        (fun e he => ⟨s, y, hs, hy, Or.inl he⟩)
        (Finset.sum_le_sum fun e _ => by linarith [abs_nonneg (C.mB e s y)]))).2
      rw [expand s y hs hy, div_le_one (mul_pos (sI s y hs hy) (sO s y hs hy))] at h3
      have h5 : ∑ e, (C.mA e s y + 1) * O e s y / s
          = ((∑ e, C.mA e s y * O e s y) + ∑ e, O e s y) / s := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h5, ← Finset.sum_div]
      have h6 : (∑ e, C.mA e s y * I e s y) / s * (∑ e, O e s y)
          - (∑ e, I e s y) * (((∑ e, C.mA e s y * O e s y) + ∑ e, O e s y) / s)
          = ((∑ e, C.mA e s y * I e s y) * (∑ e, O e s y)
            - (∑ e, I e s y) * (∑ e, C.mA e s y * O e s y)
            - (∑ e, I e s y) * ∑ e, O e s y) / s := by ring
      rw [h6]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    have hanti : AntitoneOn (fun s => (∑ e, I e s y) / ∑ e, O e s y) (Icc x x') := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s hs => (hd s (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Icc] at hs
        exact (hd s (hx.trans hs.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        rw [(hd s (hx.trans hs.1)).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (hneg s (hx.trans hs.1)) (sq_nonneg _)
    exact hanti ⟨le_refl _, hxx⟩ ⟨hxx, le_refl _⟩ hxx
  have monoB : ∀ x y y', 0 < x → 0 < y → y ≤ y' →
      (∑ e, I e x y) / (∑ e, O e x y) ≤ (∑ e, I e x y') / ∑ e, O e x y' := by
    intro x y y' hx hy hyy
    have hd : ∀ s, 0 < s → HasDerivAt (fun s => (∑ e, I e x s) / ∑ e, O e x s)
        (((∑ e, (C.mB e x s + 1) * I e x s / s) * (∑ e, O e x s)
          - (∑ e, I e x s) * ∑ e, C.mB e x s * O e x s / s) / (∑ e, O e x s) ^ 2) s :=
      fun s hs => (HasDerivAt.fun_sum fun e _ => dIB e x s hx hs).div
        (HasDerivAt.fun_sum fun e _ => dOB e x s hx hs) (sO x s hx hs).ne'
    have hnn : ∀ s, 0 < s → 0 ≤ ((∑ e, (C.mB e x s + 1) * I e x s / s) * (∑ e, O e x s)
          - (∑ e, I e x s) * ∑ e, C.mB e x s * O e x s / s) := by
      intro s hs
      have h3 := (abs_le.1 (small x s hx hs (fun e => C.mB e x s)
        (fun e he => ⟨x, s, hx, hs, Or.inr he⟩)
        (Finset.sum_le_sum fun e _ => by linarith [abs_nonneg (C.mA e x s)]))).1
      rw [expand x s hx hs, le_div_iff₀ (mul_pos (sI x s hx hs) (sO x s hx hs))] at h3
      have h5 : ∑ e, (C.mB e x s + 1) * I e x s / s
          = ((∑ e, C.mB e x s * I e x s) + ∑ e, I e x s) / s := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h5, ← Finset.sum_div]
      have h6 : ((∑ e, C.mB e x s * I e x s) + ∑ e, I e x s) / s * (∑ e, O e x s)
          - (∑ e, I e x s) * ((∑ e, C.mB e x s * O e x s) / s)
          = ((∑ e, C.mB e x s * I e x s) * (∑ e, O e x s)
            - (∑ e, I e x s) * (∑ e, C.mB e x s * O e x s)
            + (∑ e, I e x s) * ∑ e, O e x s) / s := by ring
      rw [h6]
      exact div_nonneg (by linarith) hs.le
    have hm : MonotoneOn (fun s => (∑ e, I e x s) / ∑ e, O e x s) (Icc y y') := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s hs => (hd s (hy.trans_le hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Icc] at hs
        exact (hd s (hy.trans hs.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        rw [(hd s (hy.trans hs.1)).deriv]
        exact div_nonneg (hnn s (hy.trans hs.1)) (sq_nonneg _)
    exact hm ⟨le_refl _, hyy⟩ ⟨hyy, le_refl _⟩ hyy
  have posiff : ∀ x y, 0 < x → 0 < y →
      (0 < C.rate x y ↔ 1 < (∑ e, I e x y) / ∑ e, O e x y) := fun x y hx hy => by
    rw [hrate, lt_div_iff₀ (sO x y hx hy), one_mul, sub_pos]
  have negiff : ∀ x y, 0 < x → 0 < y →
      (C.rate x y < 0 ↔ (∑ e, I e x y) / (∑ e, O e x y) < 1) := fun x y hx hy => by
    rw [hrate, div_lt_one (sO x y hx hy), sub_neg]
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
    have h5 := ((posiff _ _ (ha0 PM) (hb0 PM)).1 h4).trans_le
      (monoB _ _ _ (ha0 PM) (hb0 PM) (hQM' PM))
    have h6 := (posiff _ _ (ha0 QM) (hb0 QM)).2
      (h5.trans_le (antiA _ _ _ (ha0 QM) (hb0 QM) (hPM' QM)))
    linarith
  have hge : astar ≤ a Pm := by
    by_contra hcon
    push Not at hcon
    have h3 := hW1 _ _ (ha0 Pm) (hb0 Pm) hcon
    have h4 : C.rate (a Pm) (b Pm) < 0 := by linarith [statA Pm, minA Pm hPm']
    have h5 := (monoB _ _ _ (ha0 Pm) (hb0 Qm) (hQm' Pm)).trans_lt
      ((negiff _ _ (ha0 Pm) (hb0 Pm)).1 h4)
    have h6 := (negiff _ _ (ha0 Qm) (hb0 Qm)).2
      ((antiA _ _ _ (ha0 Pm) (hb0 Qm) (hPm' Qm)).trans_lt h5)
    linarith
  have hconst : ∀ P, a P = astar := fun P =>
    le_antisymm ((hPM' P).trans hle) (hge.trans (hPm' P))
  have hB : ∀ P, divB P = 0 := by
    intro P
    have h3 := constA (fun P Q => by rw [hconst, hconst]) P
    have h4 := statA P
    have h5 := statB P
    have h6 : W (a P) (b P) = 0 := by rw [hconst P]; exact hW0 _ (hb0 P)
    linarith
  exact ⟨b PM, fun P => ⟨hconst P, harm hB P PM⟩⟩

end Conversions2
end TuringDrive
