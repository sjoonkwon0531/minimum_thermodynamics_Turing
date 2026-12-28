import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sparse
open Finset
set_option maxHeartbeats 850000
variable {ι : Type} [Fintype ι]

theorem orient {v : ι → Fin 3 → ℝ} (h : 3 < Fintype.card ι) :
    ∃ d : ι → ℝ, (∑ i, d i • v i) = 0 ∧ 0 ≤ ∑ i, d i ∧ ∃ i, 0 < d i := by
  classical
  have n : ¬LinearIndependent ℝ v := by
    intro hv
    have r := hv.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at r
    exact (not_lt_of_ge r) h
  rw [Fintype.linearIndependent_iff] at n
  push_neg at n
  obtain ⟨g,hg,i,hi⟩ := n
  by_cases e : 0 ≤ ∑ j, g j
  · refine ⟨g,hg,e,?_⟩
    by_contra! H
    have q : (∑ j, g j) < ∑ _j : ι, (0:ℝ) :=
      sum_lt_sum (fun j _ => H j) ⟨i,mem_univ _,lt_of_le_of_ne (H i) hi⟩
    simp only [sum_const_zero] at q
    exact (not_lt_of_ge e) q
  · refine ⟨fun i => -g i,?_,?_,?_⟩
    · simp only [neg_smul,sum_neg_distrib,hg,neg_zero]
    · rw [sum_neg_distrib];linarith
    · by_contra! H
      exact e (sum_nonneg fun j _ => by linarith [H j])

theorem prune {v : ι → Fin 3 → ℝ} {w : ι → ℝ} (h : 3 < Fintype.card ι)
    (hw : ∀ i, 0 < w i) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∃ j, u j = 0) ∧
      (∑ i, u i) ≤ ∑ i, w i ∧ (∑ i, u i • v i) = ∑ i, w i • v i := by
  classical
  obtain ⟨d,hd,ht,j,hj⟩ := orient (v:=v) h
  let S := univ.filter fun i => 0 < d i
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image S (fun i => w i/d i) hs
  have dk := (mem_filter.mp hk).2
  let a := w k/d k
  have ha : 0 < a := div_pos (hw k) dk
  refine ⟨fun i => w i-a*d i,?_,⟨k,?_⟩,?_,?_⟩
  · intro i
    apply sub_nonneg.mpr
    by_cases hi : 0 < d i
    · exact (le_div_iff₀ hi).mp (hmin i (mem_filter.mpr ⟨mem_univ i,hi⟩))
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hi)) (hw i).le
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ dk.ne').symm
  · rw [sum_sub_distrib,← mul_sum]
    exact sub_le_self _ (mul_nonneg ha.le ht)
  · simp only [sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hd,smul_zero,sub_zero]

omit [Fintype ι] in
theorem three (v : ι → Fin 3 → ℝ) (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) :
    ∃ (T : Finset ι) (u : ι → ℝ), T ⊆ S ∧ T.card ≤ 3 ∧ (∀ i ∈ T, 0 < u i) ∧
    (∑ i ∈ T, u i) ≤ (∑ i ∈ S, w i) ∧ (∑ i ∈ T, u i • v i) = ∑ i ∈ S, w i • v i := by
  classical
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases h : S.card ≤ 3
    · exact ⟨S,w,Subset.rfl,h,hw,le_rfl,rfl⟩
    have card : 3 < Fintype.card S := by rw [Fintype.card_coe]; exact lt_of_not_ge h
    obtain ⟨u,hu,⟨k,hk⟩,cost,eq⟩ := prune (v:=fun i : S => v i) (w:=fun i : S => w i)
      card (fun i => hw i i.property)
    let f : ι → ℝ := fun i => if hi : i ∈ S then u ⟨i,hi⟩ else 0
    have uf : ∀ i : S, f i = u i := fun i => by simp [f,i.property]
    let T := S.filter (fun i => 0 < f i)
    have ht : T ⊂ S := by
      refine ⟨filter_subset _ _,?_⟩
      intro e
      have hk' := (mem_filter.mp (e k.property)).2
      rw [uf k,hk] at hk'
      exact lt_irrefl _ hk'
    have hz : ∀ i ∈ S, i ∉ T → f i = 0 := by
      intro i hi ni
      have nn : 0 ≤ f i := by simpa [f,hi] using hu ⟨i,hi⟩
      exact le_antisymm (le_of_not_gt fun e => ni (mem_filter.mpr ⟨hi,e⟩)) nn
    have c : (∑ i ∈ T, f i) ≤ ∑ i ∈ S, w i := by
      rw [sum_subset ht.1 hz,← sum_attach S f,← sum_attach S w]
      simpa only [T,uf,attach_eq_univ] using cost
    have e : (∑ i ∈ T, f i • v i) = ∑ i ∈ S, w i • v i := by
      rw [sum_subset ht.1 (fun i hi ni => by rw [hz i hi ni,zero_smul]),
          ← sum_attach S (fun i => f i • v i),← sum_attach S (fun i => w i • v i)]
      simpa only [uf,attach_eq_univ] using eq
    obtain ⟨D,U,sub,q,pos,cc,ee⟩ := ih T ht f (fun _ hi => (mem_filter.mp hi).2)
    exact ⟨D,U,sub.trans ht.1,q,pos,cc.trans c,ee.trans e⟩
/-- Choose a return channel at least as biased as its aggregate. -/
theorem returnEdge [Nonempty ι] {F D : ι → ℝ} (_h : ∀ i, 0 < D i) :
    ∃ i, (∑ j, F j)*D i ≤ F i*(∑ j, D j) := by
  by_contra! H
  have a := Finset.sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => H i)
  rw [← sum_mul,← mul_sum] at a
  exact lt_irrefl _ a

theorem triangleCap {a b c d e f r s t w L : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ e) (hf : 0 ≤ f) (hr : 0 < r)
    (hw : 0 < w) (ht : 0 < t) (hc : 0 ≤ c)
    (h1 : c*t ≤ r*d) (h2 : e*w ≤ s*f) (cap : a*r*s ≤ L*b*t*w) :
    a*c*e ≤ L*b*d*f := by
  apply le_of_mul_le_mul_right _ (mul_pos ht hw)
  have i : c*t*(e*w) ≤ r*d*(s*f) :=
    mul_le_mul h1 h2 (mul_nonneg he hw.le) (le_trans (mul_nonneg hc ht.le) h1)
  have hd : 0 ≤ r*d := le_trans (mul_nonneg hc ht.le) h1
  by_cases Hd : 0 ≤ d
  · linarith only [mul_le_mul_of_nonneg_left i ha,
       mul_le_mul_of_nonneg_right cap (mul_nonneg Hd hf)]
  · exact False.elim (by nlinarith)

theorem compressionCost {J : ι → ℝ} {w : ι → ℝ} {j : ℝ}
    (hj : 0 < |j|) (hu : ∀ i, |J i| ≤ |j|) :
    |(∑ i, J i * w i)/j| ≤ ∑ i, |w i| := by
  rw [abs_div,div_le_iff₀ hj,Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
end Sparse
