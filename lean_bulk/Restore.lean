import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Restore
open Finset
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem kernel (v : ι → Fin n → ℝ) (q : ι → ℝ) (h : n < Fintype.card ι) :
    ∃ d : ι → ℝ, (∑ i, d i • v i) = 0 ∧ 0 ≤ ∑ i, d i*q i ∧ ∃ i, d i ≠ 0 := by
  classical
  have neg : ¬LinearIndependent ℝ v := by
    intro hv
    have r := hv.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at r
    exact (not_lt_of_ge r) h
  rw [Fintype.linearIndependent_iff] at neg
  push_neg at neg
  obtain ⟨g,hg,i,hi⟩ := neg
  by_cases e : 0 ≤ ∑ j, g j*q j
  · exact ⟨g,hg,e,i,hi⟩
  · refine ⟨fun j => -g j,?_,?_,i,neg_ne_zero.mpr hi⟩
    · simp only [neg_smul,sum_neg_distrib,hg,neg_zero]
    · simp only [neg_mul,sum_neg_distrib]
      linarith

theorem exactOrder (v : ι → Fin n → ℝ) (q w : ι → ℝ) (h : n < Fintype.card ι)
    {M : ℝ} (hw : (∑ i, |w i|) ≤ M) :
    ∃ u : ι → ℝ, (∑ i, u i • v i) = (∑ i, w i • v i) ∧
      (∑ i, w i*q i) ≤ (∑ i, u i*q i) ∧ (∑ i, |u i|) = M := by
  classical
  obtain ⟨d,hd,hq,i,hi⟩ := kernel v q h
  have hm : 0 ≤ M := le_trans (sum_nonneg fun j _ => abs_nonneg (w j)) hw
  let T := (M+|w i|)/|d i|
  have ht : 0 ≤ T := div_nonneg (add_nonneg hm (abs_nonneg _)) (abs_nonneg _)
  let f := fun t : ℝ => ∑ j, |w j + t*d j|
  have hf : Continuous f := by
    apply continuous_finset_sum
    intro j _
    exact (continuous_const.add (continuous_id.mul continuous_const)).abs
  have hu : M ≤ f T := by
    apply le_trans _ (single_le_sum (f := fun j => |w j + T*d j|) (fun j _ => abs_nonneg _) (mem_univ i))
    have ha : |T*d i| = M+|w i| := by
      rw [abs_mul,abs_of_nonneg ht]
      exact div_mul_cancel₀ _ (abs_pos.mpr hi).ne'
    have hb := abs_sub ((w i + T*d i)) (w i)
    rw [add_sub_cancel_left,ha] at hb
    linarith
  have hw0 : f 0 ≤ M := by simpa [f] using hw
  obtain ⟨t,ht',hval⟩ := intermediate_value_Icc ht hf.continuousOn
    (show M ∈ Set.Icc (f 0) (f T) from ⟨hw0,hu⟩)
  refine ⟨fun j => w j+t*d j,?_,?_,hval⟩
  · simp only [add_smul,mul_smul,sum_add_distrib,← smul_sum,hd,smul_zero,add_zero]
  · simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg ht'.1 hq)
end Restore
