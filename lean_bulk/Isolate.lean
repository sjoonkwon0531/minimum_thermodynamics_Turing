import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Interior
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
def cost (E : ℝ) : ℝ :=
  E*(E*(E*(E*(E*(E*(E*(19199329964*E - 1078917046595) + 21282663028852) - 181569806633538) + 692050878561816) - 1724136657647859) + 3522265363531584) - 3934880180711424) + 1504591950643200

def shifted (E : ℝ) : ℝ :=
  E*(E*(E*(E*(E*(E*(E*(19199329964*E + 2607354306493) + 149671392860284) + 4695599169558846) + 86654041696818216) + 935658514998383373) + 5409202788590915304) + 12213627458879153088) - 5934483827822227968


theorem translate (x : ℝ) : cost (24+x) = shifted x := by
  unfold cost shifted
  ring

theorem increasing {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : shifted x < shifted y := by
  have hy : 0 ≤ y := le_trans hx h.le
  unfold shifted
  gcongr

noncomputable def lo : ℝ := 244071166953326723436113999414415962696604296853811 / 10^49
noncomputable def hi : ℝ := 244071166953326723436113999414415962696604296853812 / 10^49

theorem signs : 24 < lo ∧ lo < hi ∧ cost lo < 0 ∧ 0 < cost hi := by
  norm_num [lo,hi,cost]

theorem unique {x y : ℝ} (hx : 24 ≤ x) (hy : 24 ≤ y)
    (a : cost x = 0) (b : cost y = 0) : x = y := by
  have inc : ∀ u v : ℝ, 24 ≤ u → u < v → cost u < cost v := by
    intro u v hu huv
    have k := increasing (x:=u-24) (y:=v-24) (by linarith) (by linarith)
    rw [← translate,← translate,show 24+(u-24)=u by ring,show 24+(v-24)=v by ring] at k
    exact k
  rcases lt_trichotomy x y with h|h|h
  · linarith [inc x y hx h]
  · exact h
  · linarith [inc y x hy h]

theorem isolated : ∃! x : ℝ, 24 ≤ x ∧ cost x = 0 := by
  obtain ⟨a,b,c,d⟩ := signs
  have f : Continuous cost := by unfold cost; fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc b.le f.continuousOn
    (show (0:ℝ) ∈ Set.Icc (cost lo) (cost hi) from ⟨c.le,d.le⟩)
  have t := le_trans a.le hx.1
  exact ⟨x,⟨t,h⟩,fun y k => unique k.1 t k.2 h⟩

theorem bounds {x : ℝ} (hx : 24 ≤ x) (a : cost x = 0) : lo < x ∧ x < hi := by
  obtain ⟨b,c,d,e⟩ := signs
  constructor
  · by_contra! h
    have g := increasing (x:=x-24) (y:=lo-24) (by linarith) (by
      rcases h.eq_or_lt with h|h
      · rw [h] at a; linarith
      · linarith)
    rw [← translate,← translate,show 24+(x-24)=x by ring,show 24+(lo-24)=lo by ring] at g
    linarith
  · by_contra! h
    have g := increasing (x:=hi-24) (y:=x-24) (by linarith) (by
      rcases h.eq_or_lt with h|h
      · rw [← h] at a; linarith
      · linarith)
    rw [← translate,← translate,show 24+(x-24)=x by ring,show 24+(hi-24)=hi by ring] at g
    linarith
end Interior
