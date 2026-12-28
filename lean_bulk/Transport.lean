import Exact
namespace Interior
set_option maxHeartbeats 2000000
def change (z : ℝ) : ℝ :=
  z*(z*(z*(z*(z*(z*(z*(10251562500*z + 1120837500000) + 2798448750000) + 1774209825000) + 16675318125) + 8506505250) + 6530220900) + 575992470) - 1451909


theorem rescale (x : ℝ) : 6561 * critical (x+1/15) = change x := by
  unfold critical change
  ring

theorem ordered {z w : ℝ} (hz : 1/15 ≤ z) (h : z < w) : critical z < critical w := by
  have hx : 0 ≤ z-1/15 := sub_nonneg.mpr hz
  have hxy : z-1/15 < w-1/15 := by linarith
  have hy : 0 ≤ w-1/15 := le_trans hx hxy.le
  have e : change (z-1/15) < change (w-1/15) := by unfold change; gcongr
  rw [← rescale, ← rescale,sub_add_cancel,sub_add_cancel] at e
  linarith

theorem uniqueRatio {z w : ℝ} (hz : 1/15 ≤ z) (hw : 1/15 ≤ w)
    (p : critical z = 0) (q : critical w = 0) : z=w := by
  rcases lt_trichotomy z w with h|h|h
  · linarith [ordered hz h]
  · exact h
  · linarith [ordered hw h]

noncomputable def leftR : ℝ := 144678071035852941108 / 10^19
noncomputable def rightR : ℝ := 144678071035852941109 / 10^19

theorem bracket {z : ℝ} (hz : 1/15 ≤ z) (h : critical z = 0) :
    leftR < 1/z ∧ 1/z < rightR := by
  have a : 1/15 ≤ 1/rightR ∧ 1/15 ≤ 1/leftR ∧ 0 < leftR ∧ 0 < rightR ∧
      critical (1/rightR) < 0 ∧ 0 < critical (1/leftR) := by
    norm_num [leftR,rightR,critical]
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := a
  have m : 1/rightR < z := by
    rcases lt_trichotomy (1/rightR) z with g|g|g
    · exact g
    · rw [g] at he; linarith
    · linarith [ordered hz g]
  have n : z < 1/leftR := by
    rcases lt_trichotomy z (1/leftR) with g|g|g
    · exact g
    · rw [← g] at hf; linarith
    · linarith [ordered hb g]
  have hp : 0 < z := by linarith
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  rw [div_lt_iff₀ hd] at m
  rw [lt_div_iff₀ hc] at n
  constructor <;> linarith

theorem gainSlack {j P G d C K : ℝ} (hj : 0 ≤ 2*j-P)
    (hK : 0 ≤ K) (hd : d ≤ C*(2*j-P))
    (hg : j ≤ G+K*max 0 d) (hc : 0 ≤ C) :
    (1-2*K*C)*(2*j-P) ≤ 2*G-P := by
  have a := max_le (mul_nonneg hc hj) hd
  linarith [mul_le_mul_of_nonneg_left a hK]

end Interior
