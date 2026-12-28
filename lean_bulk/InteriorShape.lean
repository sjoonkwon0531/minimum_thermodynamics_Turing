import Local
import Transport

namespace Interior
open Filter Topology
set_option maxHeartbeats 4500000

-- Reciprocal chart: all coefficients become strictly positive after negation.
def revNeg (t : ℝ) : ℝ :=
  (((((((2304*t + 283680)*t + 15147000)*t + 448070250)*t + 7889975625)*t +
   82879350000)*t + 486851968750)*t + 1302467968750)*t + 567151953125

theorem reflectZ (z t : ℝ) (h : z*(t+15)=1) :
    critical z = -z^8 * revNeg t := by
  have a : z*t = 1-15*z := by linarith
  have b : z^8 * revNeg t =
      2304*(z*t)^8 + 283680*z*(z*t)^7 + 15147000*z^2*(z*t)^6 +
      448070250*z^3*(z*t)^5 + 7889975625*z^4*(z*t)^4 +
      82879350000*z^5*(z*t)^3 + 486851968750*z^6*(z*t)^2 +
      1302467968750*z^7*(z*t) + 567151953125*z^8 := by unfold revNeg; ring
  rw [neg_mul,b,a]
  unfold critical
  ring

theorem positiveBranch {z : ℝ} (hz : 0 < z) (h : critical z = 0) : 1/15 < z := by
  by_contra! he
  have w : 0 ≤ 1/z-15 := by
    apply sub_nonneg.mpr
    rw [le_div_iff₀ hz]
    linarith
  have m : z*(1/z-15+15)=1 := by rw [sub_add_cancel,one_div,mul_inv_cancel₀ hz.ne']
  have a : 0 < revNeg (1/z-15) := by unfold revNeg; positivity
  have b := mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hz 8)) a
  rw [← reflectZ z _ m,h] at b
  exact lt_irrefl _ b

theorem oneShape {z u y v : ℝ} (hz : 0 < z) (hy : 0 < y)
    (a : stationZ z u=0) (b : stationU z u=0)
    (c : stationZ y v=0) (d : stationU y v=0) : z=y ∧ u=v := by
  have p := relation hz a b
  have q := relation hy c d
  have r := eliminate hz a p
  have s := eliminate hy c q
  have t := uniqueRatio (positiveBranch hz r).le (positiveBranch hy s).le r s
  subst y
  exact ⟨rfl, mul_left_cancel₀ (nzrA r) (by linarith)⟩

theorem minimumAndTransport {z u E : ℝ} (hz : 0 < z) (hu : 1 < 2*u)
    (hd : den z u ≠ 0) (hv : E = num z u / den z u) (hE : 24 ≤ E)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), E ≤ num (z+t) u / den (z+t) u ∧
      E ≤ num z (u+t) / den z (u+t)) :
    (cost E=0 ∧ lo<E ∧ E<hi) ∧ (leftR<1/z ∧ 1/z<rightR) ∧
    (∀ y v, 0<y → stationZ y v=0 → stationU y v=0 → z=y ∧ u=v) := by
  have a := localToRoot hz hu hd hv hE hm
  rw [hv] at hm
  have f := minimumZ hz hu hd (hm.mono fun _ h => h.1)
  have g := minimumU hz hu hd (hm.mono fun _ h => h.2)
  have p := eliminate hz f (relation hz f g)
  exact ⟨a,bracket (positiveBranch hz p).le p, fun _ _ hy => oneShape hz hy f g⟩

end Interior
