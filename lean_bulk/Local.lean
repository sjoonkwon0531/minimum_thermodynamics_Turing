import Exact
namespace Interior
open Filter Topology
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem twoSided {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t*f t) : f 0 = 0 := by
  have a : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
    hf.continuousAt.mono_left nhdsWithin_le_nhds
  have b : Tendsto f (𝓝[<] (0:ℝ)) (𝓝 (f 0)) :=
    hf.continuousAt.mono_left nhdsWithin_le_nhds
  apply le_antisymm
  · apply le_of_tendsto b
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with t ht ht'
    by_contra! hn
    exact (not_lt_of_ge ht) (mul_neg_of_neg_of_pos (show t < 0 from ht') hn)
  · apply ge_of_tendsto a
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with t ht ht'
    exact nonneg_of_mul_nonneg_right ht (show 0 < t from ht')

theorem cross {n d : ℝ → ℝ} (hd : Continuous d) (h0 : d 0 ≠ 0)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), n 0/d 0 ≤ n t/d t) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ n t*d 0 - n 0*d t := by
  have ht : Continuous (fun t => d t * d 0) := hd.mul continuous_const
  filter_upwards [hm, ht.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr h0))] with t h h'
  have p : 0 < d t*d 0 := h'
  have r := sub_nonneg.mpr h
  rw [div_sub_div _ _ (left_ne_zero_of_mul p.ne') h0] at r
  have b := (le_div_iff₀ p).mp r
  linarith


theorem minimumZ {z u : ℝ} (hz : 0 < z) (hu : 1 < 2*u) (hd : den z u ≠ 0)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), num z u / den z u ≤ num (z+t) u / den (z+t) u) :
    stationZ z u = 0 := by
  let a := fun t : ℝ => t*(t*(t*(-2500*u^4 - 3750*u^3 + 1250*u) - 10000*u^4*z - 6000*u^4 - 15000*u^3*z - 11500*u^3 - 3750*u^2 + 5000*u*z + 3000*u + 1250) - 15000*u^4*z^2 - 18000*u^4*z - 3600*u^4 - 22500*u^3*z^2 - 34500*u^3*z - 8400*u^3 - 11250*u^2*z - 4500*u^2 + 7500*u*z^2 + 9000*u*z + 1800*u + 3750*z + 1500) - 10000*u^4*z^3 - 18000*u^4*z^2 - 7200*u^4*z - 15000*u^3*z^3 - 34500*u^3*z^2 - 16800*u^3*z - 11250*u^2*z^2 - 9000*u^2*z + 5000*u*z^3 + 9000*u*z^2 + 3600*u*z + 3750*z^2 + 3000*z
  let b := fun t : ℝ => t*(t*(t*(1250*u^3 + 2500*u^2 + 1250*u) + 5000*u^3*z + 500*u^3 + 10000*u^2*z + 2250*u^2 + 5000*u*z + 3000*u + 1250) + 7500*u^3*z^2 + 1500*u^3*z - 1200*u^3 + 15000*u^2*z^2 + 6750*u^2*z - 800*u^2 + 7500*u*z^2 + 9000*u*z + 1800*u + 3750*z + 1500) + 5000*u^3*z^3 + 1500*u^3*z^2 - 2400*u^3*z + 10000*u^2*z^3 + 6750*u^2*z^2 - 1600*u^2*z + 20*u^2 + 5000*u*z^3 + 9000*u*z^2 + 3600*u*z + 3750*z^2 + 3000*z
  have h : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ num (z+t) u*den z u - num z u*den (z+t) u := by
    simpa only [add_zero] using cross (n:=fun t => num (z+t) u) (d:=fun t => den (z+t) u) (by unfold den; fun_prop)
      (by simpa only [add_zero] using hd) (by simpa only [add_zero] using hm)
  have ha (t : ℝ) : num (z+t) u = num z u + t*a t := by unfold a num; ring
  have hb (t : ℝ) : den (z+t) u = den z u + t*b t := by unfold b den; ring
  have eq : a 0 * den z u - num z u * b 0 = 0 := by
    apply twoSided (f:=fun t => a t * den z u - num z u * b t) (by unfold a b; fun_prop)
    filter_upwards [h] with t ht
    rw [ha t,hb t] at ht
    linarith
  have h1 : 0 < u := by linarith
  have h2 : 0 < 2*u-1 := by linarith
  have hpos : 0 < 50*u^2*z*(u+1)^2*(2*u-1) := by positivity
  apply mul_left_cancel₀ hpos.ne'
  unfold a b num den at eq
  unfold stationZ
  linear_combination eq

theorem minimumU {z u : ℝ} (hz : 0 < z) (hu : 1 < 2*u) (hd : den z u ≠ 0)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), num z u / den z u ≤ num z (u+t) / den z (u+t)) :
    stationU z u = 0 := by
  let a := fun t : ℝ => t*(t*(t*(-2500*z^4 - 6000*z^3 - 3600*z^2) - 10000*u*z^4 - 24000*u*z^3 - 14400*u*z^2 - 3750*z^4 - 11500*z^3 - 8400*z^2) - 15000*u^2*z^4 - 36000*u^2*z^3 - 21600*u^2*z^2 - 11250*u*z^4 - 34500*u*z^3 - 25200*u*z^2 - 3750*z^3 - 4500*z^2) - 10000*u^3*z^4 - 24000*u^3*z^3 - 14400*u^3*z^2 - 11250*u^2*z^4 - 34500*u^2*z^3 - 25200*u^2*z^2 - 7500*u*z^3 - 9000*u*z^2 + 1250*z^4 + 3000*z^3 + 1800*z^2
  let b := fun t : ℝ => t*(t*(1250*z^4 + 500*z^3 - 1200*z^2) + 3750*u*z^4 + 1500*u*z^3 - 3600*u*z^2 + 2500*z^4 + 2250*z^3 - 800*z^2 + 20*z + 1) + 3750*u^2*z^4 + 1500*u^2*z^3 - 3600*u^2*z^2 + 5000*u*z^4 + 4500*u*z^3 - 1600*u*z^2 + 40*u*z + 2*u + 1250*z^4 + 3000*z^3 + 1800*z^2
  have h : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ num z (u+t)*den z u - num z u*den z (u+t) := by
    simpa only [add_zero] using cross (n:=fun t => num z (u+t)) (d:=fun t => den z (u+t)) (by unfold den; fun_prop)
      (by simpa only [add_zero] using hd) (by simpa only [add_zero] using hm)
  have ha (t : ℝ) : num z (u+t) = num z u + t*a t := by unfold a num; ring
  have hb (t : ℝ) : den z (u+t) = den z u + t*b t := by unfold b den; ring
  have eq : a 0 * den z u - num z u * b 0 = 0 := by
    apply twoSided (f:=fun t => a t * den z u - num z u * b t) (by unfold a b; fun_prop)
    filter_upwards [h] with t ht
    rw [ha t,hb t] at ht
    linarith
  have h1 : 0 < u := by linarith
  have h2 : 0 < 2*u-1 := by linarith
  have hpos : 0 < 50*u*z^2*(u+1)*(5*z+6) := by positivity
  apply mul_left_cancel₀ hpos.ne'
  unfold a b num den at eq
  unfold stationU
  linear_combination eq

theorem localToRoot {z u E : ℝ} (hz : 0 < z) (hu : 1 < 2*u) (hd : den z u ≠ 0)
    (hv : E = num z u / den z u) (hE : 24 ≤ E)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), E ≤ num (z+t) u / den (z+t) u ∧
      E ≤ num z (u+t) / den z (u+t)) : cost E = 0 ∧ lo < E ∧ E < hi := by
  have w := (eq_div_iff hd).mp hv
  rw [hv] at hm
  exact stationaryIsolation hz hE (minimumZ hz hu hd (hm.mono fun _ h => h.1))
    (minimumU hz hu hd (hm.mono fun _ h => h.2)) w.symm

end Interior
