import Rigidity
namespace Transfer
set_option maxHeartbeats 2000000

-- Same aggregate fluxes, order split across two signed scalar sensitivities.
theorem gain (b V j t : ℝ) :
    (2-t)*(j+t*(b-V)/2)-t*(b-V-(j+t*(b-V)/2))=2*j := by ring

theorem signedOrder {t : ℝ} (h : 0 ≤ t) (g : t ≤ 2) :
    |2-t| + |-t|=2 := by rw [abs_neg, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr g)]; ring

theorem price {k s j J E F : ℝ} (h : (k-j)*E=s*k-j)
    (g : (k-J)*F=s*k-J) : (F-E)*(k-j)*(k-J)=k*(s-1)*(J-j) := by
  linear_combination (k-j)*g - (k-J)*h

-- A graph-independent implication from the two aggregated cycle bounds to
-- a projected cost bound. All signs and the slack bound are explicit.
theorem projected {E j r b V s S L L₀ D W Z G C P : ℝ}
    (he : 1 < E) (hr : 0 < j+r) (hs : s*(j+r)=E*r)
    (hu : s < E) (hp : 0 < s) (hS : 0 < S) (hn : 0 ≤ Z)
    (hz : Z*S^2=E*V) (hw : (E-1)*W=b-Z)
    (hg : (E-1)*S*G=(E-S)*(b*S-V))
    (hb : 0 < 1-b) (hl : b < L₀) (hl' : b < L)
    (h₀ : (1-b)*S*(L₀-b)=(1-V)*(L₀-V))
    (hd : (1-b)*D*(L₀-b)^2=(1-V)*(b-V))
    (hpar : (j+r)*(V-r) ≤ E*r*(b-j-r))
    (htri : (1-V)*(L-V) ≤ (1-b)*s*(L-b))
    (w : 0 < W) (d : 0 < D) (lg : L-L₀ ≤ C*(2*j-P))
    (hc : 2*W*D*C < 1) (hj : P ≤ 2*j) :
    P ≤ 2*G ∧ (2*G ≤ P → 2*j=P ∧ L=L₀ ∧ s=S ∧ V-r=s*(b-j-r)) := by
  have a := ReturnCone.capacity hs hu (ReturnCone.parallel hr hs hpar)
  have t := ReturnCone.triangle hb hl htri h₀ hd
  have g := ReturnCone.support he hp hS hn hz hw hg a
  have f := ReturnCone.chain w.le hl' d.le g t
  have u := ReturnCone.excess w.le d.le lg f
  refine ⟨by linarith [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hj)], ?_⟩
  intro eq
  have v := nonneg_of_mul_nonneg_left
    (le_trans (mul_nonneg d.le (sq_nonneg (L-L₀))) t) (sub_pos.mpr hl')
  obtain ⟨x,y,z,q⟩ := ReturnCone.equality w d lg hc hj eq f g v
  refine ⟨x,z,q,ReturnCone.residual hu hs ?_⟩
  rw [q,← y]
  exact hg

-- Projection from a direct bound on the two raw return legs to the scaled ratio.
theorem rawTriangle {j r E b V L s : ℝ} (hr : 0 < j+r)
    (hs : s*(j+r)=E*r)
    (ht : (j+r)*(1-V)*(L-V) ≤ E*r*(1-b)*(L-b)) :
    (1-V)*(L-V) ≤ (1-b)*s*(L-b) := by
  rw [← hs] at ht
  apply le_of_mul_le_mul_left _ hr
  linarith

end Transfer
