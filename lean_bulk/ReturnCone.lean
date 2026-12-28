import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Direct projection using the two individual return inequalities. No interpolation. -/
namespace ReturnCone
set_option maxHeartbeats 1600000

theorem parallel {E j r b V s : ℝ} (hr : 0 < j+r) (hs : s*(j+r)=E*r)
    (h : (j+r)*(V-r) ≤ E*r*(b-j-r)) : V-r ≤ s*(b-j-r) := by
  rw [← hs] at h
  apply le_of_mul_le_mul_left _ hr
  linarith

theorem capacity {E j r b V s : ℝ} (hs : s*(j+r)=E*r) (he : s < E)
    (h : V-r ≤ s*(b-j-r)) :
    (E-1)*s*j ≤ (E-s)*(b*s-V) := by
  have a := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he.le)
  linarith [congrArg (fun y : ℝ => y*(s-1)) hs]

-- Exact tangent remainder, (E-1)*W=b-Z and Z=E*V/S^2.
theorem tangent {E b V G S W Z s : ℝ}
    (hs : 0 < S) (hz : Z*S^2=E*V) (hw : (E-1)*W=b-Z)
    (hg : (E-1)*S*G=(E-S)*(b*S-V)) :
    (E-1)*s*(G-W*(s-S))-(E-s)*(b*s-V)=Z*(s-S)^2 := by
  have a : (E-1)*G=E*b+V-b*S-Z*S := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination hg + hz
  linear_combination s*a - s*(s-S)*hw - hz

theorem support {E j b V G S W Z s : ℝ}
    (he : 1 < E) (hp : 0 < s) (hs : 0 < S) (hn : 0 ≤ Z)
    (hz : Z*S^2=E*V) (hw : (E-1)*W=b-Z)
    (hg : (E-1)*S*G=(E-S)*(b*S-V))
    (hc : (E-1)*s*j ≤ (E-s)*(b*s-V)) :
    j ≤ G-W*(s-S) := by
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr he) hp)
  linarith [tangent (s:=s) hs hz hw hg, mul_nonneg hn (sq_nonneg (s-S))]

-- a=1-b, c=1-V, D=c*(b-V)/(a*(L0-b)^2).
theorem triangle {a c b V L L₀ s S D : ℝ} (ha : 0 < a) (hl : b < L₀)
    (ht : c*(L-V) ≤ a*s*(L-b))
    (hs : a*S*(L₀-b)=c*(L₀-V))
    (hd : a*D*(L₀-b)^2=c*(b-V)) :
    D*(L-L₀)^2 ≤ (s-S+D*(L-L₀))*(L-b) := by
  have e : a*D*(L₀-b)=a*S-c := by
    apply mul_left_cancel₀ (sub_pos.mpr hl).ne'
    linear_combination hd - hs
  apply le_of_mul_le_mul_left _ ha
  linarith [congrArg (fun x : ℝ => x*(L-L₀)) e]

theorem chain {j G W s S L L₀ D b : ℝ} (hw : 0 ≤ W) (hl : b < L)
    (hd : 0 ≤ D) (hj : j ≤ G-W*(s-S))
    (ht : D*(L-L₀)^2 ≤ (s-S+D*(L-L₀))*(L-b)) :
    j ≤ G+W*D*(L-L₀) := by
  have a := nonneg_of_mul_nonneg_left
    (le_trans (mul_nonneg hd (sq_nonneg (L-L₀))) ht) (sub_pos.mpr hl)
  linarith [mul_nonneg hw a]

-- Contraction includes the equality case and a bound on the excess current.
theorem excess {P G j W D C L L₀ : ℝ} (hw : 0 ≤ W) (hd : 0 ≤ D)
    (hl : L-L₀ ≤ C*(2*j-P)) (hj : j ≤ G+W*D*(L-L₀)) :
    (1-2*W*D*C)*(2*j-P) ≤ 2*G-P := by
  linarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hw hd)]

theorem equality {P G j W D C L L₀ s S : ℝ} (hw : 0 < W) (hd : 0 < D)
    (hl : L-L₀ ≤ C*(2*j-P)) (hc : 2*W*D*C < 1)
    (hp : P ≤ 2*j) (hg : 2*G ≤ P)
    (hj : j ≤ G+W*D*(L-L₀)) (hs : j ≤ G-W*(s-S))
    (ht : 0 ≤ s-S+D*(L-L₀)) :
    2*j=P ∧ G=j ∧ L=L₀ ∧ s=S := by
  have e := excess hw.le hd.le hl hj
  have eq : 2*j=P := by
    by_contra h
    have a := mul_pos (sub_pos.mpr hc) (sub_pos.mpr (lt_of_le_of_ne hp (Ne.symm h)))
    linarith
  rw [eq,sub_self,mul_zero] at hl
  have a := mul_nonpos_of_nonneg_of_nonpos (mul_pos hw hd).le hl
  have l : L=L₀ := by
    by_contra h
    have m := mul_neg_of_pos_of_neg (mul_pos hw hd)
      (sub_neg.mpr (lt_of_le_of_ne (sub_nonpos.mp hl) h))
    linarith
  rw [l,sub_self,mul_zero,add_zero] at ht
  refine ⟨eq, by linarith, l, ?_⟩
  by_contra h
  have m := mul_pos hw (sub_pos.mpr (lt_of_le_of_ne (sub_nonneg.mp ht) (Ne.symm h)))
  linarith

theorem residual {E j r b V s : ℝ} (he : s < E) (hs : s*(j+r)=E*r)
    (h : (E-1)*s*j = (E-s)*(b*s-V)) : V-r = s*(b-j-r) := by
  apply mul_left_cancel₀ (sub_pos.mpr he).ne'
  linear_combination h - (s-1)*hs

end ReturnCone
