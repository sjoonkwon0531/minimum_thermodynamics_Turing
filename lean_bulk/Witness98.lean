import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace Witness98
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
def z : ℝ := 714946506735257363696987910946294612746531338359 / 10^49
def b : ℝ := 922215469631479052114178535018478304950344696792 / 10^48
def v : ℝ := 761989492578053724812193954650518484876081288807 / 10^48
def E : ℝ := 24975895628249499452332586 / 10^24
def P := 6/5+z
def g := (z+1/10)^2/z
def L := b*(P-v)/g
def S := (1-v)*(L-v)/((1-b)*(L-b))
def j := (E-S)*(b-v/S)/(E-1)
def r := j*S/(E-S)
def f := b-j-r
def w := v-r
def η := (2*j-P)/(b-v)

theorem positive :
    0 < z ∧ z < 1 ∧ b < 1 ∧ v < b ∧ b < L ∧ P-1 < L ∧
    0 < j ∧ 0 < r ∧ 0 < f ∧ 0 < w ∧ P/2 < j ∧ 1 < S ∧ S < E := by
  norm_num [z,b,v,E,P,g,L,S,j,r,f,w]

theorem returns :
    (j+r)*w = E*r*f ∧ (j+r)*S = E*r ∧ S*f = w := by
  norm_num [z,b,v,E,P,g,L,S,j,r,f,w]

theorem refutation :
    (2-η)*j-η*(f-w)=P ∧ b*(P-v)/L=g ∧ 1 < 2-η ∧ 2-η < 49/25 := by
  norm_num [z,b,v,E,P,g,L,S,j,r,f,w,η]
end
end Witness98
