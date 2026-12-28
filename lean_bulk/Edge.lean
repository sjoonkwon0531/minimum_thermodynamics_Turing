import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Edge
set_option maxHeartbeats 1200000

theorem localize {w x h : ℝ} (hw : w ≤ 0.18) (hx : 0.41 ≤ x)
    (hh : 0 ≤ h) (h1 : h < 1)
    (hf : x^2*(1-h) ≤ (w-h)*((1+h)*(1-h)+h)) : h ≤ 0.02 := by
  have g : 0 ≤ 1-h := by linarith
  have step : (w-h)*((1+h)*(1-h)+h) ≤ (w-(1-2*w)*h)*(1-h) := by
    nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ 1-w+(1-h) by linarith)]
  have b := le_of_mul_le_mul_right (le_trans hf step) (show 0 < 1-h by linarith)
  nlinarith [mul_nonneg (show 0 ≤ 0.18-w by linarith) hh]

theorem highGain {w x h : ℝ} (hw : w ≤ 0.18) (hx : 0.41 ≤ x)
    (hh : 0 ≤ h) (hz : 0 < w-h) :
    1.93*(w-h) ≤ (1-h)*((1-h)*(w-h)+x^2) := by
  have e : 0 ≤ x^2-2*w-2*h+0.93 := by nlinarith
  nlinarith [mul_nonneg e hh, mul_nonneg (sq_nonneg h) hz.le]

theorem edgeRatio {j f r : ℝ} (hj : j = 1-r) (hr : r ≤ 1)
    (hf : f+j ≤ 1) : f ≤ r*(f+j) := by
  nlinarith [mul_nonneg (show 0 ≤ 1-r by linarith) (show 0 ≤ 1-(f+j) by linarith)]

theorem cycleCost {A B v r y : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hv : v ≤ 0.08) (hr : 0 ≤ r) (hr' : r ≤ 0.011)
    (hy' : y ≤ v) (hs : y = r + 0.026*(v-r)) :
    r*(A-y)*(B-y) ≤ y*(A-v)*(B-v) ∧ y-r ≤ 0.03*(v-y) := by
  have a := show 0.92 ≤ A-v by linarith
  have b := show 0.92 ≤ B-v by linarith
  have ab : A-v+B-v+(v-y) ≤ 2.3*(A-v)*(B-v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  have ar : 0 ≤ (A-v)*(B-v) := mul_nonneg (by linarith) (by linarith)
  have u : r*((A-v)+(B-v)+(v-y)) ≤ 0.026*(A-v)*(B-v) := by
    nlinarith [mul_le_mul_of_nonneg_left ab hr,mul_le_mul_of_nonneg_right hr' ar]
  have i : 0.026*(v-y) ≤ y-r := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hy'),
                   mul_le_mul_of_nonneg_right i ar]
  · linarith

theorem budget {t u v m d f h c : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (he : m+t+u+v = 2) (ha : t+v+m*d ≤ h) (hb : t+u+m*f+c ≤ 0.07)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hm : 0 ≤ m) (hh : h ≤ 0.02) :
    1.89 ≤ m ∧ d ≤ 0.011 ∧ f ≤ 0.038 := by
  have m1 : 1.89 ≤ m := by linarith [mul_nonneg hm hd,mul_nonneg hm hf]
  exact ⟨m1,by nlinarith,by nlinarith⟩

theorem projectionP {t u v d b l s p P : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hd : d ≤ 0.011) (hs : s ≤ 0.03*l)
    (h : P-p ≥ (1-d)*(t+v)-d*u-2*b*s) :
    0.98*(t+v)-0.011*u-0.06*l ≤ P-p := by
  have e : b*s ≤ 0.03*l := by
    nlinarith [mul_le_mul_of_nonneg_left hs hb]
  nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ t+v+u by linarith)]

theorem projectionN {t u v d b l s n N : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hb : 0.96 ≤ b) (hd : d ≤ 0.038) (hs : s ≤ 0.03*l)
    (h : N-n ≥ (1-d)*(t+u)-d*v+b*(l-2*s)) :
    0.96*(t+u)-0.04*v+0.86*l ≤ N-n := by
  have e : 0.86*l ≤ b*(l-2*s) := by
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ l-2*s by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ t+v+u by linarith)]

theorem crossGain {t u v l b N n g : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hb : 0.98 ≤ b) (hb' : b ≤ 1)
    (hn : 0.96*(t+u)-0.04*v+0.86*l ≤ N-n) (hg : g-b*n ≤ 4.09*t) :
    0.94*u-0.04*v+0.84*l-3.15*t ≤ b*N-g := by
  linarith only [hg, mul_le_mul_of_nonneg_left hn (show 0 ≤ b by linarith),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ 0.96*(t+u)+0.86*l by linarith),
    mul_le_mul_of_nonneg_right hb' hv,ht,hu,hl]

theorem dominance {t u v l p P g G x : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hc : 0.75 ≤ g-p-P+2*x) (hc' : g-p-P+2*x ≤ 1)
    (hz : 0.14 ≤ P-2*x) (hz' : P-2*x ≤ 0.18)
    (hp : 0.98*(t+v)-0.011*u-0.06*l ≤ P-p)
    (hg : 0.94*u-0.04*v+0.84*l-3.15*t ≤ G-g) :
    (p-2*x)*(g-p)+0.05*(t+u+v+l) ≤ (P-2*x)*(G-P) := by
  have C := show 0 ≤ g-p-P+2*x by linarith
  have Z := show 0 ≤ P-2*x by linarith
  linarith only [mul_le_mul_of_nonneg_right hp C, mul_le_mul_of_nonneg_right hg Z,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 0.98*(t+v) by linarith),
    mul_le_mul_of_nonneg_left hc' (show 0 ≤ 0.011*u+0.06*l by linarith),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ 0.94*u+0.84*l by linarith),
    mul_le_mul_of_nonneg_left hz' (show 0 ≤ 0.04*v+3.15*t by linarith), ht,hu,hv,hl]

theorem triangle (A B y x z K : ℝ) (hp : 2*(1-y) = A*(1+2*x+z))
    (hg : z*(2-3*y) = A*B*(x+z)^2) :
    (K*A*x-(2*(1-y)-A))*(K*B*x+B*z)+z*(2-3*y) = A*B*x^2*(K-1)^2 := by
  rw [hp,hg]
  ring

theorem numIdentity (h r z x : ℝ) :
    (1-r)*(z-x^2)-z*r*(1-h/2)+(1-r)*((1-h)*z+x^2) =
      z*(1-h/2)*(2-3*r) := by ring

theorem leadingSlack (e h r z : ℝ) :
    h-2*r+(2+z)*r+((1-r)*(e-h)-z*r*(1-h/2)) =
    e + r*(h-e+z*h/2) := by ring

theorem leak {t b n g : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.02) (hb : b ≤ 1)
    (hn : 0 ≤ n) (hn' : n ≤ 2) (he : g*(1-t) ≤ (b+t)*n) :
    g-b*n ≤ 4.09*t := by
  apply le_of_mul_le_mul_right _ (show 0 < 1-t by linarith)
  have e : n+b*n ≤ 4 := by nlinarith
  linarith only [he, mul_le_mul_of_nonneg_right e ht, mul_le_mul_of_nonneg_right ht' ht, ht]

theorem triangleChoice {A B g P x : ℝ} (ha : 0 < A) (_hb : 1 < B)
    (hx : 0 < x) (hp : 2*x < P)
    (hd : A*B*x^2 ≤ (P-2*x)*(g-A*B*P)) :
    ∃ D : ℝ, B ≤ D ∧ (P-2*x)*g = A*D*(P-x)^2 := by
  have pos : 0 < A*(P-x)^2 := mul_pos ha (sq_pos_of_pos (by linarith))
  refine ⟨(P-2*x)*g/(A*(P-x)^2), (le_div_iff₀ pos).mpr ?_, ?_⟩
  · linarith only [hd]
  · rw [mul_comm A (_ / _), mul_assoc, div_mul_cancel₀ _ pos.ne']

theorem ratioSlack {u r e l h : ℝ} (hr : 0 < r)
    (hl : l ≤ e-h) (hh : h = u+2*r)
    (h1 : 0.90*u ≤ l) (h2 : 1.88*r ≤ l) : h < 0.69*e := by linarith

theorem costIdentity {h r A B z x : ℝ}
    (ha : (2-h)*A = 2*(1-r))
    (hb : B*((1-h)*z+x^2)*(1-r) = (1-h/2)*(2-3*r)*z) :
    (2-h)*(A-r) = 2-(4-h)*r ∧ (2-h)*(A-1) = h-2*r ∧
    (B-1)*((1-h)*z+x^2)*(1-r) = (1-r)*(z-x^2)-z*r*(1-h/2) ∧
    (B-r)*((1-h)*z+x^2)*(1-r) =
      (1-r)*(z-x^2)-z*r*(1-h/2)+(1-r)^2*((1-h)*z+x^2) := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb]

theorem logBox {a b c d : ℝ} (ha : |a| ≤ 0.012) (hb : |b| ≤ 0.006) :
    -(0.012*|c|+0.006*|d|) ≤ a*c+b*d := by
  have h1 := mul_le_mul_of_nonneg_right ha (abs_nonneg c)
  have h2 := mul_le_mul_of_nonneg_right hb (abs_nonneg d)
  rw [← abs_mul] at h1 h2
  linarith [neg_le_abs (a*c),neg_le_abs (b*d)]

/-- From normalized group estimates to a realizable equality. A and B
are the rescaled turnovers, b and k their reciprocals. -/
theorem replace {t u v l s b k n N d f p P g x A B y : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hb : 0.98 ≤ b) (hb' : b ≤ 1) (hk : 0.96 ≤ k)
    (hd : d ≤ 0.011) (hf : f ≤ 0.038) (hs : s ≤ 0.03*l)
    (hp : P-p ≥ (1-d)*(t+v)-d*u-2*b*s)
    (hn : N-n ≥ (1-f)*(t+u)-f*v+k*(l-2*s))
    (hg : g-b*n ≤ 4.09*t)
    (hc : 0.75 ≤ g-p-P+2*x) (hc' : g-p-P+2*x ≤ 1)
    (hz : 0.14 ≤ P-2*x) (hz' : P-2*x ≤ 0.18)
    (hi : x^2 ≤ (p-2*x)*(g-p))
    (ha : 0 < A) (hB : 1 < B) (hx : 0 < x)
    (he : A*B*(b*N) = 2-3*y) :
    ∃ D : ℝ, B ≤ D ∧ (P-2*x)*(2-3*y) = A*D*(P-x)^2 := by
  have U := projectionP ht hu hv hl (by linarith : 0 ≤ b) hb' hd hs hp
  have V := projectionN ht hu hv hl hk hf hs hn
  have W := crossGain ht hu hv hl hb hb' V hg
  have I := dominance ht hu hv hl hc hc' hz hz' U W
  have J : x^2 ≤ (P-2*x)*(b*N-P) := by linarith
  apply triangleChoice ha hB hx (by linarith)
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left J (mul_pos ha (show 0 < B by linarith)).le]

/-- A common cycle cap controls both gross return routes. -/
theorem returnCost {E r D a m y d u v : ℝ} (hm : 0 ≤ m)
    (he : 0 ≤ E) (hr : 0 ≤ r) (hd : 0 ≤ D+a) (hbudget : m*(D+a+r) ≤ d)
    (hp : y*u ≤ E*r*D) (ht : y*v ≤ E*r*a) :
    4*m^2*y*(u+v) ≤ d^2*E := by
  have i : y*(u+v) ≤ E*r*(D+a) := by linarith
  have j : 4*m^2*r*(D+a) ≤ d^2 := by
    have h0 := mul_nonneg hm (show 0 ≤ D+a+r by linarith)
    have h1 : (m*(D+a+r))^2 ≤ d^2 := by nlinarith
    linarith only [h1,sq_nonneg (m*(D+a-r))]
  linarith only [mul_le_mul_of_nonneg_right j he,
    mul_le_mul_of_nonneg_left i (show 0 ≤ 4*m^2 by positivity)]

theorem splitReturn (G v : ℝ) :
    (2-v-G)+G*(1-v)^2 - (2*G-1)^2*(2-v-G) =
    G*(v-(3-2*G))^2 := by ring

theorem noSplit (G v : ℝ) :
    ((2-v-G)+G*(1-v)^2)*(2-G) - 2*(2-v-G) =
    G*v*(2*G-3+v*(2-G)) := by ring

theorem smallerOrder (G m : ℝ) :
    4*m^3-27*G^2*(m-G) = (m+3*G)*(2*m-3*G)^2 := by ring

theorem endpointOrder {G m : ℝ} (hg : 4/3 ≤ G) (hg' : G < 2)
    (hm : G < m) (hm' : m ≤ 2) :
    32*(m-G) ≤ 4*m^3*(2-G) := by
  have a : 0 ≤ 8-(2-G)*(m^2+2*m+4) := by
    have h1 : m^2+2*m+4 ≤ 12 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2-G by linarith)]
  linarith only [mul_nonneg a (sub_nonneg.mpr hm')]

theorem capTriangle (K B x z b n : ℝ) (hg : b*n = B*((2*x+z)*z+x^2)) :
    (K*x-(2*x+z))*(K*B*x+B*z)+b*n = B*x^2*(K-1)^2 := by
  rw [hg]
  ring

end Edge
