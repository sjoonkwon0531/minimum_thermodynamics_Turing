import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/- Two-species bulk bounds. All entries and diffusion terms in the algebraic
   reduction have been divided by the corresponding turnover. -/
namespace Bulk
set_option maxHeartbeats 700000

/-- Normalized feedback in a column. u and v are the two exchange
contributions, r and -s the two conversion contributions. -/
structure Column (T u v r s : ℝ) : Prop where
  budgetA : |u| + |v| + |r| ≤ T
  budgetB : |u| + |v| + |s| ≤ T
  matched : (0 ≤ r ∧ 0 ≤ s) ∨ (r ≤ 0 ∧ s ≤ 0)

theorem activeColumn {T u v r s c p n : ℝ}
    (h : Column T u v r s) (hc : 0 < c) (hc' : c ≤ 1)
    (hp : 0 < p) (ha : 1+p = u+r) (hn : n = s-c-v) :
    1+p ≤ T ∧ |n| < T := by
  have A := h.budgetA
  have B := h.budgetB
  have U := le_abs_self u
  have V := le_abs_self v
  have V' := neg_le_abs v
  have R := le_abs_self r
  have S := le_abs_self s
  have S' := neg_le_abs s
  have uu := abs_nonneg u
  have vv := abs_nonneg v
  constructor
  · linarith
  rw [abs_lt]
  constructor
  · rcases h.matched with h'|h' <;> linarith [h'.1,h'.2]
  · linarith

/-- Also covers networks with no conversion link. -/
theorem exchangeColumn {T u v p n : ℝ}
    (h : |u| + |v| ≤ T) (hp : 0 < p) (ha : 1+p = u) (hn : n = -v) :
    1+p ≤ T ∧ |n| < T := by
  rw [hn,abs_neg]
  constructor <;> linarith [le_abs_self u,abs_nonneg v]

theorem inhibitorColumn {t u v r s b q a : ℝ}
    (h : Column t u v r s) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : t < 1) (hq : q = 1-v+s) (ha : a = b+u+r) :
    1-t ≤ q ∧ (1-t)*|a| ≤ q := by
  have A := h.budgetA
  have B := h.budgetB
  have U := le_abs_self u
  have U' := neg_le_abs u
  have V := le_abs_self v
  have V' := abs_nonneg v
  have R := le_abs_self r
  have R' := neg_le_abs r
  have S := neg_le_abs s
  have uu := abs_nonneg u
  have tt : 0 ≤ t := by linarith [abs_nonneg r]
  have qa : 1-t ≤ q := by linarith
  have E : |a| ≤ q+t := by
    rw [abs_le]
    constructor
    · linarith
    · rcases h.matched with h'|h' <;> linarith [h'.1,h'.2]
  exact ⟨qa,le_trans (mul_le_mul_of_nonneg_left E (by linarith))
    (by nlinarith [mul_nonneg tt (show 0 ≤ q+t-1 by linarith)])⟩

def Floor (x L : ℝ) : Prop :=
  L ≤ 1 ∧ L ≤ x^2 ∧ ∀ z : ℝ, 0 ≤ z → z ≤ x^2 →
     (L-z)*(x+z)^2 ≤ x^2-z

theorem smallFloor {x : ℝ} (hx : 0 < x) (h : x+x^2 ≤ 1) : Floor x (x^2) := by
  refine ⟨by linarith,le_rfl,?_⟩
  intro z hz hz'
  have e : (x+z)^2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr e)]

theorem largeFloor {x : ℝ} (hx : 0 < x) (h : 1+2*x ≤ x^2) : Floor x 1 := by
  refine ⟨le_rfl,by linarith,?_⟩
  intro z hz _
  have a : 0 ≤ (x^2-2*x-1)*z := mul_nonneg (by linarith) hz
  have b : 0 ≤ (2*x-1)*z^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  nlinarith [show 0 ≤ z^3 by positivity]

theorem middleFloor {x r L : ℝ} (hx : 0 < x) (hr : 0 ≤ r)
    (root : (x+r)^3 = x+2*x^2-r)
    (val : (L-r)*(x+r)^2 = x^2-r) : Floor x L := by
  have d : 0 < x+r := by linarith
  have der : 2*(x+r)*(L-r) = (x+r)^2-1 := by
    apply mul_left_cancel₀ d.ne'
    linear_combination 2*val - root
  have c : 0 ≤ 2*x+2*r-L := by
    apply nonneg_of_mul_nonneg_left _ d
    nlinarith [show 0 ≤ x*r by positivity]
  have w (z : ℝ) (hz : 0 ≤ z) : (L-z)*(x+z)^2 ≤ x^2-z := by
    have id : x^2-z-(L-z)*(x+z)^2 = (z-r)^2*(z+(2*x+2*r-L)) := by
      linear_combination -val - (z-r)*der
    have a : 0 ≤ (z-r)^2*(z+(2*x+2*r-L)) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  refine ⟨?_,?_,fun z hz _ => w z hz⟩
  · apply le_of_mul_le_mul_right _ (show 0 < (x+0)^2 by positivity)
    linarith [w 0 le_rfl]
  · apply le_of_mul_le_mul_right _ (show 0 < (x+x^2)^2 by positivity)
    linarith [w (x^2) (sq_nonneg _)]

theorem tangent {p q a n X Y : ℝ}
    (zero : (X-p)*(Y+q)+a*n=0)
    (slope : X*(Y+q)+Y*(X-p)=0) :
    (p-2*X)*Y=X*q ∧ (p-2*X)*(a*n)=q*(p-X)^2 := by
  constructor
  · linarith
  · linear_combination (p-2*X)*zero - (p-X)*slope

theorem shift {x X p : ℝ} (hx : 0 < x) (hX : x ≤ X) (hp : 2*X < p) :
    (p-2*X)*(p-x)^2 ≤ (p-2*x)*(p-X)^2 := by
  have H : 0 ≤ (X-x)*(p*(X+x)-2*X*x) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ p-2*X by linarith) (show 0 ≤ X+x by linarith)]
  linarith

theorem barrier {x z L T t : ℝ} (hx : 0 < x) (hz : 0 < z)
    (floor : Floor x L) (hT : 1+2*x+z ≤ T) (ht : 0 ≤ t)
    (bound : (1-t)*(x+z)^2 < z*T) : 1+2*x+L < T+t := by
  by_cases H : z ≤ x^2
  · have e := floor.2.2 z hz.le H
    have g : 0 ≤ (T-(1+2*x+z))*((x+z)^2-z) :=
      mul_nonneg (by linarith) (by nlinarith [mul_nonneg hx.le hz.le])
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (x+z)^2 by positivity)
    linarith
  · linarith [floor.2.1]

/-- From two column certificates and the contact equations. -/
theorem bulkBound {x L p q a n X Y T t : ℝ}
    (hx : 0 < x) (hp : 0 < p) (floor : Floor x L) (hX : x ≤ X) (hY : 0 < Y)
    (active : 1+p ≤ T ∧ |n| < T) (ht : 0 ≤ t)
    (passive : 1-t ≤ q) (other : q < 0 → x ≤ Y)
    (cross : t < 1 → (1-t)*|a| ≤ q)
    (zero : (X-p)*(Y+q)+a*n=0) (slope : X*(Y+q)+Y*(X-p)=0) :
    1+2*x+L ≤ T+t := by
  obtain ⟨id,prod⟩ := tangent zero slope
  have xp : 0 < X := by linarith
  by_cases Q : q < 0
  · -- Both diagonal entries are positive.
    have H := other Q
    by_cases h : X ≤ Y
    · have m := mul_nonneg (show 0 ≤ Y-X by linarith) (show 0 ≤ -q by linarith)
      have D : 2*X ≤ p-q := by apply le_of_mul_le_mul_right _ hY; linarith
      linarith [floor.1,active.1]
    · have m := mul_nonneg (show 0 ≤ X-Y by linarith) (show 0 ≤ p by linarith [active.1])
      have D : 2*Y ≤ p-q := by apply le_of_mul_le_mul_right _ xp; linarith
      linarith [floor.1,active.1]
  have P : 2*X ≤ p := by
    apply le_of_mul_le_mul_right _ hY
    nlinarith [mul_nonneg xp.le (show 0 ≤ q by linarith)]
  by_cases h : t < 1
  · have qp : 0 < q := by linarith
    have PP : 2*X < p := by
      apply lt_of_mul_lt_mul_right _ hY.le
      nlinarith [mul_pos xp qp]
    have c : (1-t)*(a*n) < q*T := by
      calc
        _ ≤ (1-t)*|a*n| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
        _ = (1-t)*|a| * |n| := by rw [abs_mul,mul_assoc]
        _ ≤ q*|n| := mul_le_mul_of_nonneg_right (cross h) (abs_nonneg _)
        _ < _ := mul_lt_mul_of_pos_left active.2 qp
    have sc := shift hx hX PP
    have b : (1-t)*(p-x)^2 < (p-2*x)*T := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (p-2*X)*q by
          exact mul_nonneg (by linarith) qp.le)
      have m := mul_le_mul_of_nonneg_left sc (show 0 ≤ (1-t)*q by
          exact mul_nonneg (by linarith) qp.le)
      have f := mul_lt_mul_of_pos_left c (show 0 < (p-2*x)*(p-2*X) by
          exact mul_pos (by linarith) (by linarith))
      linear_combination f + m - (p-2*x)*(1-t)*prod
    exact (barrier (z:=p-2*x) hx (by linarith) floor (by linarith [active.1]) ht
        (by linarith)).le
  · linarith [floor.1,active.1]

theorem capped {x p q X Y T t R : ℝ}
    (hx : 0 < x) (hp : 0 < p) (hX : x ≤ X) (hY : 0 < Y)
    (active : 1+p ≤ T) (ht : 0 ≤ t)
    (passive : 1-t ≤ q) (other : q < 0 → x ≤ Y)
    (slope : X*(Y+q)+Y*(X-p)=0)
    (hr : 1 ≤ R) (cap : Y ≤ R*X) :
    1+2*x+1/R ≤ T+t := by
  have xp : 0 < X := by linarith
  have rp : 0 < R := by linarith
  have le1 : 1/R ≤ 1 := by rw [div_le_iff₀ rp]; linarith
  by_cases Q : q < 0
  · have H := other Q
    have a := mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ Y-x by linarith)
    have b := mul_nonneg (show 0 ≤ -q by linarith) (show 0 ≤ X-x by linarith)
    by_cases h : X ≤ Y
    · have m := mul_nonneg (show 0 ≤ Y-X by linarith) (show 0 ≤ -q by linarith)
      have D : 2*X ≤ p-q := by apply le_of_mul_le_mul_right _ hY; linarith
      linarith
    · have m := mul_nonneg (show 0 ≤ X-Y by linarith) hp.le
      have D : 2*Y ≤ p-q := by apply le_of_mul_le_mul_right _ xp; linarith
      linarith
  have P : 2*X ≤ p := by
    apply le_of_mul_le_mul_right _ hY
    nlinarith [mul_nonneg xp.le (show 0 ≤ q by linarith)]
  have h : q ≤ R*(p-2*X) := by
    apply le_of_mul_le_mul_right _ xp
    linarith [mul_le_mul_of_nonneg_left cap (show 0 ≤ p-2*X by linarith)]
  have ht' : 1/R ≤ p-2*X+t := by
    rw [div_le_iff₀ rp]
    nlinarith
  linarith

/-- Contact polynomial and transverse derivative for the interior witnesses. -/
theorem contactWitness {x z q y a n : ℝ} (hx : 0 < x) (hz : 0 < z)
    (hy : z*y=x*q) (hg : z*(a*n)=q*(x+z)^2) (K : ℝ) :
    (K*x-(2*x+z))*(K*y+q)+a*n = x*y*(K-1)^2 ∧ x-(2*x+z)<0 := by
  constructor
  · apply mul_left_cancel₀ hz.ne'
    linear_combination hg + (-x-K*z)*hy
  · linarith

/-- Exact limiting order at the two regimes of the directed triangle. -/
theorem triangleLimit {x z q L : ℝ} (hx : 0 < x) (hz : 0 ≤ z)
    (hq : q*(x+z)^2=z*(1+2*x+z))
    (hL : (L-z)*(x+z)^2=x^2-z) :
    (1+2*x+z)+(1-q)=1+2*x+L := by
  apply mul_right_cancel₀ (show (x+z)^2 ≠ 0 by positivity)
  linear_combination -hq - hL

theorem splitLimit {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : x^2 ≤ z) :
    0 < (x+z)^2/z ∧ (x+z)^2/z ≤ 1+2*x+z := by
  constructor
  · positivity
  · rw [div_le_iff₀ hz]; linarith

theorem capacityWitness {x u : ℝ} (K : ℝ) :
    (K*x-(x+u))*(K*x-(x-u))+u*u=x^2*(K-1)^2 := by ring

/-- Family (A3), cleared denominator. -/
theorem familySquare (x g : ℝ) :
    g + (g+x*(1+g))^2 = g*(1+2*x)^2+((1+x)*g-x)^2 := by ring

theorem residual {U S Γ ε v : ℝ} (hg : Γ < 1)
    (h : U ≤ Γ*U+S*ε) (hv : v ≤ U+ε) :
    v ≤ (1+S/(1-Γ))*ε := by
  rw [add_mul,one_mul,div_mul_eq_mul_div,add_comm,← sub_le_iff_le_add,
      le_div_iff₀ (by linarith : 0 < 1-Γ)]
  nlinarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ 1-Γ by linarith)]


/-- Finite-affinity improvement, from the gross reverse flux c and an
upper bound H*c on the conversion contribution. -/
theorem finiteLoss {x p T n c H d : ℝ}
    (hx : 2*x ≤ p) (hc : 0 ≤ c) (h : 0 < H)
    (hd : d ≤ 2*x) (hd' : H*d ≤ 1)
    (up : n ≤ T-c) (low : -n ≤ T-p)
    (flux : n ≤ T-(1+p)+H*c-c) :
    |n| ≤ T-d := by
  rw [abs_le]
  constructor
  · linarith
  · by_cases a : d ≤ c
    · linarith
    · nlinarith [mul_lt_mul_of_pos_left (show c < d by linarith) h]

/-- Eliminate the slack variables including a possible finite-drive loss. -/
theorem scalarGap {x z t δ d w : ℝ}
    (h : (1-t)*(x+z)^2 ≤ z*(1+2*x+z+δ-d))
    (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hw : (x+z)^2 ≤ w) (hz : z ≤ w) :
    x^2-(1-d)*z ≤ w*(t+δ) := by
  linarith [mul_le_mul_of_nonneg_right hw ht,mul_le_mul_of_nonneg_right hz hδ]

/-- Strict feasibility of the two diagonal strategy for large turnover
asymmetry. The symmetric response has diagonal entries 1 and 1/l^2. -/
theorem stableCapacity {x u l : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hl : 1 < l) (h : 4*x*l < u*(l^2-1)) (K : ℝ) (hk : 0 ≤ K) :
    2*x*l + u*(1-l^2)/2 - 2*K*x*l < 0 ∧ 0 < 3*l^2 := by
  constructor
  · linarith [show 0 ≤ K*x*l from mul_nonneg (mul_nonneg hk hx.le) (by linarith)]
  · nlinarith

/-- For the middle root the required ratio Y/X is strictly greater than one. -/
theorem middleRatio {x z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (root : (x+z)^3 = x+2*x^2-z) :
    (x+z)^2 < 1+2*x+z := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ x+z by linarith)
  nlinarith [mul_pos hx hz]

/-- Interior order allocation at finite reverse fraction e (normalized by
total one-way turnover). Here 0 < e < 1/2 and w = 1-2e. -/
theorem triangleWitness {x z e q y : ℝ}
    (hx : 0 < x) (hz : 0 < z) (he : 0 < e) (he' : e < 1/2)
    (hq : q*(x+z)^2 = z*((1-e)*(1+2*x+z-e)))
    (hy : z*y=x*q) (K : ℝ) :
    0 < q ∧ (K*x-(2*x+z))*(K*y+q)+(1-e)*(1+2*x+z-e)=x*y*(K-1)^2 := by
  have h : 0 < 1-e := by linarith
  have h' : 0 < 1+2*x+z-e := by linarith
  constructor
  · apply pos_of_mul_pos_left _ (sq_nonneg (x+z))
    rw [hq]
    exact mul_pos hz (mul_pos h h')
  · exact (contactWitness (a:=1-e) (n:=1+2*x+z-e) hx hz hy hq.symm K).1

/-- A column assembled from the conversion slope sum j and two turnovers. -/
theorem columnBudget {u v j A B U V C T : ℝ} (ha : 0 < A) (hb : 0 < B)
    (a : |u| ≤ U) (b : |v| ≤ V) (c : |j| ≤ A*C) (d : |j| ≤ B*C)
    (e : U+V+C ≤ T) : Column T u v (j/A) (j/B) := by
  constructor
  · rw [abs_div,abs_of_pos ha]
    have : |j|/A ≤ C := (div_le_iff₀ ha).mpr (by linarith)
    linarith
  · rw [abs_div,abs_of_pos hb]
    have : |j|/B ≤ C := (div_le_iff₀ hb).mpr (by linarith)
    linarith
  · rcases le_total 0 j with hj|hj
    · exact Or.inl ⟨div_nonneg hj ha.le,div_nonneg hj hb.le⟩
    · exact Or.inr ⟨div_nonpos_of_nonpos_of_nonneg hj ha.le,
                    div_nonpos_of_nonpos_of_nonneg hj hb.le⟩

/-- With total order two, the diagonal budget first forces x<1/2.
The small-x formula then gives both ceilings. -/
theorem orderTwo {x p q a n X Y T t R : ℝ}
    (hx : 0 < x) (hp : 0 < p) (hX : x ≤ X) (hY : 0 < Y)
    (act : 1+p ≤ T ∧ |n| < T) (ht : 0 ≤ t)
    (passive : 1-t ≤ q) (other : q < 0 → x ≤ Y)
    (cross : t < 1 → (1-t)*|a| ≤ q)
    (zero : (X-p)*(Y+q)+a*n=0) (slope : X*(Y+q)+Y*(X-p)=0)
    (hr : 1 ≤ R) (cap : Y ≤ R*X) (drive : T+t < 2) :
    (1+x)^2 < 2 ∧ 2*x < 1-1/R := by
  have k := capped hx hp hX hY act.1 ht passive other slope hr cap
  have u : 0 < 1/R := one_div_pos.mpr (by linarith)
  have w : x+x^2 ≤ 1 := by nlinarith [show 2*x < 1 by linarith]
  have d := bulkBound hx hp (smallFloor hx w) hX hY act ht passive other cross zero slope
  constructor <;> linarith

/-- M=2 directed triangle with reverse share e, specified z=1/R.
The residual sensitivity is allocated to the A exchange. -/
theorem orderTwoWitness {x z e m : ℝ} (hx : 0 < x) (hz : 0 < z)
    (he : 0 < e) (_he' : e < 1/4)
    (balance : 2*x+z=1-4*e)
    (alloc : z*((1-e)*((1-2*e)*m-e))=(x+z)^2)
    (room : (x+z)^2 ≤ z*(1-e)*(2-5*e)) (K : ℝ) :
    0 < m ∧ m ≤ 2 ∧ (1-2*e)*(m+(2-m))-1=2*x+z ∧
    (K*x-(2*x+z))*(K*(x/z)+1)+(1-e)*((1-2*e)*m-e)=(x*(x/z))*(K-1)^2 := by
  have p : 0 < z*(1-e)*(1-2*e) :=
    mul_pos (mul_pos hz (by linarith)) (by linarith)
  have w : 0 < z*(1-e)*e := mul_pos (mul_pos hz (by linarith)) he
  refine ⟨?_,?_,by linarith,?_⟩
  · apply pos_of_mul_pos_right _ p.le
    linarith [sq_nonneg (x+z)]
  · apply le_of_mul_le_mul_left _ p
    linarith
  · exact (contactWitness (a:=1-e) (n:=(1-2*e)*m-e) (q:=1) hx hz
      (by field_simp) (by linarith) K).1

/-- At any rational z inside the cap-limited branch the limiting slack
is positive exactly on the required side of the crossover. -/
theorem limitingRoom {z : ℝ} (h : (1-z)^2 < 4*z) :
    ((1-z)/2+z)^2 < z*2 := by linarith

theorem derivativeSign {s x z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (contact : s = 2*x+z) : x-s < 0 := by linarith

/-- Sign transport for a two-dimensional Hessian. -/
theorem determinantSign (a b c d u v w : ℝ) :
    (a*u+b*v)*(c*v+d*w)-(a*v+b*w)*(c*u+d*v) =
      (a*d-b*c)*(u*w-v^2) := by ring

/-- Weighted response estimate by summing the two scalar bounds. -/
theorem weightedFeedback {A B U r s e u v : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : u ≤ r*U+e) (hv : v ≤ s*U+e) (hh : U=A*u+B*v) :
    U ≤ (A*r+B*s)*U+(A+B)*e := by
  linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

/-- Select an interior reciprocal ratio strictly below 1-2h. -/
theorem chooseRatio {h R : ℝ} (hh : 0 < h) (hr : 1 < R)
    (space : (1+h)^2 < 2) (cap : 2*h < 1-1/R) :
    ∃ z : ℝ, 1/R < z ∧ z < 1-2*h ∧ (1-z)^2 < 4*z := by
  let v := 1-2*h
  have a : 1/R < v := by dsimp [v];linarith
  have b : 0 < 4*v-(1-v)^2 := by dsimp [v];linarith
  obtain ⟨d,hd,hd'⟩ := exists_between (show 0 < min (v-1/R) ((4*v-(1-v)^2)/6) from
      lt_min (by linarith) (by linarith))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd'
  have back : (0:ℝ) < 1/R := one_div_pos.mpr (by linarith)
  have z : 0 < v-d := lt_trans back (by linarith only [h₁])
  refine ⟨v-d,by linarith,by dsimp [v];linarith,?_⟩
  have prod : 0 < d*(v+(v-d)) := mul_pos hd (by linarith)
  have six : 6*d < 4*v-(1-v)^2 := by rw [mul_comm]; exact (lt_div_iff₀ (by linarith : (0:ℝ)<6)).mp h₂
  linarith only [six,prod]

/-- Sharpness as an epsilon-free existence statement. For each positive
target strictly under both ceilings we exhibit an admissible triple above
the target, with a finite ratio below the cap, negative trace and a double
determinant root. The two signed A orders are m and -(2-m). -/
theorem orderTwoSharp {h R : ℝ} (hh : 0 < h) (hr : 1 < R)
    (space : (1+h)^2 < 2) (cap : 2*h < 1-1/R) :
    ∃ x z e m : ℝ, h < x ∧ 0 < z ∧ 1/z < R ∧ 0 < e ∧ e < 1/4 ∧
      0 < m ∧ m ≤ 2 ∧ (1-2*e)*(m+(2-m))-1=2*x+z ∧ 2*x+z-1 < 0 ∧
      (∀ K : ℝ, (K*x-(2*x+z))*(K*(x/z)+1)+(1-e)*((1-2*e)*m-e)=
       (x*(x/z))*(K-1)^2) := by
  obtain ⟨z,hz1,hz2,hz3⟩ := chooseRatio hh hr space cap
  have hz : 0 < z := by linarith [one_div_pos.mpr (show 0 < R by linarith)]
  have ratio : 1/z < R := by
    rw [div_lt_iff₀ hz]
    rw [div_lt_iff₀ (show 0 < R by linarith)] at hz1
    linarith
  obtain ⟨e,he,he₀⟩ := exists_between
      (show 0 < min ((1-2*h-z)/4) ((4*z-(1-z)^2)/32) from lt_min (by linarith) (by linarith))
  obtain ⟨e1,e2⟩ := lt_min_iff.mp he₀
  have e3 : e < 1/4 := by linarith
  let x := (1-4*e-z)/2
  have hx : h < x := by dsimp [x];linarith
  have bal : 2*x+z=1-4*e := by dsimp [x];ring
  have room : (x+z)^2 ≤ z*(1-e)*(2-5*e) := by
    have k : (x+z)^2 ≤ ((1+z)/2)^2 := by nlinarith
    have j : z*e ≤ e := by nlinarith
    have i : 0 < z*e^2 := by positivity
    linarith
  let m := ((x+z)^2+z*(1-e)*e)/(z*(1-e)*(1-2*e))
  have den : 0 < z*(1-e)*(1-2*e) := mul_pos (mul_pos hz (by linarith)) (by linarith)
  have eq : z*((1-e)*((1-2*e)*m-e))=(x+z)^2 := by
    have k : m*(z*(1-e)*(1-2*e))=(x+z)^2+z*(1-e)*e :=
        div_mul_cancel₀ _ den.ne'
    linarith
  have g := orderTwoWitness (show 0 < x by linarith) hz he e3 bal eq room
  obtain ⟨a,b,c,_⟩ := g 0
  exact ⟨x,z,e,m,hx,hz,ratio,he,e3,a,b,c,by linarith,fun K => (g K).2.2.2⟩

theorem transportRange {z : ℝ} (lo : 1/60 ≤ z) (hi : z ≤ 1/2) :
    let e := (4/5-z)/4
    0 < e ∧ e < 1/4 ∧ (1/10+z)^2 ≤ z*(1-e)*(2-5*e) := by
  dsimp
  refine ⟨by linarith,by linarith,?_⟩
  have hz : 0 < z := by linarith
  linarith [sq_nonneg z,show 0 < z^3 by positivity]

theorem middleRoot {x : ℝ} (hx : 0 < x) (h₁ : 1 < x+x^2) (h₂ : x^2 < 1+2*x) :
    ∃ r : ℝ, 0 < r ∧ r < x^2 ∧ (x+r)^3=x+2*x^2-r := by
  let f := fun r : ℝ => (x+r)^3+r-x-2*x^2
  have hf : Continuous f := by unfold f; fun_prop
  have a : f 0 < 0 := by unfold f;linarith [mul_lt_mul_of_pos_left h₂ hx]
  have b : 0 < f (x^2) := by
    have p : 0 < (x+x^2)*(x+x^2-1)*(x+x^2+1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    unfold f;linarith
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc (sq_nonneg x) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f (x^2)) from ⟨a.le,b.le⟩)
  have d : 0 < r := lt_of_le_of_ne hr.1 (by intro h;have g : f 0 = f r := congrArg f h; linarith)
  have u : r < x^2 := lt_of_le_of_ne hr.2 (by intro h;have g : f r = f (x^2) := congrArg f h; linarith)
  unfold f at e
  exact ⟨r,d,u,by linarith⟩

/-- Existence of an optimal scalar certificate, including the contact
parameter and the admissibility needed for the triangle sequence. -/
theorem optimalCertificate {x : ℝ} (hx : 0 < x) :
    ∃ z L : ℝ, 0 ≤ z ∧ z ≤ x^2 ∧ Floor x L ∧
    (L-z)*(x+z)^2 = x^2-z ∧
    ((z=0 ∧ L=1) ∨ (0<z ∧ (x+z)^2 < 1+2*x+z)) := by
  by_cases h : x+x^2 ≤ 1
  · refine ⟨x^2,x^2,sq_nonneg _,le_rfl,smallFloor hx h,by ring,Or.inr ⟨by positivity,?_⟩⟩
    nlinarith [show 0 < x+x^2 by positivity]
  by_cases k : 1+2*x ≤ x^2
  · exact ⟨0,1,le_rfl,sq_nonneg _,largeFloor hx k,by ring,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨z,hz,hz',root⟩ := middleRoot hx (by linarith) (by linarith)
  let L := z+(x^2-z)/(x+z)^2
  have val : (L-z)*(x+z)^2 = x^2-z := by
    unfold L
    rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]
  exact ⟨z,L,hz.le,hz'.le,middleFloor hx hz.le root val,val,
    Or.inr ⟨hz,middleRatio hx hz root⟩⟩

/-- Explicit approach to the optimal excess at positive z. The last
inequality bounds the raw order, hence also the weighted cost. -/
theorem approachPositive {x z L ε : ℝ} (hx : 0 < x) (hz : 0 < z) (hz' : z ≤ x^2)
    (ad : (x+z)^2 < 1+2*x+z) (val : (L-z)*(x+z)^2=x^2-z)
    (heps : 0 < ε) :
    ∃ e q : ℝ, 0 < e ∧ e < 1/2 ∧ z < q ∧ q < 1 ∧
      q*(x+z)^2=z*((1-e)*(1+2*x+z-e)) ∧
      (1+2*x+z+1-q)/(1-2*e) < 1+2*x+L+ε := by
  let P := 1+2*x+z
  let Q := z*P/(x+z)^2
  have hp : 1 < P := by unfold P;linarith
  have pq : 0 < (x+z)^2 := by positivity
  have hq : Q*(x+z)^2 = z*P := div_mul_cancel₀ _ pq.ne'
  have qz : z < Q := by
    apply lt_of_mul_lt_mul_right _ pq.le
    rw [hq]; exact mul_lt_mul_of_pos_left ad hz
  have q1 : Q ≤ 1 := by
    apply le_of_mul_le_mul_right _ pq
    unfold P at hq;linarith
  have lim : P+1-Q=1+2*x+L := by
    unfold P at *
    linarith [triangleLimit hx hz.le hq val]
  have pp : 0 < 2*(P+1-Q+ε)+2 := by linarith
  obtain ⟨e,ep,h⟩ := exists_between (show 0 < min ((Q-z)/2) (ε/(2*(P+1-Q+ε)+2)) from
    lt_min (by linarith) (div_pos heps pp))
  obtain ⟨ha,hb⟩ := lt_min_iff.mp h
  have e2 : e < 1/2 := by linarith
  let q := z*((1-e)*(P-e))/(x+z)^2
  have eq : q*(x+z)^2=z*((1-e)*(P-e)) := div_mul_cancel₀ _ pq.ne'
  have dq : Q-2*e < q := by
    apply lt_of_mul_lt_mul_right _ pq.le
    have t : z*P ≤ (x+z)^2 := by nlinarith
    have s : z < z*P := by nlinarith
    linarith [mul_lt_mul_of_pos_left s ep,mul_le_mul_of_nonneg_left t ep.le,
              show 0 < z*e^2 by positivity]
  have d : q < Q := by
    apply lt_of_mul_lt_mul_right _ pq.le
    have m : 0 < z*e*(P+1-e) := mul_pos (mul_pos hz ep) (by linarith)
    linarith
  refine ⟨e,q,ep,e2,by linarith,by linarith,eq,?_⟩
  rw [div_lt_iff₀ (by linarith : 0 < 1-2*e),← lim]
  rw [lt_div_iff₀ pp] at hb
  unfold P at *
  linarith

theorem approachZero {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    ∃ u l : ℝ, 0 < u ∧ u < x ∧ 1 < l ∧ 4*x*l < u*(l^2-1) ∧
    2+2*x+2*u < 2+2*x+ε := by
  obtain ⟨u,hu,hh⟩ := exists_between (show 0 < min x (ε/2) from lt_min hx (by linarith))
  obtain ⟨a,b⟩ := lt_min_iff.mp hh
  let l := 2+4*x/u
  have h : 1 < l := by unfold l;linarith [show 0 < 4*x/u by positivity]
  have eq : l*u=2*u+4*x := by unfold l;rw [add_mul,div_mul_cancel₀ _ hu.ne']
  refine ⟨u,l,hu,a,h,?_,by linarith⟩
  linarith [congrArg (fun r : ℝ => l*r) eq, mul_lt_mul_of_pos_right h hu]

/-- Sign homotopy for any continuous scalar determinant. -/
theorem homotopySign {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≠ 0) : 0 < f 1 := by
  by_contra! h
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by linarith)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨h,h0.le⟩)
  exact hn t ht eq

/-- Scalar lower certificate for a finite transport cap after shifting
the positive diagonal. -/
theorem cappedScalar {x z t δ R q : ℝ}
    (hx : 0 < x) (hz : 0 < z) (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (cap : 1-t ≤ R*z)
    (power : (1-t)*(x+z)^2 ≤ z*(1+2*x+z+δ))
    (choose : q=1 ∨ q=R*z ∨ q*(x+z)^2=z*(1+2*x+z)) :
    1+z-q ≤ z+δ+t := by
  rcases choose with a|b|c
  · linarith
  · linarith
  · apply le_of_mul_le_mul_right _ (show 0 < (x+z)^2 by positivity)
    by_cases h : z ≤ x^2
    · have m : 0 ≤ δ*((x+z)^2-z) :=
        mul_nonneg hd (by nlinarith [mul_pos hx hz])
      linarith
    · have m : 0 ≤ (δ+t)*(x+z)^2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith

/-- Perturb the chosen limiting q toward z. This creates room for
a finite reverse current and maintains the transport cap. -/
theorem cappedPerturb {x z Q R ε : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hQ : z < Q) (h1 : Q ≤ 1)
    (cap : Q ≤ R*z) (hi : Q*(x+z)^2 ≤ z*(1+2*x+z)) (hε : 0 < ε) :
    ∃ e q : ℝ, 0 < e ∧ e < 1/2 ∧ z < q ∧ q < 1 ∧ q ≤ R*z ∧
      q*(x+z)^2 < z*((1-e)*(1+2*x+z-e)) ∧
      (1+2*x+z+1-q)/(1-2*e) < 1+2*x+z+1-Q+ε := by
  let P := 1+2*x+z
  obtain ⟨v,hv,hv'⟩ := exists_between (show 0 < min (Q-z) ε from lt_min (by linarith) hε)
  obtain ⟨va,vb⟩ := lt_min_iff.mp hv'
  let q := Q-v
  have qz : z < q := by unfold q;linarith
  have qQ : q < Q := by unfold q;linarith
  have d : 0 < z*P-q*(x+z)^2 := by
    have m := mul_lt_mul_of_pos_right qQ (show 0 < (x+z)^2 by positivity)
    unfold P;linarith
  have pp : 0 < P := by unfold P;linarith
  have w : 0 < 2*(P+1-Q+ε) := by linarith
  obtain ⟨e,he,he'⟩ := exists_between (show
      0 < min ((z*P-q*(x+z)^2)/(z*(P+1))) ((ε-v)/(2*(P+1-Q+ε))) from
      lt_min (div_pos d (by positivity)) (div_pos (by linarith) w))
  obtain ⟨ea,eb⟩ := lt_min_iff.mp he'
  rw [lt_div_iff₀ (by positivity : 0 < z*(P+1))] at ea
  rw [lt_div_iff₀ w] at eb
  have e2 : e < 1/2 := by nlinarith [mul_pos he pp, mul_le_mul_of_nonneg_left h1 he.le]
  refine ⟨e,q,he,e2,qz,by linarith,by linarith,?_,?_⟩
  · change q*(x+z)^2 < z*((1-e)*(P-e))
    linarith [show 0 < z*e^2 by positivity]
  · rw [div_lt_iff₀ (by linarith : 0 < 1-2*e)]
    unfold q
    unfold P at eb
    linarith

theorem cappedAllocation {x z q e : ℝ}
    (hx : 0 < x) (hz : 0 < z) (he : 0 < e) (he2 : e < 1/2)
    (hq : z < q)
    (h : q*(x+z)^2 < z*((1-e)*(1+2*x+z-e))) :
    ∃ n : ℝ, 0 < n ∧ n+e < 1+2*x+z ∧ z*((1-e)*n)=q*(x+z)^2 := by
  have hp : 0 < q := by linarith
  have w : 0 < 1-e := by linarith
  let n := q*(x+z)^2/(z*(1-e))
  have eq : n*(z*(1-e))=q*(x+z)^2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨n,by unfold n; positivity,?_,by linarith⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ z*(1-e) by positivity)
  linarith
end Bulk
