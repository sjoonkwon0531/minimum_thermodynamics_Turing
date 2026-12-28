import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Fixed-order and small-excess asymptotics. -/
namespace Price
open Filter Topology
set_option maxHeartbeats 900000

theorem amgm3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  have X := mul_nonneg (sq_nonneg (a-b)) hc
  have Y := mul_nonneg (sq_nonneg (a+b-2*c)) (show 0 ≤ 4*a+4*b+c by linarith)
  linarith only [X,Y]

theorem tripleBound {e a b c p q r E U : ℝ} (he : p*a+q*b+r*c ≤ e)
    (ha : 0 ≤ p*a) (hb : 0 ≤ q*b) (hc : 0 ≤ r*c)
    (h : 0 ≤ p*q*r) (hE : 0 ≤ E) (hU : U ≤ E*a*b*c) :
    27*p*q*r*U ≤ e^3*E := by
  have i := amgm3 ha hb hc
  have j : (p*a+q*b+r*c)^3 ≤ e^3 := pow_le_pow_left₀ (by linarith) he 3
  linarith only [mul_le_mul_of_nonneg_left (le_trans i j) hE, mul_le_mul_of_nonneg_left hU h]

theorem twoReturns {e a r p E W : ℝ}
    (he : a+p*r ≤ e) (ha : 0 ≤ a) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hE : 0 ≤ E) (hW : W ≤ E*r*a) : 4*p*W ≤ e^2*E := by
  have j : (a+p*r)^2 ≤ e^2 := pow_le_pow_left₀ (by nlinarith) he 2
  have i : 4*p*r*a ≤ e^2 := by linarith [sq_nonneg (a-p*r)]
  linarith only [mul_le_mul_of_nonneg_left i hE, mul_le_mul_of_nonneg_left hW hp]

theorem groupCost {t T g b n a q P Q h H d L : ℝ}
    (hh : 0 ≤ H) (hn : 0 ≤ n)
    (hT : T = P+h) (ht : H = t-1+q)
    (he : a*n = q*g) (hQ : Q*g=P)
    (ha : a ≤ b+H-d) (hN : n ≤ T-L) :
    (P+1-Q+h)*(g*(1+H)) + (L-h)*(1+H) +
        n*(1-b+d)+g*t*H ≤ (T+t)*(g*(1+H)) := by
  linarith only [mul_le_mul_of_nonneg_right ha hn, he,
    mul_le_mul_of_nonneg_right hN (show 0 ≤ 1+H by linarith),
    congrArg (fun z : ℝ => z*(1+H)) hQ,
    congrArg (fun z : ℝ => z*(1+H)) hT,
    congrArg (fun z : ℝ => z*(g*(1+H))) hT,
    congrArg (fun z : ℝ => z*g) ht]

theorem mix {M P Q h H R z t A l u v : ℝ}
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hs : l+u+v=1)
    (h1 : P+1-Q+h+A ≤ M) (h2 : P+1-R*z+h+H ≤ M)
    (h3 : P+h+t=M) :
    P+1-(l*Q+u*R*z+v)+h+l*A+u*H+v*t ≤ M := by
  linarith only [mul_le_mul_of_nonneg_left h1 hl,mul_le_mul_of_nonneg_left h2 hu,
    congrArg (fun x : ℝ => v*x) h3,congrArg (fun x : ℝ => x*(P+h+1-M)) hs]

theorem splitProfile (P G V : ℝ) :
    (P-V-G)+G*(1-V)^2-(1+4*G*(1-P+G))*(P-V-G)
      =G*(V-(2*P-2*G-1))^2 := by ring

theorem straightProfile (P G V : ℝ) :
    ((P-V-G)+G*(1-V)^2)*(P-G)-P*(P-V-G)
      =G*V*(1-2*(P-G)+V*(P-G)) := by ring

theorem branchMinimum {P G V : ℝ} (hg : 0 < G) (hp : 0 < P-G)
    (hv : 0 ≤ V) (hb : 0 < P-V-G) :
    (if 1/2 < P-G then 1+4*G*(1-P+G) else P/(P-G)) ≤
      1+G*(1-V)^2/(P-V-G) := by
  rw [show 1+G*(1-V)^2/(P-V-G) = ((P-V-G)+G*(1-V)^2)/(P-V-G) by field_simp]
  split
  ·
    apply (le_div_iff₀ hb).mpr
    linarith only [splitProfile P G V, mul_nonneg hg.le (sq_nonneg (V-(2*P-2*G-1)))]
  · rename_i h
    have a : 0 ≤ G*V*(1-2*(P-G)+V*(P-G)) :=
      mul_nonneg (mul_nonneg hg.le hv) (by nlinarith)
    apply (div_le_div_iff₀ hp hb).mpr
    linarith only [straightProfile P G V,a]

theorem tripleLimit {a b c e V f : ℕ → ℝ} {p q r : ℝ}
    (ha : Tendsto (fun i => a i/e i) atTop (𝓝 p))
    (hb : Tendsto (fun i => b i/e i) atTop (𝓝 q))
    (hc : Tendsto (fun i => c i/e i) atTop (𝓝 r))
    (hv : Tendsto V atTop (𝓝 1)) (h : p*q*r ≠ 0)
    (hf : ∀ᶠ i in atTop, f i = V i/(a i*b i*c i)) :
    Tendsto (fun i => e i^3*f i) atTop (𝓝 (1/(p*q*r))) := by
  apply (hv.div ((ha.mul hb).mul hc) h).congr'
  filter_upwards [hf] with i hi
  simp only [Pi.div_apply,Pi.mul_apply,hi,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem optimalLimit {lo hi f : ℕ → ℝ} {c : ℝ}
    (hl : Tendsto lo atTop (𝓝 c)) (hu : Tendsto hi atTop (𝓝 c))
    (hb : ∀ᶠ i in atTop, lo i ≤ f i ∧ f i ≤ hi i) :
    Tendsto f atTop (𝓝 c) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem decade {e E : ℕ → ℝ} {C : ℝ} (n : ℕ) (hc : 0 < C)
    (he : ∀ᶠ i in atTop, 0 < e i) (hf : ∀ᶠ i in atTop, 0 < E i)
    (h : Tendsto (fun i => e i^n*E i) atTop (𝓝 C)) :
    Tendsto (fun i => Real.log (E i)+(n:ℝ)*Real.log (e i)) atTop (𝓝 (Real.log C)) := by
  apply (h.log hc.ne').congr'
  filter_upwards [he,hf] with i hi hj
  rw [Real.log_mul (pow_pos hi n).ne' hj.ne', Real.log_pow, add_comm]

theorem decadeGap {e E D : ℕ → ℝ} {C : ℝ} (n : ℕ) (hc : 0 < C)
    (he : ∀ᶠ i in atTop, 0 < e i) (hf : ∀ᶠ i in atTop, 0 < E i)
    (hd : ∀ᶠ i in atTop, 0 < D i)
    (h : Tendsto (fun i => e i^n*E i) atTop (𝓝 C))
    (j : Tendsto (fun i => (e i/10)^n*D i) atTop (𝓝 C)) :
    Tendsto (fun i => Real.log (D i)-Real.log (E i)) atTop (𝓝 ((n:ℝ)*Real.log 10)) := by
  have ep : ∀ᶠ i in atTop, 0 < e i/10 := he.mono fun _ h0 => by linarith
  have A := decade n hc he hf h
  have B := decade (e := fun i => e i/10) n hc ep hd j
  have T := (B.sub A).add (tendsto_const_nhds (x := (n:ℝ)*Real.log 10))
  rw [sub_self,zero_add] at T
  apply T.congr'
  filter_upwards [he] with i hi
  simp only [Pi.add_apply,Pi.sub_apply,Real.log_div hi.ne' (by norm_num : (10:ℝ) ≠ 0)]
  ring
theorem scaleIdentity {L u r e A B D U E : ℝ}
    (hl : 0 < L) 
    (ha : A*u=L) (hb : B*r=L) (he : e=L+u+D*r) (hcost : E*(r*u*L)=U) :
    e^3*E = U*A*B*(1+1/A+D/B)^3 := by
  have a : A ≠ 0 := by intro h; rw [h, zero_mul] at ha; linarith
  have b : B ≠ 0 := by intro h; rw [h, zero_mul] at hb; linarith
  have k : e=L*(1+1/A+D/B) := by
    rw [he]
    field_simp
    linear_combination B * ha + A * D * hb
  have j : U*A*B = L^3*E := by
    rw [← hcost]
    calc
      _ = L*E*(A*u)*(B*r) := by ring
      _ = _ := by rw [ha,hb];ring
  rw [k,j]
  ring

/-- Stationary ratio equations imply the full edge constant (B13).
    The limiting ratios are provided by the first-order derivative bounds. -/
theorem stationaryLimit {L u r e A B D U E : ℕ → ℝ} {z : ℝ}
    (hz : 0 < z) (ha : Tendsto A atTop (𝓝 1))
    (hb : Tendsto B atTop (𝓝 (2+z))) (hd : Tendsto D atTop (𝓝 (2+z)))
    (hn : Tendsto U atTop (𝓝 (4*z)))
    (hi : ∀ᶠ i in atTop, 0 < L i ∧ 0 < u i ∧ 0 < r i ∧
      A i*u i=L i ∧ B i*r i=L i ∧ e i=L i+u i+D i*r i ∧ E i*(r i*u i*L i)=U i) :
    Tendsto (fun i => e i^3*E i) atTop (𝓝 (108*z*(2+z))) := by
  have c : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have b : 2+z ≠ 0 := by linarith
  have f := (((hn.mul ha).mul hb).mul (((c.add (c.div ha one_ne_zero)).add (hd.div hb b)).pow 3))
  rw [div_self b,show (4*z)*1*(2+z)*(1+1/(1:ℝ)+1)^3 = 108*z*(2+z) by ring] at f
  apply f.congr'
  filter_upwards [hi] with i H
  obtain ⟨l,_,_,j,k,m,n⟩ := H
  exact (scaleIdentity l j k m n).symm

theorem activeEquations {s p q a n x y : ℝ}
    (h1 : p-a*s=x) (h2 : n=(q+x*y)*s) (h3 : q=y*(p-2*x)) (K : ℝ) :
    (K*x-p)*(K*x*y+q)+a*n=x^2*y*(K-1)^2 := by
  rw [h2,h3]
  linear_combination -y*(p-x)*h1

theorem forceSign {p q x y T t : ℝ} (hy : 1 < y)
    (h : q=y*(p-2*x)) (ha : 1+p ≤ T) (hb : 1-q ≤ t)
    (hc : T+t < 2+2*x) : 0 < q ∧ 2*x < p := by
  have hp : 2*x < p := by
    by_contra! H
    nlinarith [mul_nonneg (show 0 ≤ y-1 by linarith) (show 0 ≤ 2*x-p by linarith)]
  exact ⟨h.symm ▸ mul_pos (by linarith : 0 < y) (sub_pos.mpr hp),hp⟩

theorem splitOrder {M m w f r d : ℝ} (h : m < M) (hw : 0 < w) :
    let t := w/(w+M-m)
    0 < t ∧ t < 1 ∧ m-w+w/t=M ∧
    ((t*f+d)-(t*r+d))*(w/t)=(f-r)*w := by
  have pos : 0 < w+M-m := by linarith
  dsimp
  refine ⟨div_pos hw pos, (div_lt_one pos).mpr (by linarith),?_,?_⟩
  · field_simp
  · field_simp
    ring
/-- Full passage from the two scalar first-order equations to (B13).
    No prior convergence of the ratios of small quantities is assumed. -/
theorem fromFOC {L u r e z V E h D a b : ℕ → ℝ} {s : ℝ}
    (hs : 0 < s) (hz : Tendsto z atTop (𝓝 s))
    (hh : Tendsto h atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) (_hl : Tendsto L atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hv : Tendsto V atTop (𝓝 (4*s)))
    (hD : Tendsto D atTop (𝓝 s))
    (hi : ∀ᶠ i in atTop, 0 < L i ∧ 0 < u i ∧ 0 < r i ∧
      (1-r i*(2+z i/2-h i/2)+a i)*u i=L i ∧
      (2*(1-r i*(2+z i/2-h i/2))+D i+2*a i+b i)*r i=L i ∧
      e i=L i+u i+(2+z i-h i+e i-z i*h i/2)*r i ∧ E i*(r i*u i*L i)=V i) :
    Tendsto (fun i => e i^3*E i) atTop (𝓝 (108*s*(2+s))) := by
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have two : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have Z := hz.div_const 2
  have H := hh.div_const 2
  have A := one.sub (hr.mul ((two.add Z).sub H))
  have A1 := A.add ha
  have B1 := (((two.mul A).add hD).add (two.mul ha)).add hb
  have D1 := (((two.add hz).sub hh).add he).sub ((hz.mul hh).div_const 2)
  simp only [zero_mul,sub_zero,add_zero,mul_zero,mul_one,zero_div] at A1 B1 D1
  exact stationaryLimit hs A1 B1 D1 hv hi

theorem FOCremainder {L k : ℕ → ℝ} {C : ℝ} (_hc : 0 ≤ C)
    (hl : Tendsto L atTop (𝓝 0)) (hk : ∀ᶠ i in atTop, |k i| ≤ C) :
    Tendsto (fun i => L i*k i) atTop (𝓝 0) := by
  have a := hl.abs.mul_const C
  simp only [abs_zero,zero_mul] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun i => -(|L i| * C)) atTop (𝓝 0) by simpa using a.neg) a
  · filter_upwards [hk] with i hi
    have h := mul_le_mul_of_nonneg_left hi (abs_nonneg (L i))
    rw [← abs_mul] at h
    exact (abs_le.mp h).1
  · filter_upwards [hk] with i hi
    have h := mul_le_mul_of_nonneg_left hi (abs_nonneg (L i))
    rw [← abs_mul] at h
    exact (abs_le.mp h).2

theorem invisible {D : ℝ} (hd : 1 < D) (f r x : ℝ) :
    (f/2*x-r/(2*D))+(f/2*x-(r-r/(2*D)))=f*x-r ∧
    1 < 2-1/D ∧ 2-1/D ≤ D := by
  have p : 0 < D := by linarith
  refine ⟨by ring,?_,?_⟩
  · have k := (div_lt_one p).mpr hd
    linarith
  · have h : 2-D ≤ 1/D := (le_div_iff₀ p).mpr (by nlinarith [sq_nonneg (D-1)])
    linarith

theorem hiddenLog {D F : ℝ} (hd : 1 < D) (hf : 0 ≤ F) :
    max |F+Real.log D| |F-Real.log (2-1/D)| = F+Real.log D := by
  obtain ⟨_,h,k⟩ := invisible hd 1 1 1
  have a := Real.log_pos hd
  have b := Real.log_pos h
  have c := Real.log_le_log (by linarith) k
  rw [abs_of_nonneg (by linarith : 0 ≤ F+Real.log D)]
  apply max_eq_left
  rw [abs_le]
  constructor <;> linarith

theorem finiteUpper {z x P g M q e n m a b : ℝ}
    (hp : P=1+2*x+z) (hg : z*g=(x+z)^2) (he : 0 < 1-2*e)
    (hq : q=P+1-M+2*M*e) (hn : (1-e)*n=q*g)
    (hm : (1-2*e)*m=n+e) (ha : (1-2*e)*a=P-n-e)
    (hb : (1-2*e)*b=1-q) :
    m+a+b=M ∧ z*(1-e)*n=q*(x+z)^2 ∧
    (1-2*e)*(m+a)-1=2*x+z := by
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ he.ne'
    linarith
  · rw [mul_assoc,hn,← hg]
    ring
  · linarith

theorem equalityThreshold {B M h : ℝ} (_hb : 0 < B) (hm : B < M) (hh : 1 < h) :
    B < M*((h-1)/(h+1)) ↔ (M+B)/(M-B) < h := by
  rw [← mul_div_assoc,lt_div_iff₀ (by linarith : 0 < h+1),div_lt_iff₀ (by linarith : 0 < M-B)]
  constructor <;> intro t <;> linarith
end Price
