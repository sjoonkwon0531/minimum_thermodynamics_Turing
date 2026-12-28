import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace Returns
set_option maxHeartbeats 1800000

theorem balance {b V S k j r E : ℝ} (s : S*k=S*b-V)
    (h : S*(b-j-r)=V-r) (e : E*r=S*(j+r)) (hr : 0 < r) :
    (S-1)*r=S*(k-j) ∧ E*(k-j)=S*k-j := by
  have a : (S-1)*r=S*(k-j) := by linarith
  refine ⟨a,?_⟩
  apply mul_left_cancel₀ hr.ne'
  linear_combination (k-j)*e - j*a

def quad (b k S P g : ℝ) :=
  S*(1-b)*b*(P-S*(b-k)-g) - (1-S*(b-k))*(b*(P-S*(b-k))-g*S*(b-k))
def A (k S g : ℝ) := S*(S*k-S+1-g*(S-1))
def B (k S P g : ℝ) := -P*S*k+P*S-P+2*S^2*g*k-S^2*k^2+S^2*k-S*k
def C (k S g : ℝ) := -S^2*g*k^2-S*g*k

theorem expand (b k S P g : ℝ) : quad b k S P g =
    A k S g*b^2 + B k S P g*b + C k S g := by
  unfold A B C quad
  ring

theorem discriminant {b k S P g : ℝ} (f : quad b k S P g=0)
    (l : 2*A k S g*b+B k S P g=0) (d : S*k-S+1<0) :
    (S*k-S+1)*(P+S*k)^2+4*S^2*g*k*(g+1-P)=0 := by
  rw [expand] at f
  have h : (B k S P g)^2-4*A k S g*C k S g=0 := by
    linear_combination (2*A k S g*b+B k S P g)*l-4*A k S g*f
  apply mul_left_cancel₀ d.ne
  unfold A B C at h
  linear_combination h

theorem gate {p q g a b w : ℝ} (hq : 0 < q) (hg : 0 < g) (ha : 0 < a)
    (hw : 0 < w) :
    (0 < w*g*(p*a-q*b) ↔ b/a < p/q) ∧
    (w*g*(p*a-q*b)=0 ↔ b/a=p/q) ∧
    (w*g*(p*a-q*b)<0 ↔ p/q < b/a) := by
  have h := mul_pos hw hg
  have k : w*g*(p*a-q*b)<0 ↔ p*a-q*b<0 := by
    constructor
    · intro c; by_contra! b0; exact (not_lt_of_ge (mul_nonneg h.le b0)) c
    · exact mul_neg_of_pos_of_neg h
  rw [mul_pos_iff_of_pos_left h, mul_eq_zero, or_iff_right h.ne',
    k, div_lt_div_iff₀ ha hq, div_eq_div_iff ha.ne' hq.ne',
    div_lt_div_iff₀ hq ha]
  constructor
  · constructor <;> intro e <;> linarith
  constructor <;> constructor <;> intro e <;> linarith
end Returns
