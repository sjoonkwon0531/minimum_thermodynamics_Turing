import Tensor
import EnvelopeReal
namespace Tensor
set_option maxHeartbeats 1200000

-- An induction principle for using the checked trees. Interpretation of
-- Bernstein polynomials at the children is a separate mathematical input.
theorem certificate (th : Bool) (valid : Box → Array T → Prop)
    (skip : ∀ b w, out b = true → valid b w)
    (leaf : ∀ b w, good th w = true → valid b w)
    (join : ∀ b w j, j < 3 →
      valid (cut b j).1 (half w j false) →
      valid (cut b j).2 (half w j true) → valid b w)
    (n : Nat) (b : Box) (w : Array T) (h : walk th n b w ≠ 0) : valid b w := by
  induction n generalizing b w with
  | zero => exact (h rfl).elim
  | succ n ih =>
    by_cases o : out b = true
    · exact skip b w o
    by_cases k : good th w = true
    · exact leaf b w k
    simp only [walk, Bool.or_eq_true, o, k, or_self, if_false] at h
    let j := (300-n)%3
    have u : walk th n (cut b j).1 (half w j false) ≠ 0 := by
      intro e
      simp [j] at e
      simp [e] at h
    have v : walk th n (cut b j).2 (half w j true) ≠ 0 := by
      intro e
      simp [j] at e u
      simp [e,u] at h
    exact join b w j (Nat.mod_lt _ (by decide)) (ih _ _ u) (ih _ _ v)

theorem checkedControl (t : T) (h : test t = true) {y : ℝ} (l : 0 ≤ y) (r : y ≤ 1) :
    0 ≤ (-(max t.x t.y) : ℤ) - (t.u:ℝ)*y + (t.a:ℝ)*y^2 := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0,h1⟩,h2⟩ := h
  apply EnvelopeReal.quadratic _ _ _ l r
  · exact_mod_cast h0
  · exact_mod_cast h1
  · rw [pow_two]
    simp only [or_assoc] at h2
    exact_mod_cast h2

-- Scaled coordinates of a physically admissible point cannot trigger the skip rule.
theorem admissible (b : Box) {z a v : ℝ} (hz : z ≤ (b.z:ℝ)+b.dz)
    (ha : a ≤ (b.b:ℝ)+b.db) (hv : (b.v:ℝ) ≤ v) (p : 0 ≤ z)
    (d : v+5*2^100 ≤ a) (g : 100*2^200 < z*(100*2^100-v)) :
    out b ≠ true := by
  intro h
  simp only [out, Bool.or_eq_true, decide_eq_true_eq] at h
  have vl : v ≤ 100*2^100 := by
    by_contra! r
    have k := mul_nonpos_of_nonneg_of_nonpos p (sub_nonpos.mpr r.le)
    linarith
  have ub : (b.v:ℝ) ≤ 100*2^100 := hv.trans vl
  have vb : b.v ≤ 100*2^100 := by exact_mod_cast ub
  rcases h with f | f
  · have ff : (b.b:ℝ)+b.db < (b.v:ℝ)+5*2^100 := by exact_mod_cast f
    linarith
  · have ff : ((b.z:ℝ)+b.dz)*↑(100*2^100-b.v : Nat) ≤ 100*2^200 := by exact_mod_cast f
    rw [Nat.cast_sub vb] at ff
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ff
    exact (not_le.mpr g) ((mul_le_mul hz (sub_le_sub_left hv _) (sub_nonneg.mpr vl) (p.trans hz)).trans ff)
end Tensor
