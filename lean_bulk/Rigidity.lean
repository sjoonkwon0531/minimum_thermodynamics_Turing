import ReturnCone
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Rigidity
open Finset
set_option maxHeartbeats 1600000

-- a=b-V/S
theorem difference {G G₀ a E e S : ℝ} (h : (E-1)*G=(E-S)*a)
    (h₀ : (e-1)*G₀=(e-S)*a) :
    (E-1)*(e-1)*(G-G₀)=(E-e)*(S-1)*a := by
  linear_combination (e-1)*h - (E-1)*h₀

theorem slope {G G₀ a E e S : ℝ} (he : 24 ≤ e) (hu : e ≤ E)
    (hs : 1 ≤ S) (ht : S ≤ 7) (ha : a ≤ 1)
    (h : (E-1)*G=(E-S)*a) (h₀ : (e-1)*G₀=(e-S)*a) :
    529*(G-G₀) ≤ 6*(E-e) := by
  have z := sub_nonneg.mpr hu
  have u := sub_nonneg.mpr hs
  have w : (S-1)*a ≤ 6 := by linarith [mul_le_mul_of_nonneg_left ha u]
  have v := mul_le_mul_of_nonneg_left w z
  have f : (529:ℝ) ≤ (E-1)*(e-1) := by nlinarith
  rcases le_total G G₀ with q|q
  · linarith
  linarith [difference h h₀,mul_le_mul_of_nonneg_right f (sub_nonneg.mpr q)]

theorem leakage {G G₀ E e j P m W D C : ℝ} (hj : P ≤ 2*j)
    (hm : (2:ℝ)/25*(2-m) ≤ 2*j-P)
    (h : (1-2*W*D*C)*(2*j-P) ≤ 2*G-P)
    (hc : 2*W*D*C ≤ 19/20) (ha : 2*G₀ ≤ P)
    (hb : 529*(G-G₀) ≤ 6*(E-e)) (hu : e ≤ E) :
    2-m ≤ 6*(E-e) := by
  have v : (1:ℝ)/20 ≤ 1-2*W*D*C := by linarith
  linarith [mul_le_mul_of_nonneg_right v (sub_nonneg.mpr hj)]

variable {ι : Type}

-- Index the other scalar sensitivities, including those in column two.
theorem allocate (t : Finset ι) (w a : ι → ℝ) {j m P : ℝ}
    (hn : ∀ i ∈ t, 0 ≤ w i) (hs : ∀ i ∈ t, a i ≤ j-2/25)
    (hm : m + ∑ i ∈ t, w i = 2)
    (hp : P ≤ m*j + ∑ i ∈ t, w i*a i) :
    (2:ℝ)/25*(2-m) ≤ 2*j-P := by
  have h : ∑ i ∈ t, w i*a i ≤ ∑ i ∈ t, w i*(j-2/25) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (hn i hi)
  rw [← Finset.sum_mul] at h
  linarith [congrArg (fun x : ℝ => x*(j-2/25)) hm]

theorem concentration (t : Finset ι) (w a : ι → ℝ) {j m P G G₀ E e S A W D C L L₀ : ℝ}
    (hn : ∀ i ∈ t, 0 ≤ w i) (hs : ∀ i ∈ t, a i ≤ j-2/25)
    (hm : m + ∑ i ∈ t, w i = 2) (hp : P ≤ m*j + ∑ i ∈ t, w i*a i)
    (he : 24 ≤ e) (hu : e ≤ E) (hS : 1 ≤ S) (ht : S ≤ 7) (hA : A ≤ 1)
    (h : (E-1)*G=(E-S)*A) (h₀ : (e-1)*G₀=(e-S)*A)
    (hw : 0 ≤ W) (hd : 0 ≤ D) (hl : L-L₀ ≤ C*(2*j-P))
    (hr : j ≤ G+W*D*(L-L₀)) (hj : P ≤ 2*j) (hc : 2*W*D*C ≤ 19/20)
    (ha : 2*G₀ ≤ P) : (∑ i ∈ t, w i) ≤ 6*(E-e) := by
  have q := leakage hj (allocate t w a hn hs hm hp) (ReturnCone.excess hw hd hl hr)
    hc ha (slope he hu hS ht hA h h₀) hu
  linarith

theorem exactOrder (t : Finset ι) (w : ι → ℝ) {e : ℝ} (hn : ∀ i ∈ t, 0 ≤ w i)
    (h : ∑ i ∈ t, w i ≤ 6*(e-e)) : ∀ i ∈ t, w i = 0 := by
  apply (sum_eq_zero_iff_of_nonneg hn).mp
  exact le_antisymm (by linarith) (sum_nonneg hn)

-- If all channel ratios lie below a common upper bound and the aggregate
-- saturates, every individual ratio saturates. No genericity assumption.
theorem allTight (t : Finset ι) (f r : ι → ℝ) {s : ℝ}
    (hn : ∀ i ∈ t, f i ≤ s*r i) (h : ∑ i ∈ t, f i = s*∑ i ∈ t, r i) :
    ∀ i ∈ t, f i = s*r i := by
  have z : ∑ i ∈ t, (s*r i-f i) = 0 := by rw [sum_sub_distrib, ← mul_sum, h, sub_self]
  have q := (sum_eq_zero_iff_of_nonneg (fun i hi => sub_nonneg.mpr (hn i hi))).mp z
  exact fun i hi => (sub_eq_zero.mp (q i hi)).symm

-- Saturation of a triangle bound for every pair of return legs.
theorem legs (t u : Finset ι) (f r g v : ι → ℝ) {s : ℝ}
    (hn : ∀ i ∈ t, ∀ k ∈ u, f i*g k ≤ s*(r i*v k))
    (h : (∑ i ∈ t, f i)*(∑ k ∈ u, g k)=s*((∑ i ∈ t, r i)*(∑ k ∈ u, v k))) :
    ∀ i ∈ t, ∀ k ∈ u, f i*g k=s*(r i*v k) := by
  have a (i) (hi : i ∈ t) : (∑ k ∈ u, f i*g k) ≤ s*(∑ k ∈ u, r i*v k) := by
    rw [Finset.mul_sum u]
    exact sum_le_sum (hn i hi)
  have b : (∑ i ∈ t, ∑ k ∈ u, f i*g k)=s*(∑ i ∈ t, ∑ k ∈ u, r i*v k) := by
    simp only [← mul_sum, ← sum_mul]
    exact h
  intro i hi
  apply allTight u (fun k => f i*g k) (fun k => r i*v k) (hn i hi)
  exact allTight t (fun j => ∑ k ∈ u, f j*g k) (fun j => ∑ k ∈ u, r j*v k) a b i hi

end Rigidity
