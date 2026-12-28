import TensorSound
namespace Tensor
set_option maxHeartbeats 2500000

def InBox (x : Box) (p q r : ℝ) : Prop :=
  (x.z:ℝ) ≤ p ∧ p ≤ (x.z:ℝ)+x.dz ∧
  (x.b:ℝ) ≤ q ∧ q ≤ (x.b:ℝ)+x.db ∧
  (x.v:ℝ) ≤ r ∧ r ≤ (x.v:ℝ)+x.dv

theorem halves (x : Box) (p q r : ℝ) (h : InBox x p q r) (j : Nat) :
    InBox (cut x j).1 p q r ∨ InBox (cut x j).2 p q r := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have sub (u v : Nat) : ((u+v/2:Nat):ℝ)+((v-v/2:Nat):ℝ)=(u:ℝ)+v := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    congr 1
    omega
  unfold cut
  split
  · rcases le_total p ((x.z+x.dz/2:Nat):ℝ) with t|t
    · rw [Nat.cast_add] at t
      exact Or.inl ⟨a,t,c,d,e,f⟩
    · exact Or.inr ⟨t,(sub x.z x.dz).symm ▸ b,c,d,e,f⟩
  · split
    · rcases le_total q ((x.b+x.db/2:Nat):ℝ) with t|t
      · rw [Nat.cast_add] at t
        exact Or.inl ⟨a,b,c,t,e,f⟩
      · exact Or.inr ⟨a,b,t,(sub x.b x.db).symm ▸ d,e,f⟩
    · rcases le_total r ((x.v+x.dv/2:Nat):ℝ) with t|t
      · rw [Nat.cast_add] at t
        exact Or.inl ⟨a,b,c,d,e,t⟩
      · exact Or.inr ⟨a,b,c,d,t,(sub x.v x.dv).symm ▸ f⟩

-- The tensor at a leaf is reached by applying actual half-matrices on the path.
inductive Reach (th : Bool) (p q r : ℝ) : Box → Array T → Prop where
  | leaf {b w} : InBox b p q r → good th w = true → Reach th p q r b w
  | left {b w j} : j < 3 → Reach th p q r (cut b j).1 (half w j false) → Reach th p q r b w
  | right {b w j} : j < 3 → Reach th p q r (cut b j).2 (half w j true) → Reach th p q r b w

theorem pointwise (th : Bool) (n : Nat) (b : Box) (w : Array T) (ok : walk th n b w ≠ 0)
    {p q r : ℝ} (loc : InBox b p q r) (pos : 0 ≤ p)
    (d : r+5*2^100 ≤ q) (g : 100*2^200 < p*(100*2^100-r)) : Reach th p q r b w := by
  refine certificate th (fun a t => InBox a p q r → Reach th p q r a t) ?_ ?_ ?_ n b w ok loc
  · intro a t bad inp
    exact (admissible a inp.2.1 inp.2.2.2.1 inp.2.2.2.2.1 pos d g bad).elim
  · intro a t h inp
    exact Reach.leaf inp h
  · intro a t j h u v inp
    rcases halves _ _ _ _ inp j with x|x
    · exact Reach.left h (u x)
    · exact Reach.right h (v x)
end Tensor
