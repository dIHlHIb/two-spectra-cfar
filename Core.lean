/-
Author dIHlHIb. Written and checked with AI. No human review.
Order-theoretic part of the extremizer argument. Use ordinary < on
the test indices, and reversed < on the positive reference indices.
-/
import Std

namespace Spectra

variable {I A : Type}

/-- An entry extremal among a list and a designated starting entry. -/
private theorem extreme (lt : A → A → Prop) (v : I → A)
    (tr : ∀ x y z, lt x y → lt y z → lt x z)
    (irr : ∀ x, ¬ lt x x)
    (s : List I) (a : I) :
    ∃ p : I, ¬ lt (v p) (v a) ∧ ∀ i ∈ s, ¬ lt (v p) (v i) := by
  induction s with
  | nil => exact ⟨a, irr _, by simp⟩
  | cons b s ih =>
    obtain ⟨p, hp, hs⟩ := ih
    by_cases h : lt (v p) (v b)
    · refine ⟨b, fun hba => hp (tr _ _ _ h hba), ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact irr _
      · exact fun hbi => hs i hi (tr _ _ _ h hbi)
    · refine ⟨p, hp, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h
      · exact hs i hi

/-- Distinct indices i,j,k with i smaller than both others would permit
a strict improvement. On any finite nonempty support, absence of such a
move forces equality away from one extremal index. -/
theorem one_exception (lt : A → A → Prop) (v : I → A)
    (tr : ∀ x y z, lt x y → lt y z → lt x z)
    (irr : ∀ x, ¬ lt x x)
    (tri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (indices : List I) (cover : ∀ i, i ∈ indices) (start : I)
    (blocked : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
        lt (v i) (v j) → lt (v i) (v k) → False) :
    ∃ p : I, (∀ i, ¬ lt (v p) (v i)) ∧
      ∀ i j : I, i ≠ p → j ≠ p → v i = v j := by
  obtain ⟨p, _, hp⟩ := extreme lt v tr irr indices start
  have top : ∀ i, ¬ lt (v p) (v i) := fun i => hp i (cover i)
  have no : ∀ i j : I, i ≠ p → j ≠ p → ¬ lt (v i) (v j) := by
    intro i j hi hj hij
    have ne : i ≠ j := by
      intro h
      subst j
      exact irr _ hij
    have hip : lt (v i) (v p) := by
      rcases tri (v j) (v p) with h | h | h
      · exact tr _ _ _ hij h
      · exact h ▸ hij
      · exact False.elim (top j h)
    exact blocked i j p ne hi hj hij hip
  refine ⟨p, top, ?_⟩
  intro i j hi hj
  rcases tri (v i) (v j) with h | h | h
  · exact False.elim (no i j hi hj h)
  · exact h
  · exact False.elim (no j i hj hi h)

/-- Apply the same finite theorem in reverse order. -/
theorem reference (lt : A → A → Prop) (v : I → A)
    (tr : ∀ x y z, lt x y → lt y z → lt x z)
    (irr : ∀ x, ¬ lt x x)
    (tri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (indices : List I) (cover : ∀ i, i ∈ indices) (start : I)
    (blocked : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
        lt (v j) (v i) → lt (v k) (v i) → False) :
    ∃ p : I, (∀ i, ¬ lt (v i) (v p)) ∧
      ∀ i j : I, i ≠ p → j ≠ p → v i = v j := by
  apply one_exception (fun x y => lt y x) v
    (fun _ _ _ h g => tr _ _ _ g h) irr _ indices cover start blocked
  intro x y
  rcases tri y x with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h)

end Spectra
