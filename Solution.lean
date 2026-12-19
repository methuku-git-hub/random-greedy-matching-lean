module

public import Greedy.Bound

@[expose] public section

namespace Greedy

/-- Kang and Methuku, Theorem 1.2. The constant is chosen before the vertex
type, the hypergraph and the degree. -/
theorem mean (k : ℕ) (hk : 3 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : Type) [DecidableEq α] (S : Finset α) (H : Family α)
      (D : ℕ), 1 ≤ D → UniformOn k S H → Linear H → (∀ i ∈ S, degree H i = D) →
      expectedLeave S H ≤ K * S.card * (D:ℝ)^(-1/((k:ℝ)-1)) := by
  rcases hk.eq_or_lt with he|h
  · subst k
    rw [show ((↑(3:ℕ):ℝ)-1) = 2 by norm_num]
    exact Triple.three_bound
  exact large_bound h

end Greedy
