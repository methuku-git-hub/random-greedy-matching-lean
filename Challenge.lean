module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# On the number of uncovered vertices of a random greedy matching

Dong Yeap Kang and Abhishek Methuku, Theorem 1.2.

At every step, choose one of the remaining edges uniformly, remove its
vertices and discard all edges meeting it. Isolated vertices stay in the
vertex set. The size of that set at termination is the leave size.
-/

noncomputable section
namespace Greedy
open Finset

variable {α : Type} [DecidableEq α]

/-- An edge is a set of vertices. The edge family is simple. -/
abbrev Family (α : Type) := Finset (Finset α)

def after (H : Family α) (g : Finset α) : Family α := H.filter (Disjoint g)

def degree (H : Family α) (v : α) : ℕ := (H.filter (v ∈ ·)).card

def UniformOn (k : ℕ) (S : Finset α) (H : Family α) : Prop :=
  ∀ e ∈ H, e ⊆ S ∧ e.card = k

def Linear (H : Family α) : Prop :=
  ∀ e ∈ H, ∀ g ∈ H, e ≠ g → (e ∩ g).card ≤ 1

/-- Conditional expectation with at most the specified number of selections.
A nonempty family gives a uniform average over the next edge. -/
def leave : ℕ → Finset α → Family α → ℝ :=
  Nat.rec (motive := fun _ => Finset α → Family α → ℝ)
    (fun S _ => S.card)
    (fun _ prev S H => if H = ∅ then (S.card : ℝ) else
      (∑ g ∈ H, prev (S \ g) (after H g)) / (H.card : ℝ))

/-- At most one selection per vertex is needed for nonempty edges. -/
def expectedLeave (S : Finset α) (H : Family α) : ℝ := leave S.card S H

/-- Kang and Methuku, Theorem 1.2. The constant is chosen before the vertex
type, the hypergraph and the degree. -/
theorem mean (k : ℕ) (hk : 3 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : Type) [DecidableEq α] (S : Finset α) (H : Family α)
      (D : ℕ), 1 ≤ D → UniformOn k S H → Linear H → (∀ i ∈ S, degree H i = D) →
      expectedLeave S H ≤ K * S.card * (D:ℝ)^(-1/((k:ℝ)-1)) := by
  sorry

end Greedy
