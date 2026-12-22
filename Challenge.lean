module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# On the number of uncovered vertices of a random greedy matching

Dong Yeap Kang, Yongjin Lee and Abhishek Methuku, Theorems 1.2, 1.3 and 1.4 and Corollary 1.5.

The first target proves the weighted theorem with both conclusions. The other
three accept its conclusion as a hypothesis so that a reader can check the
deductions separately and see that they preserve the constants.
-/

noncomputable section
namespace Greedy
open Finset Real

variable {α : Type} [DecidableEq α]

/-- Distinct edge supports. Multiple copies may be recorded by their masses. -/
abbrev Family (α : Type) := Finset (Finset α)

/-- Edges still available after selecting g. -/
def after (H : Family α) (g : Finset α) : Family α := H.filter (Disjoint g)

/-- All edges are k-element subsets of S. Vertices of S may be isolated. -/
def UniformOn (k : ℕ) (S : Finset α) (H : Family α) : Prop :=
  ∀ e ∈ H, e ⊆ S ∧ e.card = k

/-- The edges containing v. -/
def star (H : Family α) (v : α) := H.filter (v ∈ ·)
/-- The edges avoiding v. -/
def miss (H : Family α) (v : α) := H.filter (v ∉ ·)

/-- Positive real weights on edge supports. Weights outside the edge family are unused and may always be set to one. -/
class Weights (α : Type) where
  wt : Finset α → ℝ
  pos : ∀ e, 0 < wt e

export Weights (wt)
variable [Weights α]

/-- Sum of the values of f over H, weighted by the given edge weights. -/
def esum (H : Family α) (f : Finset α → ℝ) : ℝ := ∑ e ∈ H, wt e * f e

/-- Total weight of H. -/
def mass (H : Family α) := ∑ e ∈ H, wt e
/-- Sum of weights of edges through v. -/
def degree (H : Family α) (v : α) := mass (star H v)

/-- Every two distinct vertices have weighted codegree at most one. -/
def PairBound (H : Family α) : Prop :=
  ∀ v i : α, i ≠ v → mass ((star H v).filter (i ∈ ·)) ≤ 1

/-- Expected terminal payoff, with a fuel counter. A step chooses each
available edge with probability equal to its weight divided by total mass. -/
def leave (p : ℝ → ℝ) : ℕ → Finset α → Family α → ℝ :=
  Nat.rec (motive := fun _ => Finset α → Family α → ℝ)
    (fun S _ => p S.card)
    (fun _ prev S H => if H = ∅ then p S.card else
      (esum H (fun g => prev (S \ g) (after H g))) / mass H)

/-- For nonempty edges at most one selection per vertex is needed. -/
def payoff (p : ℝ → ℝ) (S : Finset α) (H : Family α) : ℝ := leave p S.card S H

/-- Expected number of vertices left uncovered at termination. -/
def expectedLeave (S : Finset α) (H : Family α) := payoff id S H

/-- Probability that the number of uncovered vertices is strictly larger than u. -/
def tail (S : Finset α) (H : Family α) (u : ℝ) :=
  payoff (fun z => if u < z then 1 else 0) S H

end Greedy
end

noncomputable section
namespace Greedy
open Finset Real

/-- The two conclusions of Theorem 1.4 for fixed k, K and C. Both constants
are uniform in the vertex type, family, weights and real degree. -/
def Weighted (k : ℕ) (K C : ℝ) : Prop :=
  ∀ (α : Type) [DecidableEq α] [Weights α] (S : Finset α) (H : Family α)
    (D : ℝ), 1 ≤ D → UniformOn k S H → PairBound H → (∀ i ∈ S, degree H i = D) →
    expectedLeave S H ≤ K * S.card * D^(-1/((k:ℝ)-1)) ∧
    (exp 1 < D → tail S H (K * S.card * D^(-1/((k:ℝ)-1))) ≤ C / log (log D))

/-- Giving each edge weight one makes selection uniform. -/
@[instance_reducible] def unitWeights (α : Type) : Weights α := ⟨fun _ => 1, fun _ => one_pos⟩
/-- Distinct edges intersect in at most one vertex. -/
def Linear {α : Type} [DecidableEq α] (H : Family α) : Prop :=
  ∀ e ∈ H, ∀ g ∈ H, e ≠ g → (e ∩ g).card ≤ 1

/-- Weights for uniform choice among copies. The supported edges have strictly positive integral multiplicities.
The values off the support have no effect. -/
@[instance_reducible] def copies {α : Type} (m : Finset α → ℕ) : Weights α :=
  ⟨fun e => (max 1 (m e) : ℕ), fun _ => Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))⟩

/-- Number of edge copies in a family, counting multiplicities m. -/
def count {α : Type} (m : Finset α → ℕ) (H : Family α) := ∑ e ∈ H, m e

/-- Every pair has codegree at most L, and some pair in S attains L. -/
def MaxCodegree {α : Type} [DecidableEq α] (m : Finset α → ℕ) (S : Finset α)
    (H : Family α) (L : ℕ) : Prop :=
  (∀ v i, i ≠ v → count m ((star H v).filter (i ∈ ·)) ≤ L) ∧
  (∃ v ∈ S, ∃ i ∈ S, i ≠ v ∧ count m ((star H v).filter (i ∈ ·)) = L)

/-- Kang, Lee and Methuku, Theorem 1.4, both parts. The same constant K is
used in the expectation bound and the strict upper tail. -/
theorem weighted (k : ℕ) (hk : 3 ≤ k) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ Weighted k K C := by
  sorry

/-- Theorem 1.2 from 1.4, by taking all weights equal to one. -/
theorem mean {k : ℕ} {K C : ℝ} (_hk : 3 ≤ k) (h : Weighted k K C)
    (α : Type) [DecidableEq α] (S : Finset α) (H : Family α) (D : ℕ)
    (hd : 1 ≤ D) (hu : UniformOn k S H) (hl : Linear H)
    (reg : ∀ i ∈ S, (star H i).card = D) :
    @expectedLeave α _ (unitWeights α) S H ≤ K * S.card * (D:ℝ)^(-1/((k:ℝ)-1)) := by
  sorry

/-- Theorem 1.3 with the very same K, since 3 > exp 1. -/
theorem probability {k : ℕ} {K C : ℝ} (_hk : 3 ≤ k) (h : Weighted k K C)
    (α : Type) [DecidableEq α] (S : Finset α) (H : Family α) (D : ℕ)
    (hd : 3 ≤ D) (hu : UniformOn k S H) (hl : Linear H)
    (reg : ∀ i ∈ S, (star H i).card = D) :
    @tail α _ (unitWeights α) S H (K * S.card * (D:ℝ)^(-1/((k:ℝ)-1))) ≤ C/log (log D) := by
  sorry

/-- Corollary 1.5. Uniform choice among the copies gives a support transition
with probability m(e) divided by the sum of the remaining multiplicities. -/
theorem codegree {k : ℕ} {K C : ℝ} (h : Weighted k K C)
    (α : Type) [DecidableEq α] (S : Finset α) (H : Family α) (m : Finset α → ℕ)
    (D₀ L : ℕ) (hp : 0 < L) (hu : UniformOn k S H)
    (hm : ∀ e ∈ H, 0 < m e) (hl : MaxCodegree m S H L)
    (reg : ∀ i ∈ S, count m (star H i) = D₀) :
    let D := (D₀:ℝ) / L
    @expectedLeave α _ (copies m) S H ≤ K * S.card * D^(-1/((k:ℝ)-1)) ∧
    (exp 1 < D → @tail α _ (copies m) S H (K * S.card * D^(-1/((k:ℝ)-1))) ≤ C/log (log D)) := by
  sorry

end Greedy
end
