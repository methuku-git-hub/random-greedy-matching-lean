module

public import Greedy.Game
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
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

variable {α : Type} [DecidableEq α] {S : Finset α} {H : Family α}

lemma Linear.unit (h : Linear H) : @PairBound α _ (unitWeights α) H := by
  intro v i hi
  have hc : ((star H v).filter (i ∈ ·)).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he g hg
    simp only [mem_filter,star] at he hg
    by_contra hne
    exact hi (card_le_one.mp (h e he.1.1 g hg.1.1 hne) _ (mem_inter.mpr ⟨he.2,hg.2⟩)
      _ (mem_inter.mpr ⟨he.1.2,hg.1.2⟩))
  change (∑ _e ∈ (star H v).filter (i ∈ ·), (1:ℝ)) ≤ 1
  simpa using hc

lemma unit_reg {D : ℕ} (h : ∀ i ∈ S, (star H i).card = D) :
    ∀ i ∈ S, @degree α _ (unitWeights α) H i = D := by
  intro i hi
  change (∑ _e ∈ star H i, (1:ℝ)) = D
  simp [h i hi]

@[instance_reducible] def rescale (w : Weights α) (c : ℝ) (hc : 0 < c) : Weights α :=
  ⟨fun e => w.wt e / c, fun _ => div_pos (w.pos _) hc⟩

omit [DecidableEq α] in
lemma mass_scale (w : Weights α) {c : ℝ} (hc : 0 < c) (H : Family α) :
    @mass α (rescale w c hc) H = @mass α w H / c := by
  change (∑ e ∈ H, w.wt e / c) = (∑ e ∈ H, w.wt e) / c
  simp [div_eq_mul_inv,sum_mul]

/-- Scaling all edge weights preserves every terminal payoff, including every
tail probability. No regularity or codegree assumption is required here. -/
theorem payoff_scale (w : Weights α) {c : ℝ} (hc : 0 < c) (p : ℝ → ℝ)
    (S : Finset α) (H : Family α) :
    @payoff α _ (rescale w c hc) p S H = @payoff α _ w p S H := by
  unfold payoff
  generalize S.card = n
  induction n generalizing S H with
  | zero => rfl
  | succ n ih =>
    rw [@leave_succ α _ (rescale w c hc), @leave_succ α _ w,mass_scale]
    split
    · rfl
    have he (g : Finset α) (_ : g ∈ H) :
        (rescale w c hc).wt g * @leave α _ (rescale w c hc) p n (S \ g) (after H g) =
        w.wt g * @leave α _ w p n (S \ g) (after H g) * c⁻¹ := by
      rw [ih]; change w.wt g / c * _ = _; ring
    unfold esum
    rw [sum_congr rfl he, ← sum_mul, ← div_eq_mul_inv,div_div_div_cancel_right₀ hc.ne']

omit [DecidableEq α] in
lemma mass_copies {m : Finset α → ℕ} (hm : ∀ e ∈ H, 0 < m e) {A : Family α} (ha : A ⊆ H) :
    @mass α (copies m) A = (count m A : ℝ) := by
  unfold mass count
  rw [Nat.cast_sum]
  exact sum_congr rfl fun e he => congrArg Nat.cast (max_eq_right (show 1 ≤ m e from hm e (ha he)))

end Greedy
end
