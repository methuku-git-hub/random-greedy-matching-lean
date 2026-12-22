module

public import Greedy.Large
public import Greedy.Triple

@[expose] public section

namespace Greedy
open Finset Real

/-- Kang, Lee and Methuku, Theorem 1.4, both parts. The same constant K is
used in the expectation bound and the strict upper tail. -/
theorem weighted (k : ℕ) (hk : 3 ≤ k) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ Weighted k K C := by
  rcases hk.eq_or_lt with he|h
  · subst k; exact Triple.Early.result
  exact Large.result h

/-- Theorem 1.2 from 1.4, by taking all weights equal to one. -/
theorem mean {k : ℕ} {K C : ℝ} (_hk : 3 ≤ k) (h : Weighted k K C)
    (α : Type) [DecidableEq α] (S : Finset α) (H : Family α) (D : ℕ)
    (hd : 1 ≤ D) (hu : UniformOn k S H) (hl : Linear H)
    (reg : ∀ i ∈ S, (star H i).card = D) :
    @expectedLeave α _ (unitWeights α) S H ≤ K * S.card * (D:ℝ)^(-1/((k:ℝ)-1)) :=
  (@h α _ (unitWeights α) S H D (by exact_mod_cast hd) hu hl.unit (unit_reg reg)).1

/-- Theorem 1.3 with the very same K, since 3 > exp 1. -/
theorem probability {k : ℕ} {K C : ℝ} (_hk : 3 ≤ k) (h : Weighted k K C)
    (α : Type) [DecidableEq α] (S : Finset α) (H : Family α) (D : ℕ)
    (hd : 3 ≤ D) (hu : UniformOn k S H) (hl : Linear H)
    (reg : ∀ i ∈ S, (star H i).card = D) :
    @tail α _ (unitWeights α) S H (K * S.card * (D:ℝ)^(-1/((k:ℝ)-1))) ≤ C/log (log D) :=
  (@h α _ (unitWeights α) S H D (by exact_mod_cast (show 1 ≤ D by omega)) hu hl.unit
    (unit_reg reg)).2 (exp_one_lt_three.trans_le (by exact_mod_cast hd))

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
  have hp' : (0:ℝ) < L := Nat.cast_pos.mpr hp
  have hd : 1 ≤ (D₀:ℝ) / L := by
    obtain ⟨v,hv,i,_,_,hi⟩ := hl.2
    apply (one_le_div hp').mpr
    rw [← reg v hv,← hi]
    exact Nat.cast_le.mpr (sum_le_sum_of_subset (filter_subset _ _))
  let w := rescale (copies m) L hp'
  have hc : @PairBound α _ w H := by
    intro v i hne
    rw [mass_scale,mass_copies hm (A := (star H v).filter (i ∈ ·)) ((filter_subset _ _).trans (filter_subset _ _))]
    exact (div_le_one hp').mpr (Nat.cast_le.mpr (hl.1 v i hne))
  have hr (i) (hi : i ∈ S) : @degree α _ w H i = (D₀:ℝ) / L := by
    rw [degree,mass_scale,mass_copies hm (A := star H i) (filter_subset _ _),reg i hi]
  have hh := @h α _ w S H _ hd hu hc hr
  unfold expectedLeave tail w at hh
  simp only [payoff_scale] at hh
  exact hh

end Greedy
