module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Random greedy matching and backward comparison
-/

/-! Exact expectation for the finite random greedy matching algorithm. -/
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

variable {k : ℕ} {S : Finset α} {H : Family α} {g : Finset α}

theorem UniformOn.after (h : UniformOn k S H) (g : Finset α) :
    UniformOn k (S \ g) (Greedy.after H g) := by
  intro e he
  obtain ⟨hm, hd⟩ := mem_filter.mp he
  exact ⟨fun v hv => mem_sdiff.mpr ⟨(h e hm).1 hv, disjoint_left.mp hd.symm hv⟩, (h e hm).2⟩

theorem Linear.after (h : Linear H) (g : Finset α) : Linear (Greedy.after H g) :=
  fun e he f hf => h e (mem_filter.mp he).1 f (mem_filter.mp hf).1

theorem UniformOn.lt (h : UniformOn k S H) (hk : 0 < k) (hg : g ∈ H) :
    (S \ g).card < S.card :=
  card_lt_card (sdiff_ssubset (h _ hg).1 (card_pos.mp ((h _ hg).2.symm ▸ hk : 0 < g.card)))

theorem leave_succ (m : ℕ) (S : Finset α) (H : Family α) :
    leave (m+1) S H = if H = ∅ then (S.card : ℝ) else
      (∑ g ∈ H, leave m (S \ g) (after H g)) / (H.card : ℝ) := rfl

theorem leave_stop (m : ℕ) (S : Finset α) : leave m S ∅ = S.card := by
  cases m <;> simp [leave]

theorem leave_step (m : ℕ) (S : Finset α) (h : H.Nonempty) :
    (H.card : ℝ) * leave (m+1) S H = ∑ g ∈ H, leave m (S \ g) (after H g) := by
  rw [leave_succ, ite_eq_right h.ne_empty, mul_div_cancel₀ _ (by exact_mod_cast h.card_pos.ne')]

theorem enough (h : UniformOn k S H) (hk : 0 < k) {m m' : ℕ}
    (hm : S.card ≤ m) (hm' : S.card ≤ m') : leave m S H = leave m' S H := by
  induction m generalizing m' S H with
  | zero =>
    have he : H = ∅ := by
      by_contra! hn
      obtain ⟨g,hg⟩ := id hn
      exact (Nat.not_lt_zero _) (lt_of_lt_of_le (h.lt hk hg) hm)
    rw [he, leave_stop, leave_stop]
  | succ m ih =>
    rcases H.eq_empty_or_nonempty with he | hn
    · rw [he, leave_stop, leave_stop]
    obtain ⟨g,hg⟩ := id hn
    cases m' with
    | zero => exact False.elim ((Nat.not_lt_zero _) (lt_of_lt_of_le (h.lt hk hg) hm'))
    | succ r =>
      rw [leave_succ, leave_succ, ite_eq_right hn.ne_empty, ite_eq_right hn.ne_empty]
      congr 1
      exact sum_congr rfl fun e he => ih (h.after e)
        (Nat.le_of_lt_succ ((h.lt hk he).trans_le hm))
        (Nat.le_of_lt_succ ((h.lt hk he).trans_le hm'))

theorem expectedLeave_step (h : UniformOn k S H) (hk : 0 < k) (hn : H.Nonempty) :
    (H.card : ℝ) * expectedLeave S H = ∑ g ∈ H, expectedLeave (S \ g) (after H g) := by
  unfold expectedLeave
  rw [enough h hk le_rfl (Nat.le_succ _), leave_step _ _ hn]
  exact sum_congr rfl fun e he => enough (h.after e) hk (h.lt hk he).le le_rfl

end Greedy
end

/-! Backward comparison for the finite recursion. This replaces the construction
of a clock process and the use of optional stopping. A parameter may encode
arbitrary continuous auxiliary variables along a trajectory with no selection. -/
noncomputable section
namespace Greedy
open Finset Real Set

theorem backward {a b q L N : ℝ} {F : ℝ → ℝ} (hab : a ≤ b) (hq : 0 < q)
    (hend : L ≤ F b)
    (drift : ∀ t ∈ Set.Icc a b, ∃ v, HasDerivAt F v t ∧ v ≤ N * exp (q*t) * (F t - L)) :
    L ≤ F a := by
  let G := fun t => exp (-(N / q) * exp (q*t)) * (F t - L)
  have hG (t : ℝ) (ht : t ∈ Set.Icc a b) : ∃ u, HasDerivAt G u t ∧ u ≤ 0 := by
    obtain ⟨v,hv,h⟩ := drift t ht
    have hd := (((hasDerivAt_id' t).const_mul q).exp.const_mul (-(N / q))).exp
    refine ⟨_, hd.mul (hv.sub_const L), ?_⟩
    have hz := mul_nonpos_of_nonneg_of_nonpos
      (exp_pos (-(N/q)*exp (q*t))).le (sub_nonpos.mpr h)
    convert hz using 1
    field_simp
    ring
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ G t :=
    (hG t ht).choose_spec.1.differentiableAt
  have hm : AntitoneOn G (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableWithinAt
    · intro t ht
      obtain ⟨u,hu,hle⟩ := hG t (interior_subset ht)
      rwa [hu.deriv]
  have ha : 0 ≤ G a := (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hend)).trans
    (hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ha (exp_pos _))

variable {α β : Type} [DecidableEq α]

/-- Drift of a time-dependent quantity along one deterministic trajectory,
with specified post-selection values. -/
def jump (H : Family α) (r x : ℝ) (next : Finset α → ℝ) : ℝ :=
  r * ∑ g ∈ H, (next g - x)

/-- A finite-state supersolution. The parameter can be reset after each step. -/
structure Barrier (k : ℕ) (a b q : ℝ)
    (F : Finset α → Family α → β → ℝ → ℝ) : Prop where
  terminal : ∀ S H, UniformOn k S H → Linear H → ∀ c, (S.card : ℝ) ≤ F S H c b
  drift : ∀ S H, UniformOn k S H → Linear H → ∀ c t, t ∈ Set.Icc a b →
    ∃ (v : ℝ) (next : Finset α → β), HasDerivAt (F S H c) v t ∧
       v + jump H (exp (q*t)) (F S H c t)
         (fun g => F (S \ g) (after H g) (next g) t) ≤ 0

variable {k : ℕ} {a b q : ℝ} {F : Finset α → Family α → β → ℝ → ℝ}

theorem leave_le (m : ℕ) (S : Finset α) (H : Family α) : leave m S H ≤ S.card := by
  induction m generalizing S H with
  | zero => simp [leave]
  | succ m ih =>
    rcases H.eq_empty_or_nonempty with he | hn
    · rw [he, leave_stop]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < H.card by exact_mod_cast hn.card_pos)
    rw [leave_step m S hn, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun g _ => (ih _ _).trans
      (Nat.cast_le.mpr (Finset.card_le_card sdiff_subset))

theorem Barrier.bound (bar : Barrier k a b q F) (hk : 0 < k) (hq : 0 < q)
    {S : Finset α} {H : Family α} (h : UniformOn k S H) (hl : Linear H)
    (c : β) {s : ℝ} (hs : s ∈ Set.Icc a b) : expectedLeave S H ≤ F S H c s := by
  induction S using Finset.strongInductionOn generalizing H c s with
  | _ S ih =>
    apply backward (N := H.card) hs.2 hq
    · exact (leave_le _ S H).trans (bar.terminal S H h hl c)
    intro t ht
    have ht' : t ∈ Set.Icc a b := ⟨hs.1.trans ht.1,ht.2⟩
    obtain ⟨v, nxt, hd, hj⟩ := bar.drift S H h hl c t ht'
    refine ⟨v,hd,?_⟩
    have step : (H.card : ℝ) * expectedLeave S H = ∑ g ∈ H, expectedLeave (S \ g) (after H g) := by
      rcases H.eq_empty_or_nonempty with he | hn
      · simp [he]
      exact expectedLeave_step h hk hn
    have hlower : (H.card : ℝ) * expectedLeave S H ≤
        ∑ g ∈ H, F (S \ g) (after H g) (nxt g) t := by
      rw [step]
      apply Finset.sum_le_sum
      intro g hg
      exact ih _ (sdiff_ssubset (h _ hg).1 (Finset.card_pos.mp (by rw [(h _ hg).2]; exact hk)))
        (h.after g) (hl.after g) _ ht'
    unfold jump at hj
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hj
    linarith only [hj, mul_le_mul_of_nonneg_left hlower (exp_pos (q*t)).le]

end Greedy
end
