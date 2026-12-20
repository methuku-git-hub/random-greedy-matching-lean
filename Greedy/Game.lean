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

/-! Exact terminal law for the finite random greedy matching algorithm. -/
noncomputable section
namespace Greedy
open Finset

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

macro:max "∑ᵂ " e:ident " ∈ " H:term ", " f:term:67 : term =>
  `(esum $H (fun $e => $f))

variable {k : ℕ} {S : Finset α} {H : Family α} {g : Finset α}

omit [Weights α] in
theorem UniformOn.after (h : UniformOn k S H) (g : Finset α) :
    UniformOn k (S \ g) (Greedy.after H g) := by
  intro e he
  obtain ⟨hm, hd⟩ := mem_filter.mp he
  exact ⟨fun v hv => mem_sdiff.mpr ⟨(h e hm).1 hv, disjoint_left.mp hd.symm hv⟩, (h e hm).2⟩

omit [DecidableEq α] in
lemma wt_nn (e : Finset α) : 0 ≤ wt e := (Weights.pos _).le
omit [DecidableEq α] in
lemma mass_nn (H : Family α) : 0 ≤ mass H := sum_nonneg fun _ _ => wt_nn _
omit [DecidableEq α] in
lemma mass_pos (h : H.Nonempty) : 0 < mass H := sum_pos (fun _ _ => Weights.pos _) h
omit [DecidableEq α] in
lemma mass_mono {K : Family α} (h : H ⊆ K) : mass H ≤ mass K :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => wt_nn _

variable {f b : Finset α → ℝ}

omit [DecidableEq α] in
lemma econgr (h : ∀ e ∈ H, f e = b e) : esum H f = esum H b :=
  sum_congr rfl fun e he => congrArg (wt e * ·) (h e he)
omit [DecidableEq α] in
lemma ele (h : ∀ e ∈ H, f e ≤ b e) : esum H f ≤ esum H b :=
  sum_le_sum fun e he => mul_le_mul_of_nonneg_left (h e he) (wt_nn e)
omit [DecidableEq α] in
lemma enn (h : ∀ e ∈ H, 0 ≤ f e) : 0 ≤ esum H f :=
  sum_nonneg fun e he => mul_nonneg (wt_nn _) (h e he)
omit [DecidableEq α] in
@[simp] lemma eempty (f : Finset α → ℝ) : esum ∅ f = 0 := by simp [esum]
omit [DecidableEq α] in
@[simp] lemma ezero (H : Family α) : (∑ᵂ _e ∈ H, (0:ℝ)) = 0 := by simp [esum]
omit [DecidableEq α] in
lemma econst (H : Family α) (c : ℝ) : (∑ᵂ _e ∈ H, c) = mass H * c := by
  simp [esum,mass,sum_mul]
omit [DecidableEq α] in
lemma eadd (H : Family α) (f b : Finset α → ℝ) :
    (∑ᵂ e ∈ H, (f e + b e)) = esum H f + esum H b := by simp [esum,mul_add,sum_add_distrib]
omit [DecidableEq α] in
lemma esub (H : Family α) (f b : Finset α → ℝ) :
    (∑ᵂ e ∈ H, (f e - b e)) = esum H f - esum H b := by simp [esum,mul_sub,sum_sub_distrib]
omit [DecidableEq α] in
lemma emul (H : Family α) (f : Finset α → ℝ) (c : ℝ) :
    esum H f * c = ∑ᵂ e ∈ H, f e * c := by simp [esum,sum_mul,mul_assoc]
omit [DecidableEq α] in
lemma mule (H : Family α) (f : Finset α → ℝ) (c : ℝ) :
    c * esum H f = ∑ᵂ e ∈ H, c * f e := by simp [esum,mul_sum,mul_left_comm]
omit [DecidableEq α] in
lemma ediv (H : Family α) (f : Finset α → ℝ) (c : ℝ) :
    esum H f / c = ∑ᵂ e ∈ H, f e / c := by simp [esum,div_eq_mul_inv,sum_mul,mul_assoc]
omit [DecidableEq α] in
lemma ecomm {K : Family α} {f : Finset α → Finset α → ℝ} :
    (∑ᵂ e ∈ H, ∑ᵂ g ∈ K, f e g) = ∑ᵂ g ∈ K, ∑ᵂ e ∈ H, f e g := by
  simp only [esum,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]
omit [DecidableEq α] in
lemma evcomm {f : Finset α → α → ℝ} :
    (∑ᵂ e ∈ H, ∑ i ∈ S, f e i) = ∑ i ∈ S, ∑ᵂ e ∈ H, f e i := by
  simp only [esum,mul_sum]; rw [sum_comm]
omit [DecidableEq α] in
lemma vecomm {f : α → Finset α → ℝ} :
    (∑ i ∈ S, ∑ᵂ e ∈ H, f i e) = ∑ᵂ e ∈ H, ∑ i ∈ S, f i e := evcomm.symm

omit [DecidableEq α] in
lemma efilter (p : Finset α → Prop) [DecidablePred p] (f : Finset α → ℝ) :
    esum (H.filter p) f = ∑ᵂ e ∈ H, if p e then f e else 0 := by
  simp [esum,sum_filter,mul_ite]
omit [DecidableEq α] in
lemma esplit (H : Family α) (p : Finset α → Prop) [DecidablePred p] (f : Finset α → ℝ) :
    esum (H.filter p) f + esum (H.filter fun e => ¬ p e) f = esum H f :=
  sum_filter_add_sum_filter_not H p _
lemma PairBound.after (h : PairBound H) (g : Finset α) : PairBound (Greedy.after H g) := by
  intro v i hi
  refine (mass_mono ?_).trans (h v i hi)
  exact filter_subset_filter _ (filter_subset_filter _ (filter_subset _ _))

omit [Weights α] in
theorem UniformOn.lt (h : UniformOn k S H) (hk : 0 < k) (hg : g ∈ H) :
    (S \ g).card < S.card :=
  card_lt_card (sdiff_ssubset (h _ hg).1 (card_pos.mp ((h _ hg).2.symm ▸ hk : 0 < g.card)))

variable {p : ℝ → ℝ}

theorem leave_succ (m : ℕ) (S : Finset α) (H : Family α) :
    leave p (m+1) S H = if H = ∅ then p S.card else
      (∑ᵂ g ∈ H, leave p m (S \ g) (after H g)) / mass H := rfl

theorem leave_stop (m : ℕ) (S : Finset α) : leave p m S ∅ = p S.card := by
  cases m <;> simp [leave]

theorem leave_step (m : ℕ) (S : Finset α) (h : H.Nonempty) :
    mass H * leave p (m+1) S H = ∑ᵂ g ∈ H, leave p m (S \ g) (after H g) := by
  rw [leave_succ, ite_eq_right h.ne_empty, mul_div_cancel₀ _ (mass_pos h |>.ne')]

theorem enough (h : UniformOn k S H) (hk : 0 < k) {m m' : ℕ}
    (hm : S.card ≤ m) (hm' : S.card ≤ m') : leave p m S H = leave p m' S H := by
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
      exact econgr fun e he => ih (h.after e)
        (Nat.le_of_lt_succ ((h.lt hk he).trans_le hm))
        (Nat.le_of_lt_succ ((h.lt hk he).trans_le hm'))

theorem payoff_step (h : UniformOn k S H) (hk : 0 < k) (hn : H.Nonempty) :
    mass H * payoff p S H = ∑ᵂ g ∈ H, payoff p (S \ g) (after H g) := by
  unfold payoff
  rw [enough h hk le_rfl (Nat.le_succ _), leave_step _ _ hn]
  exact econgr fun e he => enough (h.after e) hk (h.lt hk he).le le_rfl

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

variable {α β : Type} [DecidableEq α] [Weights α]

/-- Drift of a time-dependent quantity along one deterministic trajectory,
with specified post-selection values. -/
def jump (H : Family α) (r x : ℝ) (next : Finset α → ℝ) : ℝ :=
  r * ∑ᵂ g ∈ H, (next g - x)

/-- A finite-state supersolution. The parameter can be reset after each step. -/
structure Barrier (k : ℕ) (a b q : ℝ)
    (F : Finset α → Family α → β → ℝ → ℝ) (p : ℝ → ℝ := id) : Prop where
  terminal : ∀ S H, UniformOn k S H → PairBound H → ∀ c, p S.card ≤ F S H c b
  drift : ∀ S H, UniformOn k S H → PairBound H → ∀ c t, t ∈ Set.Icc a b →
    ∃ (v : ℝ) (next : Finset α → β), HasDerivAt (F S H c) v t ∧
       v + jump H (exp (q*t)) (F S H c t)
         (fun g => F (S \ g) (after H g) (next g) t) ≤ 0

variable {k : ℕ} {a b q : ℝ} {F : Finset α → Family α → β → ℝ → ℝ}

variable {p : ℝ → ℝ}
theorem leave_le (hp : Monotone p) (m : ℕ) (S : Finset α) (H : Family α) : leave p m S H ≤ p S.card := by
  induction m generalizing S H with
  | zero => simp [leave]
  | succ m ih =>
    rcases H.eq_empty_or_nonempty with he | hn
    · rw [he, leave_stop]
    apply le_of_mul_le_mul_left _ (mass_pos hn)
    rw [leave_step m S hn, ← econst]
    exact ele fun g _ => (ih _ _).trans <| hp
      (Nat.cast_le.mpr (Finset.card_le_card sdiff_subset))

theorem Barrier.payoff_bound (bar : Barrier k a b q F p) (hp : Monotone p) (hk : 0 < k) (hq : 0 < q)
    {S : Finset α} {H : Family α} (h : UniformOn k S H) (hl : PairBound H)
    (c : β) {s : ℝ} (hs : s ∈ Set.Icc a b) : payoff p S H ≤ F S H c s := by
  induction S using Finset.strongInductionOn generalizing H c s with
  | _ S ih =>
    apply backward (N := mass H) hs.2 hq
    · exact (leave_le hp _ S H).trans (bar.terminal S H h hl c)
    intro t ht
    have ht' : t ∈ Set.Icc a b := ⟨hs.1.trans ht.1,ht.2⟩
    obtain ⟨v, nxt, hd, hj⟩ := bar.drift S H h hl c t ht'
    refine ⟨v,hd,?_⟩
    have step : mass H * payoff p S H = ∑ᵂ g ∈ H, payoff p (S \ g) (after H g) := by
      rcases H.eq_empty_or_nonempty with he | hn
      · simp [he,mass]
      exact payoff_step h hk hn
    have hlower : mass H * payoff p S H ≤
        ∑ᵂ g ∈ H, F (S \ g) (after H g) (nxt g) t := by
      rw [step]
      apply ele
      intro g hg
      exact ih _ (sdiff_ssubset (h _ hg).1 (Finset.card_pos.mp (by rw [(h _ hg).2]; exact hk)))
        (h.after g) (hl.after g) _ ht'
    unfold jump at hj
    rw [esub, econst] at hj
    linarith only [hj, mul_le_mul_of_nonneg_left hlower (exp_pos (q*t)).le]


theorem Barrier.bound (bar : Barrier k a b q F) (hk : 0 < k) (hq : 0 < q)
    {S : Finset α} {H : Family α} (h : UniformOn k S H) (hl : PairBound H)
    (c : β) {s : ℝ} (hs : s ∈ Set.Icc a b) : expectedLeave S H ≤ F S H c s :=
  bar.payoff_bound monotone_id hk hq h hl c hs

end Greedy
end
