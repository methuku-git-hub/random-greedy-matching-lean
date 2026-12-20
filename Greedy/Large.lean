module

public import Greedy.Quadratic
public import Greedy.Statements

@[expose] public section

/-!
# Terminal tail estimates and uniformity at least four

A local comparison stops charging fluctuations once the score dominates the
maximal possible payoff. A higher degree moment controls the squared jumps.
The last theorem in this file treats both conclusions for every k ≥ 4.
-/

/-! A local comparison for terminal probabilities. The squared positive
part pays only for fluctuations above the initial upper bound. -/
noncomputable section
namespace Greedy
open Finset Real Filter Topology

def hinge (a : ℝ) := (max a 0)^2
def slopeP (a : ℝ) := 2*max a 0
lemma hinge_D (a : ℝ) : HasDerivAt hinge (slopeP a) a := by
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · rw [slopeP,max_eq_right ha.le,mul_zero]
    refine (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ha] with x hx
    simp [hinge,max_eq_right hx.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : ContinuousAt (fun t : ℝ => max t 0) 0 := by fun_prop
    rw [show slopeP 0 = (fun t : ℝ => max t 0) 0 by norm_num [slopeP]]
    refine (h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x ≠ 0 := hx
    rcases le_total x 0 with hl|hl
    · simp [hinge,max_eq_right hl]
    simp only [smul_eq_mul,hinge,zero_add,max_eq_left hl,max_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sub_zero]
    field_simp
  · rw [slopeP,max_eq_left ha.le]
    refine HasDerivAt.congr_of_eventuallyEq (f := fun x : ℝ => x^2) ?_ ?_
    · simpa using (hasDerivAt_id' a).fun_pow 2
    filter_upwards [lt_mem_nhds ha] with x hx
    rw [hinge,max_eq_left hx.le]

lemma hinge_step (x y : ℝ) :
    hinge y - hinge x ≤ slopeP x * (y-x) + (y-x)^2 := by
  unfold hinge slopeP
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]; nlinarith [sq_nonneg (y-x)]
  · rw [max_eq_right hx,max_eq_left hy]; nlinarith
  · rw [max_eq_left hx,max_eq_right hy]; nlinarith [sq_nonneg y]
  · rw [max_eq_left hx,max_eq_left hy]; exact le_of_eq (by ring)

theorem backward_local {a b q L M : ℝ} {F : ℝ → ℝ} (hab : a ≤ b) (hq : 0 < q)
    (hend : L ≤ F b)
    (drift : ∀ t ∈ Set.Icc a b, ∃ v, HasDerivAt F v t ∧
      (F t < L → v ≤ M * exp (q*t) * (F t - L))) : L ≤ F a := by
  let G := fun t => exp (-(M / q) * exp (q*t)) * (L - F t)
  have hG (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∃ u, HasDerivAt (fun s => hinge (G s)) u t ∧ 0 ≤ u := by
    obtain ⟨v,hv,h⟩ := drift t ht
    have hd := (((hasDerivAt_id' t).const_mul q).exp.const_mul (-(M / q))).exp
    refine ⟨_,(hinge_D (G t)).comp t (hd.mul (hv.const_sub L)),?_⟩
    rcases le_or_gt L (F t) with hL|hL
    · have hg : G t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hL)
      rw [slopeP,max_eq_right hg,mul_zero,zero_mul]
    apply mul_nonneg (show 0 ≤ slopeP (G t) by unfold slopeP; positivity)
    have hz := mul_nonneg (exp_pos (-(M/q)*exp (q*t))).le (sub_nonneg.mpr (h hL))
    convert hz using 1
    field_simp; ring
  have hm : MonotoneOn (fun s => hinge (G s)) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht => (hG t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht => (hG t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨u,hu,h⟩ := hG t (interior_subset ht)
      rwa [hu.deriv]
  have he := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hb : G b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hend)
  change hinge (G a) ≤ hinge (G b) at he
  by_contra! h
  have ha : 0 < G a := mul_pos (exp_pos _) (sub_pos.mpr h)
  rw [hinge,hinge,max_eq_right hb,max_eq_left ha.le] at he
  linarith [sq_pos_of_pos ha]

variable {α : Type} [DecidableEq α] [Weights α] {H : Family α} {S : Finset α}
    {k : ℕ} {q a b t r : ℝ}

def qv (H : Family α) (r x : ℝ) (next : Finset α → ℝ) :=
  r * ∑ᵂ g ∈ H, (next g-x)^2

omit [DecidableEq α] in
lemma hinge_jump (hr : 0 ≤ r) (H : Family α) (l x : ℝ) (f : Finset α → ℝ) :
    jump H r (hinge (x-l)) (fun g => hinge (f g-l)) ≤
      slopeP (x-l)*jump H r x f + qv H r x f := by
  unfold jump qv
  rw [mul_left_comm,← mul_add,mule H _ (slopeP _),← eadd]
  apply mul_le_mul_of_nonneg_left _ hr
  apply ele
  intro g _
  simpa only [sub_sub_sub_cancel_right] using hinge_step (x-l) (f g-l)

abbrev Score (α : Type) := Finset α → Family α → ℝ → ℝ

def step (S : Finset α) (H : Family α) (t : ℝ) (F : Score α) (g : Finset α) :=
  F (S \ g) (after H g) t

def Rate (S : Finset α) (H : Family α) (t r : ℝ) (F : Score α) (d : ℝ) :=
  ∃ v, HasDerivAt (F S H) v t ∧ v + jump H r (F S H t) (step S H t F) ≤ d

def out (u : ℝ) (S : Finset α) (H : Family α) := tail S H u

lemma out_le (u : ℝ) (S : Finset α) (H : Family α) :
    out u S H ≤ if u < S.card then 1 else 0 := by
  apply leave_le (p := fun x => if u < x then 1 else 0)
  intro a b hab
  dsimp
  split_ifs <;> norm_num
  all_goals linarith

theorem local_score {F : Score α} {u d : ℝ} (hk : 0 < k) (hq : 0 < q) (hd : 0 < d)
    (term : ∀ S H, UniformOn k S H → PairBound H → d * out u S H ≤ F S H b)
    (rate : ∀ S H, UniformOn k S H → PairBound H → ∀ t ∈ Set.Icc a b,
      ∃ v, HasDerivAt (F S H) v t ∧
        (F S H t < d → v + jump H (exp (q*t)) (F S H t) (step S H t F) ≤ 0))
    (h : UniformOn k S H) (hl : PairBound H) (ht : t ∈ Set.Icc a b) :
    d * out u S H ≤ F S H t := by
  induction S using Finset.strongInductionOn generalizing H t with
  | _ S ih =>
    apply backward_local (M := mass H) ht.2 hq (term S H h hl)
    intro s hs
    have ht' : s ∈ Set.Icc a b := ⟨ht.1.trans hs.1,hs.2⟩
    obtain ⟨v,hv,hj⟩ := rate S H h hl s ht'
    refine ⟨v,hv,fun hf => ?_⟩
    have h₁ : out u S H ≤ 1 := (out_le _ _ _).trans (by split <;> norm_num)
    specialize hj (hf.trans_le (mul_le_of_le_one_right hd.le h₁))
    have he : mass H * out u S H = ∑ᵂ g ∈ H, out u (S \ g) (after H g) := by
      rcases H.eq_empty_or_nonempty with he | hn
      · simp [he,mass]
      exact payoff_step (p := fun x => if u < x then 1 else 0) h hk hn
    have hb : mass H * (d * out u S H) ≤ esum H (step S H s F) := by
      rw [mul_left_comm,he,mule]
      apply ele
      intro g hg
      exact ih _ (sdiff_ssubset (h _ hg).1 (Finset.card_pos.mp (by rw [(h _ hg).2]; exact hk)))
        (h.after g) (hl.after g) ht'
    unfold jump at hj
    rw [esub,econst] at hj
    linarith only [hj,mul_le_mul_of_nonneg_left hb (exp_pos (q*s)).le]

end Greedy
end

noncomputable section
namespace Greedy
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {H : Family α} {S : Finset α}
    {k : ℕ} {q a b t r L ε c D : ℝ} {F Z : Score α}

def shield (F Z : Score α) (L ε c : ℝ) : Score α :=
  fun S H t => hinge (F S H t-L) + ε*L*(Z S H t + (-t*c)*F S H t)

lemma shield_rate (hr : 0 ≤ r) (ht : t ≤ 0) (hL : 0 < L) (hε : 0 < ε) (hc : 0 ≤ c)
    (hF : 0 ≤ F S H t)
    (hf : Rate S H t r F 0) (hz : Rate S H t r Z (D * F S H t))
    (hv : ε * Z S H t < L →
       qv H r (F S H t) (step S H t F) ≤ ε*L*((c-D)*F S H t)) :
    ∃ v, HasDerivAt (shield F Z L ε c S H) v t ∧
        (shield F Z L ε c S H t < L^2 →
          v + jump H r (shield F Z L ε c S H t) (step S H t (shield F Z L ε c)) ≤ 0) := by
  obtain ⟨u,hu,hh⟩ := hf
  obtain ⟨z,hz,hz'⟩ := hz
  have hd := (hinge_D (F S H t - L)).comp t (hu.sub_const L)
  have hm := (((hasDerivAt_id' t).neg.mul_const c).fun_mul hu)
  refine ⟨_,hd.fun_add ((hz.fun_add hm).const_mul (ε*L)),fun hl => ?_⟩
  have hp : 0 ≤ -t*c := mul_nonneg (neg_nonneg.mpr ht) hc
  have hs : ε * Z S H t < L := by
    apply lt_of_mul_lt_mul_right _ hL.le
    unfold shield at hl
    linarith only [hl,show 0 ≤ hinge (F S H t - L) from sq_nonneg _,
      mul_nonneg (mul_nonneg hε.le hL.le) (mul_nonneg hp hF)]
  specialize hv hs
  have h₁ := hinge_jump hr H L (F S H t) (step S H t F)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ slopeP (F S H t-L) by unfold slopeP; positivity) hh
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hp hh
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add hz' h₃) (mul_nonneg hε.le hL.le)
  unfold step shield at *
  rw [jump_add,jump_scale,jump_add,jump_scale]
  simp only [Pi.neg_apply]
  linarith only [h₁,h₂,h₄,hv]

theorem concentrate (hk : 0 < k) (hq : 0 < q) (ha : a ≤ 0) (hL : 0 < L) (hε : 0 < ε)
    (hc : 0 ≤ c) (hf : Barrier k a 0 q (fun S H (_ : Unit) => F S H))
    (pos : ∀ S H, UniformOn k S H → PairBound H → ∀ t ∈ Set.Icc a 0, 0 ≤ F S H t ∧ 0 ≤ Z S H t)
    (hz : ∀ S H, UniformOn k S H → PairBound H → ∀ t ∈ Set.Icc a 0,
       Rate S H t (exp (q*t)) Z (D * F S H t))
    (hv : ∀ S H, UniformOn k S H → PairBound H → ∀ t ∈ Set.Icc a 0,
       ε * Z S H t < L → qv H (exp (q*t)) (F S H t) (step S H t F) ≤ ε*L*((c-D)*F S H t))
    (h : UniformOn k S H) (hl : PairBound H)
    (hi : F S H a ≤ L) (hi' : Z S H a ≤ L) :
    tail S H (2*L) ≤ ε * (1 + -a*c) := by
  have ht (U K) (hu : UniformOn k U K) (hp : PairBound K) :
      L^2 * out (2*L) U K ≤ shield F Z L ε c U K 0 := by
    have h₁ := hf.terminal U K hu hp ()
    have h₂ := (pos U K hu hp 0 ⟨ha,le_rfl⟩).2
    have hw := mul_nonneg (mul_nonneg hε.le hL.le) h₂
    refine (mul_le_mul_of_nonneg_left (out_le _ _ _) (sq_nonneg L)).trans ?_
    simp only [shield,neg_zero,zero_mul,add_zero]
    split
    next h₃ =>
      have hx : L ≤ F U K 0 - L := by simp only [id_eq] at h₁; linarith only [h₁,h₃]
      rw [mul_one,hinge,max_eq_left (hL.le.trans hx)]
      exact (pow_le_pow_left₀ hL.le hx _).trans (le_add_of_nonneg_right hw)
    rw [mul_zero]
    exact add_nonneg (sq_nonneg _) hw
  have hi'' := local_score hk hq (sq_pos_of_pos hL) ht (a := a) (fun U K hu hp t ht' => by
    obtain ⟨v,_,hd,hb⟩ := hf.drift U K hu hp () t ht'
    exact shield_rate (exp_pos _).le ht'.2 hL hε hc (pos U K hu hp t ht').1
      ⟨v,hd,hb⟩ (hz U K hu hp t ht') (hv U K hu hp t ht')) h hl ⟨le_rfl,ha⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
  refine hi''.trans ?_
  rw [shield,hinge,max_eq_right (sub_nonpos.mpr hi)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hi'
    (mul_le_mul_of_nonneg_left hi (mul_nonneg (neg_nonneg.mpr ha) hc))) (mul_nonneg hε.le hL.le)]

end Greedy
end

noncomputable section
namespace Greedy
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {H : Family α} {S g : Finset α}
    {k : ℕ} {q r b w : ℝ}

lemma row (h : UniformOn k S H) (hk : (k:ℝ) = q+1) (r : ℝ) (i : α) :
    r * ∑ j ∈ S, N H i j = q*y H r i := by
  have he : (∑ j ∈ S, N H i j) = ∑ᵂ e ∈ star H i, ∑ _j ∈ e.erase i, (1:ℝ) := by
    have hh : (∑ j ∈ S, ∑ᵂ _e ∈ link H i j, (1:ℝ)) =
        ∑ᵂ e ∈ star H i, ∑ _j ∈ e.erase i, (1:ℝ) := by
      simp only [esum,mul_sum]
      apply sum_comm'
      intro j e
      simp only [link,mem_filter]
      exact ⟨fun t => t.2.symm,fun t => ⟨(h e (mem_star.mp t.2).1).1
        (mem_of_mem_erase t.1),t.symm⟩⟩
    simpa only [N,econst,mul_one] using hh
  have hc (e) (he : e ∈ star H i) : (∑ _j ∈ e.erase i, (1:ℝ)) = q := by
    obtain ⟨he,hi⟩ := mem_star.mp he
    rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),
      (h e he).2,hk,Nat.cast_one,add_sub_cancel_right]
  rw [he,econgr hc,econst,y,degree]; ring

lemma size_lb (h : UniformOn k S H) (hl : PairBound H) (hk : (k:ℝ) = q+1)
    (hq : 1 ≤ q) (hs : S.Nonempty) {D : ℝ} (reg : ∀ i ∈ S, degree H i = D) :
    D ≤ S.card := by
  obtain ⟨i,hi⟩ := hs
  have hn := sum_le_sum (s := S) fun j _ => N_le hl i j
  rw [sum_const,nsmul_eq_mul,mul_one] at hn
  have he := row h hk 1 i
  rw [one_mul,y,one_mul,reg i hi] at he
  rw [he] at hn
  exact (le_mul_of_one_le_left (by rw [← reg i hi]; exact mass_nn _) hq).trans hn

lemma weighted_sq {β : Type} (s : Finset β) (u v : β → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, u i*v i)^2 ≤ (∑ i ∈ s, u i)*(∑ i ∈ s, u i*(v i)^2) := by
  have hh := sum_le_sum (s := s) fun i hi => sum_le_sum (s := s) fun j hj =>
    (show 2*(u i*v i)*(u j*v j) ≤ (u i*v i^2)*u j+u i*(u j*v j^2) by
      linarith only [mul_nonneg (mul_nonneg (hu i hi) (hu j hj)) (sq_nonneg (v i-v j))])
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at hh
  linarith only [hh]

/-- The cost of a change at vertex i. A covered vertex contributes one.
A surviving vertex contributes its lost scaled degree. -/
def changeCost (H : Family α) (r : ℝ) (g : Finset α) (i : α) :=
  if i ∈ g then (1:ℝ) else loss H r i g
lemma cost_nn (hr : 0 ≤ r) (H : Family α) (g : Finset α) (i : α) :
    0 ≤ changeCost H r g i := by unfold changeCost; split; exact zero_le_one; exact loss_nn hr _ _ _

lemma cost_total (h : UniformOn k S H) (hk : (k:ℝ) = q+1) (hq : 1 ≤ q)
    (hr : 0 ≤ r) (hb : 1 ≤ b) (hy : ∀ i ∈ S, y H r i ≤ b) (hg : g ∈ H) :
    ∑ i ∈ S, changeCost H r g i ≤ (k:ℝ)^2*b := by
  have hi (i : α) (_ : i ∈ S) :
      changeCost H r g i ≤ ind g i + r*(∑ j ∈ g, N H j i) := by
    by_cases hm : i ∈ g
    · rw [changeCost,ind,ite_eq_left hm,ite_eq_left hm]
      exact le_add_of_nonneg_right (mul_nonneg hr (sum_nonneg fun _ _ => N_nn _ _ _))
    rw [changeCost,ind,ite_eq_right hm,ite_eq_right hm,zero_add]
    simp_rw [N_symm H _ i]
    exact loss_N (mem_miss.mpr ⟨hg,hm⟩) hr
  refine (sum_le_sum hi).trans ?_
  have hc : (∑ i ∈ S, ind g i) = (k:ℝ) := by
    unfold ind
    rw [sum_boole,show S.filter (· ∈ g) = g by
      ext j; rw [mem_filter]; exact and_iff_right_of_imp fun hj => (h g hg).1 hj,(h g hg).2]
  rw [sum_add_distrib,hc]
  rw [← mul_sum,sum_comm,mul_sum]
  have hh := sum_le_sum (s := g) fun i hi =>
    (row h hk r i).trans_le (mul_le_mul_of_nonneg_left (hy i ((h _ hg).1 hi)) (by linarith))
  rw [sum_const,nsmul_eq_mul,(h _ hg).2] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k),
    congrArg (fun x => (k:ℝ)*x*b) hk]

lemma cost_rate (h : UniformOn k S H) (hk : (k:ℝ) = q+1) (hq : 1 ≤ q)
    (hr : 0 ≤ r) (hb : 1 ≤ b) (hy : ∀ i ∈ S, y H r i ≤ b) (i : α) (hi : i ∈ S) :
    r * (∑ᵂ g ∈ H, changeCost H r g i) ≤ k*b^2 := by
  have he : (∑ᵂ g ∈ H, changeCost H r g i) =
      degree H i + ∑ᵂ g ∈ miss H i, loss H r i g := by
    rw [← esplit H (fun g => i ∈ g),degree,show mass (star H i) = mass (star H i)*1 by rw [mul_one],
        ← econst]
    congr 1
    · exact econgr fun g hg => ite_eq_left (mem_filter.mp hg).2
    · exact econgr fun g hg => ite_eq_right (mem_filter.mp hg).2
  rw [he,mul_add]
  have he' : C H r (y H r) i ≤ q*b*y H r i := by
    have hh (e) (he : e ∈ star H i) : (∑ j ∈ e.erase i, y H r j) ≤ q*b := by
      obtain ⟨he,hi⟩ := mem_star.mp he
      have hx := sum_le_sum (s := e.erase i) (fun j hj => hy j ((h _ he).1 (mem_of_mem_erase hj)))
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),
        (h e he).2,hk,Nat.cast_one,add_sub_cancel_right] at hx
      exact hx
    refine (mul_le_mul_of_nonneg_left (ele hh) hr).trans_eq ?_
    rw [econst,y,degree]; ring
  change y H r i+B H r i ≤ _
  rw [hk]
  linarith only [(B_upper hr H i).trans he',hy i hi,
    mul_le_mul_of_nonneg_left (hy i hi) (show 0 ≤ q*b by nlinarith),show b ≤ b^2 by nlinarith]

namespace Large

def shift (H : Family α) (r w : ℝ) (g : Finset α) (i : α) :=
  if i ∈ g then -(1+w*x H r i^2) else w*(loss H r i g - 2*x H r i)

def U (S : Finset α) (H : Family α) (r w : ℝ) := (S.card:ℝ)+w*X S H r

lemma U_sum (S : Finset α) (H : Family α) (r w : ℝ) :
    U S H r w = ∑ i ∈ S, (1+w*x H r i^2) := by simp [U,X,sum_add_distrib,← mul_sum]

lemma U_jump (S : Finset α) (H : Family α) (r w : ℝ) (g : Finset α) :
    U (S \ g) (after H g) r w - U S H r w =
      ∑ i ∈ S, changeCost H r g i * shift H r w g i := by
  rw [U_sum,U_sum,sdiff_eq_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ g
  · simp [hi,changeCost,shift]
  simp only [hi,not_false_eq_true,ite_true,changeCost,shift,ite_false,x,loss]
  ring

lemma shift_sq (h : UniformOn k S H) (hl : PairBound H) (hg : g ∈ H)
    (hk : (1:ℝ) ≤ k) (hr : 0 ≤ r) (hw : 1 ≤ w) (hwr : w*r ≤ 1) (hb : 1 ≤ b)
    (i : α) (hy : y H r i ≤ b) :
    shift H r w g i ^ 2 ≤ 10*k^2*b^2*w*(1+w*x H r i^2) := by
  have hw' : 0 ≤ w := by linarith
  have h₁ : (1:ℝ) ≤ k^2*b^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) (one_le_pow₀ hb)
  have h₂ : 0 ≤ 1+w*x H r i^2 := by positivity
  unfold shift
  split
  · rw [neg_sq,sq (1+_)]
    apply mul_le_mul_of_nonneg_right _ h₂
    have hz : x H r i^2 ≤ b^2 := sq_le_sq' (by unfold x; linarith [y_nn hr H i]) (by unfold x; linarith)
    linarith only [hw,mul_le_mul_of_nonneg_left hz hw',
      mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hk) (show 0 ≤ b^2*w by positivity),
      mul_le_mul_of_nonneg_right h₁ hw']
  next hi =>
    have hx := loss_le hl (mem_miss.mpr ⟨hg,hi⟩) hr
    rw [(h g hg).2] at hx
    have he : w*loss H r i g ≤ k := by
      linarith only [mul_le_mul_of_nonneg_left hx hw',
        mul_le_mul_of_nonneg_left hwr (Nat.cast_nonneg (α := ℝ) k)]
    have hh : w*loss H r i g ≥ 0 := mul_nonneg hw' (loss_nn hr _ _ _)
    linarith only [pow_le_pow_left₀ hh he 2,sq_nonneg (w*loss H r i g+2*w*x H r i),
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hb) hw)
        (sq_nonneg (k:ℝ)),mul_le_mul_of_nonneg_right h₁ (sq_nonneg (w*x H r i)),
      sq_nonneg (w*x H r i),sq_nonneg (k:ℝ)]

lemma qv_bound (h : UniformOn k S H) (hl : PairBound H) (hk : (k:ℝ) = q+1)
    (hq : 1 ≤ q) (hr : 0 ≤ r) (hw : 1 ≤ w) (hwr : w*r ≤ 1) (hb : 1 ≤ b)
    (hy : ∀ i ∈ S, y H r i ≤ b) :
    qv H r (U S H r w) (fun g => U (S \ g) (after H g) r w) ≤
      10*k^5*b^5*w*U S H r w := by
  have hw' : 0 ≤ w := by linarith
  have hb' : 0 ≤ b := by linarith
  let d := fun i => 1+w*x H r i^2
  have hh (g) (hg : g ∈ H) :
      (U (S \ g) (after H g) r w - U S H r w)^2 ≤
        (k:ℝ)^2*b*(10*k^2*b^2*w)*(∑ i ∈ S, changeCost H r g i*d i) := by
    rw [U_jump]
    refine (weighted_sq S (changeCost H r g) (shift H r w g) (fun _ _ => cost_nn hr _ _ _)).trans ?_
    rw [mul_assoc ((k:ℝ)^2*b),mul_sum S _ (10*(k:ℝ)^2*b^2*w)]
    apply mul_le_mul (cost_total h hk hq hr hb hy hg) _
      (sum_nonneg fun i _ => mul_nonneg (cost_nn hr _ _ _) (sq_nonneg _)) (by positivity)
    exact sum_le_sum fun i hi => by
      rw [mul_left_comm (10*(k:ℝ)^2*b^2*w)]
      exact mul_le_mul_of_nonneg_left (shift_sq h hl hg (by linarith) hr hw hwr hb i (hy i hi))
        (cost_nn hr _ _ _)
  refine (mul_le_mul_of_nonneg_left (ele hh) hr).trans ?_
  rw [← mule,evcomm,mul_left_comm r,mul_sum S _ r]
  have hc (i) (hi : i ∈ S) :
      r*(∑ᵂ g ∈ H, changeCost H r g i*d i) ≤ k*b^2*d i := by
    rw [← emul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cost_rate h hk hq hr hb hy i hi) (by unfold d; positivity)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hc) (by positivity)).trans_eq ?_
  rw [← mul_sum,U_sum]
  unfold d; ring

end Large
end Greedy
end

noncomputable section
namespace Greedy.Large
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {H : Family α} {S : Finset α}
    {k m : ℕ} {q t s n r : ℝ}

def growthM (m : ℕ) (q : ℝ) := (1+m*q)^(m+1)
def scale (q : ℝ) := exp (8*growth q)
def high (S : Finset α) (H : Family α) (r : ℝ) (m : ℕ) := ∑ i ∈ S, y H r i^m
def Z (q : ℝ) (m : ℕ) : Score α :=
  fun S H t => scale q * exp t * high S H (exp (q*t)) m
def main (q : ℝ) : Score α := fun S H => largeF q S H ()

lemma scale_pos (q : ℝ) : 0 < scale q := exp_pos _
lemma growth_nn (hq : 0 ≤ q) : 0 ≤ growth q := by unfold growth; positivity
lemma growthM_nn (hq : 0 ≤ q) (m : ℕ) : 0 ≤ growthM m q := by unfold growthM; positivity

lemma high_D (S : Finset α) (H : Family α) (q t : ℝ) (m : ℕ) :
    HasDerivAt (fun v => high S H (exp (q*v)) m) (m*q*high S H (exp (q*t)) m) t := by
  unfold high
  rw [mul_sum]
  apply HasDerivAt.fun_sum (A := fun i s => y H (exp (q*s)) i ^ m)
  intro i _
  have hh : HasDerivAt (fun s => y H (exp (q*s)) i) (q*y H (exp (q*t)) i) t := by
    unfold y
    rw [← mul_assoc]
    exact (expD q t).mul_const _
  cases m with
  | zero => simpa using hasDerivAt_const t (1:ℝ)
  | succ m =>
    convert hh.fun_pow (m+1) using 1
    rw [Nat.add_sub_cancel,pow_succ]
    ring

lemma cost_pow (hq : 0 ≤ q) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1+m*q)*x^m - x*x^m ≤ growthM m q := by
  rcases le_total x (1+m*q) with h|h
  · unfold growthM
    rw [pow_succ']
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h m) (by positivity))
  exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_right h (pow_nonneg hx m))).trans (growthM_nn hq m)

lemma high_jump (hq : 0 ≤ q) (hr : 0 ≤ r) (m : ℕ) (S : Finset α) (H : Family α) :
    (1+m*q)*high S H r m +
      jump H r (high S H r m) (fun g => high (S \ g) (after H g) r m) ≤
        growthM m q * S.card := by
  unfold high
  rw [bracket H S r (fun i => y H r i ^ m) (fun g i => y (after H g) r i ^ m),
    mul_sum,← sum_add_distrib,mul_comm (growthM _ _),← nsmul_eq_mul S.card (growthM m q),← sum_const]
  apply sum_le_sum
  intro i _
  have he : (∑ᵂ g ∈ miss H i, (y (after H g) r i ^m-y H r i^m)) ≤ 0 :=
    sum_nonpos fun g _ => mul_nonpos_of_nonneg_of_nonpos (wt_nn g) (sub_nonpos.mpr
      (pow_le_pow_left₀ (y_nn hr _ _) (sub_nonneg.mp (loss_nn hr H i g)) _))
  linarith only [cost_pow hq m (y_nn hr H i),mul_nonpos_of_nonneg_of_nonpos hr he]

lemma main_lb (hq : 0 ≤ q) (ht : t ≤ 0) (S : Finset α) (H : Family α) :
    exp t * S.card ≤ main q S H t := by
  have he : exp t ≤ factor (growth q) t := by
    rw [factor,exp_le_exp]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (growth_nn hq))
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))))
  exact mul_le_mul he (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le
    (sum_nonneg fun _ _ => sq_nonneg _))) (Nat.cast_nonneg _) (exp_pos _).le

lemma high_rate (hq : 0 ≤ q) (ht : t ≤ 0) (m : ℕ) (S : Finset α) (H : Family α) :
    Rate S H t (exp (q*t)) (Z q m) ((scale q*growthM m q) * main q S H t) := by
  have hd := ((hasDerivAt_exp t).const_mul (scale q)).fun_mul (high_D S H q t m)
  refine ⟨_,hd,?_⟩
  unfold step Z
  rw [jump_scale]
  have hy := mul_le_mul_of_nonneg_left (high_jump hq (exp_pos (q*t)).le m S H)
    (mul_nonneg (scale_pos q).le (exp_pos t).le)
  linarith only [hy,mul_le_mul_of_nonneg_left (main_lb hq ht S H)
    (mul_nonneg (scale_pos q).le (growthM_nn hq m))]

def tiny (s : ℝ) := exp (s/32)
def cut (n q s : ℝ) := n*exp ((q-1/32)*s)
def order (k : ℕ) := 5*(32*k)

lemma cut_lb (hs : s ≤ 0) (hn : 1 ≤ n*exp (q*s)) : 1 ≤ cut n q s := by
  have hp : 0 ≤ n := nonneg_of_mul_nonneg_left (zero_le_one.trans hn) (exp_pos _)
  exact hn.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hp)

lemma cut_pow (hk : (k:ℝ) = q+1) (hq : 3 ≤ q) (hs : s ≤ 0) (hn : 1 ≤ n*exp (q*s)) :
    n ≤ tiny s * cut n q s ^ (32*k) := by
  have h₁ : 1 ≤ 32*k := by
    have hk' : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
    omega
  have he := pow_le_pow_right₀ hn h₁
  rw [pow_one] at he
  have hx : cut n q s = (n*exp (q*s)) * exp (-s/32) := by
    rw [cut,mul_assoc,← exp_add]; congr 2; ring
  rw [hx,mul_pow,mul_left_comm (tiny s),← exp_nat_mul,tiny,← exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [mul_assoc,← exp_add]
  have hp := nonneg_of_mul_nonneg_left (zero_le_one.trans hn) (exp_pos _)
  apply le_mul_of_one_le_right hp
  rw [one_le_exp_iff,Nat.cast_mul,hk]
  norm_num
  linarith

lemma cap (hk : (k:ℝ) = q+1) (hq : 3 ≤ q) (hs : s ≤ 0) (hn : 1 ≤ n*exp (q*s))
    (ht : s ≤ t) (H : Family α) (S : Finset α)
    (hz : tiny s * Z q (order k) S H t < scale q*n*exp s) :
    ∃ b : ℝ, 1 ≤ b ∧ b^5 ≤ cut n q s ∧ ∀ i ∈ S, y H (exp (q*t)) i ≤ b := by
  have he : tiny s * high S H (exp (q*t)) (order k) ≤ n := by
    have hp := nonneg_of_mul_nonneg_left (zero_le_one.trans hn) (exp_pos _)
    apply le_of_mul_le_mul_left _ (mul_pos (scale_pos q) (exp_pos t))
    unfold Z at hz
    linarith only [hz,mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) (mul_nonneg (scale_pos q).le hp)]
  have hc := cut_lb hs hn
  let A := insert (1:ℝ) (S.image (y H (exp (q*t))))
  have ha : A.Nonempty := ⟨1,mem_insert_self ..⟩
  refine ⟨A.max' ha,le_max' _ _ (mem_insert_self ..),?_,fun i hi =>
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hi))⟩
  rcases mem_insert.mp (A.max'_mem ha) with hh|hh
  · rw [hh,one_pow]; exact hc
  obtain ⟨i,hi,hi'⟩ := mem_image.mp hh
  rw [← hi']
  apply le_of_pow_le_pow_left₀ (show 32*k ≠ 0 by
    have hk' : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
    omega) (zero_le_one.trans hc)
  apply le_of_mul_le_mul_left _ (show 0 < tiny s from exp_pos _)
  rw [← pow_mul]
  exact (mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => y H (exp (q*t)) j ^ order k)
    (fun j _ => pow_nonneg (y_nn (exp_pos _).le _ _) _) hi) (exp_pos _).le).trans
    (he.trans (cut_pow hk hq hs hn))

end Greedy.Large
end

noncomputable section
namespace Greedy.Large
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {H : Family α} {S : Finset α}
    {k : ℕ} {q t s n D : ℝ}

lemma coefficient (hq : 3 ≤ q) (hs : s ≤ 0) (ht : t ∈ Set.Icc s 0)
    (hn : 1 ≤ n*exp (q*s)) :
    cut n q s * exp ((1/8-q)*t) * factor (growth q) t ≤ tiny s * (scale q*n*exp s) := by
  have hn' := nonneg_of_mul_nonneg_left (zero_le_one.trans hn) (exp_pos _)
  unfold cut scale tiny factor
  rw [mul_assoc n,mul_assoc n,← exp_add,← exp_add,mul_comm (exp (8*growth q)) n,
    mul_assoc n,mul_left_comm _ n,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hn'
  rw [exp_le_exp]
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ht.1),ht.1,
     mul_nonneg (growth_nn (show 0 ≤ q by linarith)) (exp_pos (1/8*t)).le]

lemma main_qv (h : UniformOn k S H) (hl : PairBound H) (hk : (k:ℝ) = q+1) (hq : 3 ≤ q)
    (hs : s ≤ 0) (ht : t ∈ Set.Icc s 0) (hn : 1 ≤ n*exp (q*s))
    (hz : tiny s * Z q (order k) S H t < scale q*n*exp s) :
    qv H (exp (q*t)) (main q S H t) (step S H t (main q)) ≤
      tiny s*(scale q*n*exp s)*(10*k^5*main q S H t) := by
  let r := exp (q*t)
  let w := exp ((1/8-q)*t)
  let f := factor (growth q) t
  obtain ⟨b,hb,hb',hy⟩ := cap hk hq hs hn ht.1 H S hz
  have hw : 1 ≤ w := one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (by linarith) ht.2)
  have hw' : w*r ≤ 1 := by
    unfold w r
    rw [← exp_add,exp_le_one_iff]
    linarith only [ht.2]
  have hf : 0 ≤ f := (exp_pos _).le
  have h₀ := qv_bound h hl hk (by linarith) (exp_pos _).le hw hw' hb hy
  have he : qv H r (main q S H t) (step S H t (main q)) =
      f^2*qv H r (U S H r w) (fun g => U (S \ g) (after H g) r w) := by
    change qv H r (f*U S H r w) (fun g => f*U (S \ g) (after H g) r w) = _
    simp only [qv,← mul_sub,mul_pow,← mule]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left h₀ (sq_nonneg f)).trans ?_
  have hi := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb' (zero_le_one.trans hw)) hf).trans (coefficient hq hs ht hn)
  have hu : 0 ≤ U S H r w := add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (zero_le_one.trans hw) (sum_nonneg fun _ _ => sq_nonneg _))
  change _ ≤ tiny s*(scale q*n*exp s)*(10*k^5*(f*U S H r w))
  linarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ 10*(k:ℝ)^5*f*U S H r w by positivity)]

def cost (q : ℝ) (k : ℕ) := 10*(k:ℝ)^5 + scale q*growthM (order k) q
lemma cost_nn (hq : 0 ≤ q) (k : ℕ) : 0 ≤ cost q k :=
  add_nonneg (by positivity) (mul_nonneg (scale_pos _).le (growthM_nn hq _))

lemma estimate (h : UniformOn k S H) (hl : PairBound H) (hk : (k:ℝ) = q+1) (hq : 3 ≤ q)
    (hd : 1 ≤ D) (reg : ∀ i ∈ S, degree H i = D) (hs : S.Nonempty) :
    tail S H (2*(scale q*S.card*D^(-1/q))) ≤ tiny (start D q)*(1 + -start D q * cost q k) := by
  let s := start D q
  have hq' : 0 < q := by linarith
  have hd' : 0 < D := by linarith
  have ha := start_le hd hq'
  have hn : 1 ≤ S.card*exp (q*s) := by
    rw [mul_comm]
    exact (start_rate hd' hq').symm.le.trans (mul_le_mul_of_nonneg_left
      (size_lb h hl hk (by linarith) hs reg) (exp_pos _).le)
  have hl' : 0 < scale q*S.card*exp s :=
    mul_pos (mul_pos (scale_pos q) (Nat.cast_pos.mpr hs.card_pos)) (exp_pos _)
  have hi : main q S H s ≤ scale q*S.card*exp s := by
    rw [show exp s = D ^ (-1/q) from start_scale _ _ hd']
    exact initial_large hd hq reg
  have hi' : Z q (order k) S H s ≤ scale q*S.card*exp s := by
    have hh (i) (hi : i ∈ S) : y H (exp (q*s)) i ^ order k = 1 := by
      rw [y,reg i hi,start_rate hd' hq',one_pow]
    rw [Z,high,sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_one,mul_right_comm]
  rw [← start_scale _ _ hd']
  apply concentrate (F := main q) (Z := Z q (order k)) (D := scale q*growthM (order k) q)
    (show 0 < k by exact_mod_cast (show (0:ℝ) < k by linarith)) hq' ha hl' (exp_pos _)
    (cost_nn hq'.le k) (largeBarrier hk hq s) _ _ _ h hl hi hi'
  · intro U K _ _ t ht
    exact ⟨(mul_nonneg (exp_pos _).le (Nat.cast_nonneg _)).trans (main_lb hq'.le ht.2 U K),
      mul_nonneg (mul_nonneg (scale_pos _).le (exp_pos _).le)
        (sum_nonneg fun i _ => pow_nonneg (y_nn (exp_pos _).le _ i) _)⟩
  · exact fun U K _ _ t ht => high_rate hq'.le ht.2 _ U K
  · intro U K hu hp t ht hz
    rw [cost,add_sub_cancel_right]
    exact main_qv hu hp hk hq ha ht hn hz

lemma log_estimate (hq : 0 < q) (hd : exp 1 < D) {c : ℝ} (hc : 0 ≤ c) :
    tiny (start D q)*(1 + -start D q*c) ≤ (32*q*(1+128*c))/log (log D) := by
  let x := -start D q/32
  have hd' : 1 < log D := by simpa only [log_exp] using log_lt_log (exp_pos _) hd
  have hx : 0 ≤ x := div_nonneg (neg_nonneg.mpr (start_le (by
    linarith [add_one_le_exp (1:ℝ)]) hq)) (by norm_num)
  have he : log D = 32*q*x := by unfold x start; field_simp
  have he' : -start D q = 32*x := by unfold x; ring
  have hp : x ≤ exp x := by linarith [add_one_le_exp x]
  have hp' : x^2 ≤ 4*exp x := by
    have hi := pow_le_pow_left₀ (by positivity : 0 ≤ x/2)
      (show x/2 ≤ exp (x/2) by linarith [add_one_le_exp (x/2)]) 2
    rw [sq (exp _),← exp_add,show x/2+x/2=x by ring] at hi
    linarith
  have h₀ : 0 < log D := by linarith
  rw [le_div_iff₀ (log_pos hd'),tiny,show start D q/32 = -x by unfold x; ring,exp_neg,
    inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _),he']
  have hh : log (log D) ≤ 32*q*x := by linarith only [he,log_le_sub_one_of_pos h₀]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+32*x*c)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hp hq.le,
    mul_le_mul_of_nonneg_left hp' (mul_nonneg hq.le hc)]

theorem result (hk' : 4 ≤ k) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ Weighted k K C := by
  let q : ℝ := k-1
  have hk : (k:ℝ) = q+1 := by unfold q; ring
  have hq : 3 ≤ q := by linarith [show (4:ℝ) ≤ k by exact_mod_cast hk']
  have hp : 0 < q := by linarith
  have hc := cost_nn hp.le k
  have he := scale_pos q
  have hc' : 0 < 32*q*(1+128*cost q k) := by positivity
  refine ⟨2*scale q,32*q*(1+128*cost q k),by positivity,hc',?_⟩
  intro V _ _ S H D hd h hl reg
  have ha : 0 < D := by linarith
  change expectedLeave S H ≤ 2*scale q*S.card*D^(-1/q) ∧
    (exp 1 < D → tail S H (2*scale q*S.card*D^(-1/q)) ≤ _)
  constructor
  · have hs := start_le hd hp
    have h₀ := ((largeBarrier hk hq (start D q)).bound (by omega) hp h hl () ⟨le_rfl,hs⟩).trans
      (initial_large hd hq reg)
    exact h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show scale q ≤ 2*scale q by linarith) (Nat.cast_nonneg _)) (by positivity))
  intro hd'
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ)]
  rcases S.eq_empty_or_nonempty with he'|hs
  · have heZZ : 1 < log D := by simpa only [log_exp] using log_lt_log (exp_pos _) hd'
    have h₀ := out_le (2*(scale q*S.card*D^(-1/q))) S H
    simp [he'] at h₀
    simp [he']
    exact h₀.trans (div_nonneg hc'.le (log_pos heZZ).le)
  exact (estimate h hl hk hq hd reg hs).trans (log_estimate hp hd' hc)

end Greedy.Large
end
