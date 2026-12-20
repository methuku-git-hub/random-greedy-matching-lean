module

public import Greedy.Reserve

@[expose] public section

/-!
# The middle interval and the comparison across three intervals

The function ramp interpolates between the vertex count and the sum of that
count and the continuous energy. The initial interval must pay for this
interpolation by controlling the time integral of the energy.
-/

noncomputable section
namespace Greedy.Triple
open Finset Real

def errCost := 10^14*E^2
def midCost := errCost + (10^9+6000*Cmain+Cbig)*E
def reach (s t : ℝ) := exp ((s-t)/8)
def price (s R t : ℝ) := reach s t/R+R*late t
def budget (s R t : ℝ) :=
  1/R + R*fee*exp (-R) + midCost * (8*reach s t/R + 2*R*(late (-R)-late t))

lemma err_nn' : 0 ≤ errCost := by unfold errCost; positivity
lemma mid_nn : 0 ≤ midCost := by
  unfold midCost
  exact add_nonneg err_nn' (mul_nonneg
    (add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) cmain_nn)) Cbig_nn) E_pos.le)

variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
  {c z : α → ℝ} {s t a R p l u v : ℝ}

lemma price_nn (s t : ℝ) (hr : 0 < R) : 0 ≤ price s R t :=
  add_nonneg (div_nonneg (exp_pos _).le hr.le) (mul_nonneg hr.le (exp_pos _).le)
lemma late_price (s t : ℝ) (hr : 1 ≤ R) : late t ≤ price s R t :=
  (le_mul_of_one_le_left (exp_pos _).le hr).trans
    (le_add_of_nonneg_left (div_nonneg (exp_pos _).le (zero_le_one.trans hr)))
lemma budget_lb (s : ℝ) (hr : 0 < R) (ht : t ≤ -R) :
    1/R + R*fee*exp (-R) ≤ budget s R t := by
  have hh : late t ≤ late (-R) := exp_le_exp.mpr (by linarith)
  have hp : 0 < reach s t := exp_pos _
  unfold budget
  exact le_add_of_nonneg_right (mul_nonneg mid_nn (add_nonneg (by positivity)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hh))))

lemma budget_D (s R t : ℝ) :
    HasDerivAt (budget s R) (-midCost*price s R t) t := by
  have hd := (((hasDerivAt_id' t).const_sub s).div_const 8).exp
  have hh := (((((hd.const_mul 8).div_const R).fun_add
    (((late_D t).const_sub (late (-R))).const_mul (2*R))).const_mul midCost).const_add
      (1/R+R*fee*exp (-R)))
  unfold budget price reach
  convert hh using 1; ring

lemma price_psi (hst : s ≤ t) (hr : 1 ≤ R) (_hu : 0 ≤ u) (hu' : u ≤ 1)
    (ht : R*u ≤ t-s) : (u+32/R)*psi s t ≤ 40*price s R t := by
  have hr' := zero_lt_one.trans_le hr
  have he : (t-s+32)*slow s t ≤ 40*reach s t := by
    have hx : reach s t = slow s t*exp ((t-s)/8) := by
      unfold reach slow; rw [← exp_add]; congr 1; ring
    rw [hx]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp ((t-s)/8))
      (show 0 ≤ slow s t from (exp_pos _).le), mul_nonneg (sub_nonneg.mpr hst)
        (show 0 ≤ slow s t from (exp_pos _).le),show 0 < slow s t from exp_pos _]
  have hh : (u+32/R)*slow s t ≤ 40*(reach s t/R) := by
    apply le_of_mul_le_mul_left _ hr'
    rw [← mul_assoc,mul_add,mul_div_cancel₀ _ hr'.ne',mul_left_comm R 40,mul_div_cancel₀ _ hr'.ne']
    linarith only [he,mul_le_mul_of_nonneg_right ht (show 0 ≤ slow s t from (exp_pos _).le)]
  have hz : u+32/R ≤ 40*R := by linarith [div_le_self (by norm_num : (0:ℝ) ≤ 32) hr]
  unfold psi price
  linarith only [hh,mul_le_mul_of_nonneg_right hz (show 0 ≤ late t from (exp_pos _).le)]

lemma variance_payment (ht : t ≤ 0) (hr : 1 ≤ R) (hl : 1 ≤ l)
    (hF : val S H c t (main s) ≤ R*l) :
    let a := exp t
    let z := noise H c t
    6*a^2*M S H a z + 300*error4 (late t) S H a z ≤
      errCost * price s R t * l * val S H c t (main s) := by
  let F := val S H c t (main s)
  let a := exp t
  let z := noise H c t
  let p := late t
  have ha : 0 < a := exp_pos _
  have ha' : a ≤ 1 := exp_le_one_iff.mpr ht
  have hp : 0 < p := exp_pos _
  have hf : 0 ≤ F := main_nn _ _ _ _ _
  have h₁ : a^2*M S H a z ≤ p*(E*F) := by
    have he : a^2*M S H a z = p*(a*p*M S H a z) := by
      rw [show a = p^2 from (late_sq t).symm]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (main_M s ht S H c) hp.le
  have h₂ : a^6*M S H a z ≤ a^2*M S H a z :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha' (by decide)) (M_nn _ _ _ _)
  have hu := V_nn S H a z
  have hm := M_nn S H a z
  have h₃ : (a*p*(V S H a z+M S H a z))^2 ≤ (2*E*F)^2 :=
    pow_le_pow_left₀ (by positivity) (main_VM _ ht _ _ _) _
  have h₄ := mul_le_mul_of_nonneg_left hF (show 0 ≤ p*E^2*F by positivity)
  have h₅ : 1 ≤ E*R*l := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le E_one hr) hl
  have h₆ := mul_le_mul_of_nonneg_right h₅ (mul_nonneg hp.le (mul_nonneg E_pos.le hf))
  have h₇ : R*p ≤ price s R t := le_add_of_nonneg_left
    (div_nonneg (exp_pos _).le (zero_le_one.trans hr))
  have h₈ := mul_le_mul_of_nonneg_right h₇ (mul_nonneg (mul_nonneg (sq_nonneg E)
    (zero_le_one.trans hl)) hf)
  change 6*a^2*M S H a z + 300*error4 p S H a z ≤ errCost*price s R t*l*F
  unfold error4 errCost
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hp.le,h₄,h₆,h₈,h₇,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hr) hp.le)
      (sq_nonneg E)) (zero_le_one.trans hl)) hf]

def mix (l : ℝ) (w : ℝ → ℝ) : Value α := plus
  (times (fun t => 1-w t) (posScore l (normalized W)))
  (times w (posScore l (normalized core)))

lemma mix_est (s : ℝ) (ht : t ≤ 0) (h : UniformOn 3 S H) (hl : PairBound H)
    {w : ℝ → ℝ} (hw : HasDerivAt w v t) (hv : 0 ≤ v) (hu : 0 ≤ w t) (hu' : w t ≤ 1)
    (hl' : 0 ≤ l) (c : α → ℝ) :
    Est S H c t (mix l w)
       (2*l*(4*late t*(E*val S H c t (main s)) +
           w t*(26000*psi s t*(E*val S H c t (main s)) + val S H c t (extra s))) +
        (6*exp t^2*M S H (exp t) (noise H c t)+150*pay4 S H (exp t) (noise H c t))+
        2*l*v*val S H c t (normalized V)) := by
  have hx := main_nn s t S H c
  have hp := E_pos
  have hm := psi_pos s t
  have ha : 0 < late t := exp_pos _
  have he := extra_nn S H s t c
  have hh := ((W_est s ht S H c).cap (by positivity) hl').mul (hw.const_sub 1) (sub_nonneg.mpr hu')
  have hh' := ((core_est s ht h hl c).cap (by positivity) hl').mul hw hu
  have ht' : val S H c t (normalized core) =
      val S H c t (normalized W) + val S H c t (normalized V) := mul_add _ _ _
  have h₁ : val S H c t (posScore l (normalized core)) ≤
      val S H c t (posScore l (normalized W)) + 2*l*val S H c t (normalized V) :=
    cap_shift hl' (mul_nonneg (exp_pos _).le (V_nn _ _ _ _)) (by unfold val at *; linarith only [ht'])
  apply (hh.add hh').weaken
  linarith only [mul_le_mul_of_nonneg_left h₁ hv,mul_le_mul_of_nonneg_left (W_var h c t) (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left (core_var h c t) hu]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
  {c z : α → ℝ} {s t a R p l u v D : ℝ} {w : ℝ → ℝ}

def mid (s R l : ℝ) (w : ℝ → ℝ) : Value α :=
  plus (plus (mix l w) (times (fun _ => 300) raw4))
    (times (fun _ => l) (plus (times (fun t => 128*(w t + 32/R)) (extra s))
      (plus (times exp (normalized highM)) (times (budget s R) (main s)))))

lemma low (hr : 1 ≤ R) (hl : 1 ≤ l) (hw : 0 ≤ w t) (hw' : w t ≤ 1)
    (ht : t ≤ -R) (S : Finset α) (H : Family α) (c : α → ℝ) :
    l * ((1/R) * val S H c t (main s)) ≤ val S H c t (mid s R l w) := by
  have h₀ := zero_lt_one.trans_le hr
  have h₁ := zero_lt_one.trans_le hl
  have hu : 0 ≤ val S H c t (mix l w) := by
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw') (cap_lb h₁.le _)) (mul_nonneg hw (cap_lb h₁.le _))
  have hh : 1/R ≤ budget s R t := (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg h₀.le fee_nn) (exp_pos _).le)).trans (budget_lb s h₀ ht)
  exact le_add_of_nonneg_of_le (add_nonneg hu (mul_nonneg (by norm_num) (f4_nn _ _ _ _)))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (extra_nn _ _ _ _ _))
      (le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le
        (mul_nonneg (exp_pos _).le (high_nn _ _ _ _)))
        (mul_le_mul_of_nonneg_right hh (main_nn _ _ _ _ _)))) h₁.le)

lemma start_cap (hr : 1 ≤ R) (hl : 1 ≤ l) (hw : 0 ≤ w t) (hw' : w t ≤ 1)
    (ht : t ≤ -R) (hx : val S H c t (mid s R l w) < l^2) :
    val S H c t (main s) ≤ R*l := by
  have h₀ := zero_lt_one.trans_le hr
  have h₁ := zero_lt_one.trans_le hl
  have hh := (low hr hl hw hw' ht S H c (s := s)).trans hx.le
  rw [sq] at hh
  have he := le_of_mul_le_mul_left hh h₁
  rwa [one_div,inv_mul_le_iff₀ h₀] at he

lemma aux_est (hr : 1 ≤ R) (hst : s ≤ t) (ht : t ≤ -R)
    (h : UniformOn 3 S H) (hl : PairBound H)
    (hw : HasDerivAt w v t) (hv : v ≤ 1/R) (hu : 0 ≤ w t) (hu' : w t ≤ 1)
    (hw' : R*w t ≤ t-s) (c : α → ℝ) :
    Est S H c t
      (plus (times (fun t => 128*(w t + 32/R)) (extra s))
        (plus (times exp (normalized highM)) (times (budget s R) (main s))))
      (5120*Cmain*price s R t*(E*val S H c t (main s)) -
        4*w t*val S H c t (extra s) +
        Cbig*price s R t*(E*val S H c t (main s)) -
        midCost*price s R t*val S H c t (main s)) := by
  have hr' := zero_lt_one.trans_le hr
  have ht₀ : t ≤ 0 := by linarith
  have hb := (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hr'.le fee_nn) (exp_pos _).le)).trans
    (budget_lb s hr' ht)
  have hp : 0 ≤ budget s R t := (by positivity : 0 ≤ 1/R).trans hb
  have h₁ := (extra_est s ht₀ h hl c).mul ((hw.add_const (32/R)).const_mul 128) (by positivity)
  have h₂ := (drift_highM hl h c ht₀).est.mul (hasDerivAt_exp t) (exp_pos _).le
  have h₃ := (main_est s h hl c ht₀).mul (budget_D s R t) hp
  apply (h₁.add (h₂.add h₃)).weaken
  have hh := extra_nn S H s t c
  have hf := mul_nonneg E_pos.le (main_nn s t S H c)
  have hx := mul_le_mul_of_nonneg_right (price_psi hst hr hu hu' hw') (mul_nonneg cmain_nn hf)
  have hb' : exp t ≤ price s R t :=
    (exp_le_exp.mpr (show t ≤ 1/2*t by linarith)).trans (late_price s t hr)
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul (main_W s ht₀ S H c) hb' (exp_pos t).le hf) Cbig_nn
  have h₅ := mul_le_mul_of_nonneg_right hv hh
  have hn : val S H c t (normalized highM) = exp t*highM S H (exp t) (noise H c t) := rfl
  rw [hn]
  simp only [div_eq_mul_inv] at h₅ hx ⊢
  linarith only [hx,h₄,h₅,mul_nonneg hu hh,mul_nonneg (inv_pos.mpr hr').le hh]

lemma mid_est (hr : 1 ≤ R) (hl' : 1 ≤ l) (hst : s ≤ t) (ht : t ≤ -R)
    (h : UniformOn 3 S H) (hl : PairBound H) (hw : HasDerivAt w v t) (hv : 0 ≤ v)
    (hv' : v ≤ 1/R) (hu : 0 ≤ w t) (hu' : w t ≤ 1) (hw' : R*w t ≤ t-s) (c : α → ℝ) :
    ∃ d, Est S H c t (mid s R l w) d ∧
      (val S H c t (mid s R l w) < l^2 → d ≤ 2*l*v*val S H c t (normalized V)) := by
  have ht₀ : t ≤ 0 := by linarith
  have hl₀ := zero_le_one.trans hl'
  have h₁ := mix_est s ht₀ h hl hw hv hu hu' hl₀ c
  have h₂ := (fourth_drift h hl c t).scale (by norm_num : (0:ℝ) ≤ 300)
  have h₃ := (aux_est hr hst ht h hl hw hv' hu hu' hw' c).scale hl₀
  refine ⟨_,(h₁.add h₂).add h₃,fun hx => ?_⟩
  have hf := main_nn s t S H c
  have h₄ := variance_payment ht₀ hr hl' (start_cap hr hl' hu hu' ht hx)
  have h₅ := mul_le_mul_of_nonneg_right (late_price s t hr)
    (mul_nonneg hl₀ (mul_nonneg E_pos.le hf))
  have h₆ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity : 0 ≤ 32/R)) (psi_pos s t).le).trans
      (price_psi hst hr hu hu' hw')) (mul_nonneg hl₀ (mul_nonneg E_pos.le hf))
  have h₇ := mul_nonneg (mul_nonneg hl₀ hu) (extra_nn S H s t c)
  have h₈ := mul_nonneg (price_nn s t (zero_lt_one.trans_le hr))
    (mul_nonneg hl₀ (mul_nonneg E_pos.le hf))
  unfold midCost
  linarith only [h₄,h₅,h₆,h₇,h₈,mul_nonneg cmain_nn h₈]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
  {c z : α → ℝ} {s t R p l D : ℝ}

lemma cross_to_final (hr : 1 ≤ R) (hs : s ≤ -R) (hl : 1 ≤ l)
    (S : Finset α) (H : Family α) (c : α → ℝ) :
    val S H c (-R) (finalScore s (exp R) l) ≤ val S H c (-R) (mid s R l (fun _ => 1)) := by
  have hp := zero_lt_one.trans_le hr
  have hl₀ := zero_le_one.trans hl
  have hu := extra_nn S H s (-R) c
  have h₁ : val S H c (-R) (posScore l (main s)) ≤
      val S H c (-R) (posScore l (normalized core)) + 2*l*val S H c (-R) (extra s) := by
    apply cap_shift hl₀ hu
    have hh := main_top hs S H c
    unfold val at *
    linarith only [hh]
  have h₂ := mul_le_mul_of_nonneg_right (budget_lb s hp (le_refl (-R))) (main_nn s (-R) S H c)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hl₀
  have h₄ := mul_nonneg (mul_nonneg hl₀ (div_nonneg (by norm_num : (0:ℝ) ≤ 32) hp.le)) hu
  have h₅ := mul_nonneg (mul_nonneg hl₀ (div_nonneg zero_le_one hp.le)) (main_nn s (-R) S H c)
  have h₆ := mul_nonneg hl₀ hu
  have h₇ : 0 ≤ val S H c (-R) raw4 := f4_nn _ _ _ _
  simp only [val,mid,finalScore,times,plus,mix,div_eq_mul_inv,← exp_neg,neg_neg] at h₁ h₃ h₄ h₅ h₆ h₇ ⊢
  linarith only [h₁,h₃,h₄,h₅,h₆,h₇]

lemma middle_interval (D : ℝ) (hr : 1 ≤ R) (hs : s+R ≤ -R) (hL : (exp R)^300 ≤ l) :
    Held (α := α) D (2*E*l) l (s+R) (mid s R l (fun _ => 1)) := by
  have hp := zero_lt_one.trans_le hr
  have hs' : s ≤ -R := by linarith
  have hl := (one_le_pow₀ (one_le_exp_iff.mpr hp.le)).trans hL
  have hf := (final_interval (α := α) D hs' hp.le hL).mono
    (fun S H _ _ c => cross_to_final hr hs' hl S H c)
  apply move hf (zero_lt_one.trans_le hl) hs
  intro S H h hl' _ c t ht
  obtain ⟨d,he,hh⟩ := mid_est hr hl (by linarith [ht.1] : s ≤ t) ht.2 h hl'
    (hasDerivAt_const t (1:ℝ)) le_rfl (by positivity) zero_le_one le_rfl
    (by linarith [ht.1]) c
  exact ⟨d,he,fun hx => by simpa using hh hx⟩

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
  {c z : α → ℝ} {s t R p l D : ℝ} {F : Value α}

def ramp (s R t : ℝ) := (t-s)/R
def opening (s R l : ℝ) (F : Value α) :=
  plus (mid s R l (ramp s R)) (times (fun _ => 2*l*(1/R)) F)

theorem join_interval (D : ℝ) (hr : 1 ≤ R) (hs : s+R ≤ -R) (hL : (exp R)^300 ≤ l)
    (term : ∀ S H, UniformOn 3 S H → PairBound H → ∀ c, 0 ≤ val S H c (s+R) F)
    (est : ∀ S H, UniformOn 3 S H → PairBound H → (∀ i ∈ S, degree H i ≤ D) →
      ∀ c t, t ∈ Set.Icc s (s+R) → 0 ≤ val S H c t F ∧
        Est S H c t F (-val S H c t (normalized V))) :
    Held D (2*E*l) l s (opening s R l F) := by
  have hp := zero_lt_one.trans_le hr
  have hl := (one_le_pow₀ (one_le_exp_iff.mpr hp.le)).trans hL
  have hl₀ := zero_lt_one.trans_le hl
  apply move (b := s+R) _ hl₀ (by linarith)
  · intro S H hu hb hd c t ht
    obtain ⟨hn,hf⟩ := est S H hu hb hd c t ht
    have ht' := ht.2.trans hs
    have hw : HasDerivAt (ramp s R) (1/R) t := ((hasDerivAt_id' t).sub_const s).div_const R
    have hu' : ramp s R t ≤ 1 := (div_le_one hp).mpr (by linarith [ht.2])
    have hv : 0 ≤ ramp s R t := div_nonneg (sub_nonneg.mpr ht.1) hp.le
    have he : R*ramp s R t ≤ t-s := (mul_div_cancel₀ _ hp.ne').le
    obtain ⟨d,h₁,h₂⟩ := mid_est hr hl ht.1 ht' hu hb hw (by positivity) le_rfl hv hu' he c
    refine ⟨_,h₁.add (hf.scale (show 0 ≤ 2*l*(1/R) by positivity)),fun hx => ?_⟩
    have h₃ : val S H c t (mid s R l (ramp s R)) < l^2 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2*l*(1/R)) hn)) hx
    linarith only [h₂ h₃]
  apply (middle_interval D hr hs hL).mono
  intro U K hu hb c
  have he : ramp s R (s+R) = 1 := by rw [ramp,add_sub_cancel_left,div_self hp.ne']
  have hx : val U K c (s+R) (mid s R l (fun _ => 1)) =
      val U K c (s+R) (mid s R l (ramp s R)) := by
    simp only [val,mid,mix,plus,times,he]
  rw [hx]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2*l*(1/R)) (term U K hu hb c))

def fixedBudget := 1+4*fee+40*midCost
lemma fixedBudget_nn : 0 ≤ fixedBudget := by unfold fixedBudget; linarith only [fee_nn,mid_nn]

lemma budget_start (s : ℝ) (hr : 1 ≤ R) :
    budget s R s ≤ fixedBudget/R := by
  have hp := zero_lt_one.trans_le hr
  have hh (r : ℝ) (hh : 0 ≤ r) : r^2 * exp (-r) ≤ 4 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have he := pow_le_pow_left₀ (by linarith : 0 ≤ r/2)
      (show r/2 ≤ exp (r/2) by linarith [add_one_le_exp (r/2)]) 2
    rw [sq (exp _),← exp_add,show r/2+r/2=r by ring] at he
    linarith only [he]
  have he : R^2 * late (-R) ≤ 16 := by
    have hx := hh (R/2) (by positivity)
    rw [late,show 1/2*(-R)=-(R/2) by ring]
    linarith only [hx]
  rw [budget,fixedBudget,reach,sub_self,zero_div,exp_zero]
  apply (le_div_iff₀ hp).mpr
  rw [add_mul,add_mul,div_mul_cancel₀ _ hp.ne',mul_assoc midCost,add_mul,
    div_mul_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_left (hh R hp.le) fee_nn,
    mul_le_mul_of_nonneg_left he mid_nn,mul_nonneg mid_nn (mul_nonneg (sq_nonneg R)
      (show 0 ≤ late s from (exp_pos _).le)),mid_nn]

end Greedy.Triple
end
