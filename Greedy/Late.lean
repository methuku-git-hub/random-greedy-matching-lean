module

public import Greedy.Wide

@[expose] public section

/-!
# A comparison with a capped square and the final time interval

A bound on the high moment restricts the jump size while the score is small.
Once the score is large, the trivial bound on terminal probabilities suffices.
-/

noncomputable section
namespace Greedy.Triple
open Finset Real

def capSq (l x : ℝ) := hinge x - hinge (x-l)
def capSlope (l x : ℝ) := slopeP x - slopeP (x-l)

lemma capSlope_mem {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    0 ≤ capSlope l x ∧ capSlope l x ≤ 2*l := by
  unfold capSlope slopeP
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx,max_eq_right (show x-l ≤ 0 by linarith)]; constructor <;> linarith
  rw [max_eq_left hx]
  rcases max_choice (x-l) 0 with h|h
  · rw [h]; constructor <;> linarith
  have hh := le_max_left (x-l) 0
  rw [h] at *
  constructor <;> linarith

lemma hinge_lower (x y : ℝ) : slopeP x * (y-x) ≤ hinge y - hinge x := by
  unfold hinge slopeP
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]; norm_num
  · rw [max_eq_right hx,max_eq_left hy]; nlinarith
  · rw [max_eq_left hx,max_eq_right hy]; nlinarith
  · rw [max_eq_left hx,max_eq_left hy]; nlinarith [sq_nonneg (x-y)]

lemma cap_step (l x y : ℝ) :
    capSq l y - capSq l x ≤ capSlope l x * (y-x) + (y-x)^2 := by
  unfold capSq capSlope
  linarith only [hinge_step x y,hinge_lower (x-l) (y-l)]

lemma cap_lb {l : ℝ} (hl : 0 ≤ l) (x : ℝ) : 0 ≤ capSq l x := by
  exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_self x hl) le_rfl) _)

lemma cap_hit {l x : ℝ} (hl : 0 ≤ l) (hx : 2*l ≤ x) :
    l^2 ≤ capSq l (x-l) := by
  rw [capSq,hinge,hinge,max_eq_left (by linarith : 0 ≤ x-l),
    max_eq_left (by linarith : 0 ≤ x-l-l)]
  linarith only [mul_le_mul_of_nonneg_right hx hl]

lemma cap_D (l x : ℝ) : HasDerivAt (capSq l) (capSlope l x) x := by
  unfold capSq capSlope
  simpa only [mul_one,capSq,capSlope,Function.comp_apply] using (hinge_D x).fun_sub ((hinge_D (x-l)).comp x
    ((hasDerivAt_id' x).sub_const l))

lemma cap_shift {l x y u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (hx : y ≤ x+u) :
    capSq l y ≤ capSq l x + 2*l*u := by
  rcases lt_or_ge x y with hh|hh
  · obtain ⟨c,_,he⟩ := exists_hasDerivAt_eq_slope (capSq l) (capSlope l)
      hh (fun t _ => (cap_D _ t).continuousAt.continuousWithinAt)
          (fun t _ => cap_D _ t)
    rw [eq_div_iff (sub_pos.mpr hh).ne'] at he
    linarith only [he,mul_le_mul (capSlope_mem hl c).2 (by linarith only [hx] : y-x ≤ u)
      (sub_nonneg.mpr hh.le) (by linarith)]
  have hm : Monotone (capSq l) := by
    apply monotone_of_deriv_nonneg (fun t => (cap_D l t).differentiableAt)
    exact fun x => (cap_D l x).deriv.symm ▸ (capSlope_mem hl x).1
  exact (hm hh).trans (le_add_of_nonneg_right (by positivity))

abbrev Value (α : Type) := ℝ → Obs α
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
  {c : α → ℝ} {t b d : ℝ} {F F' : Value α}

def val (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ) (F : Value α) :=
  F t S H (exp t) (noise H c t)
def trail (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ) (F : Value α) (g : Finset α) :=
  F t (S \ g) (after H g) (exp t) (post H (exp t) (noise H c t) g)
def varRate (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ) (F : Value α) :=
  qv H (exp t ^ 2) (val S H c t F) (trail S H c t F)
def Jet (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ) (F : Value α) (v b : ℝ) : Prop :=
  HasDerivAt (fun s => val S H c s F) v t ∧
    v + jump H (exp t^2) (val S H c t F) (trail S H c t F) ≤ b
def Est (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ) (F : Value α) (b : ℝ) :=
  ∃ v, Jet S H c t F v b
def plus (F G : Value α) : Value α := fun t S H a z => F t S H a z + G t S H a z
def times (p : ℝ → ℝ) (F : Value α) : Value α := fun t S H a z => p t * F t S H a z
def posScore (l : ℝ) (F : Value α) : Value α := fun t S H a z => capSq l (F t S H a z-l)
def normalized (U : Obs α) : Value α := fun _ S H a z => a*U S H a z

lemma Est.weaken (hf : Est S H c t F b) (hb : b ≤ d) : Est S H c t F d := by
  obtain ⟨v,hv,h⟩ := hf
  exact ⟨v,hv,h.trans hb⟩

lemma Est.add (hf : Est S H c t F b) (hg : Est S H c t F' d) :
    Est S H c t (plus F F') (b+d) := by
  obtain ⟨v,hv,h⟩ := hf
  obtain ⟨u,hu,h'⟩ := hg
  refine ⟨_,hv.fun_add hu,?_⟩
  unfold val trail plus at *
  rw [jump_add]
  linarith only [h,h']

lemma Est.mul {w : ℝ → ℝ} {w' : ℝ} (hf : Est S H c t F b) (hd : HasDerivAt w w' t)
    (hw : 0 ≤ w t) :
    Est S H c t (times w F) (w t*b+w'*val S H c t F) := by
  obtain ⟨v,hv,h⟩ := hf
  refine ⟨_,hd.fun_mul hv,?_⟩
  unfold val trail times at *
  rw [jump_scale]
  linarith only [mul_le_mul_of_nonneg_left h hw]

lemma Est.scale (hf : Est S H c t F b) {w : ℝ} (hw : 0 ≤ w) :
    Est S H c t (times (fun _ => w) F) (w*b) := by
  simpa only [zero_mul,add_zero] using hf.mul (hasDerivAt_const t w) hw

lemma Drift.est {U : Obs α} (hf : Drift S H c t U b) :
    Est S H c t (normalized U) (exp t*b) := by
  obtain ⟨v,hv,h⟩ := hf
  refine ⟨_,(hasDerivAt_exp t).fun_mul hv,?_⟩
  unfold val trail normalized
  rw [jump_scale]
  unfold flux at h
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos t).le]

omit [DecidableEq α] in
lemma cap_jump (H : Family α) (r l x : ℝ) (hr : 0 ≤ r) (f : Finset α → ℝ) :
    jump H r (capSq l (x-l)) (fun g => capSq l (f g-l)) ≤
      capSlope l (x-l)*jump H r x f + qv H r x f := by
  unfold jump qv
  rw [mul_left_comm,← mul_add,mule H _ (capSlope _ _),← eadd]
  apply mul_le_mul_of_nonneg_left _ hr
  apply ele
  intro g _
  simpa only [sub_sub_sub_cancel_right] using cap_step l (x-l) (f g-l)

lemma Est.cap {l : ℝ} (hf : Est S H c t F b) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    Est S H c t (posScore l F) (2*l*b + varRate S H c t F) := by
  obtain ⟨v,hv,h⟩ := hf
  refine ⟨_,(cap_D l _).comp t (hv.sub_const l),?_⟩
  have hh := cap_jump H _ l (val S H c t F) (sq_nonneg (exp t)) (trail S H c t F)
  have hx := (mul_le_mul_of_nonneg_left h (capSlope_mem hl (val S H c t F-l)).1).trans
    (mul_le_mul_of_nonneg_right (capSlope_mem hl (val S H c t F-l)).2 hb)
  unfold varRate
  unfold val trail posScore at *
  linarith only [hh,hx]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
  {c : α → ℝ} {t a b u l D : ℝ} {F G : Value α}

def Held (D u l t : ℝ) (F : Value α) : Prop :=
  ∀ S H, UniformOn 3 S H → PairBound H → (∀ i ∈ S, degree H i ≤ D) →
    ∀ c, l^2 * out u S H ≤ val S H c t F

lemma Held.mono (hf : Held D u l t F)
    (hm : ∀ S H, UniformOn 3 S H → PairBound H → ∀ c, val S H c t F ≤ val S H c t G) :
    Held D u l t G := by
  intro U K hu hp hd z
  exact (hf U K hu hp hd z).trans (hm U K hu hp z)

lemma move (hf : Held D u l b F) (_hl : 0 < l) (hab : a ≤ b)
    (h : ∀ S H, UniformOn 3 S H → PairBound H → (∀ i ∈ S, degree H i ≤ D) →
      ∀ c t, t ∈ Set.Icc a b →
      ∃ d, Est S H c t F d ∧ (val S H c t F < l^2 → d ≤ 0)) :
    Held D u l a F := by
  suffices ∀ S H, UniformOn 3 S H → PairBound H → (∀ i ∈ S, degree H i ≤ D) →
      ∀ c v, v ∈ Set.Icc a b → l^2*out u S H ≤ val S H c v F from
    fun S H hu hp hd z => this S H hu hp hd z a ⟨le_rfl,hab⟩
  intro S H hu hp hd c v hv
  induction S using Finset.strongInductionOn generalizing H c v with
  | _ S ih =>
    apply backward_local (F := fun t => val S H c t F) (M := mass H) (q := 2)
      hv.2 (by norm_num) (hf S H hu hp hd c)
    intro t ht
    have ht' : t ∈ Set.Icc a b := ⟨hv.1.trans ht.1,ht.2⟩
    obtain ⟨d,⟨w,hw,hj⟩,h₁⟩ := h S H hu hp hd c t ht'
    refine ⟨w,hw,fun ht₀ => ?_⟩
    have he : out u S H ≤ 1 := (out_le _ _ _).trans (by split <;> norm_num)
    have h₂ := hj.trans (h₁ (ht₀.trans_le (mul_le_of_le_one_right (sq_nonneg _) he)))
    have hs : mass H * out u S H = ∑ᵂ g ∈ H, out u (S \ g) (after H g) := by
      rcases H.eq_empty_or_nonempty with he | hn
      · simp [he,mass]
      exact payoff_step (p := fun x => if u < x then 1 else 0) hu (by decide) hn
    have hb : mass H * (l^2 * out u S H) ≤ esum H (trail S H c t F) := by
      rw [mul_left_comm,hs,mule]
      apply ele
      intro g hg
      have hn (i) (hi : i ∈ S \ g) : degree (after H g) i ≤ D :=
        (mass_mono (filter_subset_filter _ (filter_subset _ _))).trans (hd i (mem_sdiff.mp hi).1)
      let z := post H (exp t) (noise H c t) g
      have hh := ih _ (sdiff_ssubset (hu _ hg).1 (Finset.card_pos.mp (by rw [(hu _ hg).2]; decide)))
        (after H g) (hu.after g) (hp.after g) hn (encode (after H g) (exp t) z) t ht'
      rw [val,decode] at hh
      exact hh
    rw [jump,esub,econst] at h₂
    rw [two_mul,exp_add,← sq]
    linarith only [h₂,mul_le_mul_of_nonneg_left hb (sq_nonneg (exp t))]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {c z : α → ℝ} {s t a b p l u D : ℝ}

def E := exp (6*Cmain)
def mult (s t : ℝ) := E⁻¹ * adjust s Cmain t
def main (s : ℝ) : Value α := times (mult s) (Y s)
lemma E_one : 1 ≤ E := one_le_exp_iff.mpr (mul_nonneg (by norm_num) cmain_nn)
lemma E_pos : 0 < E := zero_lt_one.trans_le E_one
lemma mult_pos (s t : ℝ) : 0 < mult s t := mul_pos (inv_pos.mpr E_pos) (exp_pos _)
lemma mult_le (hst : s ≤ t) : mult s t ≤ exp t := by
  have hi : integral s t ≤ 6 := by
    unfold integral slow late
    linarith only [exp_pos ((s-0)/4),exp_pos (1/2*t),exp_le_one_iff.mpr (by linarith : (s-t)/4 ≤ 0)]
  rw [mult,inv_mul_le_iff₀ E_pos,adjust,E,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hi cmain_nn]

lemma mult_ge (s : ℝ) (ht : t ≤ 0) : exp t ≤ E * mult s t := by
  have hi : 0 ≤ integral s t := by
    unfold integral slow late
    linarith only [exp_le_exp.mpr (show (s-0)/4 ≤ (s-t)/4 by linarith),
      exp_le_one_iff.mpr (by linarith : 1/2*t ≤ 0)]
  rw [mult,mul_inv_cancel_left₀ E_pos.ne',adjust,exp_le_exp]
  exact le_add_of_nonneg_right (mul_nonneg cmain_nn hi)

lemma main_nn (s t : ℝ) (S : Finset α) (H : Family α) (c : α → ℝ) :
    0 ≤ val S H c t (main s) :=
  mul_nonneg (mult_pos _ _).le ((Nat.cast_nonneg _).trans (Y_lb _ _ _ _ _ _))

lemma main_W (s : ℝ) (ht : t ≤ 0) (S : Finset α) (H : Family α) (c : α → ℝ) :
    exp t * S.card ≤ E * val S H c t (main s) := by
  rw [val,main,times,← mul_assoc]
  exact mul_le_mul (mult_ge s ht) (Y_lb _ _ _ _ _ _) (Nat.cast_nonneg _) (mul_pos E_pos (mult_pos _ _)).le

lemma main_est (s : ℝ) (h : UniformOn 3 S H) (hl : PairBound H) (c : α → ℝ) (ht : t ≤ 0) :
    Est S H c t (main s) 0 := by
  obtain ⟨v,hv,hb⟩ := drift_Y h hl s c ht
  have hd := ((adjust_D s Cmain t).const_mul E⁻¹).fun_mul hv
  refine ⟨_,hd,?_⟩
  unfold val trail main times
  rw [jump_scale]
  have he := mul_le_mul_of_nonneg_left hb (mult_pos s t).le
  unfold flux mult at *
  linarith only [he]

lemma psi_ub (hst : s ≤ t) (ht : t ≤ 0) : psi s t ≤ 2 := by
  unfold psi slow late
  linarith only [exp_le_one_iff.mpr (show (s-t)/4 ≤ 0 by linarith),
    exp_le_one_iff.mpr (show 1/2*t ≤ 0 by linarith)]

lemma Y_change (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (ha' : a ≤ 1)
    (hp : a⁻¹ ≤ p) (hp' : 1 ≤ p) (hb : 1 ≤ b) (hm : ∀ i ∈ S, m H a z i ≤ b)
    (hg : g ∈ H) (hw : a ≤ psi s t) (hw' : psi s t ≤ 2) :
    |Y s t (S \ g) (after H g) a (post H a z g) - Y s t S H a z| ≤ 10^14*(p*b)^13 := by
  let L (F : Obs α) := F (S \ g) (after H g) a (post H a z g) - F S H a z
  have hw₀ : |L W| ≤ 3 := by
    rw [show L W = (↑(S \ g).card:ℝ)-S.card from rfl,card_sdiff_of_subset (h _ hg).1,
      Nat.cast_sub (card_le_card (h _ hg).1),(h _ hg).2]
    norm_num
  have hd : |L Dterm| ≤ 300*(p*b)^4+24*(300*b^3) := by
    unfold L Dterm
    rw [add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add (A_change h ha hp hp' hb hm hg) ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<24)]
    exact mul_le_mul_of_nonneg_left (G_change h hl (sq_nonneg a) hb
      (fun i hi => (m_y H a z i).trans (hm i hi)) hg) (by norm_num)
  have hw₀' := psi_pos s t
  have hd' : 24/psi s t ≤ 24*p := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le ha hw |>.trans
      (by simpa only [one_div] using hp)) |>.trans' (le_of_eq (one_div _).symm)) (by norm_num)
  have hv : |L V| ≤ _ := V_change h ha ha' hp hb hm hg
  have hm' : |L M| ≤ _ := M_change h ha hp hp' hb hm hg
  have he : |L (Y s t)| ≤ ((|L W|+|L V|)+24/psi s t*|L Dterm|)+7000000*psi s t*|L M| := by
    unfold L Y
    rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm,← mul_sub,← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) ?_)) ?_)
    · rw [abs_mul,abs_of_pos (show 0 < 24/psi s t by positivity)]
    · rw [abs_mul,abs_of_pos (show 0 < 7000000*psi s t by positivity)]
  have hx := one_le_mul_of_one_le_of_one_le hp' hb
  have hp₀ := zero_le_one.trans hp'
  have hb₀ := zero_le_one.trans hb
  have ht : p*(p*b)^4 ≤ (p*b)^13 := by
    rw [show 13=1+12 by decide,pow_add,pow_one]
    exact mul_le_mul (le_mul_of_one_le_right hp₀ hb) (pow_le_pow_right₀ hx (by decide)) (by positivity) (by positivity)
  have ht' : p*b^3 ≤ (p*b)^13 := by
    rw [mul_pow]; exact mul_le_mul (le_self_pow₀ hp' (by decide)) (pow_le_pow_right₀ hb (by decide))
      (by positivity) (by positivity)
  refine he.trans ?_
  linarith only [hw₀,hv,mul_le_mul hd' hd (abs_nonneg _) (by positivity),
    mul_le_mul (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 7000000)) hm' (abs_nonneg _)
      (by norm_num),ht,ht',pow_le_pow_right₀ hx (show 2 ≤ 13 by decide),
    pow_le_pow_right₀ hx (show 12 ≤ 13 by decide),one_le_pow₀ (n := 13) hx]

lemma late_size (hp : 1 ≤ p) (hb : 1 ≤ b) (hL : p^300 ≤ l) (hm : b^32 ≤ l*p^2) :
    p*(p*b)^26*b ≤ l := by
  have hp₀ := zero_le_one.trans hp
  have hb₀ := zero_le_one.trans hb
  have hl := (pow_nonneg hp₀ 300).trans hL
  apply le_of_pow_le_pow_left₀ (show 32 ≠ 0 by decide) hl
  rw [show (p*(p*b)^26*b)^32 = p^864*(b^32)^27 by ring]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 27)
    (by positivity : 0 ≤ p^864)).trans ?_
  rw [show p^864*(l*p^2)^27=l^27*p^918 by ring,show l^32=l^27*l^5 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hL 5)
  rw [← pow_mul]
  exact pow_le_pow_right₀ hp (by decide)

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {c z : α → ℝ} {s t a b p l u D R : ℝ}

lemma mass_bound (h : UniformOn 3 S H) (hr : 0 ≤ a)
    (hy : ∀ i ∈ S, y H a i ≤ b) :
    a*mass H ≤ b*S.card := by
  have he (e) (he : e ∈ H) : (∑ _i ∈ e, (1:ℝ)) = 3 := by simp [(h e he).2]
  have hh := incidence_y h a (fun _ => 1)
  rw [econgr he,econst] at hh
  simp only [mul_one] at hh
  have hs := sum_le_sum hy
  rw [sum_const,nsmul_eq_mul] at hs
  linarith only [hh,hs,mul_nonneg hr (mass_nn H)]

lemma late_cap (ha : 0 < a) (hp : 1 ≤ p) (hp' : a⁻¹ ≤ p) (hL : p^300 ≤ l)
    (hm : p⁻¹ * (a * highM S H a z) < l) :
    ∃ b, 1 ≤ b ∧ b^32 ≤ l*p^2 ∧ ∀ i ∈ S, m H a z i ≤ b := by
  have hp₀ := zero_lt_one.trans_le hp
  have hc := (one_le_pow₀ hp).trans hL
  have he : highM S H a z ≤ l*p^2 := by
    rw [inv_mul_lt_iff₀ hp₀] at hm
    have hh := mul_le_mul_of_nonneg_left hm.le (inv_pos.mpr ha).le
    rw [inv_mul_cancel_left₀ ha.ne'] at hh
    refine hh.trans ?_
    rw [sq,mul_left_comm l p,mul_comm l p]
    exact mul_le_mul_of_nonneg_right hp' (mul_nonneg hp₀.le (zero_le_one.trans hc))
  let Q := insert (1:ℝ) (S.image (m H a z))
  have hq : Q.Nonempty := ⟨1,mem_insert_self ..⟩
  refine ⟨Q.max' hq,le_max' _ _ (mem_insert_self ..),?_,
    fun i hi => le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hi))⟩
  rcases mem_insert.mp (Q.max'_mem hq) with hh|hh
  · rw [hh,one_pow]; exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hp)
  obtain ⟨i,hi,hi'⟩ := mem_image.mp hh
  rw [← hi']
  exact (single_le_sum (f := fun j => m H a z j^32)
    (fun j _ => pow_nonneg (m_nn _ _ _ _) _) hi).trans ((m_big_sum _ _ _ _).trans he)

lemma late_qv (h : UniformOn 3 S H) (hl : PairBound H) (hst : s ≤ t) (ht : t ≤ 0)
    (hp : 1 ≤ p) (hp' : (exp t)⁻¹ ≤ p) (hL : p^300 ≤ l)
    (hm : p⁻¹ * val S H c t (normalized highM) < l) :
    varRate S H c t (main s) ≤ p⁻¹*l*(10^28 * (E * val S H c t (main s))) := by
  let a := exp t
  let z := noise H c t
  have ha := exp_pos t
  have ha' := exp_le_one_iff.mpr ht
  have hp₀ := zero_lt_one.trans_le hp
  obtain ⟨b,hb,hb',hz⟩ := late_cap ha hp hp' hL hm
  have hx := (mult_le hst).trans ha'
  have hh (g) (hg : g ∈ H) : (trail S H c t (main s) g - val S H c t (main s))^2 ≤
      a * (10^14*(p*b)^13)^2 := by
    unfold trail val main times
    rw [← mul_sub,mul_pow]
    have hf : mult s t ^ 2 ≤ a := by
      rw [sq]
      exact (mul_le_of_le_one_right (mult_pos _ _).le hx).trans (mult_le hst)
    have hv := pow_le_pow_left₀ (abs_nonneg _) (Y_change h hl ha ha' hp' hp hb hz hg
      (psi_time s ht) (psi_ub hst ht)) 2
    rw [sq_abs] at hv
    exact mul_le_mul hf hv (sq_nonneg _) ha.le
  refine (mul_le_mul_of_nonneg_left (ele hh) (sq_nonneg (exp t))).trans ?_
  rw [econst,← mul_assoc]
  have h₁ := mass_bound h (sq_nonneg (exp t)) (fun i hi => (m_y H a z i).trans (hz i hi))
  refine (mul_le_mul_of_nonneg_right h₁ (by unfold a; positivity)).trans ?_
  have h₂ := late_size hp hb hL hb'
  have h₃ : (p*b)^26*b ≤ p⁻¹*l := by rwa [le_inv_mul_iff₀ hp₀,← mul_assoc]
  have h₄ := mul_le_mul h₃ (main_W s ht S H c) (mul_nonneg ha.le (Nat.cast_nonneg _))
    (mul_nonneg (inv_pos.mpr hp₀).le (zero_le_one.trans ((one_le_pow₀ hp).trans hL)))
  unfold a
  linarith only [h₄]

def fee := (10^28+Cbig)*E
lemma Cbig_nn : 0 ≤ Cbig := by unfold Cbig; positivity
lemma fee_nn : 0 ≤ fee := mul_nonneg (add_nonneg (by norm_num) Cbig_nn) E_pos.le

def finalScore (s p l : ℝ) : Value α := plus (posScore l (main s))
  (times (fun _ => p⁻¹*l) (plus (normalized highM) (times (fun t => -t*fee) (main s))))

lemma high_nn (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) : 0 ≤ highM S H a z :=
  sum_nonneg fun _ _ => by positivity

lemma final_pos (_hst : s ≤ t) (ht : t ≤ 0) (hp : 0 < p) (hl : 0 < l)
    (S : Finset α) (H : Family α) (c : α → ℝ) :
    p⁻¹*l * val S H c t (normalized highM) ≤ val S H c t (finalScore s p l) := by
  have hh := mul_nonneg (mul_nonneg (neg_nonneg.mpr ht) fee_nn) (main_nn s t S H c)
  exact le_add_of_nonneg_of_le (cap_lb hl.le _)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) (by positivity))

lemma final_est (h : UniformOn 3 S H) (hl : PairBound H) (hst : s ≤ t) (ht : t ≤ 0)
    (hp : 1 ≤ p) (hp' : (exp t)⁻¹ ≤ p) (hL : p^300 ≤ l) (c : α → ℝ) :
    ∃ d, Est S H c t (finalScore s p l) d ∧ (val S H c t (finalScore s p l) < l^2 → d ≤ 0) := by
  have hp₀ := zero_lt_one.trans_le hp
  have hl₀ := zero_lt_one.trans_le ((one_le_pow₀ hp).trans hL)
  have he := main_est s h hl c ht
  have hw := he.mul (((hasDerivAt_id' t).fun_neg).mul_const fee)
    (mul_nonneg (neg_nonneg.mpr ht) fee_nn)
  have hz := (drift_highM hl h c ht).est
  refine ⟨_,(he.cap le_rfl hl₀.le).add ((hz.add hw).scale
    (show 0 ≤ p⁻¹*l by positivity)),fun hx => ?_⟩
  have hm : p⁻¹*val S H c t (normalized highM) < l := by
    apply lt_of_mul_lt_mul_right _ hl₀.le
    linarith only [(final_pos hst ht hp₀ hl₀ S H c).trans_lt hx]
  have hv := late_qv h hl hst ht hp hp' hL hm
  have hc := mul_le_mul_of_nonneg_left (main_W s ht S H c) Cbig_nn
  have hn := mul_nonneg (exp_pos t).le (high_nn S H (exp t) (noise H c t))
  unfold fee
  linarith only [hv,mul_le_mul_of_nonneg_left hc (show 0 ≤ p⁻¹*l by positivity),
    mul_nonneg (show 0 ≤ p⁻¹*l by positivity) hn]

lemma final_interval (D : ℝ) (hs : s ≤ -R) (hr : 0 ≤ R) (hL : (exp R)^300 ≤ l) :
    Held (α := α) D (2*E*l) l (-R) (finalScore s (exp R) l) := by
  have hp := one_le_exp_iff.mpr hr
  have hl := zero_lt_one.trans_le ((one_le_pow₀ hp).trans hL)
  apply move (b := 0) _ hl (by linarith)
  · intro S H h hl' _ c t ht
    exact final_est h hl' (hs.trans ht.1) ht.2 hp (by
      rw [← exp_neg,exp_le_exp]; linarith only [ht.1]) hL c
  intro S H h hl' _ c
  have h₀ : 0 ≤ val S H c 0 (finalScore s (exp R) l) :=
    le_trans (mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (high_nn _ _ _ _)))
      (final_pos (by linarith : s ≤ 0) le_rfl (exp_pos R) hl S H c)
  apply (mul_le_mul_of_nonneg_left (out_le _ _ _) (sq_nonneg l)).trans
  split
  next he =>
    have hw := main_W s (le_refl 0) S H c
    rw [exp_zero,one_mul] at hw
    have hx : 2*l ≤ val S H c 0 (main s) := by
      apply le_of_mul_le_mul_left _ E_pos
      linarith only [he,hw]
    rw [mul_one]
    refine (cap_hit hl.le hx).trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (exp_pos _).le (high_nn _ _ _ _))
        (mul_nonneg (mul_nonneg (by norm_num) fee_nn) (main_nn _ _ _ _ _)))
  rw [mul_zero]
  exact h₀

end Greedy.Triple
end
