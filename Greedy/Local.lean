module

public import Greedy.Middle

@[expose] public section

/-!
# Degree fluctuations during the initial interval

We track observables with a linear approximation to each jump and a bound on
the squared error in their drift. The quantity P controls the fourth moments.
-/

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b r K : ℝ} {f z : α → ℝ}

structure Frame (S : Finset α) (H : Family α) (a b : ℝ) : Prop where
  unif : UniformOn 3 S H
  pair : PairBound H
  pos : 0 < a
  top : a ≤ 1
  big : 1 ≤ b
  bounded : ∀ i ∈ S, y H (a^2) i ≤ b

def dev (H : Family α) (a : ℝ) (i : α) := x H (a^2) i / a
def P (S : Finset α) (H : Family α) (a : ℝ) := (S.card:ℝ)+∑ i ∈ S, dev H a i^4
def trouble : Value α := fun _ S H a _ => a*P S H a

lemma p_size (S : Finset α) (H : Family α) (a : ℝ) : (S.card:ℝ) ≤ P S H a :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
lemma p_nn (S : Finset α) (H : Family α) (a : ℝ) : 0 ≤ P S H a :=
  (Nat.cast_nonneg _).trans (p_size _ _ _)
lemma d4 (S : Finset α) (H : Family α) (a : ℝ) :
    ∑ i ∈ S, dev H a i^4 ≤ P S H a := le_add_of_nonneg_left (Nat.cast_nonneg _)
lemma d2 (S : Finset α) (H : Family α) (a : ℝ) :
    ∑ i ∈ S, dev H a i^2 ≤ P S H a := by
  have hh := sum_le_sum (s := S) fun i _ =>
    (show dev H a i^2 ≤ 1+dev H a i^4 by linarith only [sq_nonneg (1-dev H a i^2),sq_nonneg (dev H a i)])
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,P] using hh

lemma dev_mul (H : Family α) (ha : 0 < a) (i : α) : a*dev H a i = x H (a^2) i :=
  mul_div_cancel₀ _ ha.ne'
lemma dev_abs (H : Family α) (ha : 0 < a) (i : α) : a*|dev H a i| = |x H (a^2) i| := by
  rw [← abs_of_pos ha,← abs_mul]
  simp [abs_of_pos ha,dev_mul H ha]
lemma Frame.bpos (fr : Frame S H a b) : 0 < b := zero_lt_one.trans_le fr.big
lemma Frame.dev_bound (fr : Frame S H a b) (i) (hi : i ∈ S) :
    |dev H a i| ≤ b/a := by
  rw [dev,abs_div,abs_of_pos fr.pos]
  apply div_le_div_of_nonneg_right _ fr.pos.le
  rw [abs_le,x]
  constructor <;> linarith only [fr.bounded i hi,fr.big,y_nn (sq_nonneg a) H i]

lemma c_add (H : Family α) (r : ℝ) (f z : α → ℝ) (i : α) :
    C H r (fun j => f j+z j) i = C H r f i+C H r z i := by
  simp only [C,sum_add_distrib,eadd,mul_add]
lemma c_mul (H : Family α) (r w : ℝ) (f : α → ℝ) (i : α) :
    C H r (fun j => w*f j) i = w*C H r f i := by
  simp only [C,← mul_sum,← mule]; ring
lemma c_const (h : UniformOn 3 S H) (r w : ℝ) (i : α) :
    C H r (fun _ => w) i = 2*y H r i*w := by
  rw [← N_C h,← sum_mul,← mul_assoc,N_sum h]
lemma c_mono (h : UniformOn 3 S H) (hr : 0 ≤ r) (hf : ∀ i ∈ S, f i ≤ z i) (i : α) :
    C H r f i ≤ C H r z i := by
  rw [← N_C h,← N_C h]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (hf j hj) (N_nn _ _ _)) hr
lemma c_abs (h : UniformOn 3 S H) (hr : 0 ≤ r) (f : α → ℝ) (i : α) :
    |C H r f i| ≤ C H r (fun j => |f j|) i := by
  rw [← N_C h,← N_C h,abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans_eq
    (sum_congr rfl fun j _ => by rw [abs_mul,abs_of_nonneg (N_nn _ _ _)])) hr

lemma c_symm (h : UniformOn 3 S H) (r : ℝ) (f z : α → ℝ) :
    ∑ i ∈ S, f i*C H r z i = ∑ i ∈ S, z i*C H r f i := by
  simp_rw [← N_C h,mul_left_comm _ r,mul_sum,← mul_sum S _ r]
  rw [sum_comm]
  exact congrArg (r*·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [N_symm H i j]; ring)

lemma Frame.c_sum (fr : Frame S H a b) (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, C H (a^2) f i ≤ 2*b*∑ i ∈ S, f i := by
  rw [sum_C fr.unif (q := 2) (by norm_num),mul_assoc,mul_sum S _ b]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (fr.bounded i hi) (hf i hi)) (by norm_num)

lemma c_sq (h : UniformOn 3 S H) (hr : 0 ≤ r) (f : α → ℝ) (i : α) :
    C H r f i ^ 2 ≤ 2*y H r i * C H r (fun j => f j^2) i := by
  have hh := weighted_sq S (N H i) f (fun j _ => N_nn _ _ _)
  rw [← N_C h,← N_C h,← N_sum h r i,mul_pow,mul_mul_mul_comm r _ r,sq r]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg hr hr)

lemma Frame.c2 (fr : Frame S H a b) (f : α → ℝ) :
    ∑ i ∈ S, C H (a^2) f i ^2 ≤ (2*b)^2*∑ i ∈ S, f i^2 := by
  have hp := fr.bpos
  have hh := sum_le_sum (s := S) fun i hi => (c_sq fr.unif (sq_nonneg a) f i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fr.bounded i hi)
      (by norm_num : (0:ℝ)≤2)) (C_nn (sq_nonneg a) (fun _ => sq_nonneg _) H i))
  rw [← mul_sum] at hh
  refine hh.trans ?_
  rw [sq (2*b),mul_assoc (2*b) (2*b)]
  exact mul_le_mul_of_nonneg_left (fr.c_sum (fun i _ => sq_nonneg (f i))) (by positivity)

lemma Frame.c4 (fr : Frame S H a b) (f : α → ℝ) :
    ∑ i ∈ S, C H (a^2) f i ^4 ≤ (2*b)^4*∑ i ∈ S, f i^4 := by
  have hp := fr.bpos
  have hi (i) (hi : i ∈ S) : C H (a^2) f i^4 ≤ (2*b)^2 * C H (a^2) (fun j => f j^2) i ^2 := by
    have hh := (c_sq fr.unif (sq_nonneg a) f i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fr.bounded i hi)
        (by norm_num : (0:ℝ)≤2)) (C_nn (sq_nonneg a) (fun _ => sq_nonneg _) H i))
    simpa only [mul_pow,← pow_mul,show 2*2=4 by decide] using pow_le_pow_left₀ (sq_nonneg _) hh 2
  refine (sum_le_sum hi).trans ?_
  rw [← mul_sum,show (2*b)^4=(2*b)^2*(2*b)^2 by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (fr.c2 (fun j => f j^2)).trans_eq ?_
  simp only [← pow_mul,show 2*2=4 by decide]

lemma Frame.Bcap (fr : Frame S H a b) (i : α) (hi : i ∈ S) :
    B H (a^2) i ≤ 2*b^2 := by
  refine (B_upper (sq_nonneg a) H i).trans ((c_mono fr.unif (sq_nonneg a) fr.bounded i).trans ?_)
  rw [c_const fr.unif]
  linarith only [mul_le_mul_of_nonneg_right (fr.bounded i hi) fr.bpos.le]

lemma Frame.kill (fr : Frame S H a b) {e : Finset α} (he : e ∈ H) :
    Greedy.kill H (a^2) e ≤ 3*b := by
  refine (kill_ub (sq_nonneg a) H e).trans ?_
  simpa [(fr.unif e he).2] using sum_le_sum (s := e) (fun i hi => fr.bounded i ((fr.unif _ he).1 hi))

end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
abbrev Field (α : Type) := Family α → ℝ → α → ℝ
abbrev Prediction (α : Type) := Finset α → α → ℝ
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

def diff (f : Field α) (H : Family α) (a : ℝ) (g : Finset α) (i : α) :=
  if i ∈ g then 0 else f (after H g) a i - f H a i

def through (f : Field α) : Field α := fun H a => C H (a^2) (f H a)
def driftError (f : Field α) (H : Family α) (a : ℝ) (d : α → ℝ) (i : α) :=
  d i + a^2*(∑ᵂ g ∈ H, diff f H a g i) + f H a i + through f H a i

def rem (f : Field α) (w : Prediction α) (H : Family α) (a : ℝ) (i : α) :=
  a^2 * ∑ᵂ g ∈ H, |diff f H a g i + w g i|

/-- Estimates for a linear observable. The errors use the first moment of
the jump approximation and the second moment of the drift approximation. -/
structure Tracked (S : Finset α) (H : Family α) (t K : ℝ) (f : Field α) (w : Prediction α) : Prop where
  big : 1 ≤ K
  value : ∀ i ∈ S, |f H (exp t) i| ≤ K/exp t
  fourth : (∑ i ∈ S, f H (exp t) i ^4) ≤ K*P S H (exp t)
  changes : ∀ g ∈ H, ∀ i ∈ S, |diff f H (exp t) g i| ≤ exp t * K
  approx : ∀ g ∈ H, ∀ i ∈ S, |w g i| ≤ exp t * K
  remainder : (∑ i ∈ S, rem f w H (exp t) i) ≤ K*P S H (exp t)
  derivative : ∃ d, (∀ i ∈ S, HasDerivAt (fun s => f H (exp s) i) (d i) t) ∧
    (∑ i ∈ S, driftError f H (exp t) d i ^ 2) ≤ (exp t * K)^2 * P S H (exp t)

lemma diff_rate (f : Field α) (H : Family α) (a : ℝ) (i : α) :
    (∑ᵂ g ∈ H, diff f H a g i) =
    ∑ᵂ g ∈ miss H i, (f (after H g) a i-f H a i) := by
  simp only [diff,miss,efilter,ite_not]

def baseJump (H : Family α) (a : ℝ) (g : Finset α) (i : α) :=
  a*∑ j ∈ g, N H i j

lemma dev_change (H : Family α) (a : ℝ) (g : Finset α) (i : α) :
    diff dev H a g i = -L H a g i := by
  unfold diff L dev x loss
  split <;> ring

lemma dev_D (H : Family α) (t : ℝ) (i : α) :
    HasDerivAt (fun s => dev H (exp s) i) (2*y H (exp t ^ 2) i/exp t-dev H (exp t) i) t := by
  convert ((y_D H t i).sub_const 1).fun_div (hasDerivAt_exp t) (exp_pos _).ne' using 1
  · rfl
  have ha := exp_pos t
  unfold dev x; field_simp

lemma dev_drift (h : UniformOn 3 S H) (ha : 0 < a) (i : α) :
    driftError dev H a (fun i => 2*y H (a^2) i/a-dev H a i) i = excess H (a^2) i/a := by
  rw [driftError,through]
  simp_rw [dev_change,eneg,mul_neg,L_sum]
  have he : C H (a^2) (dev H a) i = C H (a^2) (x H (a^2)) i / a := by
    change C H (a^2) (fun j => x H (a^2) j / a) i = _
    simp only [div_eq_inv_mul,c_mul]
  rw [he]
  have hh := rate_shift h (q := 2) (by norm_num) (a^2) i
  field_simp; linarith only [hh]

lemma base_mass (h : UniformOn 3 S H) (ha : 0 < a) (i : α) :
    a^2*(∑ᵂ g ∈ H, baseJump H a g i) = C H (a^2) (y H (a^2)) i/a := by
  have he := incidence_y h (a^2) (N H i)
  rw [← N_C h]
  simp_rw [baseJump,← mule,mul_left_comm (a^2) a,he,mul_comm (y H (a^2) _) (N H i _)]
  field_simp

lemma base_rem (h : UniformOn 3 S H) (ha : 0 < a) (i : α) :
    rem dev (baseJump H a) H a i = excess H (a^2) i/a := by
  have he (g) (hg : g ∈ H) :
      |diff dev H a g i + baseJump H a g i| = baseJump H a g i - L H a g i := by
    rw [dev_change,neg_add_eq_sub,abs_of_nonneg]
    apply sub_nonneg.mpr
    unfold L baseJump
    split
    · exact mul_nonneg ha.le (sum_nonneg fun _ _ => N_nn _ _ _)
    next hi =>
      rw [div_le_iff₀ ha]
      exact (loss_N (mem_miss.mpr ⟨hg,hi⟩) (sq_nonneg a)).trans_eq (by ring)
  rw [rem,econgr he,esub,mul_sub,base_mass h ha,L_sum,excess,sub_div]

lemma dev_tracked (fr : Frame S H (exp t) b) :
    Tracked S H t (10*b) dev (baseJump H (exp t)) := by
  let a := exp t
  have ha := exp_pos t
  have hb := fr.bpos
  have hk : 1 ≤ 10*b := by linarith only [fr.big]
  have hh (i) (hi : i ∈ S) : excess H (a^2) i/a ≤ a*(10*b) := by
    have hx := (excess_bounds fr.pair fr.unif (sq_nonneg a) i).2
    norm_num at hx
    rw [div_le_iff₀ ha]
    linarith only [hx,mul_le_mul_of_nonneg_left (fr.bounded i hi) (sq_nonneg a),
      mul_nonneg (sq_nonneg a) hb.le]
  refine ⟨hk,fun i hi => (fr.dev_bound i hi).trans (div_le_div_of_nonneg_right
    (by linarith) ha.le), (d4 _ _ _).trans (le_mul_of_one_le_left (p_nn _ _ _) hk),?_,?_,?_,?_⟩
  · intro g hg i _
    rw [dev_change,abs_neg,abs_of_nonneg (L_nn H ha g i)]
    exact (L_le fr.unif fr.pair ha hg i).trans (by linarith [mul_le_mul_of_nonneg_left fr.big ha.le])
  · intro g hg i _
    rw [baseJump,abs_of_nonneg (mul_nonneg ha.le (sum_nonneg fun _ _ => N_nn _ _ _))]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have hx := sum_le_sum (s := g) fun j _ => N_le fr.pair i j
    rw [sum_const,nsmul_eq_mul,mul_one,(fr.unif g hg).2,Nat.cast_ofNat] at hx
    linarith only [hx,fr.big]
  · simp_rw [base_rem fr.unif ha]
    refine (sum_le_sum hh).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul (p_size _ _ _) (mul_le_of_le_one_left (by positivity : 0 ≤ 10*b) fr.top)
      (by positivity) (p_nn _ _ _)).trans_eq (mul_comm _ _)
  · refine ⟨_,fun i _ => dev_D H t i,?_⟩
    simp_rw [dev_drift fr.unif ha]
    have hs := sum_le_sum (s := S) fun i hi => pow_le_pow_left₀
      (div_nonneg (excess_bounds fr.pair fr.unif (sq_nonneg a) i).1 ha.le) (hh i hi) 2
    rw [sum_const,nsmul_eq_mul,mul_comm] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (p_size _ _ _) (sq_nonneg _))

end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

variable {u v L : ℝ} {q : Field α} {z : Prediction α}

lemma Tracked.mono (h : Tracked S H t K f w) (hl : K ≤ L) :
    Tracked S H t L f w := by
  have ha := exp_pos t
  have hp := p_nn S H (exp t)
  have hh := mul_le_mul_of_nonneg_left hl ha.le
  have he := mul_le_mul_of_nonneg_right hl hp
  refine ⟨h.big.trans hl, fun i hi => (h.value i hi).trans (div_le_div_of_nonneg_right hl ha.le),
    h.fourth.trans he,fun g hg i hi => (h.changes g hg i hi).trans hh,
    fun g hg i hi => (h.approx g hg i hi).trans hh,h.remainder.trans he,?_⟩
  obtain ⟨d,hd,he⟩ := h.derivative
  exact ⟨d,hd,he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg ha.le (zero_le_one.trans h.big)) hh 2) hp)⟩

lemma comb_abs (hu : |u| ≤ 1) (hv : |v| ≤ 1) (x y : ℝ) :
    |u*x+v*y| ≤ |x|+|y| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hu)
    (mul_le_of_le_one_left (abs_nonneg _) hv)

lemma comb_sq (hu : |u| ≤ 1) (hv : |v| ≤ 1) (x y : ℝ) :
    (u*x+v*y)^2 ≤ 2*(x^2+y^2) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (comb_abs hu hv x y) 2
  rw [sq_abs] at hh
  linarith only [hh,sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]

lemma comb_four (hu : |u| ≤ 1) (hv : |v| ≤ 1) (x y : ℝ) :
    (u*x+v*y)^4 ≤ 8*(x^4+y^4) := by
  linarith only [pow_le_pow_left₀ (sq_nonneg _) (comb_sq hu hv x y) 2,sq_nonneg (x^2-y^2)]

def combine (u v : ℝ) (f q : Field α) : Field α := fun H a i => u*f H a i+v*q H a i
def predict (u v : ℝ) (w z : Prediction α) : Prediction α := fun g i => u*w g i+v*z g i

omit [Weights α] in
lemma diff_comb (H : Family α) (f q : Field α) (u v a : ℝ) (g : Finset α) (i : α) :
    diff (combine u v f q) H a g i = u*diff f H a g i+v*diff q H a g i := by
  unfold diff combine
  split <;> ring

lemma Tracked.mix (h : Tracked S H t K f w) (h' : Tracked S H t K q z)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Tracked S H t (16*K) (combine u v f q) (predict u v w z) := by
  let a := exp t
  have ha := exp_pos t
  have hk := zero_lt_one.trans_le h.big
  have hp := mul_nonneg hk.le (p_nn S H a)
  refine ⟨by linarith [h.big],?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    refine (comb_abs hu hv _ _).trans ((add_le_add (h.value i hi) (h'.value i hi)).trans ?_)
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) ha.le
  · have hh := sum_le_sum (s := S) fun i _ => comb_four hu hv (f H a i) (q H a i)
    rw [← mul_sum,sum_add_distrib] at hh
    exact hh.trans (by linarith only [h.fourth,h'.fourth])
  · intro g hg i hi
    rw [diff_comb]
    exact (comb_abs hu hv _ _).trans ((add_le_add (h.changes g hg i hi)
      (h'.changes g hg i hi)).trans (by linarith only [mul_nonneg ha.le hk.le]))
  · intro g hg i hi
    exact (comb_abs hu hv _ _).trans ((add_le_add (h.approx g hg i hi)
      (h'.approx g hg i hi)).trans (by linarith only [mul_nonneg ha.le hk.le]))
  · have hh (i : α) (_ : i ∈ S) : rem (combine u v f q) (predict u v w z) H a i ≤
        rem f w H a i+rem q z H a i := by
      rw [rem,rem,rem,← mul_add,← eadd]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply ele
      intro g _
      rw [diff_comb,predict,add_add_add_comm,← mul_add,← mul_add]
      exact comb_abs hu hv _ _
    refine (sum_le_sum hh).trans ?_
    rw [sum_add_distrib]
    linarith only [h.remainder,h'.remainder,hp]
  obtain ⟨d,hd,he⟩ := h.derivative
  obtain ⟨m,hm,hk'⟩ := h'.derivative
  refine ⟨fun i => u*d i+v*m i, fun i hi =>
    ((hd i hi).const_mul u).add ((hm i hi).const_mul v),?_⟩
  have h₁ (i : α) : driftError (combine u v f q) H a (fun j => u*d j+v*m j) i =
      u*driftError f H a d i+v*driftError q H a m i := by
    simp only [driftError,diff_comb,eadd,← mule,through]
    unfold combine
    rw [c_add,c_mul,c_mul]
    ring
  change ∑ i ∈ S, driftError (combine u v f q) H a (fun j => u*d j+v*m j) i ^ 2 ≤ _
  simp_rw [h₁]
  have hh := sum_le_sum (s := S) fun i _ => comb_sq hu hv (driftError f H a d i) (driftError q H a m i)
  rw [← mul_sum,sum_add_distrib] at hh
  exact hh.trans (by linarith only [he,hk',mul_nonneg (sq_nonneg (a*K)) (p_nn S H a)])
end Greedy.Triple.Early
end
