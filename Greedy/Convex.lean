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
# The nonlinear inequality on a triple

We use f(x) = x² + 4x²/(1+|x|). The explicit sum of squares in num
handles the case when the positive coordinates dominate.
-/

noncomputable section
namespace Greedy.Triple

def P (t : ℝ) := 2*t + 4*t*(2+t)/(1+t)^2
def gp (t : ℝ) := t^3/(1+t)
def gn (t : ℝ) := t^3/(1-t)*(1+8/(1+t)^2)

def form (b t : ℝ) :=
  (b-2*t)*(4*(b-2*t)*(1+b)^2*(1+t)^2 + 8*b*(2+b)*(1+t)^2 -
             16*t*(2+t)*(1+b)^2)*(1-t) +
     4*t^3*((1+t)^2+8)*(1+b)^2 - 2*b^3*(1+b)*(1+t)^2*(1-t)

def num (u s : ℝ) :=
  (2*s-5*u^2)^2 +
      (4*s-5*u^2)^2 +
      u*(3*s-4*u)^2 +
      3*u*(2*s-5*u^2)^2 +
      6*u*(3*s-5*u^2)^2 +
      3*u^2*(4*s-5*u)^2 +
      3*s*(2*s-5*u^3)^2 +
      (s^2-5*u^3)^2 +
      u*s^2*(4-5*u^2)^2 +
      u*s*(3*s-5*u^2)^2 +
      u*s*(5*s-4*u^2)^2 +
      2*u*(2*s^2-5*u^2)^2 +
      u^2*(2*s^2-5*u)^2 +
      u^2*s*(3-5*u^2)^2 +
      2*u^2*(2*s-5*u^2)^2 +
      11*u^3*(3*s-5*u)^2 +
      u^4*(5-4*s)^2 +
      u^2*s*(2*s-5*u^2)^2 +
      3*u^2*s*(3*s-5*u^2)^2 +
      u^2*(2*s^2-5*u^2)^2 +
      2*s^3 +
      s^4 +
      u*s^2 +
      4*u*s^3 +
      3*u^2*s +
      u^2*s^3 +
      4*u^3 +
      8*u^3*s +
      u^3*s^2 +
      8*u^3*s^3 +
      9*u^4 +
      2*u^4*s^2 +
      46*u^5 +
      7*u^5*s +
      23*u^5*s^2 +
      716*u^6 +
      88*u^6*s +
      432*u^7

set_option maxHeartbeats 2000000 in
lemma cert (u s : ℝ) (hu : 0 ≤ u) :
    form ((2*u+s)/(1+u)) (u/(1+u)) * (1+u)^7 = num u s := by
  unfold form num
  field_simp
  ring

set_option maxHeartbeats 900000 in
lemma num_nn (u s : ℝ) (hu : 0 ≤ u) (hs : 0 ≤ s) : 0 ≤ num u s := by
  unfold num
  positivity

lemma main_poly {b t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hb : 2*t ≤ b) :
    0 ≤ (b-2*t)*(P b-2*P t)+2*gn t-gp b := by
  have hb' : 0 ≤ b := by linarith
  have h : 0 < 1-t := by linarith
  let u := t/(1-t)
  let s := (b-2*t)/(1-t)
  have hu : 0 ≤ u := div_nonneg ht h.le
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hb) h.le
  have hpoly : 0 ≤ form b t := by
    have h₁ : (2*u+s)/(1+u) = b := by
      rw [div_eq_iff (by positivity)]
      unfold u s
      field_simp
      ring
    have h₂ : u/(1+u) = t := by
      rw [div_eq_iff (by positivity)]
      unfold u
      field_simp
      ring
    have hp := (cert u s hu).symm ▸ num_nn u s hu hs
    rw [h₁,h₂] at hp
    exact nonneg_of_mul_nonneg_left hp (by positivity)
  have he : ((b-2*t)*(P b-2*P t)+2*gn t-gp b) *
      (2*(1-t)*(1+b)^2*(1+t)^2) = form b t := by
    unfold form P gn gp
    field_simp
    ring
  exact nonneg_of_mul_nonneg_left (he.symm ▸ hpoly) (by positivity)

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple

variable {a b t z : ℝ}

lemma P_sub (ha : 0 ≤ a) (hb : 0 ≤ b) : P (a+b) ≤ P a + P b := by
  unfold P
  field_simp
  ring_nf
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma P_mono (ha : 0 ≤ a) (hab : a ≤ b) : P a ≤ P b := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le hab
  unfold P
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma P_tan (ha : 0 ≤ a) (hz : 0 ≤ z) :
    P a ≤ P z + (2+8/(1+z)^3)*(a-z) := by
  unfold P
  field_simp
  linarith only [mul_nonneg (show 0 ≤ 3+2*a+z by positivity) (sq_nonneg (a-z))]

lemma P_mid (ha : 0 ≤ a) (hb : 0 ≤ b) : P a + P b ≤ 2 * P ((a+b)/2) := by
  have hz : 0 ≤ (a+b)/2 := by positivity
  linarith only [P_tan ha hz,P_tan hb hz]

lemma P_gap (ha : 0 ≤ a) : 2*P (a/2) ≤ P a + 6*a^2 := by
  unfold P
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma gp_add (ha : 0 ≤ a) (hb : 0 ≤ b) : gp a + gp b ≤ gp (a+b) := by
  unfold gp
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

def R (t : ℝ) := t^3 + 8*t^3/(1+t)^2

lemma R_mid (ha : 0 ≤ a) (hb : 0 ≤ b) : 2*R ((a+b)/2) ≤ R a + R b := by
  have ht (v z : ℝ) (hv : 0 ≤ v) (hz : 0 ≤ z) :
      R z + (3*z^2+8*z^2*(3+z)/(1+z)^3)*(v-z) ≤ R v := by
    have h₀ : z^3 + 3*z^2*(v-z) ≤ v^3 := by
      linarith only [mul_nonneg (show 0 ≤ v+2*z by positivity) (sq_nonneg (v-z))]
    have h₁ : z^3/(1+z)^2 + z^2*(3+z)/(1+z)^3*(v-z) ≤ v^3/(1+v)^2 := by
      field_simp
      linarith only [mul_nonneg (show 0 ≤ v*(1+3*z)+2*z by positivity) (sq_nonneg (v-z))]
    unfold R
    simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₀,h₁]
  have hz : 0 ≤ (a+b)/2 := by positivity
  linarith only [ht _ _ ha hz,ht _ _ hb hz]

lemma R_mono (ha : 0 ≤ a) (hab : a ≤ b) : R a ≤ R b := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le hab
  unfold R
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma gn_eq (a : ℝ) : gn a = R a/(1-a) := by
  unfold gn R
  simp only [div_eq_mul_inv]
  ring

lemma gn_mid (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a < 1) (hb' : b < 1) :
    2*gn ((a+b)/2) ≤ gn a + gn b := by
  have h₁ : 0 < 1-a := by linarith
  have h₂ : 0 < 1-b := by linarith
  have h₃ : 0 < 1-(a+b)/2 := by linarith
  have ht : 0 ≤ (R b-R a)*(b-a) := by
    rcases le_total a b with h|h
    · exact mul_nonneg (sub_nonneg.mpr (R_mono ha h)) (sub_nonneg.mpr h)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (R_mono hb h)) (sub_nonpos.mpr h)
  simp_rw [gn_eq]
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (R_mid ha hb) h₃.le).trans ?_
  have hr : 0 ≤ R a + R b := by unfold R; positivity
  have h₄ : 0 < 2-(a+b) := by linarith
  field_simp
  linarith only [mul_nonneg hr (sq_nonneg (b-a)),mul_nonneg ht h₃.le]

lemma gn_lb (ht : 0 ≤ t) (ht' : t < 1) : 6*t^3 ≤ gn t := by
  have h : 0 < 1-t := by linarith
  have he : 6*(1-t)*(1+t)^2 ≤ (1+t)^2+8 := by
    linarith only [sq_nonneg (2*t-1),show 0 ≤ t^3 by positivity,sq_nonneg t]
  unfold gn
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ t^3 by positivity)]

lemma split_pos {c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hc' : c < 1) (hd' : d < 1) :
    0 ≤ (a+b-(c+d))*(P a+P b-(P c+P d)) + (gn c+gn d) - (gp a+gp b) := by
  have ht : 0 ≤ (c+d)/2 := by positivity
  have ht' : (c+d)/2 < 1 := by linarith
  have hs := gn_mid hc hd hc' hd'
  have hg := gp_add ha hb
  rcases le_total (c+d) (a+b) with h|h
  · have h₁ := main_poly ht ht' (show 2*((c+d)/2) ≤ a+b by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub (P_sub ha hb) (P_mid hc hd))
      (sub_nonneg.mpr h)
    linarith only [h₁,h₂,hs,hg]
  have hab : 0 ≤ a+b := by positivity
  have hp : P a+P b-(P c+P d) ≤ 6*(a+b)^2 := by
    linarith only [P_mid ha hb,P_gap hab,P_mono hab h,P_sub hc hd]
  have hu : gp (a+b) ≤ (a+b)^3 := by
    unfold gp
    exact div_le_self (by positivity) (by linarith)
  have hj (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      0 ≤ 12*t^3-s^3-6*(2*t-s)*s^2 := by
    linarith only [mul_nonneg (show 0 ≤ s+4/5*t by positivity) (sq_nonneg (s-8/5*t)),
      show 0 ≤ t^3 by positivity]
  linarith only [hs,hg,hu,mul_le_mul_of_nonpos_left hp (sub_nonpos.mpr h),gn_lb ht ht',
    hj _ _ hab ht]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset

def f (x : ℝ) := x^2 + 4*x^2/(1+|x|)
def fp (x : ℝ) := 2*x + 4*x*(2+|x|)/(1+|x|)^2
def R0 (x : ℝ) := (1+1/(1+x))*f x - fp x*x

variable {a b c : ℝ}

lemma f_lo (a : ℝ) : a^2 ≤ f a := le_add_of_nonneg_right (by positivity)
lemma f_nn (a : ℝ) : 0 ≤ f a := (sq_nonneg _).trans (f_lo a)
lemma f_hi (a : ℝ) : f a ≤ 5*a^2 := by
  unfold f
  linarith only [div_le_self (show 0 ≤ 4*a^2 by positivity) (show 1 ≤ 1+|a| by simp)]

lemma fp_pos (ha : 0 ≤ a) : fp a = P a := by rw [fp,abs_of_nonneg ha,P]
lemma fp_neg (ha : a ≤ 0) : fp a = -P (-a) := by rw [fp,abs_of_nonpos ha,P]; ring
lemma fp_abs (a : ℝ) : |fp a| ≤ 10*|a| := by
  have hp : 0 < 1+|a| := by positivity
  unfold fp
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_div, abs_of_pos (show (0:ℝ)<4 by norm_num),
    abs_of_pos (show (0:ℝ)<2 by norm_num), abs_of_pos (show 0<2+|a| by positivity),
    abs_of_pos (sq_pos_of_pos hp)]
  field_simp
  linarith only [sq_nonneg |a|,show 0 ≤ |a|^3 by positivity,abs_nonneg a]

lemma R0_pos (ha : 0 ≤ a) : R0 a = -gp a := by
  rw [R0,f,fp_pos ha,abs_of_nonneg ha,gp,P]
  field_simp
  ring

lemma R0_neg (ha : a ≤ 0) (ha' : -1 < a) : R0 a = gn (-a) := by
  have : 0 < 1+a := by linarith
  have : 0 < 1+ -a := by linarith
  rw [R0,f,fp_neg ha,abs_of_nonpos ha,gn,P,sub_neg_eq_add]
  field_simp
  ring

def test (a b c : ℝ) := (a+b+c)*(fp a+fp b+fp c)+R0 a+R0 b+R0 c

lemma two_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 0) (hc' : -1 < c) :
    0 ≤ test a b c := by
  rw [test, R0_pos ha,R0_pos hb,R0_neg hc hc',fp_pos ha,fp_pos hb,fp_neg hc]
  have h := split_pos ha hb (neg_nonneg.mpr hc) (le_refl (0:ℝ)) (by linarith) zero_lt_one
  rw [show P 0 = 0 by norm_num [P],show gn 0 = 0 by norm_num [gn]] at h
  linarith only [h]

lemma one_pos (ha : 0 ≤ a) (hb : b ≤ 0) (hc : c ≤ 0) (hb' : -1 < b) (hc' : -1 < c) :
    0 ≤ test a b c := by
  rw [test, R0_pos ha,R0_neg hb hb',R0_neg hc hc',fp_pos ha,fp_neg hb,fp_neg hc]
  have h := split_pos ha (le_refl (0:ℝ)) (neg_nonneg.mpr hb) (neg_nonneg.mpr hc)
    (by linarith) (by linarith)
  rw [show P 0 = 0 by norm_num [P],show gp 0 = 0 by norm_num [gp]] at h
  linarith only [h]

def piece (x y z : ℝ) := (1+1/(1+x))*f x+fp x*(y+z)

lemma sign (ha : -1 < a) (hs : (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0)) :
    0 ≤ piece a b c := by
  have h : 0 < 1+a := by linarith
  apply add_nonneg (mul_nonneg (by positivity) (f_nn a))
  rcases hs with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · unfold fp
    positivity
  · rw [fp_neg ha]
    have : 0 ≤ -a := by linarith
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by unfold P; positivity)) (add_nonpos hb hc)

lemma cyc (a b c : ℝ) : test a b c = test b c a := by unfold test; ring

lemma three (ha : -1 < a) (hb : -1 < b) (hc : -1 < c) : 0 ≤ test a b c := by
  have he : test a b c = piece a b c+piece b c a+piece c a b := by unfold test R0 piece; ring
  rcases le_total 0 a with h|h <;> rcases le_total 0 b with j|j <;> rcases le_total 0 c with l|l
  · rw [he]
    exact add_nonneg (add_nonneg (sign ha (.inl ⟨h,j,l⟩)) (sign hb (.inl ⟨j,l,h⟩)))
      (sign hc (.inl ⟨l,h,j⟩))
  · exact two_pos h j l hc
  · rw [cyc,cyc]; exact two_pos l h j hb
  · exact one_pos h j l hb hc
  · rw [cyc]; exact two_pos j l h ha
  · rw [cyc]; exact one_pos j l h hc ha
  · rw [cyc,cyc]; exact one_pos l h j ha hb
  · rw [he]
    exact add_nonneg (add_nonneg (sign ha (.inr ⟨h,j,l⟩)) (sign hb (.inr ⟨j,l,h⟩)))
      (sign hc (.inr ⟨l,h,j⟩))

lemma edge_three {α : Type} [DecidableEq α] (e : Finset α) (he : e.card = 3)
    (s : α → ℝ) (hs : ∀ i ∈ e, -1 < s i) :
    0 ≤ ∑ i ∈ e, ((1+1/(1+s i))*f (s i)+fp (s i)*(∑ j ∈ e.erase i, s j)) := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp he
  refine (three (hs i (by simp)) (hs j (by simp)) (hs k (by simp))).trans_eq ?_
  rw [sum_congr rfl (fun i hi => congrArg (fun t => (1+1/(1+s i))*f (s i)+fp (s i)*t)
    (sum_erase_eq_sub (f := s) hi))]
  simp [hij,hik,hjk,test,R0]
  ring

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Filter Topology
lemma fD (a : ℝ) : HasDerivAt f (fp a) a := by
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · have hd := (hasDerivAt_id' a).pow 2
    have h : 0 < 1-a := by linarith
    have h' := hd.add ((hd.const_mul 4).div ((hasDerivAt_id' a).const_sub 1) h.ne')
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h'
    refine HasDerivAt.congr_of_eventuallyEq (f := fun x : ℝ => x^2+4*x^2/(1-x)) ?_ ?_
    · convert h' using 1
      simp only [fp,abs_of_neg ha,← sub_eq_add_neg]
      field_simp
      ring
    · filter_upwards [gt_mem_nhds ha] with x hx
      rw [f,abs_of_neg hx,← sub_eq_add_neg]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : ContinuousAt (fun t : ℝ => t+4*t/(1+|t|)) 0 := by fun_prop (disch := norm_num)
    have h0 : fp 0 = (fun t : ℝ => t+4*t/(1+|t|)) 0 := by norm_num [fp]
    rw [h0]
    refine (h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x ≠ 0 := hx
    simp only [smul_eq_mul,f,zero_add,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_div,add_zero,sub_zero]
    field_simp
  · have hd := (hasDerivAt_id' a).pow 2
    have h : 0 < 1+a := by linarith
    have h' := hd.add ((hd.const_mul 4).div ((hasDerivAt_id' a).const_add 1) h.ne')
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h'
    refine HasDerivAt.congr_of_eventuallyEq (f := fun x : ℝ => x^2+4*x^2/(1+x)) ?_ ?_
    · convert h' using 1
      rw [fp,abs_of_pos ha]
      field_simp
      ring
    · filter_upwards [lt_mem_nhds ha] with x hx
      rw [f,abs_of_pos hx]

lemma f_scale {d : ℝ} (hd : 1 ≤ d) (s : ℝ) : d * f s ≤ f (d*s) := by
  have hd' : 0 < d := by linarith
  rw [f,f,abs_mul,abs_of_pos hd']
  have h₁ : d*s^2 ≤ (d*s)^2 := by
    linarith only [mul_nonneg (mul_nonneg hd'.le (sub_nonneg.mpr hd)) (sq_nonneg s)]
  have h₂ : d*(4*s^2/(1+|s|)) ≤ 4*(d*s)^2/(1+d*|s|) := by
    field_simp
    linarith only [mul_nonneg (mul_nonneg hd'.le (sub_nonneg.mpr hd)) (sq_nonneg s),
      mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg s),hd]
  linarith only [h₁,h₂]

lemma fp_scale {d : ℝ} (hd : 1 ≤ d) (s : ℝ) :
    |fp (d*s) - fp s| ≤ 10*(d-1)*|s| := by
  have hd' : 0 < d := by linarith
  have hh (t : ℝ) (ht : 0 ≤ t) : |P (d*t)-P t| ≤ 10*(d-1)*t := by
    have hdt : t ≤ d*t := by simpa using mul_le_mul_of_nonneg_right hd ht
    rw [abs_of_nonneg (sub_nonneg.mpr (P_mono ht hdt))]
    have hbound := P_sub ht (sub_nonneg.mpr hdt)
    rw [add_sub_cancel] at hbound
    have hl : 0 ≤ d*t-t := by linarith
    have hz := (le_abs_self _).trans (fp_abs (d*t-t))
    rw [fp_pos hl, abs_of_nonneg hl] at hz
    linarith only [hz,hbound]
  rcases le_total 0 s with hs|hs
  · rw [fp_pos (mul_nonneg hd'.le hs),fp_pos hs,abs_of_nonneg hs]
    exact hh s hs
  rw [fp_neg (mul_nonpos_of_nonneg_of_nonpos hd'.le hs),fp_neg hs,← mul_neg,abs_of_nonpos hs,
    neg_sub_neg,abs_sub_comm]
  exact hh _ (neg_nonneg.mpr hs)

end Greedy.Triple
end
