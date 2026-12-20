module

public import Greedy.Flow
public import Greedy.Quadratic

@[expose] public section

/-!
# Rescaling and drift of the nonlinear potential
-/

noncomputable section
namespace Greedy.Triple
open Finset

variable {d u v : ℝ}
lemma scaled_pair (hd : 1 ≤ d) (u v : ℝ) :
    fp (u/d)*(v/d) - fp u*v ≤ 10*(d-1)*(u^2+v^2) := by
  have hd' : 0 < d := by linarith
  have hs := fp_scale hd (u/d)
  rw [mul_div_cancel₀ _ hd'.ne'] at hs
  have hle (x : ℝ) : |x/d| ≤ |x| := by
    rw [abs_div,abs_of_pos hd']
    exact div_le_self (abs_nonneg _) hd
  have h₁ := mul_le_mul_of_nonneg_right (hs.trans
    (mul_le_mul_of_nonneg_left (hle u) (by linarith))) (abs_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_right ((fp_abs (u/d)).trans
    (mul_le_mul_of_nonneg_left (hle u) (by norm_num))) (abs_nonneg (v/d-v))
  have h₃ : |v/d-v| ≤ (d-1)*|v| := by
    rw [show v/d-v = -((d-1)*(v/d)) by field_simp; ring,
      abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr hd)]
    exact mul_le_mul_of_nonneg_left (hle v) (sub_nonneg.mpr hd)
  rw [← abs_mul] at h₁ h₂
  have h₄ : 2*|u| * |v| ≤ u^2+v^2 := by
    linarith only [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]
  linarith only [(neg_le_abs _).trans h₁, (le_abs_self _).trans h₂,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 10*|u| by positivity),
    mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hd)]

lemma scaled_diag {y : ℝ} (hd : 1 ≤ d) (hy : 0 < y) (hy' : y ≤ d+u) :
    (1+1/(1+u/d))*f (u/d) ≤ (1+1/y)*f u := by
  have hd' : 0 < d := by linarith
  have hf := f_scale hd (u/d)
  rw [mul_div_cancel₀ _ hd'.ne'] at hf
  have hz : y/d ≤ 1+u/d := by rw [← div_self hd'.ne',← add_div]; exact div_le_div_of_nonneg_right hy' hd'.le
  have hq : 1/(1+u/d) ≤ d/y := by
    rw [le_div_iff₀ hy,div_mul_eq_mul_div,one_mul,div_le_iff₀ ((div_pos hy hd').trans_le hz)]
    rw [mul_add,mul_one,mul_div_cancel₀ _ hd'.ne']
    exact hy'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 1+1/y))
  rw [← mul_assoc,show (1+1/y)*d = d+d/y by ring]
  exact mul_le_mul_of_nonneg_right (add_le_add hd hq) (f_nn _)

variable {α : Type} [DecidableEq α] [Weights α]
omit [Weights α] in
lemma perturb (e : Finset α) (he : e.card = 3) (u z Y : α → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hy : ∀ i ∈ e, 0 < Y i) (hEq : ∀ i ∈ e, Y i = 1+u i+a*z i) :
    -(40*a*(∑ i ∈ e, |z i|)*(∑ i ∈ e, u i^2)) ≤
      ∑ i ∈ e, ((1+1/Y i)*f (u i) + fp (u i)*(∑ j ∈ e.erase i, u j)) := by
  let d := 1+a*∑ i ∈ e, |z i|
  have hd : 1 ≤ d := le_add_of_nonneg_right (by positivity)
  have h (i) (hi : i ∈ e) : Y i ≤ d + u i := by
    have hz := (le_abs_self (z i)).trans (single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) hi)
    unfold d
    linarith only [hEq i hi,mul_le_mul_of_nonneg_left hz ha]
  have hl (i) (hi : i ∈ e) : -1 < u i/d := by
    rw [lt_div_iff₀ (by linarith : 0 < d)]
    linarith [h i hi,hy i hi]
  have h₁ := edge_three e he (fun i => u i/d) hl
  have hb (i) (hi : i ∈ e) :
      fp (u i/d)*(∑ j ∈ e.erase i, u j/d) - fp (u i)*(∑ j ∈ e.erase i, u j) ≤
        10*(d-1)*(u i^2+∑ j ∈ e, u j^2) := by
    have htwo : ((e.erase i).card : ℝ) = 2 := by rw [card_erase_of_mem hi,he]; norm_num
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine (sum_le_sum fun j _ => scaled_pair hd (u i) (u j)).trans_eq ?_
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,htwo,sum_erase_eq_sub hi]
    ring
  have hi := sum_le_sum (s := e) fun i hi => add_le_add
    (scaled_diag hd (hy i hi) (h i hi)) (sub_le_iff_le_add.mp (hb i hi))
  simp only [sum_add_distrib] at h₁ hi ⊢
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,he] at hi
  norm_num only [Nat.cast_ofNat] at hi
  unfold d at hi
  linarith only [hi,h₁]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {a p : ℝ}

lemma V_nn (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) : 0 ≤ V S H a z :=
  div_nonneg (sum_nonneg fun _ _ => f_nn _) (sq_nonneg _)
lemma M_nn (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) : 0 ≤ M S H a z :=
  sum_nonneg fun i _ => by have := y_nn (sq_nonneg a) H i; positivity
lemma A_nn (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) : 0 ≤ A S H a z :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma Vs (S : Finset α) (H : Family α) (ha : 0 < a) (z : α → ℝ) :
    ∑ i ∈ S, f (u H a z i) = a^2 * V S H a z := by
  rw [V,mul_div_cancel₀ _ (by positivity)]

lemma Xm (S : Finset α) (H : Family α) (ha : 0 < a) (z : α → ℝ) :
    X S H (a^2) ≤ 2*a^2*(V S H a z+M S H a z) := by
  have h₁ (i) : x H (a^2) i ^2 ≤ 2*f (u H a z i) + 2*a^2*m H a z i^2 := by
    have hz := pow_le_pow_left₀ (abs_nonneg _) (m_z H a z i) 2
    rw [sq_abs] at hz
    have he : x H (a^2) i = u H a z i + a*z i := by unfold u; ring
    rw [he]
    linarith only [f_lo (u H a z i),sq_nonneg (u H a z i-a*z i),
      mul_le_mul_of_nonneg_left hz (sq_nonneg a)]
  have he := sum_le_sum (s := S) fun i _ => h₁ i
  rw [sum_add_distrib,← mul_sum,← mul_sum,Vs S H ha] at he
  unfold X
  linarith only [he,mul_le_mul_of_nonneg_left (m_small S H a z 2 (by decide)) (sq_nonneg a)]

lemma Werr (S : Finset α) (H : Family α) (ha : 0 < a) (z : α → ℝ) :
    (∑ i ∈ S, -x H (a^2) i) ≤ 2*a*(V S H a z+M S H a z) := by
  apply le_of_mul_le_mul_left _ ha
  have hh := sum_le_sum (s := S) fun i _ =>
    (show a * -x H (a^2) i ≤ (x H (a^2) i^2+a^2)/2 by
      linarith only [sq_nonneg (x H (a^2) i+a)])
  simp_rw [div_eq_mul_inv] at hh
  rw [← mul_sum,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  have hm := m_small S H a z 0 (by decide)
  simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one] at hm
  have hx := Xm S H ha z
  unfold X at hx
  linarith only [hx,hh,mul_le_mul_of_nonneg_left hm (sq_nonneg a),
    mul_nonneg (sq_nonneg a) (V_nn S H a z),mul_nonneg (sq_nonneg a) (M_nn S H a z)]

lemma cut (hp : 0 < p) (he : p^2 = a) (g : ℝ) (hg : 0 ≤ g) :
    a*g ≤ p + p*a^2*g^4 := by
  subst a
  rcases le_total (p*g) 1 with h|h
  · linarith only [mul_le_mul_of_nonneg_left h hp.le,show 0 ≤ p^5*g^4 by positivity]
  have h₁ := pow_le_pow_left₀ zero_le_one h 3
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ p^2*g by positivity),hp]

lemma perturb_sum (h : UniformOn 3 S H) (ha : 0 < a) (ha' : a ≤ 1)
    (hp : 0 < p) (he : p^2 = a) (z : α → ℝ) :
    a * (∑ i ∈ S, u H a z i ^ 2 * J H (a^2) (fun j => |z j|) i) ≤
      p*a^2*(V S H a z + 648*M S H a z) := by
  let g := J H (a^2) (m H a z)
  have hb (i) : a*(u H a z i^2*J H (a^2) (fun j => |z j|) i) ≤
      p*f (u H a z i)+4*p*a^2*(m H a z i^2*g i^4) := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (m_u ha ha' H z i) 2
    rw [sq_abs] at hu
    have hj := cut hp he (g i) (J_nn (sq_nonneg a) (m_nn H a z) H i)
    linarith only [mul_le_mul_of_nonneg_left (J_mono (sq_nonneg a) (m_z H a z) H i)
        (show 0 ≤ a*u H a z i^2 by positivity),
      mul_le_mul_of_nonneg_right hj (sq_nonneg (u H a z i)),
      mul_le_mul_of_nonneg_right hu (show 0 ≤ p*a^2*g i^4 by positivity),
      mul_le_mul_of_nonneg_left (f_lo (u H a z i)) hp.le]
  have hm : (∑ i ∈ S, m H a z i^2*g i^4) ≤ 162*M S H a z := by
    simpa [g, show (2:ℝ)*3^4 = 162 by norm_num] using m_J h a z 2 1 3 (by decide)
  have hh := sum_le_sum (s := S) fun i _ => hb i
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,Vs S H ha] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hm (show 0 ≤ p*a^2 by positivity)]

omit [DecidableEq α] in
lemma eneg (H : Family α) (b : Finset α → ℝ) : (∑ᵂ e ∈ H, -b e) = -esum H b := by
  simp [esum,sum_neg_distrib]

lemma V_core (h : UniformOn 3 S H) (ha : 0 < a) (ha' : a ≤ 1)
    (hp : 0 < p) (he : p^2 = a) (z : α → ℝ) :
    -(40*(p*a^2*(V S H a z+648*M S H a z))) ≤
    ∑ i ∈ S, ((y H (a^2) i+1)*f (u H a z i) + fp (u H a z i)*C H (a^2) (u H a z) i) := by
  refine le_trans ?_ (assemble h (sq_pos_of_pos ha) 1 (fun i => f (u H a z i))
    (fun i => fp (u H a z i)) (u H a z) zero_le_one (fun _ _ => f_nn _))
  have hh (e) (he : e ∈ H) := perturb e (h e he).2 (u H a z) z (y H (a^2)) ha.le
    (fun _ hi => y_pos (sq_pos_of_pos ha) he hi)
    (fun _ _ => by unfold u x; ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ele hh) (sq_nonneg a))
  have hu := perturb_sum h ha ha' hp he z
  rw [J_symm h,J_exchange h] at hu
  simp_rw [eneg, mul_assoc (40*a),← mule]
  linarith only [hu]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {a p w : ℝ}

lemma cross (ha : 0 < a) (hw : a ≤ w) (u y h d : ℝ) (hd : 0 ≤ d) (hb : d ≤ 9*a^2*y) :
    fp u*(d-a*h) ≤ 45*w*(f u+a^2*y^2)+5*w*f u+5*a^2*h^2/w := by
  have hw' := ha.trans_le hw
  have h₁ : fp u*y ≤ 10*|u| * |y| := by
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (fp_abs _) (abs_nonneg _))
  have h₂ : - (fp u*h) ≤ 10*|u| * |h| := by
    exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (fp_abs _) (abs_nonneg _))
  have h₃ : fp u*d ≤ 45*w*(f u+a^2*y^2) := by
    have hl : 2*|u| * a*|y| ≤ f u+a^2*y^2 := by
      have hh := sq_nonneg (|u|-a*|y|)
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
      linarith only [hh,f_lo u]
    linarith only [mul_le_mul_of_nonneg_left hl hw'.le,
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (fp_abs u)) hd,
      mul_le_mul_of_nonneg_left hb (abs_nonneg u),
      mul_le_mul_of_nonneg_left (le_abs_self y) (show 0 ≤ |u| *a^2 by positivity),
      mul_le_mul_of_nonneg_right hw (show 0 ≤ |u| * a*|y| by positivity)]
  have h₄ : -fp u*(a*h) ≤ 5*w*f u+5*a^2*h^2/w := by
    apply le_of_mul_le_mul_right _ hw'
    rw [add_mul,div_mul_cancel₀ _ hw'.ne']
    have hh := sq_nonneg (w*|u|-a*|h|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (f_lo u) (sq_nonneg w),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a*w by positivity)]
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₃,h₄]

lemma shift_u (h : UniformOn 3 S H) (_hl : PairBound H) (a : ℝ) (z : α → ℝ) (i : α) :
    2*y H (a^2) i - B H (a^2) i =
    -C H (a^2) (u H a z) i + (excess H (a^2) i-a*C H (a^2) z i) := by
  rw [rate_shift h (q := 2) (by norm_num)]
  unfold C u
  simp_rw [sum_sub_distrib, ← mul_sum,esub,← mule]
  ring

def vTerm (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :=
  fp (u H a z i)*(2*y H (a^2) i-B H (a^2) i) - (1+y H (a^2) i)*f (u H a z i)

lemma vBound (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (ha' : a ≤ 1)
    (hp : 0 < p) (he : p^2 = a) (hw : p ≤ w) (z : α → ℝ) :
    ∑ i ∈ S, vTerm H a z i ≤
      a^2*(26000*w*(V S H a z + M S H a z) + 5*A S H a z/w) := by
  have hw' := hp.trans_le hw
  have haw : a ≤ w := by
    apply le_trans _ hw
    by_contra! h'
    linarith only [h',he,mul_le_mul_of_nonneg_right (h'.le.trans ha') hp.le]
  have hi (i) : vTerm H a z i ≤
      45*w*(f (u H a z i)+a^2*m H a z i^2)+5*w*f (u H a z i)+5*a^2/w*C H (a^2) z i^2 -
       ((y H (a^2) i+1)*f (u H a z i)+fp (u H a z i)*C H (a^2) (u H a z) i) := by
    rw [vTerm,shift_u h hl]
    obtain ⟨he₀,he₁⟩ := excess_bounds hl h (sq_nonneg a) i
    norm_num at he₁
    have hh := cross ha haw (u H a z i) (y H (a^2) i) (C H (a^2) z i) _ he₀ he₁
    simp only [div_eq_mul_inv] at hh ⊢
    generalize w⁻¹ = wInv at hh ⊢
    linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (y_nn (sq_nonneg a) H i)
      (m_y H a z i) 2) (show 0 ≤ w*a^2 by positivity)]
  have hh := sum_le_sum (s := S) fun i _ => hi i
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,Vs S H ha] at hh
  unfold A
  simp only [div_eq_mul_inv] at hh ⊢
  generalize w⁻¹ = wInv at hh ⊢
  have hv := V_nn S H a z
  have hm := M_nn S H a z
  have hcore := V_core h ha ha' hp he z
  rw [sum_add_distrib] at hcore
  linarith only [hh,hcore,
    mul_le_mul_of_nonneg_left (m_small S H a z 2 (by decide)) (show 0 ≤ w*a^2 by positivity),
    mul_le_mul_of_nonneg_right hw (show 0 ≤ a^2*V S H a z by positivity),
    mul_le_mul_of_nonneg_right hw (show 0 ≤ a^2*M S H a z by positivity),
    show 0 ≤ w*a^2*V S H a z by positivity, show 0 ≤ w*a^2*M S H a z by positivity]

lemma drift_V (h : UniformOn 3 S H) (hl : PairBound H) (c : α → ℝ) {t : ℝ} (ht : t ≤ 0)
    (hp : 0 < p) (he : p^2 = exp t) (hw : p ≤ w) :
    Drift S H c t V (26000*w*(V S H (exp t) (noise H c t)+M S H (exp t) (noise H c t))+
      5*A S H (exp t) (noise H c t)/w) := by
  refine ⟨_,V_D S H c t,?_⟩
  rw [flux_V S H (exp_pos _)]
  have hh := vBound h hl (exp_pos t) (exp_le_one_iff.mpr ht) hp he hw (noise H c t)
  refine le_trans ?_ ((div_le_iff₀' (by positivity : 0 < exp t^2)).mpr hh)
  unfold V vTerm
  simp only [add_mul,one_mul,neg_mul,sum_neg_distrib,sum_sub_distrib,sum_add_distrib,div_eq_mul_inv]
  exact le_of_eq (by ring)

end Greedy.Triple
end
