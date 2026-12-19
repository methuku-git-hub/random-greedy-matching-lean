module

public import Greedy.Flow

@[expose] public section

/-!
# Uniform control of twelfth moments
-/

noncomputable section
namespace Greedy.Triple

private lemma monom {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 3) (z : ℝ)
    (n : ℕ) (hn : n ≤ 10) :
    |z^(10-n)*v^n| ≤ 3^n * (1+z^10) := by
  rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg hv, mul_comm]
  apply mul_le_mul (pow_le_pow_left₀ hv hv' n) _ (by positivity) (by positivity)
  rw [← Even.pow_abs (by decide : Even 10) z]
  rcases le_total 1 |z| with h|h
  · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ h (by omega))
  exact le_add_of_le_of_nonneg (pow_le_one₀ (abs_nonneg _) h) (by positivity)

set_option maxHeartbeats 600000 in
lemma remainder {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 3) (z : ℝ) :
    (z-v)^12-z^12 ≤ -12*z^11*v + 2000000*(1+z^10)*v^2 := by
  let b := 66*z^10-220*z^9*v+495*z^8*v^2-792*z^7*v^3+924*z^6*v^4
    -792*z^5*v^5+495*z^4*v^6-220*z^3*v^7+66*z^2*v^8-12*z*v^9+v^10
  have h (n : ℕ) (hn : n ≤ 10) := abs_le.mp (monom hv hv' z n hn)
  have hb : b ≤ 2000000*(1+z^10) := by
    unfold b
    have hs : ∀ n ≤ 10, -(3 ^ n * (1 + z ^ 10)) ≤ z ^ (10 - n) * v ^ n ∧ z ^ (10 - n) * v ^ n ≤ 3 ^ n * (1 + z ^ 10) := h
    have e0 := (hs 0 (by decide)).2
    have e1 := (hs 1 (by decide)).1
    have e2 := (hs 2 (by decide)).2
    have e3 := (hs 3 (by decide)).1
    have e4 := (hs 4 (by decide)).2
    have e5 := (hs 5 (by decide)).1
    have e6 := (hs 6 (by decide)).2
    have e7 := (hs 7 (by decide)).1
    have e8 := (hs 8 (by decide)).2
    have e9 := (hs 9 (by decide)).1
    have e10 := (hs 10 (by decide)).2
    norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    linarith only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,(h 0 (by decide)).2,(h 1 (by decide)).1,(h 2 (by decide)).2,
      (h 3 (by decide)).1,(h 4 (by decide)).2,(h 5 (by decide)).1,(h 6 (by decide)).2,
      (h 7 (by decide)).1,(h 8 (by decide)).2,(h 9 (by decide)).1,(h 10 (by decide)).2,
      show 0 ≤ z^10 by positivity]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (sq_nonneg v)))
  unfold b
  exact le_of_eq (by ring)

lemma split_noise (z b : ℝ) (hb : 0 ≤ b) :
    6000000*(1+z^10)*b ≤ 2*z^12+10^50*(1+b^6) := by
  have h : 6000000*z^10*b ≤ z^12+10^48*b^6 := by
    rcases le_total (6000000*b) (z^2) with h|h
    · linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ z^10 by positivity), show 0 ≤ b^6 by positivity]
    have hi := pow_le_pow_left₀ (sq_nonneg z) h 5
    linarith only [mul_le_mul_of_nonneg_right hi hb,show 0 ≤ b^6 by positivity,show 0 ≤ z^12 by positivity]
  have hb' : b ≤ 1+b^6 := by
    rcases le_total b 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_of_le zero_le_one (by simpa using pow_le_pow_right₀ h (show 1 ≤ 6 by decide))
  linarith only [h,hb',show 0 ≤ b^6 by positivity,show 0 ≤ z^12 by positivity]

lemma absorb_degree {y : ℝ} (hy : 0 ≤ y) :
    (26-y)*y^12+10^54*y^12 ≤ (10^56:ℝ)^13 := by
  rcases le_total y (10^56) with h|h
  · linarith only [pow_le_pow_left₀ hy h 12,show 0 ≤ y^13 by positivity]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ y^12 by positivity),
    show 0 ≤ y^12 by positivity]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] {S : Finset α} {H : Family α} {a : ℝ} {z : α → ℝ}

lemma B_nn (H : Family α) (a : ℝ) (i : α) : 0 ≤ B H (a^2) i :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => loss_nn (sq_nonneg _) _ _ _)

lemma B_le (hl : Linear H) (a : ℝ) (i : α) :
    B H (a^2) i ≤ J H (a^2) (y H (a^2)) i := by
  rw [loss_rate hl]
  exact C_J (sq_nonneg a) (fun _ => sub_le_self _ (sq_nonneg _)) (y_nn (sq_nonneg _) H) _ _

lemma B_six (hl : Linear H) (h : UniformOn 3 S H) (a : ℝ) :
    ∑ i ∈ S, B H (a^2) i ^ 6 ≤ 1458 * ∑ i ∈ S, y H (a^2) i ^ 12 := by
  refine (sum_le_sum fun i _ => pow_le_pow_left₀ (B_nn H a i) (B_le hl a i) 6).trans ?_
  rw [show (1458:ℝ) = 2*3^6 by norm_num]
  simpa using J_moment h (sq_nonneg a) (b := y H (a^2)) (fun _ => le_rfl) 0 1 5

def dM (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :=
  24*y H (a^2) i ^12 + 12*z i ^ 11 * (B H (a^2) i / a - z i)

lemma M_D (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ) :
    HasDerivAt (fun s => M S H (exp s) (noise H c s)) (∑ i ∈ S, dM H (exp t) (noise H c t) i) t := by
  unfold M
  apply HasDerivAt.fun_sum (A := fun i s => 1+y H (exp s ^ 2) i ^ 12 + noise H c s i ^ 12)
  intro i _
  unfold dM
  convert (((y_D H t i).fun_pow 12).const_add 1).fun_add ((noise_D H c t i).fun_pow 12) using 1
  norm_num
  ring

lemma M_jumps (hl : Linear H) (h : UniformOn 3 S H) (ha : 0 < a) (ha' : a ≤ 1)
    (z : α → ℝ) (i : α) :
    a^2 * (∑ g ∈ miss H i, ((1 + y (after H g) (a^2) i^12 + post H a z g i^12)
        -(1 + y H (a^2) i^12 + z i^12))) ≤
      -12*z i^11*(B H (a^2) i / a) + (2*z i^12 + 10^50*(1+B H (a^2) i^6)) := by
  have hj (g) (hg : g ∈ miss H i) :
      (1 + y (after H g) (a^2) i^12 + post H a z g i^12) -(1 + y H (a^2) i^12 + z i^12) ≤
      (-12*z i^11/a)*loss H (a^2) i g + 6000000*(1+z i^10)*loss H (a^2) i g := by
    have he := loss_le hl hg (sq_nonneg a)
    rw [(h g (mem_miss.mp hg).1).2, Nat.cast_ofNat] at he
    have hn := loss_nn (sq_nonneg a) H i g
    have hv := div_nonneg hn ha.le
    have hv' : loss H (a^2) i g / a ≤ 3 := by
      rw [div_le_iff₀ ha]
      linarith only [he,mul_le_mul_of_nonneg_left ha' ha.le]
    have hv₂ : (loss H (a^2) i g / a)^2 ≤ 3*loss H (a^2) i g := by
      rw [div_pow,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right he hn]
    have hy := pow_le_pow_left₀ (y_nn (sq_nonneg a) (after H g) i) (sub_nonneg.mp hn) 12
    rw [post, div_mul_eq_mul_div]
    have hrem := remainder hv hv' (z i)
    rw [← mul_div_assoc] at hrem
    linarith only [hy,hrem,mul_le_mul_of_nonneg_left hv₂
      (show 0 ≤ 2000000*(1+z i^10) by positivity)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hj) (sq_nonneg a)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,mul_add, mul_left_comm (a^2),mul_left_comm (a^2)]
  change _ * B H (a^2) i + _ * B H (a^2) i ≤ _
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact add_le_add le_rfl (split_noise _ _ (B_nn _ _ _))

def Cmom : ℝ := (10^56)^13+10^50+2

lemma drift_M (hl : Linear H) (h : UniformOn 3 S H) (c : α → ℝ) {t : ℝ} (ht : t ≤ 0) :
    Drift S H c t M (-M S H (exp t) (noise H c t) + Cmom*S.card) := by
  refine ⟨_, M_D S H c t, ?_⟩
  let a := exp t
  let z := noise H c t
  let b := fun i => 1+y H (a^2) i^12+z i^12
  let p := fun g i => 1+y (after H g) (a^2) i^12+post H a z g i^12
  let L := fun i => -y H (a^2) i*b i + a^2*(∑ g ∈ miss H i, (p g i-b i))
  have hh (i) : b i + dM H a z i + L i ≤
      -b i + Cmom + 10^50*(B H (a^2) i ^ 6-1458*y H (a^2) i ^ 12) := by
    have hj := M_jumps hl h (exp_pos t) (exp_le_one_iff.mpr ht) z i
    have hy := y_nn (sq_nonneg a) H i
    change a^2*(∑ g ∈ miss H i, (p g i-b i)) ≤
      -12*z i^11*(B H (a^2) i / a) + (2*z i^12 + 10^50*(1+B H (a^2) i^6)) at hj
    unfold L dM b Cmom
    unfold b at hj
    simp only [div_eq_mul_inv] at hj ⊢
    linarith only [hj,absorb_degree hy,hy,show 0 ≤ y H (a^2) i^12 by positivity,
      show 0 ≤ z i^12 by positivity,mul_nonneg hy (show 0 ≤ z i^12 by positivity)]
  have hj := sum_le_sum (s := S) fun i _ => hh i
  have hf : flux M S H a z = ∑ i ∈ S, L i := bracket H S _ b p
  change (∑ i ∈ S,b i) + (∑ i ∈ S, dM H a z i) + flux M S H a z ≤ -(∑ i ∈ S,b i) + Cmom*S.card
  rw [hf]
  simp only [sum_add_distrib,sum_neg_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib] at hj
  linarith only [hj,B_six hl h a]

end Greedy.Triple
end
