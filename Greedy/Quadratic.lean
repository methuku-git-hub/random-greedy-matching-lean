module

public import Greedy.Incidence

@[expose] public section

/-!
# A quadratic potential for uniformity at least four
-/

/-! A strict quadratic edge inequality in uniformity at least four.
The surplus of 1/8 permits a slightly smaller power of the reference degree. -/
noncomputable section
namespace Greedy
open Finset
namespace Edge

def cost (q x : ℝ) := (5*q/8/(1+x) - 1) * x^2
def pen (q t : ℝ) := q * (2/9*t^2 + 10/9*t^3)

lemma neg {q t : ℝ} (hq : 3 ≤ q) (_ht : 0 ≤ t) (hl : t < 1) :
    pen q t ≤ cost q (-t) := by
  have hy : 0 < 1 + -t := by linarith
  have hb : (2/9 + 10/9*t)*q ≤ 5*q/8/(1 + -t) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hy]
    linarith only [mul_nonneg (show 0 ≤ q by linarith) (sq_nonneg (4*t-1)),
      mul_nonneg (sub_nonneg.mpr hq) hy.le]
  unfold pen cost
  rw [neg_sq]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg t)]

lemma tangent {q t z : ℝ} (hq : 3 ≤ q) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    q * ((4/9*z + 10/3*z^2)*t - (2/9*z^2 + 20/9*z^3)) ≤ pen q t := by
  unfold pen
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  linarith only [sq_nonneg (t-z), mul_nonneg (show 0 ≤ t + 2*z by positivity) (sq_nonneg (t-z))]

lemma point {q x P : ℝ} (hq : 3 ≤ q) (hx : -1 < x)
    (hp : max x 0 ≤ P) (hc : 5*q/8 ≤ 1+P) :
    (5*q/8/(1+P)-1)*P*max x 0 + pen q (max (-x) 0) ≤ cost q x := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), mul_zero, zero_add]
    simpa only [neg_neg] using neg hq (neg_nonneg.mpr h) (by linarith : -x < 1)
  rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  have hxp := (le_max_left x 0).trans hp
  have hp' : 0 < 1+P := by linarith
  have hm := mul_le_mul_of_nonpos_left hxp (sub_nonpos.mpr ((div_le_iff₀ hp').mpr (by linarith : 5*q/8 ≤ 1*(1+P))))
  have hd : 5*q/8/(1+P) ≤ 5*q/8/(1+x) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  unfold pen cost
  linarith only [mul_le_mul_of_nonneg_right hm h, mul_le_mul_of_nonneg_right hd (sq_nonneg x)]

lemma finish {q P N z : ℝ} (hq : 3 ≤ q) (hp : 0 ≤ P) (hz : 0 ≤ z)
    (hz' : z ≤ 1) (he : q*z = N) :
    0 ≤ 2*(P-N)^2 + ((5*q/8/(1+P)-1)*P*P +
      q*( (4/9*z+10/3*z^2)*N - q*(2/9*z^2 + 20/9*z^3))) := by
  have h₁ : 2*P*z-(1+P)*z^2 ≤ (1+P)⁻¹*P*P := by
    field_simp
    linarith only [sq_nonneg (P-(1+P)*z)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 5*q/8 by linarith)
  subst N
  rw [div_eq_mul_inv (5*q/8)]
  linarith only [h₂, sq_nonneg (P-(11/8+5/16*z)*(q*z)),
    mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg (show 0 ≤ q by linarith) (sq_nonneg z)),
    sq_nonneg (q*z), mul_nonneg hz (sq_nonneg (q*z)),
    mul_nonneg (mul_nonneg hz (sub_nonneg.mpr hz')) (sq_nonneg (q*z))]

variable {α : Type}

lemma total (e : Finset α) (x : α → ℝ) {q : ℝ} (hq : 3 ≤ q)
    (he : (e.card : ℝ) = q+1) (hx : ∀ i ∈ e, -1 < x i) :
    0 ≤ 2*(∑ i ∈ e, x i)^2 + ∑ i ∈ e, cost q (x i) := by
  classical
  by_cases h : ∀ i ∈ e, 1+x i ≤ 5*q/8
  · apply add_nonneg (by positivity)
    exact sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr
      ((le_div_iff₀ (by linarith [hx i hi] : 0 < 1+x i)).mpr (by simpa using h i hi))) (sq_nonneg _)
  push Not at h
  obtain ⟨a,ha,ha'⟩ := h
  let p := fun i => max (x i) 0
  let n := fun i => max (-x i) 0
  let P := ∑ i ∈ e, p i
  let N := ∑ i ∈ e.erase a, n i
  have hp (i) (_ : i ∈ e) : 0 ≤ p i := le_max_right _ _
  have hn (i) : 0 ≤ n i := le_max_right _ _
  have hP : 0 ≤ P := sum_nonneg hp
  have ha0 : n a = 0 := max_eq_right (by linarith)
  have he' : ((e.erase a).card : ℝ) = q := by
    rw [card_erase_of_mem ha, Nat.cast_sub (card_pos.mpr ⟨a,ha⟩), Nat.cast_one, he]
    ring
  have hN : N ≤ q := by
    have h' := sum_le_card_nsmul (e.erase a) n 1 fun i hi =>
      max_le (by linarith [hx i (mem_of_mem_erase hi)]) zero_le_one
    rwa [nsmul_eq_mul, he', mul_one] at h'
  have hN0 : 0 ≤ N := sum_nonneg fun i _ => hn i
  let z := N/q
  have hz : 0 ≤ z := div_nonneg hN0 (by linarith)
  have hz' : z ≤ 1 := (div_le_one (by linarith : 0 < q)).mpr hN
  have hPN : ∑ i ∈ e, x i = P-N := by
    unfold P N
    rw [sum_erase e ha0, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by
      unfold n p
      rcases le_total 0 (x i) with hi|hi
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
  have hc : 5*q/8 ≤ 1+P := ha'.le.trans (add_le_add_right ((le_max_left _ _).trans (single_le_sum hp ha)) _)
  have hsum : (5*q/8/(1+P)-1)*P*P + (∑ i ∈ e.erase a, pen q (n i)) ≤ ∑ i ∈ e, cost q (x i) := by
    rw [sum_erase e (a := a) (f := fun i => pen q (n i)) (by simp [ha0,pen])]
    conv_lhs => enter [1,2]; unfold P
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => point hq (hx i hi) (single_le_sum hp hi) hc
  have htan := sum_le_sum (s := e.erase a) fun i _ => tangent hq (hn i) hz
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, he'] at htan
  rw [hPN]
  exact (finish hq hP hz hz' (mul_div_cancel₀ N (by linarith : q ≠ 0))).trans
    (add_le_add le_rfl ((add_le_add le_rfl htan).trans hsum))

end Edge
end Greedy
end

noncomputable section
namespace Greedy
open Finset

variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {k : ℕ} {q r : ℝ}

lemma assemble (h : UniformOn k S H) (hr : 0 < r)
    (a : ℝ) (b c u : α → ℝ) (ha : 0 ≤ a) (hb : ∀ i ∈ S, 0 ≤ b i) :
    r * (∑ᵂ e ∈ H, ∑ i ∈ e, ((1+a/y H r i)*b i + c i*(∑ j ∈ e.erase i, u j))) ≤
    ∑ i ∈ S, ((y H r i+a)*b i + c i*C H r u i) := by
  rw [← incidence h (fun i e => (1+a/y H r i)*b i + c i*(∑ j ∈ e.erase i, u j)), mul_sum]
  apply sum_le_sum
  intro i hi
  rw [eadd,econst,← mule,mul_add,← mul_assoc]
  apply add_le_add
  · change y H r i * _ ≤ _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hb i hi)
    rcases (y_nn hr.le H i).eq_or_lt with hz|hp
    · rw [← hz, zero_mul,zero_add]
      exact ha
    rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  · exact le_of_eq (mul_left_comm _ _ _)

omit [Weights α] in
lemma edge_quad (e : Finset α) (u : α → ℝ) (hq : 3 ≤ q)
    (he : (e.card : ℝ) = q+1) (hu : ∀ i ∈ e, -1 < u i) :
    0 ≤ ∑ i ∈ e, ((1+5*q/8/(1+u i))*u i^2 + 2*u i*(∑ j ∈ e.erase i, u j)) := by
  refine (Edge.total e u hq he hu).trans_eq ?_
  have hs : 2*(∑ i ∈ e, u i)^2 = ∑ i ∈ e, 2*(∑ j ∈ e, u j)*u i := by
    rw [← mul_sum,sq,mul_assoc]
  rw [hs,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [sum_erase_eq_sub hi,Edge.cost]
  ring

lemma quadratic (h : UniformOn k S H) (hk : (k:ℝ) = q+1) (hq : 3 ≤ q) (hr : 0 < r) :
    0 ≤ ∑ i ∈ S, ((y H r i + 5*q/8)*x H r i^2 + 2*x H r i*C H r (x H r) i) := by
  refine le_trans ?_ (assemble h hr (5*q/8) (fun i => x H r i^2) (fun i => 2*x H r i)
    (x H r) (by linarith) (fun _ _ => sq_nonneg _))
  apply mul_nonneg hr.le
  apply enn
  intro e he
  have hy (i) : y H r i = 1+x H r i := by unfold x; ring
  have hx (i) (hi : i ∈ e) : -1 < x H r i := by linarith [y_pos hr he hi, hy i]
  simp_rw [hy]
  exact edge_quad e _ hq (by rw [(h e he).2,hk]) hx

end Greedy
end

noncomputable section
namespace Greedy
open Finset
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
    {k : ℕ} {q r w u : ℝ}

def dX (S : Finset α) (H : Family α) (r q : ℝ) :=
  ∑ i ∈ S, 2*x H r i*(q*y H r i)

lemma raw_X (hl : PairBound H) (h : UniformOn k S H) (hk : (k:ℝ) = q+1)
    (hq : 3 ≤ q) (hr : 0 < r) :
    (1 + 1/8 - q)*X S H r + dX S H r q +
      jump H r (X S H r) (fun g => X (S \ g) (after H g) r) ≤
    r * ∑ i ∈ S, (2*k^2*y H r i^2 + k*q*y H r i^2) := by
  have hq' : 0 ≤ q := by linarith
  rw [jump_X]
  have hsum := add_le_add (neg_nonpos.mpr (quadratic h hk hq hr)) (variance_sum hl h hk hq' hr.le)
  rw [← sum_neg_distrib, ← sum_add_distrib, zero_add] at hsum
  apply sub_nonpos.mp
  refine le_trans ?_ (sub_nonpos.mpr hsum)
  unfold X dX
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have hs := congrArg (fun t => 2*x H r i*t) (rate_shift h hk r i)
  obtain ⟨he,hu⟩ := excess_bounds hl h hr.le i
  have ha : x H r i * excess H r i ≤ (k:ℝ)^2*r*y H r i^2 := by
    unfold x
    linarith only [he,mul_le_mul_of_nonneg_left hu (y_nn hr.le H i)]
  linarith only [hs,ha,mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (x H r i))]

def growth (q : ℝ) := 1 + 4*(q+1)^2 + 2*(q+1)*q

lemma scalar (hq : 3 ≤ q) (hk : (k:ℝ) = q+1)
    (hu : 0 < u) (hw : 1 ≤ w) (hw' : 1 ≤ u^2*w)
    (a b : ℝ) (hab : b = a - 1) :
    1 - a + u * (2*k^2*a^2 + k*q*a^2) ≤ growth q * u * (1 + w*b^2) := by
  have hq' : 0 ≤ q := by linarith
  have h₁ : 1-a ≤ u*(1+w*b^2) := by
    have h₀ : 0 ≤ (u+b)^2 := sq_nonneg _
    apply le_of_mul_le_mul_left _ hu
    linarith only [h₀, sq_nonneg u, sq_nonneg b, mul_le_mul_of_nonneg_right hw'
      (show 0 ≤ u*b^2 by positivity), mul_le_mul_of_nonneg_right hw' (sq_nonneg b),
      congrArg (fun p => u*p) hab]
  have h₃ : a^2 ≤ 2*(1+w*b^2) := by
    rw [show a = b+1 by linarith]
    linarith only [sq_nonneg (b-1),mul_le_mul_of_nonneg_right hw (sq_nonneg b)]
  unfold growth
  rw [hk]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*(q+1)^2*u by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (q+1)*q*u by positivity)]

lemma raw_total (hl : PairBound H) (h : UniformOn k S H) (hk : (k:ℝ) = q+1)
    (hq : 3 ≤ q) (hr : 0 < r) (hu : 0 < u) (hw : 1 ≤ w) (hw' : 1 ≤ u^2*w) (hwr : w*r = u) :
    (S.card : ℝ) + w * ((1+1/8-q)*X S H r + dX S H r q) +
      jump H r (↑S.card + w*X S H r)
        (fun g => ↑(S \ g).card + w*X (S \ g) (after H g) r)
    ≤ growth q * u * (↑S.card + w*X S H r) := by
  rw [jump_add,jump_scale,jump_W]
  have hp : (S.card : ℝ) + (∑ i ∈ S, -y H r i) +
      u * (∑ i ∈ S, (2*k^2*y H r i^2 + ↑k*q*y H r i^2)) ≤
      growth q * u * (↑S.card + w*X S H r) := by
    have hh : (S.card : ℝ) = ∑ _i ∈ S, (1:ℝ) := by simp
    unfold X
    rw [hh,mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro i _
    simpa only [sub_eq_add_neg] using scalar hq hk hu hw hw' (y H r i) (x H r i) rfl
  have hs := mul_le_mul_of_nonneg_left (raw_X hl h hk hq hr) (show 0 ≤ w by linarith)
  rw [← mul_assoc w r, hwr] at hs
  linarith only [hp, hs]

end Greedy
end

/-! The sharp expectation bound in uniformity at least four. We shift the
time origin to the endpoint, so the rate is exp(q*t) and t ≤ 0. -/
noncomputable section
namespace Greedy
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
    {k : ℕ} {q t : ℝ}

lemma expD (q t : ℝ) : HasDerivAt (fun s => exp (q*s)) (q*exp (q*t)) t := by
  simpa only [mul_one,mul_comm] using ((hasDerivAt_id' t).const_mul q).exp

lemma deriv_X (S : Finset α) (H : Family α) (q t : ℝ) :
    HasDerivAt (fun s => X S H (exp (q*s))) (dX S H (exp (q*t)) q) t := by
  unfold X dX
  apply HasDerivAt.fun_sum (A := fun i s => x H (exp (q*s)) i ^ 2)
  intro i _
  have hy : HasDerivAt (fun s => x H (exp (q*s)) i) (q*y H (exp (q*t)) i) t := by
    unfold x y
    rw [← mul_assoc]
    exact ((expD q t).mul_const (degree H i : ℝ)).sub_const 1
  simpa [Pi.pow_def] using hy.pow 2

def factor (c t : ℝ) := exp (t + 8*c*(1-exp (1/8*t)))
lemma factor_D (c t : ℝ) :
    HasDerivAt (factor c) (factor c t * (1 - c*exp (1/8*t))) t := by
  have h := ((hasDerivAt_id' t).add (((expD (1/8) t).const_sub 1).const_mul (8*c))).exp
  simp only [Pi.add_apply] at h
  rw [show 1-c*exp (1/8*t) = 1+8*c*(-(1/8*exp (1/8*t))) by ring]
  exact h

def largeF (q : ℝ) (S : Finset α) (H : Family α) (_ : Unit) (t : ℝ) :=
  factor (growth q) t * (↑S.card + exp ((1/8-q)*t) * X S H (exp (q*t)))

lemma largeBarrier (hk : (k:ℝ) = q+1) (hq : 3 ≤ q) (a : ℝ) :
    Barrier (α := α) k a 0 q (largeF q) where
  terminal S H _ _ _ := by
    simp only [id_eq,largeF,factor,mul_zero,exp_zero,sub_self,add_zero,one_mul]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  drift S H h hl c t ht := by
    let r := exp (q*t)
    let u := exp (1/8*t)
    let w := exp ((1/8-q)*t)
    have h₀ : t ≤ 0 := ht.2
    have hw : 1 ≤ w := one_le_exp_iff.mpr
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) h₀)
    have hw' : 1 ≤ u^2*w := by
      unfold u w
      rw [sq,← exp_add,← exp_add,one_le_exp_iff]
      convert mul_nonneg_of_nonpos_of_nonpos (by linarith : 3/8-q ≤ 0) h₀ using 1
      ring
    have hwr : w*r = u := by unfold w r u; rw [← exp_add]; congr 1; ring
    have hd := (factor_D (growth q) t).mul
      (((expD (1/8-q) t).mul (deriv_X S H q t)).const_add (S.card : ℝ))
    refine ⟨_, fun _ => (), hd, ?_⟩
    unfold largeF
    rw [jump_scale]
    have hraw := raw_total hl h hk hq (exp_pos (q*t)) (exp_pos (1/8*t)) hw hw' hwr
    have hz := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ factor (growth q) t from (exp_pos _).le)
      (sub_nonpos.mpr hraw)
    unfold w at hz
    simp only [Pi.mul_apply]
    linarith only [hz]

def start (D q : ℝ) := -log D / q

lemma start_le {D : ℝ} (hD : 1 ≤ D) (hq : 0 < q) : start D q ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nonneg hD)) hq.le

lemma start_rate {D : ℝ} (hD : 0 < D) (hq : 0 < q) :
    exp (q * start D q) * D = 1 := by
  rw [start,mul_div_cancel₀ _ hq.ne',exp_neg,exp_log hD,inv_mul_cancel₀ hD.ne']

lemma start_scale (D q : ℝ) (hD : 0 < D) : exp (start D q) = D ^ (-1/q) := by
  rw [start,rpow_def_of_pos hD]
  congr 1
  ring

lemma initial_large {D : ℝ} (hD : 1 ≤ D) (hq : 3 ≤ q)
    (reg : ∀ i ∈ S, degree H i = D) :
    largeF q S H () (start D q) ≤ exp (8*growth q) * S.card * (D:ℝ)^(-1/q) := by
  have hd : 0 < (D : ℝ) := by linarith
  have hX : X S H (exp (q * start D q)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [x,y,reg i hi,start_rate hd (by linarith : 0 < q),sub_self,zero_pow (by decide : 2 ≠ 0)]
  rw [largeF,hX,mul_zero,add_zero,← start_scale _ _ hd, mul_right_comm,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold factor
  apply exp_le_exp.mpr
  have hg : 0 ≤ growth q := by
    unfold growth
    have : 0 ≤ q := by linarith
    positivity
  linarith only [mul_nonneg hg (exp_pos (1/8*start D q)).le]

theorem large_bound (hk : 4 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : Type) [DecidableEq α] [Weights α] (S : Finset α) (H : Family α)
      (D : ℝ), 1 ≤ D → UniformOn k S H → PairBound H → (∀ i ∈ S, degree H i = D) →
      expectedLeave S H ≤ K * S.card * (D:ℝ)^(-1/((k:ℝ)-1)) := by
  let q : ℝ := k-1
  have hk' : (k:ℝ) = q+1 := by unfold q; ring
  have hq : 3 ≤ q := by linarith [show (4:ℝ) ≤ k by exact_mod_cast hk]
  have hq' : 0 < q := by linarith
  refine ⟨exp (8*growth q),exp_pos _,?_⟩
  intro V _ _ S H D hD h hl reg
  have ha := start_le (show (1:ℝ) ≤ D by exact_mod_cast hD) hq'
  exact ((largeBarrier hk' hq (start D q)).bound (by omega) hq' h hl () ⟨le_rfl,ha⟩).trans
    (initial_large hD hq reg)

end Greedy
end
