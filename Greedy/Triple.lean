module

public import Greedy.Average

@[expose] public section

/-!
# Theorem 1.4 for triples

The polynomial and fourth-moment estimates supply the early integral bound.
Choose the length of this interval proportional to log log D. Evaluate the
combined score at the regular initial state and use the same threshold
constant for the expectation and the tail.
-/

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

variable {s R : ℝ} {n : ℕ}

def cost (b : ℝ) (n : ℕ) := 3240*b^2+3360000*b^12+4000*n*cap b n^2

def payment (s R b : ℝ) (n : ℕ) (t : ℝ) :=
  cost b n * exp (s+R+(growth b+1)*(s+R-t))

def startScore (s R b : ℝ) (n : ℕ) : Value α :=
  plus (plus (times (fun _ => 10) (normalized Z)) (times (fun _ => 40) (average s R b n)))
    (plus (times (fun _ => 120) (normalized Gamma)) (times (payment s R b n) trouble))

lemma payment_nn (s R b : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ payment s R b n t := by
  unfold payment cost; positivity

lemma start_nn (s R : ℝ) (hb : 1 ≤ b) (n : ℕ) (S : Finset α) (H : Family α)
    (c : α → ℝ) (t : ℝ) : 0 ≤ val S H c t (startScore s R b n) := by
  have ha := exp_pos t
  let a := exp t
  let z := noise H c t
  have hg : 0 ≤ G S H (a^2) := mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)
  have hv := Z_nn S H a z
  have hs := series_nn S H a hb n z
  have hp := p_nn S H a
  have hw := payment_nn s R b n t
  change 0 ≤ 10*(a*Z S H a z) + 40*(boost s R t*(a*series b n S H a z)) +
    (120*(a*G S H (a^2))+payment s R b n t*(a*P S H a))
  unfold boost; positivity

lemma payment_D (s R b : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (payment s R b n) (-(growth b+1)*payment s R b n t) t := by
  unfold payment
  convert (((((hasDerivAt_id' t).const_sub (s+R)).const_mul (growth b+1)).const_add
    (s+R)).exp.const_mul (cost b n)) using 1
  ring

lemma pay_est (fr : Frame S H (exp t) b) (ht : t ≤ s+R) (c : α → ℝ) (n : ℕ) :
    Est S H c t (times (payment s R b n) trouble)
      (-(cost b n)*exp t*(exp t*P S H (exp t))) := by
  have hh : cost b n * exp t ≤ payment s R b n t := by
    apply mul_le_mul_of_nonneg_left _ (by unfold cost; positivity)
    exact exp_le_exp.mpr (ht.trans (le_add_of_nonneg_right
      (mul_nonneg (by unfold growth; positivity) (sub_nonneg.mpr ht))))
  refine ((drift_trouble fr c).mul (payment_D s R b n t) (payment_nn _ _ _ _ _)).weaken ?_
  unfold val trouble
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg fr.pos.le (p_nn S H (exp t)))]

theorem start_est (fr : Frame S H (exp t) b) (hR : 0 < R) (hn : R ≤ n*eta b)
    (ht : t ∈ Set.Icc s (s+R)) (c : α → ℝ) :
    Est S H c t (startScore s R b n) (-val S H c t (normalized V)) := by
  have h₁ := (drift_Z fr c).est.scale (by norm_num : (0:ℝ) ≤ 10)
  have h₂ := (average_est fr hR hn ht c).scale (by norm_num : (0:ℝ) ≤ 40)
  have h₃ := (early_gamma fr c).est.scale (by norm_num : (0:ℝ) ≤ 120)
  refine ((h₁.add h₂).add (h₃.add (pay_est fr ht.2 c n))).weaken ?_
  unfold val normalized cost
  linarith only [mul_le_mul_of_nonneg_left (V_Z S H (exp t) (noise H c t)) fr.pos.le]

lemma mode_zero (h : UniformOn 3 S H) (hy : ∀ i ∈ S, y H (a^2) i = 1) (b : ℝ)
    (j : ℕ) (i : α) : mode b j H a i = 0 := by
  induction j generalizing i with
  | zero =>
    change C H (a^2) (dev H a) i = 0
    rw [← N_C h,sum_eq_zero (fun v hv => by simp [dev,x,hy v hv]),mul_zero]
  | succ j ih =>
    change (1-eta b)*mode b j H a i + (-eta b)*C H (a^2) (mode b j H a) i = 0
    simp only [← N_C h,ih,mul_zero,sum_const_zero,add_zero]

lemma initial_G (h : UniformOn 3 S H) (hl : PairBound H)
    (hy : ∀ i ∈ S, y H (a^2) i = 1) : G S H (a^2) ≤ 48*S.card := by
  have hh : M S H a (fun _ => 0) = S.card*(2:ℝ) := by
    have he (i) (hi : i ∈ S) : 1+y H (a^2) i^12+(0:ℝ)^12 = 2 := by rw [hy i hi]; norm_num
    rw [M,sum_congr rfl he,sum_const,nsmul_eq_mul]
  linarith only [hh,g_bound h hl a (fun _ => 0)]

lemma initial_start (h : UniformOn 3 S H) (hl : PairBound H)
    (hy : ∀ i ∈ S, y H (exp s^2) i = 1) (hp : payment s R b n s ≤ 1) :
    startScore s R b n s S H (exp s) (fun _ => 0) ≤ 5761*(exp s*S.card) := by
  let a := exp s
  have hz : Z S H a (fun _ => 0) = 0 := by
    apply sum_eq_zero; intro i hi; simp [smooth,u,x,a,hy i hi]
  have hv : P S H a = S.card := by
    rw [P,sum_eq_zero (fun i hi => by simp [dev,x,a,hy i hi]),add_zero]
  have hs : series b n S H a (fun _ => 0) = 0 := by
    simp [series,piece,energy,sqSum,a,mode_zero h hy]
  unfold startScore plus average times normalized Gamma trouble
  rw [hz,hv,hs]
  linarith only [mul_le_mul_of_nonneg_left (initial_G h hl hy) (exp_pos s).le,
    mul_le_mul_of_nonneg_right hp (mul_nonneg (exp_pos s).le (Nat.cast_nonneg (α:=ℝ) S.card))]
end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

variable {s R D : ℝ}

def levels (R : ℝ) := ⌈exp (20*R)⌉₊

lemma levels_ge (hR : 1 ≤ R) : R ≤ levels R*eta (exp (2*R)) := by
  rw [eta,← div_eq_mul_one_div,le_div_iff₀ (by positivity : 0 < 10*exp (2*R))]
  refine le_trans ?_ (Nat.le_ceil _)
  rw [show 20*R=18*R+2*R by ring,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hR,add_one_le_exp (18*R)]) (exp_pos _).le

lemma levels_le (hR : 10000000 ≤ R) : (levels R:ℝ)+2 ≤ exp (21*R) := by
  have hh : (levels R:ℝ) < exp (20*R)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hp := add_one_le_exp R
  have hm := mul_le_mul_of_nonneg_left (show 4 ≤ exp R by linarith) (exp_pos (20*R)).le
  rw [← exp_add,show 20*R+R=21*R by ring] at hm
  linarith only [hh,hm,add_one_le_exp (20*R),hR]

lemma cap_le (hR : 10000000 ≤ R) :
    cap (exp (2*R)) (levels R) ≤ exp (exp (31*R)) := by
  have hb : grow (exp (2*R)) ≤ exp (9*R) := by
    rw [grow,factor,← exp_nat_mul,← mul_assoc]
    norm_num
    rw [show 9*R=R+4*(2*R) by ring, exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hR,add_one_le_exp R]) (exp_pos _).le
  have hh := pow_le_pow_left₀ (show 0 ≤ grow (exp (2*R)) by unfold grow factor; positivity)
    hb (levels R+2)
  refine hh.trans ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_add,Nat.cast_ofNat]
  refine (mul_le_mul (levels_le hR) (show 9*R ≤ exp (10*R) by linarith only [add_one_le_exp (10*R),hR])
    (by linarith only [hR]) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; congr 1; ring

lemma cost_le (hR : 10000000 ≤ R) :
    cost (exp (2*R)) (levels R) ≤ exp (exp (40*R)) := by
  let x := exp (31*R)
  let u := exp x
  have hx : 31*R+1 ≤ x := add_one_le_exp _
  have hu : 1 ≤ u := one_le_exp_iff.mpr (exp_pos _).le
  have hp := zero_lt_one.trans_le hu
  have h₁ : exp (2*R)^2 ≤ u := by
    rw [← exp_nat_mul,show u = exp x from rfl,exp_le_exp]; norm_num; linarith
  have h₂ : exp (2*R)^12 ≤ u := by
    rw [← exp_nat_mul,show u = exp x from rfl,exp_le_exp]; norm_num; linarith
  have h₃ : (levels R:ℝ) ≤ u := by
    refine (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans ((levels_le hR).trans ?_)
    exact exp_le_exp.mpr (by linarith : 21*R ≤ x)
  have h₄ := mul_le_mul h₃ (pow_le_pow_left₀ (by unfold cap grow factor; positivity :
    0 ≤ cap (exp (2*R)) (levels R)) (cap_le hR) 2) (sq_nonneg _) hp.le
  have h₅ : u^4 ≤ exp (exp (40*R)) := by
    unfold u
    rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat,show 40*R = 9*R+31*R by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hR,add_one_le_exp (9*R)]) (exp_pos _).le
  have h₆ : 4000000 ≤ u := by linarith only [hR,hx,show x+1 ≤ u from add_one_le_exp x]
  have hw := mul_le_mul_of_nonneg_right h₆ (pow_nonneg hp.le 3)
  unfold cost
  linarith only [h₁,h₂,h₄,h₅,hw,le_self_pow₀ hu (by decide : 3 ≠ 0),hp]

lemma initial_payment (hR : 10000000 ≤ R) (hs : exp (1000*R) ≤ -s) :
    payment s R (exp (2*R)) (levels R) s ≤ 1 := by
  have hp : 0 < R := by linarith
  have he : growth (exp (2*R)) ≤ exp (9*R) := by
    rw [growth,← exp_nat_mul,Nat.cast_ofNat,show 9*R=R+4*(2*R) by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hR,add_one_le_exp R]) (exp_pos _).le
  have hm := mul_le_mul he (show R ≤ exp R by linarith [add_one_le_exp R]) hp.le (exp_pos _).le
  rw [← exp_add,show 9*R+R=10*R by ring] at hm
  have hh := mul_le_mul_of_nonneg_left (show 4 ≤ exp (960*R) by
    linarith only [add_one_le_exp (960*R),hR]) (exp_pos (40*R)).le
  rw [← exp_add,show 40*R+960*R=1000*R by ring] at hh
  unfold payment
  refine (mul_le_mul_of_nonneg_right (cost_le hR) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_one_iff]
  linarith only [hm,hs,hh,exp_le_exp.mpr (show 10*R ≤ 40*R by linarith),add_one_le_exp (40*R),hp]

lemma local_frame (h : UniformOn 3 S H) (hl : PairBound H) (hd : 0 < D)
    (reg : ∀ i ∈ S, degree H i ≤ D) (hR : 0 ≤ R) (ht : t ≤ start D 2+R) (ht' : t ≤ 0) :
    Frame S H (exp t) (exp (2*R)) := by
  refine ⟨h,hl,exp_pos _,exp_le_one_iff.mpr ht',one_le_exp_iff.mpr (by positivity),fun i hi => ?_⟩
  rw [y,sq,← exp_add,← two_mul]
  refine (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)))
    (reg i hi) (mass_nn _) (exp_pos _).le).trans_eq ?_
  rw [mul_add,exp_add,mul_right_comm,start_rate hd (by norm_num : (0:ℝ)<2),one_mul]
end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

variable {s R l D : ℝ} {n : ℕ}
def amount := 130000000000+30000000*fixedBudget
lemma amount_ge : 10000000 ≤ amount := by unfold amount; linarith only [fixedBudget_nn]

lemma init_open (h : UniformOn 3 S H) (hl : PairBound H) (hr : 1 ≤ R) (hs : s ≤ -R)
    (hy : ∀ i ∈ S, y H (exp s^2) i = 1) (hp : payment s R b n s ≤ 1)
    (he : l = exp s*S.card) :
    opening s R l (startScore s R b n) s S H (exp s) (fun _ => 0) ≤ amount/R*l^2 := by
  let a := exp s
  let z := fun _ : α => (0:ℝ)
  have ha : 0 < a := exp_pos s
  have hR := zero_lt_one.trans_le hr
  have hn : 0 ≤ l := he.symm ▸ mul_nonneg (exp_pos s).le (Nat.cast_nonneg _)
  have hf : fourth S H a z = 0 := by
    rw [fourth,sum_eq_zero (fun i hi => by simp [u,x,z,a,hy i hi]),zero_div]
  have hw : a*highM S H a z = 2*l := by
    have hh (i) (hi : i ∈ S) : 1+y H (a^2) i^32+z i^32 = 2 := by
      simp [z,a,hy i hi]; norm_num
    rw [highM,sum_congr rfl hh,sum_const,nsmul_eq_mul,he]; dsimp [a]; ring
  have hm : mix l (ramp s R) s S H a z = 0 := by
    have hz : a*W S H a z = l := he.symm
    simp only [mix,plus,times,posScore,normalized,ramp,sub_self,zero_div,zero_mul,add_zero,
      sub_zero,one_mul,hz,capSq,hinge,zero_sub,max_eq_right (neg_nonpos.mpr hn),max_self]
  have ht : s ≤ 0 := by linarith
  have hx : a*Y s s S H a z ≤ 30000000*l := by
    rw [he]; linarith only [mul_le_mul_of_nonneg_left (ini_Y h hl ht hy) ha.le]
  have he' : extra s s S H a z ≤ 30000000*l := by
    refine le_trans ?_ hx
    apply mul_le_mul_of_nonneg_left _ ha.le
    unfold Y
    linarith only [show 0 ≤ W S H a z from Nat.cast_nonneg _,V_nn S H a z]
  have hq : main s s S H a z ≤ 30000000*l :=
    (mul_le_mul_of_nonneg_right (mult_le (le_refl s))
      ((Nat.cast_nonneg _).trans (Y_lb s s S H a z))).trans hx
  have hq' : 0 ≤ main s s S H a z :=
    mul_nonneg (mult_pos _ _).le ((Nat.cast_nonneg _).trans (Y_lb s s S H a z))
  have hb := mul_le_mul (budget_start s hr) hq hq' (div_nonneg fixedBudget_nn hR.le)
  have hb' := mul_le_mul_of_nonneg_left hb hn
  have hc := initial_start h hl hy hp
  rw [← he] at hc
  have hd : exp s ≤ 1/R := by
    rw [one_div,← inv_inv (exp s),inv_le_inv₀ (inv_pos.mpr (exp_pos s)) hR,← exp_neg]
    linarith only [hs,add_one_le_exp (-s)]
  have h₁ := mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ l*(128*(32/R)))
  have h₂ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ l*(2*l))
  have h₃ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*l*(1/R))
  unfold opening mid
  simp only [plus,times,raw4,normalized,ramp,sub_self,zero_div,zero_add] at *
  dsimp [a,z] at hm hf hw
  rw [hm,hf,hw]
  unfold amount
  simp only [div_eq_mul_inv] at *
  linarith only [h₁,h₂,h₃,hb',show 0 ≤ R⁻¹*l^2 by positivity]

lemma long_interval (h : UniformOn 3 S H) (hl : PairBound H) (hd : 1 ≤ D)
    (reg : ∀ i ∈ S, degree H i = D) (hS : S.Nonempty) (hr : 10000000 ≤ R)
    (hs : exp (1000*R) ≤ -start D 2) :
    tail S H (2*E*(exp (start D 2)*S.card)) ≤ amount/R := by
  let s := start D 2
  let b := exp (2*R)
  let l := exp s * S.card
  let F : Value α := startScore s R b (levels R)
  have hR : 1 ≤ R := by linarith
  have hR' := zero_lt_one.trans_le hR
  have hb : 1 ≤ b := one_le_exp_iff.mpr (by positivity)
  have hd' := zero_lt_one.trans_le hd
  have ha := exp_pos s
  have hp : 0 < l := mul_pos ha (Nat.cast_pos.mpr hS.card_pos)
  have ht : s+R ≤ -R := by linarith only [hs,add_one_le_exp (1000*R),hr]
  have hL : (exp R)^300 ≤ l := by
    have hi : exp (-s) ≤ l := by
      have hu := size_lb h hl (q:=2) (by norm_num) (by norm_num) hS reg
      have he : exp (-s) = exp s*D := by
        rw [← mul_one (exp (-s)),← start_rate hd' (by norm_num : (0:ℝ)<2),
          ← mul_assoc,← exp_add,show -s+2*start D 2=s by dsimp [s]; ring]
      rw [he]; exact mul_le_mul_of_nonneg_left hu ha.le
    refine le_trans ?_ hi
    rw [← exp_nat_mul,Nat.cast_ofNat,exp_le_exp]
    linarith only [hs,add_one_le_exp (1000*R),hr]
  have hj : Held D (2*E*l) l s (opening s R l F) := by
    apply join_interval D hR ht hL
    · exact fun U K _ _ c => start_nn s R hb _ U K c _
    intro U K hu hk hdK c t hT
    have ht' : t ≤ 0 := (hT.2.trans ht).trans (by linarith)
    exact ⟨start_nn s R hb _ U K c t,start_est (local_frame hu hk hd' hdK hR'.le hT.2 ht')
      hR' (levels_ge hR) hT c⟩
  have hh := hj S H h hl (fun i hi => (reg i hi).le) (encode H (exp s) (fun _ => 0))
  rw [val,decode] at hh
  have hy (i) (hi : i ∈ S) : y H (exp s^2) i = 1 := by
    rw [y,reg i hi,sq,← exp_add,← two_mul,start_rate hd' (by norm_num : (0:ℝ)<2)]
  have hx := hh.trans (init_open h hl hR (by linarith only [ht,hR']) hy
    (initial_payment hr hs) rfl)
  rw [mul_comm (amount/R)] at hx
  exact le_of_mul_le_mul_left hx (sq_pos_of_pos hp)
end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

variable {D : ℝ}

lemma tail_anti (S : Finset α) (H : Family α) {u v : ℝ} (hu : u ≤ v) :
    tail S H v ≤ tail S H u := by
  let p := fun (v z : ℝ) => if v < z then (1:ℝ) else 0
  have he (z : ℝ) : p v z ≤ p u z := by
    unfold p; split_ifs <;> first | exact le_rfl | linarith
  have hh (n : ℕ) (S : Finset α) (H : Family α) : leave (p v) n S H ≤ leave (p u) n S H := by
    induction n generalizing S H with
    | zero => exact he _
    | succ m ih =>
      rcases H.eq_empty_or_nonempty with h|h
      · rw [h,leave_stop,leave_stop]; exact he _
      apply le_of_mul_le_mul_left _ (mass_pos h)
      rw [leave_step _ _ h,leave_step _ _ h]
      exact ele fun _ _ => ih _ _
  exact hh _ _ _

lemma tail_triple (h : UniformOn 3 S H) (hl : PairBound H) (hd : exp 1 < D)
    (reg : ∀ i ∈ S, degree H i = D) :
    tail S H (2*E*(exp (start D 2)*S.card)) ≤ (2000*amount)/log (log D) := by
  let u := 2*E*(exp (start D 2)*S.card)
  have hd₁ : 1 ≤ D := (one_le_exp_iff.mpr zero_le_one).trans hd.le
  have hx : 1 < log D := by simpa only [log_exp] using log_lt_log (exp_pos _) hd
  have hy := log_pos hx
  have hp := amount_ge
  have hq : 0 ≤ 2000*amount/log (log D) := div_nonneg (by linarith) hy.le
  have hc := out_le u S H
  rcases S.eq_empty_or_nonempty with he|hs
  · have hu : 0 ≤ u := mul_nonneg (mul_nonneg (by norm_num) E_pos.le)
      (mul_nonneg (exp_pos _).le (Nat.cast_nonneg _))
    rw [he,card_empty,Nat.cast_zero,ite_eq_right (not_lt.mpr hu)] at hc
    change out u S H ≤ _
    rw [he]; exact hc.trans hq
  let R := log (log D) / 2000
  rcases le_total R 10000000 with hr|hr
  · have he : 1 ≤ 2000*amount/log (log D) := (one_le_div hy).mpr (by dsimp [R] at hr; linarith)
    exact hc.trans (by split; exact he; exact hq)
  have hh : exp (1000*R) ≤ -start D 2 := by
    have he : exp (1000*R)*exp (1000*R) = log D := by
      rw [← exp_add,show 1000*R+1000*R=log (log D) by unfold R; ring,
        exp_log (zero_lt_one.trans hx)]
    have hi := mul_le_mul_of_nonneg_left
      (show 2 ≤ exp (1000*R) by linarith only [add_one_le_exp (1000*R),hr]) (exp_pos (1000*R)).le
    unfold start
    linarith only [hi,he]
  exact (long_interval h hl hd₁ reg hs hr hh).trans_eq (by unfold R; field_simp)

theorem result : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ Weighted 3 K C := by
  have he := E_pos
  have ha := amount_ge
  refine ⟨30000000*E,2000*amount,by positivity,by linarith,?_⟩
  intro α _ _ S H D hd h hl reg
  rw [show ((↑(3:ℕ):ℝ)-1) = 2 by norm_num]
  constructor
  · have hs := start_le hd (by norm_num : (0:ℝ)<2)
    exact ((tripleBarrier (start D 2)).bound (by decide) (by norm_num) h hl
      (encode H (exp (start D 2)) (fun _ => 0)) ⟨le_rfl,hs⟩).trans (ini h hl hd reg)
  intro hd'
  refine (tail_anti S H ?_).trans (tail_triple h hl hd' reg)
  rw [← start_scale _ _ (zero_lt_one.trans_le hd)]
  linarith only [show 0 ≤ E*exp (start D 2)*S.card by positivity]
end Greedy.Triple.Early
end
