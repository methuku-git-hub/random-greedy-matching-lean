module

public import Greedy.Local

@[expose] public section

/-!
# Propagating the estimates through the weighted codegree matrix

For each deleted edge we separate the change in the observable from the
change in the matrix. The latter involves the rate of hitting an edge.
-/

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

def damage (H : Family α) (r : ℝ) (g : Finset α) (z : α → ℝ) (i : α) :=
  C H r z i - C (after H g) r z i

lemma damage_rate (H : Family α) (r : ℝ) (z : α → ℝ) (i : α) :
    r*(∑ᵂ g ∈ H, damage H r g z i) =
      r*∑ᵂ e ∈ star H i, kill H r e * ∑ j ∈ e.erase i, z j := by
  simp only [damage,C_lost,← mule]
  rw [ecomm (H := H)]
  simp only [kill,← emul,← mule,mul_assoc]

lemma damage_abs (hr : 0 ≤ r) (H : Family α) (g : Finset α) (z : α → ℝ) (i : α) :
    |damage H r g z i| ≤ damage H r g (fun j => |z j|) i := by
  rw [damage,damage,C_lost,C_lost,abs_mul,abs_of_nonneg hr]
  apply mul_le_mul_of_nonneg_left _ hr
  refine (eabs _ _).trans (ele fun e _ => ?_)
  rw [abs_mul,abs_of_nonneg (hit_nn g e)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hit_nn g e)

lemma Frame.rate (fr : Frame S H a b) {z : α → ℝ} (hz : ∀ i, 0 ≤ z i) (i : α) :
    a^2*(∑ᵂ g ∈ H, damage H (a^2) g z i) ≤ 3*b*C H (a^2) z i := by
  rw [damage_rate,C,mul_left_comm (3*b),mule (star H i) _ (3*b)]
  exact mul_le_mul_of_nonneg_left (ele fun e he =>
    mul_le_mul_of_nonneg_right (fr.kill (mem_star.mp he).1) (sum_nonneg fun j _ => hz j)) (sq_nonneg _)

omit [Weights α] in
lemma broad (h : UniformOn 3 S H) (g : Finset α) : UniformOn 3 S (after H g) :=
  fun e he => h e (mem_filter.mp he).1

lemma Frame.rate_loss (fr : Frame S H a b) (i : α) (hi : i ∈ S) :
    a^2*(∑ᵂ g ∈ H, loss H (a^2) i g) ≤ 3*b^2 := by
  have hh := fr.rate (fun _ => zero_le_one) i
  have he (g : Finset α) : damage H (a^2) g (fun _ => 1) i = 2*loss H (a^2) i g := by
    rw [damage,c_const fr.unif,c_const (broad fr.unif g),loss]; ring
  simp_rw [he,← mule,c_const fr.unif] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (fr.bounded i hi) fr.bpos.le]

lemma through_step (h : UniformOn 3 S H) (f : Field α) (a : ℝ) (g : Finset α) (i : α) :
    diff (through f) H a g i =
      C H (a^2) (diff f H a g) i - damage H (a^2) g (diff f H a g) i -
      damage H (a^2) g (f H a) i + ind g i * through f H a i := by
  have he : C (after H g) (a^2) (diff f H a g) i =
      C (after H g) (a^2) (f (after H g) a) i-C (after H g) (a^2) (f H a) i := by
    rw [← C_sub,C,C]; congr 1
    apply econgr
    intro e he
    apply sum_congr rfl
    intro j hj
    exact ite_eq_right (show j ∉ g from fun hj' =>
      disjoint_left.mp (mem_filter.mp (mem_star.mp he).1).2 hj' (mem_of_mem_erase hj))
  rw [damage,damage,he,diff,ind]
  unfold through
  split
  next hi =>
    have hz : C (after H g) (a^2) (f (after H g) a) i = 0 := by
      simp only [← N_C (broad h g),N_dead H hi,zero_mul,sum_const_zero,mul_zero]
    rw [hz]; ring
  ring

lemma through_change (fr : Frame S H (exp t) b) (hk : Tracked S H t K f w)
    (hg : g ∈ H) (i : α) (hi : i ∈ S) :
    |diff (through f) H (exp t) g i| ≤ exp t * (8*b*K) := by
  have ha := exp_pos t
  have hb := fr.bpos
  have hK := zero_lt_one.trans_le hk.big
  by_cases he : i ∈ g
  · rw [diff,ite_eq_left he,abs_zero]; positivity
  rw [through_step fr.unif,ind,ite_eq_right he,zero_mul,add_zero,damage,sub_sub_cancel]
  refine (abs_sub _ _).trans (add_le_add (C_abs (broad fr.unif g)
    (sq_nonneg _) (hk.changes g hg) i) (lost_abs fr.unif (sq_nonneg _) hk.value i) |>.trans ?_)
  have hl := loss_le fr.pair (mem_miss.mpr ⟨hg,he⟩) (sq_nonneg (exp t))
  rw [(fr.unif g hg).2,Nat.cast_ofNat] at hl
  have hy : y (after H g) (exp t^2) i ≤ b :=
    (sub_nonneg.mp (loss_nn (sq_nonneg _) H i g)).trans (fr.bounded i hi)
  refine (add_le_add (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2*(exp t*K)))
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*(K/exp t)))).trans ?_
  field_simp
  linarith only [fr.big]

def nextJump (H : Family α) (a : ℝ) (w : Prediction α) : Prediction α :=
  fun g => C H (a^2) (w g)

lemma rem_through (fr : Frame S H (exp t) b) (hk : Tracked S H t K f w)
    (i : α) (hi : i ∈ S) :
    rem (through f) (nextJump H (exp t) w) H (exp t) i ≤
      C H (exp t^2) (rem f w H (exp t)) i + 6*exp t*K*b^2 +
      3*b*C H (exp t^2) (fun j => |f H (exp t) j|) i := by
  let a := exp t
  let p := fun g j => |diff f H a g j+w g j|
  have ha := exp_pos t
  have hK := zero_lt_one.trans_le hk.big
  have hh (g) (hg : g ∈ H) : |diff (through f) H a g i+nextJump H a w g i| ≤
      C H (a^2) (p g) i+2*(a*K)*loss H (a^2) i g+damage H (a^2) g (fun j => |f H a j|) i := by
    by_cases he : i ∈ g
    · have hy : y (after H g) (a^2) i = 0 := by
        have hs : star (after H g) i = ∅ := eq_empty_of_forall_notMem fun e h =>
          disjoint_left.mp (mem_filter.mp (mem_star.mp h).1).2 he (mem_star.mp h).2
        simp [y,degree,hs,mass]
      rw [diff,ite_eq_left he,zero_add,loss,hy,sub_zero]
      exact (C_abs fr.unif (sq_nonneg _) (hk.approx g hg) i).trans
        ((le_add_of_nonneg_left (C_nn (sq_nonneg _) (fun j => abs_nonneg _) H i)).trans
        (le_add_of_nonneg_right ((abs_nonneg _).trans (damage_abs (sq_nonneg _) H g (f H a) i))))
    rw [through_step fr.unif,ind,ite_eq_right he,zero_mul,add_zero,nextJump,
      sub_add_eq_add_sub,sub_add_eq_add_sub,← c_add]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      (c_abs fr.unif (sq_nonneg _) _ i) (lost_abs fr.unif (sq_nonneg _) (hk.changes g hg) i)))
      (damage_abs (sq_nonneg _) _ _ _ _))
  have hc : a^2 * (∑ᵂ g ∈ H, C H (a^2) (p g) i) = C H (a^2) (rem f w H a) i := by
    simp only [← N_C fr.unif,← mule,evcomm,rem,p,mul_left_comm (N H i _) (a^2),← mul_sum]
  refine (mul_le_mul_of_nonneg_left (ele hh) (sq_nonneg a)).trans ?_
  rw [eadd,eadd,mul_add,mul_add,hc,← mule H _ (2*(a*K)),mul_left_comm (a^2) (2*(a*K))]
  exact add_le_add (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (fr.rate_loss i hi)
    (by positivity : 0 ≤ 2*(a*K))).trans_eq (by dsimp [a]; ring))) (fr.rate (fun j => abs_nonneg _) i)
end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

def sizeAt (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) := 1+|dev H a i|+|z i|
lemma size_nn (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :
    0 ≤ sizeAt H a z i := by unfold sizeAt; positivity

lemma size_four (hk : Tracked S H t K f w) :
    (∑ i ∈ S, sizeAt H (exp t) (f H (exp t)) i^4) ≤ 128*K * P S H (exp t) := by
  have hh (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
    simpa using comb_four (u:=1) (v:=1) (by simp) (by simp) x y
  have ht (i : α) (_ : i ∈ S) : sizeAt H (exp t) (f H (exp t)) i^4 ≤
      64*(1+dev H (exp t) i^4)+8*f H (exp t) i^4 := by
    unfold sizeAt
    have hp := hh (1+|dev H (exp t) i|) |f H (exp t) i|
    have hq := hh 1 |dev H (exp t) i|
    simp only [Even.pow_abs (by decide : Even 4),one_pow] at hp hq
    linarith only [hp,hq]
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  change 64*P S H (exp t) + _ ≤ _
  linarith only [hk.fourth,le_mul_of_one_le_left (p_nn S H (exp t)) hk.big,p_nn S H (exp t)]

lemma Frame.j2 (fr : Frame S H a b) (z : α → ℝ) :
    ∑ i ∈ S, J H (a^2) z i ^ 2 ≤ (3*b)^2 * ∑ i ∈ S, z i ^ 2 := by
  have hb := fr.bpos
  have hh := sum_le_sum (s := S) fun i hi => (J_sq fr.unif (a^2) z i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fr.bounded i hi)
      (by norm_num : (0:ℝ)≤3)) (J_nn (sq_nonneg a) (fun _ => sq_nonneg _) H i))
  rw [← mul_sum,J_sum fr.unif] at hh
  refine hh.trans ?_
  rw [sq (3*b),mul_assoc (3*b) (3*b),mul_assoc 3 b (∑ i ∈ S,z i^2),mul_sum S _ b]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (fr.bounded i hi) (sq_nonneg _)) (by norm_num)) (by positivity)

lemma Frame.residual (fr : Frame S H a b) (z : α → ℝ) (i : α) :
    |(2+y H (a^2) i)*C H (a^2) z i-a^2*(∑ᵂ g ∈ H, damage H (a^2) g z i)| ≤
      33*a*J H (a^2) (fun j => sizeAt H a z j^2) i := by
  have ha := fr.pos
  rw [damage_rate,C,J,mul_left_comm (2+_),← mul_sub,mule (star H i) _ (2+_),← esub,
    abs_mul,abs_of_nonneg (sq_nonneg a),mul_left_comm (33*a),mule (star H i) _ (33*a)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (eabs _ _).trans (ele fun e he => ?_)
  obtain ⟨he,hi⟩ := mem_star.mp he
  let m := sizeAt H a z
  let M := ∑ j ∈ e, m j
  have hn (j : α) : 0 ≤ m j := size_nn _ _ _ _
  have hm : m i ≤ M := single_le_sum (fun j _ => hn j) hi
  have ho : 1 ≤ M := le_trans (by dsimp [m,sizeAt]; linarith [abs_nonneg (dev H a i),abs_nonneg (z i)]) hm
  have hx : |x H (a^2) i| ≤ a*M := by
    rw [← dev_abs H ha]
    exact mul_le_mul_of_nonneg_left (le_trans (by
      dsimp [m,sizeAt]; linarith only [abs_nonneg (z i)]) hm) ha.le
  have he' : err H (a^2) e ≤ a*M := by
    unfold err M
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [← dev_abs H ha]
    exact mul_le_mul_of_nonneg_left (by dsimp [m,sizeAt]; linarith only [abs_nonneg (z j)]) ha.le
  have hy : |2+y H (a^2) i-Greedy.kill H (a^2) e| ≤ 11*a*M := by
    rw [show 2+y H (a^2) i-Greedy.kill H (a^2) e = (3-Greedy.kill H (a^2) e)+x H (a^2) i by unfold x; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hx,he',kap fr.unif fr.pair (sq_nonneg a) he,
      mul_le_mul_of_nonneg_left (fr.top.trans ho) ha.le]
  have hz : |∑ j ∈ e.erase i, z j| ≤ M := (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun j _ => (show |z j| ≤ m j from le_add_of_nonneg_left (by positivity))).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => hn j)))
  rw [← sub_mul,abs_mul]
  refine (mul_le_mul hy hz (abs_nonneg _) ((abs_nonneg _).trans hy)).trans ?_
  have hq : M^2 ≤ 3*∑ j ∈ e, m j^2 := by simpa [(fr.unif e he).2] using sum_sq e m
  linarith only [mul_le_mul_of_nonneg_left hq ha.le]

lemma through_D (h : UniformOn 3 S H) {d : α → ℝ}
    (hd : ∀ i ∈ S, HasDerivAt (fun s => f H (exp s) i) (d i) t) (i : α) :
    HasDerivAt (fun s => through f H (exp s) i)
      (2*through f H (exp t) i+C H (exp t^2) d i) t := by
  have hh := HasDerivAt.fun_sum (u := S) (A := fun j s => N H i j*f H (exp s) j)
    (A' := fun j => N H i j*d j) (fun j hj => (hd j hj).const_mul (N H i j))
  simp_rw [through,← N_C h]
  convert ((hasDerivAt_exp t).fun_pow 2).fun_mul hh using 1
  norm_num; ring

lemma through_error (h : UniformOn 3 S H) (a : ℝ) (f : Field α) (d : α → ℝ) (i : α) :
    driftError (through f) H a (fun j => 2*through f H a j+C H (a^2) d j) i =
      C H (a^2) (driftError f H a d) i +
      ((2+y H (a^2) i)*C H (a^2) (f H a) i-a^2*(∑ᵂ g ∈ H, damage H (a^2) g (f H a) i)) -
      a^2*(∑ᵂ g ∈ H, damage H (a^2) g (diff f H a g) i) := by
  have hc : a^2*(∑ᵂ g ∈ H, C H (a^2) (diff f H a g) i) =
      C H (a^2) (fun j => a^2*∑ᵂ g ∈ H, diff f H a g j) i := by
    simp only [← N_C h,← mule,evcomm,mul_left_comm (N H i _) (a^2),← mul_sum]
  have he : C H (a^2) (driftError f H a d) i =
      C H (a^2) d i+C H (a^2) (fun j => a^2*∑ᵂ g ∈ H, diff f H a g j) i+
      C H (a^2) (f H a) i+C H (a^2) (through f H a) i := by
    unfold driftError; rw [c_add,c_add,c_add]
  rw [he,driftError]
  simp_rw [through_step h,eadd,esub,← emul,mul_add,mul_sub,hc,← mul_assoc (a^2) (esum H (fun g => ind g i)),ind_rate]
  unfold through; ring

lemma through_small (fr : Frame S H (exp t) b) (hk : Tracked S H t K f w)
    (i : α) (hi : i ∈ S) :
    |exp t^2*(∑ᵂ g ∈ H, damage H (exp t^2) g (diff f H (exp t) g) i)| ≤ 6*exp t*K*b^2 := by
  have ha := exp_pos t
  have hK := zero_lt_one.trans_le hk.big
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((eabs _ _).trans (ele fun g hg =>
    lost_abs fr.unif (g:=g) (sq_nonneg _) (hk.changes g hg) i)) (sq_nonneg _)).trans ?_
  rw [← mule,mul_left_comm (exp t^2)]
  exact (mul_le_mul_of_nonneg_left (fr.rate_loss i hi) (by positivity : 0 ≤ 2*(exp t*K))).trans_eq (by ring)
end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

lemma fourth_first {v : α → ℝ} (hk : 1 ≤ K) (hv : ∑ i ∈ S,v i^4 ≤ K*P S H a) :
    ∑ i ∈ S, |v i| ≤ 2*K * P S H a := by
  have hi (x : ℝ) : |x| ≤ 1+x^4 := by
    linarith only [sq_nonneg (|x|-1),sq_abs x,sq_nonneg (x^2-1),show 0 ≤ x^4 by positivity]
  refine (sum_le_sum (s:=S) fun i _ => hi (v i)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [hv,(p_size S H a).trans (le_mul_of_one_le_left (p_nn _ _ _) hk)]

lemma fourth_second {v : α → ℝ} (hk : 1 ≤ K) (hv : ∑ i ∈ S,v i^4 ≤ K*P S H a) :
    ∑ i ∈ S, v i^2 ≤ 2*K * P S H a := by
  have hi (x : ℝ) : x^2 ≤ 1+x^4 := by linarith only [sq_nonneg (x^2-1),sq_nonneg x]
  refine (sum_le_sum (s:=S) fun i _ => hi (v i)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [hv,(p_size S H a).trans (le_mul_of_one_le_left (p_nn _ _ _) hk)]

lemma rem_bound (fr : Frame S H (exp t) b) (hk : Tracked S H t K f w) :
    ∑ i ∈ S, rem (through f) (nextJump H (exp t) w) H (exp t) i ≤
      20*b^2*K*P S H (exp t) := by
  have hb := fr.bpos
  have ha := exp_pos t
  have hK := zero_lt_one.trans_le hk.big
  have hp := p_nn S H (exp t)
  have h₁ := (fr.c_sum (f:=rem f w H (exp t)) fun i _ =>
    mul_nonneg (sq_nonneg _) (enn fun _ _ => abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hk.remainder (by positivity))
  have h₂ := (fr.c_sum (f:=fun j => |f H (exp t) j|) fun i _ => abs_nonneg _).trans
    (mul_le_mul_of_nonneg_left (fourth_first hk.big hk.fourth) (by positivity))
  refine (sum_le_sum (rem_through fr hk)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum S _ (3*b),sum_const,nsmul_eq_mul]
  have h₃ := mul_le_mul (p_size S H (exp t)) fr.top ha.le hp
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hb.le,
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ K*b^2),
    mul_le_mul_of_nonneg_right fr.big (by positivity : 0 ≤ b*K*P S H (exp t))]

lemma three_sq (u v w : ℝ) : (u+v-w)^2 ≤ 3*(u^2+v^2+w^2) := by
  linarith only [sq_nonneg (u-v),sq_nonneg (u+w),sq_nonneg (v+w)]

lemma err_bound (fr : Frame S H (exp t) b) (hk : Tracked S H t K f w) (d : α → ℝ)
    (hd : ∑ i ∈ S, driftError f H (exp t) d i ^ 2 ≤ (exp t * K)^2 * P S H (exp t)) :
    ∑ i ∈ S, driftError (through f) H (exp t)
      (fun j => 2*through f H (exp t) j+C H (exp t^2) d j) i ^ 2 ≤
      (exp t * (10000*b^2*K))^2*P S H (exp t) := by
  let a := exp t
  let z := f H a
  let q := fun j => sizeAt H a z j^2
  have hi (i) (hi : i ∈ S) : driftError (through f) H a
      (fun j => 2*through f H a j+C H (a^2) d j) i ^ 2 ≤
      3*((C H (a^2) (driftError f H a d) i)^2+
      (33*a)^2*J H (a^2) q i^2 + (6*a*K*b^2)^2) := by
    rw [through_error fr.unif]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (fr.residual z i) 2
    have hj := pow_le_pow_left₀ (abs_nonneg _) (through_small fr hk i hi) 2
    rw [sq_abs,mul_pow] at hh
    rw [sq_abs] at hj
    exact (three_sq _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hh) hj) (by norm_num))
  have ha := exp_pos t
  have hb := fr.bpos
  have hK := zero_lt_one.trans_le hk.big
  have hp := p_nn S H a
  have h₁ := (fr.c2 _).trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  have hs : ∑ i ∈ S, q i ^2 ≤ 128*K*P S H a := by
    simp only [q,← pow_mul,show 2*2=4 by decide]; exact size_four hk
  have h₂ := (fr.j2 _).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  refine (sum_le_sum hi).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hh := mul_le_mul_of_nonneg_right (show 1 ≤ b^2 from one_le_pow₀ fr.big)
    (by positivity : 0 ≤ a^2*b^2*K^2*P S H a)
  have hj := mul_le_mul_of_nonneg_right hk.big (by positivity : 0 ≤ a^2*b^2*K*P S H a)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (33*a)),
    mul_le_mul_of_nonneg_right (p_size S H a) (sq_nonneg (6*a*K*b^2)),hh,hj,
    show 0 ≤ a^2*b^4*K^2*P S H a by positivity]

def factor (b : ℝ) := 10000*b^4
lemma factor_ge (hb : 1 ≤ b) : 1 ≤ factor b := by
  unfold factor; linarith only [one_le_pow₀ (n:=4) hb]

lemma propagate (fr : Frame S H (exp t) b) (hk : Tracked S H t K f w) :
    Tracked S H t (factor b*K) (through f) (nextJump H (exp t) w) := by
  have ha := exp_pos t
  have hb := fr.bpos
  have hK := zero_lt_one.trans_le hk.big
  have hp := p_nn S H (exp t)
  have h₂ : 10000*b^2 ≤ factor b := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ fr.big (by decide : 2 ≤ 4)) (by norm_num)
  have h₃ : 8*b ≤ factor b := by
    unfold factor; linarith only [le_self_pow₀ fr.big (by decide : 4 ≠ 0),hb]
  refine ⟨one_le_mul_of_one_le_of_one_le (factor_ge fr.big) hk.big,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    refine (C_abs fr.unif (sq_nonneg _) hk.value i).trans
      ((mul_le_mul_of_nonneg_left (fr.bounded i hi) (by positivity : 0 ≤ 2*(K/exp t))).trans ?_)
    field_simp
    linarith only [h₃,hb]
  · exact (fr.c4 _).trans ((mul_le_mul_of_nonneg_left hk.fourth (by positivity)).trans
      (by unfold factor; linarith only [show 0 ≤ b^4*K*P S H (exp t) by positivity]))
  · exact fun _g hg i hi => (through_change fr hk hg i hi).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ hK.le) ha.le)
  · intro g hg i hi
    refine (C_abs fr.unif (sq_nonneg _) (hk.approx g hg) i).trans
      ((mul_le_mul_of_nonneg_left (fr.bounded i hi) (by positivity : 0 ≤ 2*(exp t*K))).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (show 2*b ≤ factor b by linarith only [h₃,hb])
      (mul_nonneg ha.le hK.le)]
  · exact (rem_bound fr hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [h₂,sq_nonneg b]) hK.le) hp)
  obtain ⟨d,hd,he⟩ := hk.derivative
  exact ⟨_,fun i _ => through_D fr.unif hd i,(err_bound fr hk d he).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hK.le) ha.le) 2) hp)⟩
end Greedy.Triple.Early
end
