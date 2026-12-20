module

public import Greedy.Transport

@[expose] public section

/-!
# Finite polynomial estimates for the early fluctuations

Apply I − η(I + C) repeatedly to the scaled deviation after one application
of the codegree matrix C. The nonnegative quadratic form of the incidence
matrix controls both the energy change and the jump variance. This gives
a difference of consecutive terms in drift_piece.
-/

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

/-- One step of the polynomial approximation. -/
def eta (b : ℝ) := 1/(10*b)
def step (H : Family α) (a b : ℝ) (z : α → ℝ) (i : α) :=
  (1-eta b)*z i + (-eta b)*C H (a^2) z i

def mode (b : ℝ) : ℕ → Field α :=
  Nat.rec (motive := fun _ => Field α) (through dev)
    (fun _ prev => combine (1-eta b) (-eta b) prev (through prev))

lemma mode_base (b : ℝ) : mode (α:=α) b 0 = through dev := rfl
lemma mode_next (b : ℝ) (j : ℕ) : mode (α:=α) b (j+1) =
    combine (1-eta b) (-eta b) (mode b j) (through (mode b j)) := rfl

def matrix (S : Finset α) (H : Family α) (a b : ℝ) : ℕ → α → α → ℝ :=
  Nat.rec (motive := fun _ => α → α → ℝ) (paths S H (a^2))
    (fun _ prev i => step H a b (prev i))

lemma matrix_base (S : Finset α) (H : Family α) (a b : ℝ) :
    matrix S H a b 0 = paths S H (a^2) := rfl
lemma matrix_next (S : Finset α) (H : Family α) (a b : ℝ) (j : ℕ) :
    matrix S H a b (j+1) = fun i => step H a b (matrix S H a b j i) := rfl

def forecast (S : Finset α) (H : Family α) (a b : ℝ) (j : ℕ) : Prediction α :=
  fun g i => a*∑ v ∈ g, matrix S H a b j i v

def grow (b : ℝ) := 16*factor b
def cap (b : ℝ) (j : ℕ) := grow b ^ (j+2)

lemma eta_pos (hb : 1 ≤ b) : 0 < eta b := by
  have := zero_lt_one.trans_le hb; unfold eta; positivity
lemma eta_le (hb : 1 ≤ b) : eta b ≤ 1 := (div_le_one (by linarith : 0 < 10*b)).mpr (by linarith)
lemma left_le (hb : 1 ≤ b) : |1-eta b| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (eta_le hb))]; linarith only [eta_pos hb]
lemma right_le (hb : 1 ≤ b) : |-eta b| ≤ 1 := by
  rw [abs_neg,abs_of_pos (eta_pos hb)]; exact eta_le hb
lemma grow_ge (hb : 1 ≤ b) : 1 ≤ grow b := by unfold grow; linarith only [factor_ge hb]
lemma cap_ge (hb : 1 ≤ b) (j : ℕ) : 1 ≤ cap b j := one_le_pow₀ (grow_ge hb)
lemma cap_mono (hb : 1 ≤ b) {i j : ℕ} (h : i ≤ j) : cap b i ≤ cap b j :=
  pow_le_pow_right₀ (grow_ge hb) (Nat.add_le_add_right h 2)
lemma cap_succ (b : ℝ) (j : ℕ) : cap b (j+1) = grow b*cap b j := pow_succ' _ _

lemma c_exchange (h : UniformOn 3 S H) (M : α → α → ℝ) (r : ℝ) (i v : α) :
    C H r (fun j => C H r (M j) v) i =
      C H r (fun u => C H r (fun j => M j u) i) v := by
  simp only [← N_C h,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun j _ => by ring

lemma intertwine (h : UniformOn 3 S H) (a b : ℝ) (j : ℕ) (i v : α) :
    C H (a^2) (fun u => matrix S H a b j u v) i = C H (a^2) (matrix S H a b j i) v := by
  induction j generalizing i v with
  | zero =>
    simp only [matrix_base,← N_C h,paths,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by rw [N_symm H w u]; ring
  | succ j ih =>
    have he : matrix S H a b (j+1) i =
        fun u => (1-eta b)*matrix S H a b j i u+(-eta b)*C H (a^2) (matrix S H a b j i) u := rfl
    rw [he]
    simp only [matrix_next,step,c_add,c_mul,c_exchange h (matrix S H a b j) _ i v, ih]

lemma first_forecast (h : UniformOn 3 S H) (a b : ℝ) :
    forecast S H a b 0 = nextJump H a (baseJump H a) := by
  funext g i
  simp only [forecast,matrix_base,nextJump,← N_C h,baseJump,paths,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => by rw [N_symm H v j]; ring

lemma forecast_succ (h : UniformOn 3 S H) (a b : ℝ) (j : ℕ) :
    forecast S H a b (j+1) = predict (1-eta b) (-eta b) (forecast S H a b j)
      (nextJump H a (forecast S H a b j)) := by
  funext g i
  have he : C H (a^2) (forecast S H a b j g) i = a*∑ v ∈ g, C H (a^2) (matrix S H a b j i) v := by
    simp only [← intertwine h,← N_C h,forecast,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  rw [predict,nextJump,he]
  simp only [forecast,matrix_next,step,sum_add_distrib,← mul_sum]
  ring

theorem mode_tracked (fr : Frame S H (exp t) b) (j : ℕ) :
    Tracked S H t (cap b j) (mode b j) (forecast S H (exp t) b j) := by
  have hb := fr.big
  have hg := factor_ge hb
  induction j with
  | zero =>
    rw [mode_base,first_forecast fr.unif]
    refine (propagate fr (dev_tracked fr)).mono ?_
    have hf : 10*b ≤ factor b := by
      unfold factor; linarith only [le_self_pow₀ hb (by decide : 4 ≠ 0),hb]
    simp only [cap,grow,Nat.zero_add]
    linarith only [mul_le_mul_of_nonneg_left hf (zero_le_one.trans hg),sq_nonneg (factor b)]
  | succ j ih =>
    rw [mode_next,forecast_succ fr.unif,cap_succ,grow,mul_assoc]
    have hc := ih.mono (le_mul_of_one_le_left (zero_le_one.trans (cap_ge hb j)) hg)
    exact hc.mix (propagate fr ih) (left_le hb) (right_le hb)

lemma matrix_symm (h : UniformOn 3 S H) (a b : ℝ) (j : ℕ) (i v : α) :
    matrix S H a b j i v = matrix S H a b j v i := by
  induction j generalizing i v with
  | zero => exact paths_symm S H _ i v
  | succ j ih =>
    simp only [matrix_next,step]
    rw [ih i v,← intertwine h]
    rw [show (fun u => matrix S H a b j u v) = matrix S H a b j v from funext fun u => ih u v]

lemma row_bound (fr : Frame S H a b) (j : ℕ) (i : α) (hi : i ∈ S) :
    a^2*(∑ v ∈ S, matrix S H a b j i v ^2) ≤ cap b j := by
  have hb := fr.bpos
  have hh := fr.big
  have hf : 8*b^3 ≤ factor b := by
    unfold factor
    linarith only [pow_le_pow_right₀ hh (by decide : 3 ≤ 4),pow_nonneg hb.le 4]
  induction j with
  | zero =>
    have hp (v : α) (_ : v ∈ S) : paths S H (a^2) i v ^2 ≤ 2*b*paths S H (a^2) i v := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((paths_le fr.unif fr.pair (sq_nonneg a) i v).trans
        (mul_le_mul_of_nonneg_left (fr.bounded i hi) (by norm_num))) (paths_nn (sq_nonneg _) _ _ _ _)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hp) (sq_nonneg a)).trans ?_
    rw [← mul_sum,mul_left_comm (a^2),paths_sum fr.unif]
    have hc := c_mono fr.unif (sq_nonneg a) fr.bounded i
    rw [c_const fr.unif] at hc
    have hm : grow b ≤ cap b 0 := le_self_pow₀ (grow_ge hh) (by decide : 0+2 ≠ 0)
    refine le_trans ?_ hm
    unfold grow
    linarith only [mul_le_mul_of_nonneg_left hc hb.le,
      mul_le_mul_of_nonneg_left (fr.bounded i hi) (sq_nonneg b),hf,factor_ge hh]
  | succ j ih =>
    let z := matrix S H a b j i
    have ht := sum_le_sum (s := S) fun v _ =>
      comb_sq (left_le hh) (right_le hh) (z v) (C H (a^2) z v)
    rw [← mul_sum,sum_add_distrib] at ht
    have hs : 2*(1+(2*b)^2) ≤ grow b := by
      unfold grow; linarith only [hf,pow_le_pow_right₀ hh (by decide : 2 ≤ 3),one_le_pow₀ (n:=3) hh]
    rw [cap_succ]
    have he := mul_le_mul hs ih (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
      (zero_le_one.trans (grow_ge hh))
    refine (mul_le_mul_of_nonneg_left ht (sq_nonneg a)).trans ?_
    linarith only [he,mul_le_mul_of_nonneg_left (fr.c2 z) (sq_nonneg a)]
end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

def sqSum (S : Finset α) (z : α → ℝ) := ∑ i ∈ S, z i^2
def form (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :=
  ∑ i ∈ S, z i * J H (a^2) z i
def defect (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :=
  ∑ i ∈ S, |x H (a^2) i| *z i^2

lemma form_eq (h : UniformOn 3 S H) (a : ℝ) (z : α → ℝ) :
    form S H a z = a^2*∑ᵂ e ∈ H, (∑ j ∈ e,z j)^2 := by
  simp only [form,J_exchange h,sq]
lemma form_nn (h : UniformOn 3 S H) (a : ℝ) (z : α → ℝ) : 0 ≤ form S H a z := by
  rw [form_eq h]; exact mul_nonneg (sq_nonneg _) (enn fun _ _ => sq_nonneg _)

lemma Frame.form_bound (fr : Frame S H a b) (z : α → ℝ) :
    ∑ i ∈ S, J H (a^2) z i^2 ≤ 3*b*form S H a z := by
  let u := fun e : Finset α => ∑ i ∈ e,z i
  have hr := sq_nonneg a
  have hi (i) (hi : i ∈ S) : J H (a^2) z i^2 ≤ b*a^2 * ∑ᵂ e ∈ star H i,u e^2 := by
    rw [J,mul_pow]
    refine (mul_le_mul_of_nonneg_left (esq (star H i) u) (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      have hh := mul_le_mul_of_nonneg_left (fr.bounded i hi) hr
      unfold y degree at hh; linarith only [hh]) (enn fun _ _ => sq_nonneg _)
  refine (sum_le_sum hi).trans_eq ?_
  rw [← mul_sum,incidence fr.unif (fun _ e => u e^2),form_eq fr.unif]
  have hh (e) (he : e ∈ H) : ∑ _i ∈ e,u e^2 = 3*u e^2 := by simp [(fr.unif e he).2]
  rw [econgr hh,← mule]; dsimp [u]; ring

lemma full (H : Family α) (r : ℝ) (z : α → ℝ) (i : α) :
    J H r z i = y H r i*z i+C H r z i := by
  have hh (e) (he : e ∈ star H i) : ∑ j ∈ e,z j = z i+∑ j ∈ e.erase i,z j :=
    (add_sum_erase _ _ (mem_star.mp he).2).symm
  rw [J,econgr hh,eadd,econst,C,y,degree]; ring

lemma Frame.xcap (fr : Frame S H a b) (i : α) (hi : i ∈ S) : |x H (a^2) i| ≤ b := by
  rw [← dev_abs H fr.pos]
  exact (mul_le_mul_of_nonneg_left (fr.dev_bound i hi) fr.pos.le).trans_eq
    (mul_div_cancel₀ _ fr.pos.ne')

lemma eta_mul (hb : 1 ≤ b) : eta b*b = 1/10 := by
  have := zero_lt_one.trans_le hb; unfold eta; field_simp

lemma basic_square (d u v x : ℝ) (hd : 0 ≤ d) (hx : d*|x| ≤ 1) :
    (u-d*v+d*x*u)^2 ≤ u^2-2*d*(u*v)+2*d^2*v^2+4*d*(|x| *u^2) := by
  have he := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ d*|x| *u^2)
  rw [show d*|x| *(d*|x| *u^2) = d^2*x^2*u^2 by rw [← sq_abs x]; ring] at he
  linarith only [he,sq_nonneg (d*v+d*x*u),
    mul_le_mul_of_nonneg_right (le_abs_self x) (by positivity : 0 ≤ d*u^2)]

lemma contract (fr : Frame S H a b) (z : α → ℝ) :
    sqSum S (step H a b z) ≤ sqSum S z - eta b * form S H a z +
      4*eta b*defect S H a z := by
  have he := (eta_pos fr.big).le
  have hi (i) (hi : i ∈ S) : step H a b z i ^2 ≤ z i^2-2*eta b*(z i*J H (a^2) z i)+
      2*eta b^2*J H (a^2) z i^2+4*eta b*(|x H (a^2) i| *z i^2) := by
    have hh := mul_le_mul_of_nonneg_left (fr.xcap i hi) he
    rw [eta_mul fr.big] at hh
    have ht : step H a b z i = z i-eta b*J H (a^2) z i+eta b*x H (a^2) i*z i := by
      rw [step,full,x]; ring
    rw [ht]; exact basic_square _ _ _ _ he (by linarith only [hh])
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum]
  have hn := mul_nonneg he (form_nn fr.unif a z)
  have ht := congrArg (· * (eta b * form S H a z)) (eta_mul fr.big)
  change sqSum S z-2*eta b*form S H a z + _ + 4*eta b*defect S H a z ≤ _
  linarith only [ht,hn,mul_le_mul_of_nonneg_left (fr.form_bound z) (sq_nonneg (eta b))]

lemma defect_bound (fr : Frame S H (exp t) b) (hk : Tracked S H t K f w) :
    defect S H (exp t) (f H (exp t)) ≤ 2*exp t*K*P S H (exp t) := by
  let a := exp t
  have hi (i : α) (_ : i ∈ S) : |x H (a^2) i| *f H a i^2 ≤
      a*(dev H a i^2+f H a i^4) := by
    rw [← dev_abs H fr.pos,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ fr.pos.le
    linarith only [sq_nonneg (|dev H a i|-f H a i^2),
      sq_abs (dev H a i),sq_nonneg (dev H a i),show 0 ≤ f H a i^4 by positivity]
  refine (sum_le_sum hi).trans ?_
  rw [← mul_sum,sum_add_distrib]
  linarith only [mul_le_mul_of_nonneg_left ((d2 S H a).trans
    (le_mul_of_one_le_left (p_nn S H a) hk.big)) fr.pos.le,
    mul_le_mul_of_nonneg_left hk.fourth fr.pos.le]

def energy (b : ℝ) (j : ℕ) : Obs α := fun S H a _ => sqSum S (mode b j H a)
def traceSq (S : Finset α) (H : Family α) (a b : ℝ) (j : ℕ) :=
  a^2 * ∑ i ∈ S, sqSum S (matrix S H a b j i)
def variance (S : Finset α) (H : Family α) (a : ℝ) (w : Prediction α) :=
  a^2 * ∑ᵂ g ∈ H, ∑ i ∈ S, w g i^2

lemma variance_eq (h : UniformOn 3 S H) (a b : ℝ) (j : ℕ) :
    variance S H a (forecast S H a b j) = a^2 * ∑ i ∈ S, form S H a (matrix S H a b j i) := by
  simp only [variance,forecast,evcomm,form_eq h,mul_pow,← mule]

lemma defect_sum (fr : Frame S H a b) (j : ℕ) :
    a^2 * ∑ i ∈ S, defect S H a (matrix S H a b j i) ≤ 2*a*cap b j*P S H a := by
  have ha := fr.pos
  have hk := zero_le_one.trans (cap_ge fr.big j)
  unfold defect
  rw [sum_comm,mul_sum]
  have hi (v) (hv : v ∈ S) :
      a^2*(∑ i ∈ S, |x H (a^2) v| *matrix S H a b j i v^2) ≤ a*cap b j*|dev H a v| := by
    rw [← mul_sum,mul_left_comm,← dev_abs H ha]
    simp_rw [matrix_symm fr.unif a b j _ v]
    exact (mul_le_mul_of_nonneg_left (row_bound fr j v hv) (by positivity :
      0 ≤ a*|dev H a v|)).trans_eq (by ring)
  refine (sum_le_sum hi).trans ?_
  rw [← mul_sum]
  have hx := fourth_first (K:=1) le_rfl (by simpa using d4 S H a :
    ∑ i ∈ S,dev H a i ^4 ≤ 1*P S H a)
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg ha.le hk)]

lemma forecast_bound (fr : Frame S H a b) (j : ℕ) :
    eta b*variance S H a (forecast S H a b j) ≤ traceSq S H a b j-traceSq S H a b (j+1)+
      8*eta b*a*cap b j*P S H a := by
  have hh := sum_le_sum (s := S) fun i _ => contract fr (matrix S H a b j i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at hh
  rw [variance_eq fr.unif,traceSq,traceSq,matrix_next]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg a),
    mul_le_mul_of_nonneg_left (defect_sum fr j) (eta_pos fr.big).le]
end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

def powerField (f : Field α) (m : ℕ) : Obs α :=
  fun S H a _ => ∑ i ∈ S, f H a i ^ m

lemma drift_field (f : Field α) (c : α → ℝ) (m : ℕ) {d : α → ℝ}
    (hd : ∀ i ∈ S, HasDerivAt (fun s => f H (exp s) i) (d i) t) :
    Drift S H c t (powerField f m)
      (∑ i ∈ S, ((1-y H (exp t^2) i)*f H (exp t) i^m +
        m*f H (exp t) i^(m-1)*d i + exp t^2*(∑ᵂ g ∈ H,
          ((f H (exp t) i+diff f H (exp t) g i)^m-f H (exp t) i^m)))) := by
  let a := exp t
  have hd' := HasDerivAt.fun_sum (u := S) (A := fun i s => f H (exp s) i ^ m)
    (A' := fun i => (m:ℝ)*f H a i^(m-1)*d i)
    (fun i hi => (hd i hi).fun_pow m)
  have hh (i : α) :
      (∑ᵂ g ∈ miss H i, (f (after H g) a i^m-f H a i^m)) =
      (∑ᵂ g ∈ H, ((f H a i+diff f H a g i)^m-f H a i^m)) := by
    rw [miss,efilter]; apply econgr
    intro g _
    unfold diff
    by_cases h : i ∈ g <;> simp [h]
  refine ⟨_,hd',le_of_eq ?_⟩
  unfold flux powerField
  rw [bracket H S _ (fun i => f H a i^m) (fun g i => f (after H g) a i^m),
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hh]; dsimp [a]; ring

lemma jump_square (f : Field α) (H : Family α) (a : ℝ) (d : α → ℝ) (i : α) :
    (1-y H (a^2) i)*f H a i^2+2*f H a i*d i +
      a^2*(∑ᵂ g ∈ H, ((f H a i+diff f H a g i)^2-f H a i^2)) =
    -2*(f H a i * J H (a^2) (f H a) i) + x H (a^2) i*f H a i^2 +
      2*f H a i * driftError f H a d i + a^2*(∑ᵂ g ∈ H, diff f H a g i^2) := by
  have hh (g : Finset α) : (f H a i+diff f H a g i)^2-f H a i^2 =
      2*f H a i*diff f H a g i+diff f H a g i^2 := by ring
  simp only [hh,eadd,← mule,driftError,through,full,x]; ring

lemma approx_sq (hk : Tracked S H t K f w) (i : α) (hi : i ∈ S) :
    exp t^2*(∑ᵂ g ∈ H,diff f H (exp t) g i^2) ≤
    exp t^2*(∑ᵂ g ∈ H,w g i^2) + 2*(exp t*K)*rem f w H (exp t) i := by
  have hh (g) (hg : g ∈ H) : diff f H (exp t) g i^2 ≤
      w g i^2 + 2*(exp t*K)*|diff f H (exp t) g i+w g i| := by
    rw [← sub_le_iff_le_add',sq_sub_sq]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (by linarith only [hk.changes g hg i hi,hk.approx g hg i hi])) (abs_nonneg _)
  have hx := ele hh
  rw [eadd,← mule] at hx
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg (exp t))).trans_eq (by rw [rem]; ring)

lemma square_cost (fr : Frame S H (exp t) b) (hk : Tracked S H t K f w) (d : α → ℝ)
    (hd : ∑ i ∈ S, driftError f H (exp t) d i ^ 2 ≤ (exp t * K)^2 * P S H (exp t)) :
    ∑ i ∈ S, 2*f H (exp t) i*driftError f H (exp t) d i ≤
      3*exp t*K^2*P S H (exp t) := by
  let a := exp t
  have ha := fr.pos
  have hp := p_nn S H a
  have he := sum_nonneg (s:=S) (fun i _ => sq_nonneg (a*f H a i-driftError f H a d i))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_pow,← mul_sum] at he
  apply le_of_mul_le_mul_left _ ha
  have hi := mul_le_mul_of_nonneg_right hk.big
    (show 0 ≤ a^2*K*P S H a from mul_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans hk.big)) hp)
  rw [mul_sum]
  simp_rw [show ∀ i, exp t*(2*f H (exp t) i*driftError f H (exp t) d i) =
    2*(a*f H a i)*driftError f H a d i from fun _ => by dsimp [a]; ring]
  linarith only [he,hi,hd,mul_le_mul_of_nonneg_left (fourth_second hk.big hk.fourth) (sq_nonneg a)]

lemma drift_square (fr : Frame S H (exp t) b) (hk : Tracked S H t K f w) (c : α → ℝ) :
    Drift S H c t (powerField f 2)
      (-2*form S H (exp t) (f H (exp t)) + variance S H (exp t) w +
        7*exp t*K^2*P S H (exp t)) := by
  let a := exp t
  have ha := fr.pos
  have hp := p_nn S H a
  have hK := zero_le_one.trans hk.big
  obtain ⟨d,hh,hd⟩ := hk.derivative
  refine (drift_field f c 2 hh).mono ?_
  norm_num only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
  simp_rw [jump_square]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum]
  have h₁ := sum_le_sum (s := S) fun i _ => mul_le_mul_of_nonneg_right
    (le_abs_self (x H (a^2) i)) (sq_nonneg (f H a i))
  have h₂ := sum_le_sum (approx_sq hk)
  rw [sum_add_distrib,← mul_sum S (fun i => ∑ᵂ g ∈ H,w g i^2) (exp t^2),vecomm (f:=fun i g => w g i^2),← mul_sum S _ (2*(exp t*K))] at h₂
  have h₃ := h₁.trans (defect_bound fr hk)
  have h₄ := square_cost fr hk d hd
  unfold form variance at *
  linarith only [h₂,h₃,h₄,mul_le_mul_of_nonneg_left hk.remainder (mul_nonneg ha.le hK),
    mul_le_mul_of_nonneg_right hk.big (show 0 ≤ a*K*P S H a from mul_nonneg (mul_nonneg ha.le hK) hp)]

lemma mode_cost (fr : Frame S H (exp t) b) (j : ℕ) (z : α → ℝ) :
    energy b (j+1) S H (exp t) z ≤ energy b j S H (exp t) z -
    eta b * form S H (exp t) (mode b j H (exp t)) + 8*eta b*exp t*cap b j*P S H (exp t) := by
  exact (contract fr (mode b j H (exp t))).trans
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (defect_bound fr (mode_tracked fr j))
      (mul_nonneg (by norm_num : (0:ℝ)≤4) (eta_pos fr.big).le)).trans_eq (by ring)))

lemma mode_lower (fr : Frame S H (exp t) b) (j : ℕ) (z : α → ℝ) :
    -2*eta b*form S H (exp t) (mode b j H (exp t)) ≤
      energy b (j+1) S H (exp t) z - energy b j S H (exp t) z +
        8*eta b*exp t*cap b j*P S H (exp t) := by
  let a := exp t
  let p := mode b j H a
  have he := (eta_pos fr.big).le
  have hi (i) (_ : i ∈ S) : -2*eta b*(p i*J H (a^2) p i) ≤
      step H a b p i^2-p i^2+2*eta b*(|x H (a^2) i| *p i^2) := by
    rw [step,full]
    have hh := mul_le_mul_of_nonneg_right (neg_le_abs (x H (a^2) i))
      (mul_nonneg he (sq_nonneg (p i)))
    unfold x at *
    linarith only [hh,sq_nonneg (eta b*(p i+C H (a^2) p i))]
  have ht := sum_le_sum hi
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,← mul_sum] at ht
  have hd := mul_le_mul_of_nonneg_left (defect_bound fr (mode_tracked fr j)) he
  change -2*eta b*form S H a p ≤ energy b (j+1) S H a z - energy b j S H a z +
    2*eta b*defect S H a p at ht
  have hp := mul_nonneg (mul_nonneg he fr.pos.le)
    (mul_nonneg (zero_le_one.trans (cap_ge fr.big j)) (p_nn S H a))
  linarith only [ht,hd,hp]

def piece (b : ℝ) (j : ℕ) : Obs α := fun S H a z => eta b * energy b j S H a z
def change (S : Finset α) (H : Family α) (a b : ℝ) (z : α → ℝ) (j : ℕ) :=
  energy b j S H a z - traceSq S H a b j

lemma drift_piece (fr : Frame S H (exp t) b) (c : α → ℝ) {j n : ℕ} (hj : j ≤ n) :
    Drift S H c t (piece b j)
      (change S H (exp t) b (noise H c t) (j+1) - change S H (exp t) b (noise H c t) j +
        23*exp t*cap b n^2*P S H (exp t)) := by
  let a := exp t
  have ha := fr.pos
  have hp := p_nn S H a
  have he := (eta_pos fr.big).le
  have ht := (drift_square fr (mode_tracked fr j) c).scale _ he
  have hs := mode_lower fr j (noise H c t)
  have hn := zero_le_one.trans (cap_ge fr.big n)
  have h₂ := mul_le_mul (eta_le fr.big) (pow_le_pow_left₀ (zero_le_one.trans (cap_ge fr.big j))
    (cap_mono fr.big hj) 2) (sq_nonneg _) zero_le_one
  have h₄ := mul_le_mul_of_nonneg_right (cap_ge fr.big n) (by positivity : 0 ≤ a*cap b n*P S H a)
  have h₅ := mul_le_mul_of_nonneg_right (eta_le fr.big)
    (mul_nonneg (mul_nonneg ha.le (zero_le_one.trans (cap_ge fr.big j))) hp)
  refine ht.mono ?_
  unfold change
  linarith only [hs,forecast_bound fr j,h₅,h₄,
    mul_le_mul_of_nonneg_right (cap_mono fr.big hj) (mul_nonneg ha.le hp),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg ha.le hp)]
end Greedy.Triple.Early
end
