module

public import Greedy.Polynomial

@[expose] public section

/-!
# Averaging the polynomial estimates

A finite telescoping sum pays for the first mode. A decaying exponential
factor absorbs the last mode, which is bounded by the average and a small
fourth-moment error. The first mode controls the continuous deviation.
-/

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

lemma Frame.excess_le (fr : Frame S H a b) (i : α) (hi : i ∈ S) :
    |excess H (a^2) i / a| ≤ 9*a*b := by
  have ha := fr.pos
  obtain ⟨hl,hu⟩ := excess_bounds fr.pair fr.unif (sq_nonneg a) i
  norm_num at hu
  rw [abs_of_nonneg (div_nonneg hl ha.le),div_le_iff₀ ha]
  linarith only [hu,mul_le_mul_of_nonneg_left (fr.bounded i hi) (sq_nonneg a)]

lemma fourth_jump {l : ℝ} (v : ℝ) (hl : 0 ≤ l) (ht : l ≤ 3) :
    (v + -l)^4-v^4 ≤ 4*v^3*(-l) + 20*(1+v^2)*l^2 := by
  have hh := mul_le_mul_of_nonneg_right (show l^2 ≤ 9 by nlinarith only [hl,ht]) (sq_nonneg l)
  linarith only [sq_nonneg (2*v*l+l^2),hh,show 0 ≤ v^2*l^2 by positivity,sq_nonneg l]

lemma Frame.l_cost (fr : Frame S H a b) (i : α) (hi : i ∈ S) :
    a^2*(∑ᵂ g ∈ H, L H a g i^2) ≤ 6*b^2 := by
  have ha := fr.pos
  have hh := ele (H:=H) fun g hg => (show L H a g i^2 ≤ 3*a*L H a g i by
    rw [sq]; exact mul_le_mul_of_nonneg_right (L_le fr.unif fr.pair ha hg i) (L_nn H ha g i))
  rw [← mule] at hh
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg a)).trans ?_
  rw [mul_left_comm (a^2),L_sum,mul_assoc 3 a,mul_div_cancel₀ _ ha.ne']
  linarith only [fr.Bcap i hi]

lemma young4 (x y : ℝ) : x^3*y ≤ x^4+y^4 := by
  have he := product_powers (abs_nonneg x) (abs_nonneg y) 3 1
  norm_num [Even.pow_abs (by decide : Even 4)] at he
  exact (le_abs_self _).trans (by rw [abs_mul,abs_pow]; exact he)

lemma fourth_algebra (v q d y e b : ℝ) (hy : 0 ≤ y) (he : |e| ≤ 9*b) (hb : 1 ≤ b)
    (h : d+v+q=e) :
    (1-y)*v^4 + 4*v^3*d + 20*(1+v^2)*(6*b^2) ≤
    30000*b^4*(1+v^4)+4*q^4 := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) he 4
  rw [Even.pow_abs (by decide : Even 4)] at ht
  have hh : 1+v^2 ≤ 2*(1+v^4) := by
    linarith only [sq_nonneg (1-v^2),show 0 ≤ v^4 by positivity,zero_le_one (α:=ℝ)]
  have hn : 0 ≤ v^4 := by positivity
  have hq := young4 v (-q)
  rw [show (-q)^4=q^4 by ring] at hq
  have hp := mul_le_mul hh (pow_le_pow_right₀ hb (by decide : 2 ≤ 4))
    (sq_nonneg _) (by positivity)
  rw [show d=e-v-q by linarith only [h]]
  linarith only [ht,hp,hq,young4 v e,mul_nonneg hy hn,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) hb) hn,one_le_pow₀ (n:=4) hb,hn]

lemma Frame.fourth (fr : Frame S H a b) (i : α) (hi : i ∈ S) :
    (1-y H (a^2) i)*dev H a i^4 + 4*dev H a i^3*(2*y H (a^2) i/a-dev H a i) +
    a^2*(∑ᵂ g ∈ H, ((dev H a i+diff dev H a g i)^4-dev H a i^4)) ≤
      30000*b^4*(1+dev H a i^4)+4*through dev H a i^4 := by
  let v := dev H a i
  let d := 2*y H (a^2) i/a-v
  have ha := fr.pos
  have he := (fr.excess_le i hi).trans (by linarith only [mul_le_mul_of_nonneg_right fr.top fr.bpos.le] :
    9*a*b ≤ 9*b)
  have hh := fourth_algebra v (through dev H a i) (d+a^2*∑ᵂ g ∈ H,diff dev H a g i)
    _ _ b (y_nn (sq_nonneg a) H i) he fr.big (dev_drift fr.unif ha i)
  have hj := ele (H:=H) fun g hg => (show (v+diff dev H a g i)^4-v^4 ≤
      4*v^3*diff dev H a g i + 20*(1+v^2)*L H a g i^2 by
    rw [dev_change]; exact fourth_jump v (L_nn H ha g i)
      ((L_le fr.unif fr.pair ha hg i).trans (by linarith only [fr.top])))
  rw [eadd,← mule,← mule] at hj
  linarith only [hh,mul_le_mul_of_nonneg_left hj (sq_nonneg a),
    mul_le_mul_of_nonneg_left (fr.l_cost i hi) (by positivity : 0 ≤ 20*(1+v^2))]

def growth (b : ℝ) := 40000*b^4

theorem drift_trouble (fr : Frame S H (exp t) b) (c : α → ℝ) :
    Est S H c t trouble (growth b*val S H c t trouble) := by
  let a := exp t
  have hp := p_nn S H a
  have hh := drift_field dev c 4 (S:=S) (fun i _ => dev_D H t i)
  norm_num only [Nat.cast_ofNat,show 4-1=3 by decide] at hh
  have hs := sum_le_sum (fr.fourth)
  conv_rhs at hs => rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  have hc : ∑ i ∈ S, through dev H a i^4 ≤ (2*b)^4*P S H a :=
    (fr.c4 _).trans (mul_le_mul_of_nonneg_left (d4 _ _ _) (by positivity))
  have hw : ∑ i ∈ S, -x H (a^2) i ≤ P S H a := by
    have hx := sum_le_sum (s := S) fun i _ => (show -x H (a^2) i ≤ 1 by
      unfold x; linarith only [y_nn (sq_nonneg a) H i])
    rw [sum_const,nsmul_eq_mul,mul_one] at hx
    exact hx.trans (p_size _ _ _)
  refine ((drift_W S H c t).add hh).est.weaken ?_
  change a * _ ≤ growth b * (a*P S H a)
  rw [mul_left_comm (growth b)]
  apply mul_le_mul_of_nonneg_left _ fr.pos.le
  have hb := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) fr.big) hp
  unfold P growth at *
  linarith only [hc,hw,hs,hb,hp]
end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

variable {R s : ℝ} {n : ℕ}

def series (b : ℝ) (n : ℕ) : Obs α :=
  fun S H a z => ∑ j ∈ range n, piece b j S H a z

lemma energy_nn (S : Finset α) (H : Family α) (a b : ℝ) (j : ℕ) (z : α → ℝ) :
    0 ≤ energy b j S H a z := sum_nonneg fun _ _ => sq_nonneg _

lemma series_nn (S : Finset α) (H : Family α) (a : ℝ) (hb : 1 ≤ b) (n : ℕ) (z : α → ℝ) :
    0 ≤ series b n S H a z := sum_nonneg fun _ _ => mul_nonneg (eta_pos hb).le (energy_nn _ _ _ _ _ _)

lemma drift_series (fr : Frame S H (exp t) b) (c : α → ℝ) (n : ℕ) :
    Drift S H c t (series b n)
      (energy b n S H (exp t) (noise H c t)-energy b 0 S H (exp t) (noise H c t)+
        G S H (exp t^2)+n*(23*exp t*cap b n^2*P S H (exp t))) := by
  let a := exp t
  let z := noise H c t
  let h := change S H a b z
  let u := 23*a*cap b n^2*P S H a
  have hh (m : ℕ) (hm : m ≤ n) : Drift S H c t (series b m) (h m-h 0 + m*u) := by
    induction m with
    | zero =>
      simp only [sub_self,Nat.cast_zero,zero_mul,add_zero]
      refine ⟨_,hasDerivAt_const _ _,?_⟩
      simp [flux,jump,esum,series]
    | succ m ih =>
      have he : series b (m+1) (α:=α) =
          fun S H a z => series b m S H a z + piece b m S H a z := by
        funext; simp [series,sum_range_succ]
      rw [he,Nat.cast_succ]
      have hl := (Nat.le_succ m).trans hm
      refine ((ih hl).add (drift_piece fr c hl)).mono ?_
      dsimp [u,h,a,z]; exact le_of_eq (by ring)
  refine (hh n le_rfl).mono ?_
  have hn : 0 ≤ traceSq S H a b n := mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)
  have hz : traceSq S H a b 0 = G S H (a^2) := by simp [traceSq,G,matrix_base,sqSum]
  unfold h change u; rw [hz]
  linarith only [hn]

lemma last_energy (fr : Frame S H (exp t) b) (hR : 0 < R) (hn : R ≤ n*eta b)
    (z : α → ℝ) :
    energy b n S H (exp t) z ≤ 1/R * series b n S H (exp t) z+
      n*(8*exp t*cap b n*P S H (exp t)) := by
  let a := exp t
  let p := fun j => energy b j S H a z
  let u := 8*a*cap b n*P S H a
  have hη := (eta_pos fr.big).le
  have ha := fr.pos
  have hp := p_nn S H a
  have hu : 0 ≤ u := mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (cap_ge fr.big n))) hp
  have hi (j : ℕ) (hj : j ≤ n) : p (j+1) ≤ p j + u := by
    have h₁ := mul_le_mul (eta_le fr.big) (cap_mono fr.big hj)
      (zero_le_one.trans (cap_ge fr.big j)) zero_le_one
    dsimp [p,u]
    linarith only [mode_cost fr j z,mul_nonneg hη (form_nn fr.unif a (mode b j H a)),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg ha.le hp)]
  have hstep (j m : ℕ) (hj : j ≤ m) (hm : m ≤ n) : p m ≤ p j + m*u := by
    induction m, hj using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hu)
    | succ k _ ih =>
      have hk := (Nat.le_succ k).trans hm
      rw [Nat.cast_succ]
      linarith only [ih hk,hi k hk]
  have hs := sum_le_sum (s := range n) fun j hj =>
    mul_le_mul_of_nonneg_left (show p n-n*u ≤ p j by
      linarith only [hstep j n (mem_range.mp hj).le le_rfl]) hη
  rw [sum_const,nsmul_eq_mul,card_range,← mul_assoc] at hs
  change n*eta b*(p n-n*u) ≤ series b n S H a z at hs
  rcases le_total (p n) (n*u) with hx|hx
  · exact hx.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (series_nn _ _ _ fr.big _ _)))
  have he := (mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hx)).trans hs
  rw [one_div,← div_eq_inv_mul,← sub_le_iff_le_add,le_div_iff₀ hR]
  exact (mul_comm _ _).le.trans he

def boost (s R t : ℝ) := exp ((s+R-t)/R)
def average (s R b : ℝ) (n : ℕ) : Value α := times (boost s R) (normalized (series b n))

lemma boost_D (s R t : ℝ) : HasDerivAt (boost s R) (-(boost s R t)*(1/R)) t := by
  unfold boost
  convert (((hasDerivAt_id' t).const_sub (s+R)).div_const R).exp using 1; ring

lemma average_est (fr : Frame S H (exp t) b) (hR : 0 < R) (hn : R ≤ n*eta b)
    (ht : t ∈ Set.Icc s (s+R)) (c : α → ℝ) :
    Est S H c t (average s R b n) (exp t * (-energy b 0 S H (exp t) (noise H c t) +
      3*G S H (exp t^2)+100*n*cap b n^2*exp t*P S H (exp t))) := by
  let a := exp t
  let z := noise H c t
  have ha := fr.pos
  have hp := p_nn S H a
  have hb : 1 ≤ boost s R t := one_le_exp_iff.mpr (div_nonneg (sub_nonneg.mpr ht.2) hR.le)
  have hb' : boost s R t ≤ 3 := (exp_le_exp.mpr ((div_le_one hR).mpr
    (by linarith only [ht.1]))).trans exp_one_lt_three.le
  have hg : 0 ≤ G S H (a^2) := mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)
  have hc := cap_ge fr.big n
  have hc' := zero_le_one.trans hc
  have hh := (drift_series fr c n).est.mul (boost_D s R t) (zero_le_one.trans hb)
  refine hh.weaken ?_
  unfold val normalized
  have he := mul_le_mul_of_nonneg_left (last_energy fr hR hn z) (mul_nonneg (zero_le_one.trans hb) ha.le)
  have hi := mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ a^2*n*cap b n*P S H a)
  have hj := mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ a^2*n*cap b n^2*P S H a)
  have hl := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ a^2*n*cap b n*P S H a)
  linarith only [he,hi,hj,hl,mul_le_mul_of_nonneg_right hb (mul_nonneg ha.le (energy_nn S H a b 0 z)),
    mul_le_mul_of_nonneg_right hb' (mul_nonneg ha.le hg),
    show 0 ≤ a^2*n*cap b n^2*P S H a by positivity]
end Greedy.Triple.Early
end

noncomputable section
namespace Greedy.Triple.Early
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S g : Finset α} {H : Family α}
  {a b t r K : ℝ} {f : Field α} {w : Prediction α}

omit [DecidableEq α] in
omit [Weights α] in
lemma div_sum (S : Finset α) (z : α → ℝ) (r : ℝ) :
    (∑ i ∈ S,z i/r) = (∑ i ∈ S,z i)/r := by simp [div_eq_mul_inv,sum_mul]

def smooth (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) := u H a z i / a
def Z : Obs α := fun S H a z => sqSum S (smooth H a z)

lemma Z_nn (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :
    0 ≤ Z S H a z := sum_nonneg fun _ _ => sq_nonneg _

lemma V_Z (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :
    V S H a z ≤ 5*Z S H a z := by
  unfold V Z sqSum smooth
  simp only [div_pow,div_sum,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by rw [mul_sum]; exact sum_le_sum fun _ _ => f_hi _) (sq_nonneg _)

lemma smooth_D (h : UniformOn 3 S H) (c : α → ℝ) (t : ℝ) (i : α) :
    HasDerivAt (fun s => smooth H (exp s) (noise H c s) i)
      (-smooth H (exp t) (noise H c t) i - through dev H (exp t) i + excess H (exp t^2) i/exp t) t := by
  have ha := exp_pos t
  have he : through dev H (exp t) i = C H (exp t^2) (x H (exp t^2)) i/exp t := by
    unfold through dev
    simp only [div_eq_inv_mul,c_mul]
  rw [he]
  unfold smooth
  convert (u_D H c t i).fun_div (hasDerivAt_exp t) ha.ne' using 1
  rw [rate_shift h (q:=2) (by norm_num)]
  field_simp; ring

lemma drift_Z (fr : Frame S H (exp t) b) (c : α → ℝ) :
    Drift S H c t Z (-Z S H (exp t) (noise H c t)/2 + 4*energy b 0 S H (exp t) (noise H c t) +
      324*b^2*exp t*P S H (exp t)) := by
  let a := exp t
  let z := noise H c t
  let v := smooth H a z
  let p := through dev H a
  let e := fun i => excess H (a^2) i/a
  let d := fun i => 2*v i*(-v i-p i+e i)
  have ha : 0 < a := fr.pos
  have hd := HasDerivAt.fun_sum (u:=S)
    (A:=fun i s => smooth H (exp s) (noise H c s) i^2) (A':=d)
    (fun i _ => by simpa [d,v,p,e,a,z] using (smooth_D fr.unif c t i).fun_pow 2)
  have hf : flux Z S H a z = ∑ i ∈ S, -y H (a^2) i*v i^2 := by
    unfold flux Z sqSum smooth
    simp_rw [post_u H ha]
    rw [bracket H S _ (fun i => (u H a z i/a)^2) (fun _ i => (u H a z i/a)^2)]
    simp [esum,v,smooth]
  have hi (i) (hi : i ∈ S) :
      v i^2+d i+ -y H (a^2) i*v i^2 ≤ -v i^2/2+4*p i^2+4*(9*a*b)^2 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (fr.excess_le i hi) 2
    rw [sq_abs] at he
    dsimp [d]
    linarith only [he,sq_nonneg (v i+4*p i),sq_nonneg (v i-4*e i),
      mul_nonneg (y_nn (sq_nonneg a) H i) (sq_nonneg (v i))]
  refine ⟨_,hd,?_⟩
  rw [hf]
  change (∑ i ∈ S,v i^2) + _ + _ ≤ -(∑ i ∈ S,v i^2)/2 + 4*(∑ i ∈ S,p i^2)+_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib,sum_add_distrib,div_sum,sum_neg_distrib,← mul_sum,
    sum_const,nsmul_eq_mul]
  have hh := mul_le_mul (p_size S H a) fr.top ha.le (p_nn _ _ _)
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg ha.le (sq_nonneg b))]

lemma base_VM (fr : Frame S H a b) :
    V S H a (fun _ => 0)+M S H a (fun _ => 0) ≤ 7*b^12*P S H a := by
  have hv := V_Z S H a (fun _ => 0)
  have hz : Z S H a (fun _ => 0) = ∑ i ∈ S,dev H a i^2 := by
    simp [Z,sqSum,smooth,dev,u]
  rw [hz] at hv
  have he := sum_le_sum (s:=S) fun i hi =>
    (show 1+y H (a^2) i^12+(0:ℝ)^12 ≤ 1+b^12 from by
      rw [zero_pow (by decide : 12 ≠ 0),add_zero]; exact add_le_add le_rfl
        (pow_le_pow_left₀ (y_nn (sq_nonneg _) H i) (fr.bounded i hi) 12))
  rw [sum_const,nsmul_eq_mul] at he
  have hh := mul_le_mul_of_nonneg_right (p_size S H a) (by positivity : 0 ≤ 1+b^12)
  unfold M
  linarith only [hv,d2 S H a,he,hh,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=12) fr.big) (p_nn S H a)]

lemma early_gamma (fr : Frame S H (exp t) b) (c : α → ℝ) :
    Drift S H c t Gamma (-G S H (exp t^2)+28000*b^12*exp t*P S H (exp t)) := by
  have hh := drift_G fr.unif fr.pair (encode H (exp t) (fun _ => 0)) (exp_le_one_iff.mp fr.top)
  rw [decode] at hh
  have hd : Drift S H c t Gamma (-G S H (exp t^2)+4000*exp t*
      (V S H (exp t) (fun _ => 0)+M S H (exp t) (fun _ => 0))) := hh
  exact hd.mono (by linarith only [mul_le_mul_of_nonneg_left (base_VM fr) fr.pos.le])
end Greedy.Triple.Early
end
