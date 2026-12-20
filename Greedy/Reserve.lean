module

public import Greedy.Late

@[expose] public section

/-!
# Controlling the fourth moment and the remaining terms of the potential
-/

/-! The continuous deviation u has no jump at a surviving vertex.
Its fourth power controls the quadratic variation of the energy. -/
noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
  {a b p r t s : ℝ} {z c : α → ℝ}

def XX (H : Family α) (r : ℝ) (i : α) := x H r i ^ 2
def fourth : Obs α := fun S H a z => (∑ i ∈ S, u H a z i ^4)/a^2
def pay4 : Obs α := fun S H a z => (∑ i ∈ S, y H (a^2) i*u H a z i ^4)/a^2
def raw4 : Value α := fun _ => fourth

lemma f4_nn (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) : 0 ≤ fourth S H a z :=
  div_nonneg (sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
lemma pay4_nn (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) : 0 ≤ pay4 S H a z :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (y_nn (sq_nonneg a) _ _) (by positivity)) (sq_nonneg _)

lemma fourth_der (S : Finset α) (H : Family α) (t : ℝ) (c : α → ℝ) :
    HasDerivAt (fun s => fourth S H (exp s) (noise H c s))
      ((∑ i ∈ S, 4*u H (exp t) (noise H c t) i^3 *
        (2*y H (exp t ^ 2) i-B H (exp t^2) i))/(exp t)^2-2*fourth S H (exp t) (noise H c t)) t := by
  have he := HasDerivAt.fun_sum (u := S)
    (A := fun i s => u H (exp s) (noise H c s) i ^ 4)
    (A' := fun i => 4*u H (exp t) (noise H c t) i^3 *
        (2*y H (exp t ^ 2) i-B H (exp t^2) i))
    (fun i _ => by simpa using (u_D H c t i).fun_pow 4)
  unfold fourth
  convert he.fun_div ((hasDerivAt_exp t).fun_pow 2) (by positivity) using 1
  norm_num
  field_simp

lemma flux4 (S : Finset α) (H : Family α) (ha : 0 < a) (z : α → ℝ) :
    flux fourth S H a z = -pay4 S H a z := by
  unfold flux fourth pay4
  simp_rw [post_u H ha,div_eq_inv_mul]
  rw [jump_scale,bracket H S _ (fun i => u H a z i^4) (fun _ i => u H a z i^4)]
  simp [sum_neg_distrib]

lemma C_cauchy (h : UniformOn 3 S H) (hr : 0 ≤ r) (i : α) :
    C H r (x H r) i ^ 2 ≤ 2*y H r i * C H r (XX H r) i := by
  have hh := weighted_sq S (N H i) (x H r) (fun j _ => N_nn _ _ _)
  rw [← N_C h,← N_C h,← N_sum h r i,mul_pow,mul_mul_mul_comm r _ r,sq r]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg hr hr)

lemma C_four (h : UniformOn 3 S H) (hl : PairBound H) (hr : 0 ≤ r) (i : α) :
    (C H r (x H r) i)^4 ≤
      (1+y H r i)^3*(4*r*X S H r*C H r (XX H r) i) := by
  have hx : 0 ≤ X S H r := sum_nonneg fun _ _ => sq_nonneg _
  have hy := y_nn hr H i
  have hc := C_nn hr (show ∀ j, 0 ≤ XX H r j from fun _ => sq_nonneg _) H i
  have h₁ : C H r (XX H r) i ≤ r*X S H r := by
    rw [← N_C h]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_of_le_one_left (sq_nonneg _) (N_le hl i j)) hr
  have hh := pow_le_pow_left₀ (sq_nonneg _) (C_cauchy h hr i) 2
  have hz : (y H r i)^2 ≤ (1+y H r i)^3 := by
    linarith only [hy,pow_nonneg hy 3,sq_nonneg (y H r i),zero_le_one (α := ℝ)]
  linarith only [hh,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (y H r i)^2*C H r (XX H r) i by positivity),
    mul_le_mul_of_nonneg_right hz (show 0 ≤ r*X S H r*C H r (XX H r) i by positivity)]

lemma young4 {u d y R : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ R) (hd : d^4 ≤ (1+y)^3*R) :
    4*u^3*d ≤ (1+y)*u^4/4+16384*R := by
  have hh : 4*u^3*d ≤ 4*|u|^3*|d| := by
    apply (le_abs_self _).trans_eq; rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have he : |u|^4 = u^4 := Even.pow_abs (by decide : Even 4) _
  rcases le_total (16*|d|) ((1+y)*|u|) with h|h
  · have hl := mul_le_mul_of_nonneg_left h (show 0 ≤ |u|^3 by positivity)
    linarith only [hh,hr,hl,he,congrArg (y*·) he]
  have hu := pow_le_pow_left₀ (by positivity) h 3
  have hx := mul_le_mul_of_nonneg_right hu (abs_nonneg d)
  have hv := congrArg ((1+y)^3*·) he
  have hs : |d|^4 = d^4 := Even.pow_abs (by decide : Even 4) _
  apply le_of_mul_le_mul_left _ (show 0 < (1+y)^3 by positivity)
  linarith only [hx,hs,hd,mul_le_mul_of_nonneg_left hh (show 0 ≤ (1+y)^3 by positivity),
    show 0 ≤ (1+y)^4*u^4 by positivity]

lemma fourth_point (h : UniformOn 3 S H) (hl : PairBound H) (hr : 0 ≤ r) (u : ℝ) (i : α) :
    4*u^3*(2*y H r i-B H r i) ≤ (1+y H r i)*u^4/2 +
      65536*r*X S H r*C H r (XX H r) i + 10^9*r^4*y H r i := by
  have hy := y_nn hr H i
  obtain ⟨hd,hd'⟩ := excess_bounds hl h hr i
  norm_num at hd'
  have he : excess H r i ^4 ≤ (1+y H r i)^3*(9^4*r^4*y H r i) := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy (le_add_of_nonneg_left zero_le_one) 3)
      (show 0 ≤ 9^4*r^4*y H r i by positivity)
    linarith only [hh,pow_le_pow_left₀ hd hd' 4]
  have hh := young4 (u := u) hy (by positivity) he
  have hx := C_four h hl hr i
  rw [← Even.neg_pow (by decide : Even 4)] at hx
  have ht : 0 ≤ X S H r := sum_nonneg fun _ _ => sq_nonneg _
  have hc := C_nn hr (show ∀ j, 0 ≤ XX H r j from fun _ => sq_nonneg _) H i
  have hz := young4 (u := u) hy (by positivity) hx
  rw [rate_shift h (q := 2) (by norm_num)]
  linarith only [hh,hz,show 0 ≤ r^4*y H r i by positivity]

lemma x_cut (ha : 0 < a) (hp : 0 < p) (he : p^2 = a) (H : Family α) (z : α → ℝ) (i : α) :
    p*(y H (a^2) i*XX H (a^2) i) ≤ XX H (a^2) i + a^2*m H a z i^6 := by
  have hy := y_nn (sq_nonneg a) H i
  have hm := m_nn H a z i
  have hx : |x H (a^2) i| ≤ m H a z i := by
    rw [abs_le,x]; constructor <;> linarith only [hy,m_one H a z i,m_y H a z i]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  unfold XX
  rcases le_total (p*y H (a^2) i) 1 with h₀|h₀
  · linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (x H (a^2) i)),
      show 0 ≤ a^2*m H a z i^6 by positivity]
  have h₁ := (le_self_pow₀ h₀ (show 4 ≠ 0 by decide)).trans
    (pow_le_pow_left₀ (zero_le_one.trans h₀) (mul_le_mul_of_nonneg_left (m_y H a z i) hp.le) 4)
  subst a
  linarith only [mul_le_mul h₁ hh (sq_nonneg _) (by positivity),sq_nonneg (x H ((p^2)^2) i)]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
  {a b p r t s : ℝ} {z c : α → ℝ}

lemma weighted_x (h : UniformOn 3 S H) (ha : 0 < a) (hp : 0 < p) (he : p^2 = a) (z : α → ℝ) :
    ∑ i ∈ S, C H (a^2) (XX H (a^2)) i ≤ 6*p^3*(V S H a z+M S H a z) := by
  rw [sum_C h (q := 2) (by norm_num)]
  have hx := sum_le_sum (s := S) fun i _ => x_cut ha hp he H z i
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hx
  have hh := Xm S H ha z
  unfold X XX at *
  apply le_of_mul_le_mul_left _ hp
  subst a
  linarith only [hx,hh,mul_le_mul_of_nonneg_left (m_small S H (p^2) z 6 (by decide))
    (sq_nonneg (p^2)),mul_nonneg (sq_nonneg (p^2)) (V_nn S H (p^2) z)]

lemma y_sum (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :
    ∑ i ∈ S, y H (a^2) i ≤ M S H a z := by
  refine le_trans ?_ (m_small S H a z 1 (by decide))
  simpa only [pow_one] using sum_le_sum (s := S) fun i _ => m_y H a z i

def error4 (p : ℝ) (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :=
  10^9*a^6*M S H a z + 10^6*p*(a*p*(V S H a z+M S H a z))^2

lemma fourth_drift (h : UniformOn 3 S H) (hl : PairBound H) (c : α → ℝ) (t : ℝ) :
    Est S H c t raw4 (error4 (late t) S H (exp t) (noise H c t) -
        pay4 S H (exp t) (noise H c t)/2) := by
  refine ⟨_,fourth_der S H t c,?_⟩
  let a := exp t
  let z := noise H c t
  let p := late t
  have hp : 0 < p := exp_pos _
  have ha : 0 < a := exp_pos _
  have he : p^2 = a := late_sq t
  change ((∑ i ∈ S, 4*u H a z i^3*(2*y H (a^2) i-B H (a^2) i))/a^2-
    2*fourth S H a z)+flux fourth S H a z ≤ error4 p S H a z-pay4 S H a z/2
  rw [flux4 S H ha]
  have hu := sum_le_sum (s := S) fun i _ => fourth_point h hl (sq_nonneg a) (u H a z i) i
  simp only [div_eq_mul_inv,add_mul,one_mul,sum_add_distrib,← mul_sum,← sum_mul] at hu
  have hv := V_nn S H a z
  have hm := M_nn S H a z
  have hh := mul_le_mul (Xm S H ha z) (weighted_x h ha hp he z)
    (sum_nonneg fun i _ => C_nn (sq_nonneg a) (fun _ => sq_nonneg _) H i) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hh (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left (y_sum S H a z) (show 0 ≤ a^8 by positivity)
  have hf : 0 ≤ ∑ i ∈ S, u H a z i ^ 4 := sum_nonneg fun _ _ => by positivity
  have h₃ : 0 ≤ p^11*(V S H a z+M S H a z)^2 := by positivity
  unfold fourth pay4 error4
  field_simp
  rw [← he] at *
  linarith only [hu,h₁,h₂,hf,show 0 ≤ p^11*(V S H (p^2) z+M S H (p^2) z)^2 by positivity]

def core : Obs α := fun S H a z => W S H a z + V S H a z

lemma sum_variation (h : UniformOn 3 S H) (hr : 0 ≤ r) (b : α → ℝ) :
    qv H r (∑ i ∈ S,b i) (fun g => ∑ i ∈ S \ g,b i) ≤
      3*∑ i ∈ S,y H r i*b i^2 := by
  rw [← incidence_y h,mul_left_comm,mule H _ (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hr
  apply ele
  intro g hg
  have hh := sum_sdiff (f := b) (h g hg).1
  rw [← hh,sub_add_cancel_left,neg_sq]
  simpa [(h g hg).2] using sum_sq g b

lemma core_var (h : UniformOn 3 S H) (c : α → ℝ) (t : ℝ) :
    varRate S H c t (normalized core) ≤
    6*exp t^2*M S H (exp t) (noise H c t)+150*pay4 S H (exp t) (noise H c t) := by
  let a := exp t
  let z := noise H c t
  let b := fun i => a+f (u H a z i)/a
  have ha : 0 < a := exp_pos _
  have he (T : Finset α) (K : Family α) (v : α → ℝ) :
      a*core T K a v = ∑ i ∈ T, (a+f (u K a v i)/a) := by
    rw [core,W,V,sum_add_distrib,sum_const,nsmul_eq_mul]
    simp only [div_eq_mul_inv,← sum_mul]; field_simp
  unfold varRate val trail normalized
  change qv H (a^2) (a*core S H a z) (fun g => a*core (S \ g) (after H g) a (post H a z g)) ≤ _
  simp_rw [he,post_u H ha]
  refine (sum_variation h (sq_nonneg a) b).trans ?_
  have hi (i) (_ : i ∈ S) : y H (a^2) i * b i^2 ≤
      2*a^2*y H (a^2) i + (50/a^2)*(y H (a^2) i*u H a z i^4) := by
    have hh : b i^2 ≤ 2*a^2+50/a^2*u H a z i^4 := by
      unfold b
      field_simp
      linarith only [sq_nonneg (a^2-f (u H a z i)),pow_le_pow_left₀ (f_nn _) (f_hi (u H a z i)) 2]
    exact (mul_le_mul_of_nonneg_left hh (y_nn (sq_nonneg a) H i)).trans_eq (by ring)
  have hh := sum_le_sum hi
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  change _ ≤ 6*a^2*M S H a z + 150*pay4 S H a z
  unfold pay4
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left (y_sum S H a z) (sq_nonneg a)]

lemma W_var (h : UniformOn 3 S H) (c : α → ℝ) (t : ℝ) :
    varRate S H c t (normalized W) ≤ 6*exp t^2*M S H (exp t) (noise H c t) +
    150*pay4 S H (exp t) (noise H c t) := by
  have he := sum_variation h (sq_nonneg (exp t)) (fun _ => exp t)
  simp only [sum_const,nsmul_eq_mul,mul_comm _ (exp t),← sum_mul] at he
  have hh := mul_le_mul_of_nonneg_right (y_sum S H (exp t) (noise H c t)) (sq_nonneg (exp t))
  refine he.trans ?_
  linarith only [hh,pay4_nn S H (exp t) (noise H c t),
    mul_nonneg (sq_nonneg (exp t)) (M_nn S H (exp t) (noise H c t))]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
  {c z : α → ℝ} {s t a r p l : ℝ}

def extra (s : ℝ) : Value α := fun t S H a z =>
  a*(24/psi s t * Dterm S H a z + 7000000*psi s t*M S H a z)

lemma extra_nn (S : Finset α) (H : Family α) (s t : ℝ) (c : α → ℝ) :
    0 ≤ val S H c t (extra s) := by
  have hd := (A_nn S H (exp t) (noise H c t)).trans (A_Dterm _ _ _ _)
  have hp := psi_pos s t
  have hm := M_nn S H (exp t) (noise H c t)
  unfold val extra
  positivity

lemma main_parts (s : ℝ) (ht : t ≤ 0) (S : Finset α) (H : Family α) (c : α → ℝ) :
    val S H c t (normalized W) + val S H c t (normalized V) + val S H c t (extra s) ≤
      E * val S H c t (main s) := by
  have hn := (Nat.cast_nonneg _).trans (Y_lb s t S H (exp t) (noise H c t))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mult_ge s ht) hn |>.trans_eq (mul_assoc _ _ _))
  unfold val normalized extra Y W
  exact le_of_eq (by ring)

lemma main_V (s : ℝ) (ht : t ≤ 0) (S : Finset α) (H : Family α) (c : α → ℝ) :
    val S H c t (normalized V) ≤ E * val S H c t (main s) := by
  have hh := main_parts s ht S H c
  exact (le_add_of_nonneg_left (show 0 ≤ val S H c t (normalized W) from
    mul_nonneg (exp_pos _).le (Nat.cast_nonneg _))).trans
      ((le_add_of_nonneg_right (extra_nn _ _ _ _ _)).trans hh)

lemma main_M (s : ℝ) (ht : t ≤ 0) (S : Finset α) (H : Family α) (c : α → ℝ) :
    exp t * late t * M S H (exp t) (noise H c t) ≤ E * val S H c t (main s) := by
  have hv := mul_nonneg (exp_pos t).le (V_nn S H (exp t) (noise H c t))
  have hh := main_parts s ht S H c
  have he : val S H c t (extra s) ≤ E * val S H c t (main s) :=
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg (exp_pos _).le (Nat.cast_nonneg _)) hv)).trans hh
  refine le_trans ?_ he
  have hd := (A_nn S H (exp t) (noise H c t)).trans (A_Dterm _ _ _ _)
  have hp := psi_pos s t
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact le_add_of_nonneg_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith [psi_lo s t]) (M_nn _ _ _ _))

lemma main_VM (s : ℝ) (ht : t ≤ 0) (S : Finset α) (H : Family α) (c : α → ℝ) :
    exp t * late t * (V S H (exp t) (noise H c t)+M S H (exp t) (noise H c t)) ≤
      2* E * val S H c t (main s) := by
  have hv := main_V s ht S H c
  change exp t*V S H (exp t) (noise H c t) ≤ _ at hv
  have he : late t ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith only [hv,main_M s ht S H c,mul_le_mul_of_nonneg_right he
    (mul_nonneg (exp_pos t).le (V_nn S H (exp t) (noise H c t)))]

lemma main_top (hst : s ≤ t) (S : Finset α) (H : Family α) (c : α → ℝ) :
    val S H c t (main s) ≤ val S H c t (normalized core) + val S H c t (extra s) := by
  have hn := (Nat.cast_nonneg _).trans (Y_lb s t S H (exp t) (noise H c t))
  refine (mul_le_mul_of_nonneg_right (mult_le hst) hn).trans_eq ?_
  unfold val normalized extra Y core
  ring

lemma extra_est (s : ℝ) (ht : t ≤ 0) (h : UniformOn 3 S H) (hl : PairBound H) (c : α → ℝ) :
    Est S H c t (extra s) (-val S H c t (extra s)/16 +
      Cmain*psi s t*(E * val S H c t (main s))) := by
  let a := exp t
  let z := noise H c t
  let xd := Dterm S H a z
  let xm := M S H a z
  let xv := V S H a z
  let w := psi s t
  have hp := psi_pos s t
  have hm := M_nn S H a z
  have hv := V_nn S H a z
  have hd := (A_nn S H a z).trans (A_Dterm _ _ _ _)
  have hD := (weighted (drift_D h hl c ht) (reciprocal_D s t) (by positivity)).mono
    (rec_bound (psi_sq s t) hp (psi'_bound s t).1 hd (add_nonneg hv hm))
  have hM := (weighted (drift_M hl h c ht) ((psi_D s t).const_mul 7000000)
    (by positivity)).mono (m_bound (psi'_bound s t).2 hm)
  obtain ⟨v,hv',hh⟩ := hD.plus hM
  refine ⟨_,(hasDerivAt_exp t).fun_mul hv',?_⟩
  change _ + jump _ _ (a*_) (fun g => a*_) ≤ _
  rw [jump_scale]
  have he := mul_le_mul_of_nonneg_left hh (exp_pos t).le
  have hh' := main_parts s ht S H c
  have hs := mul_le_mul_of_nonneg_left hh' hp.le
  have hx := mul_le_mul_of_nonneg_left (main_W s ht S H c) (mul_nonneg cm_nn hp.le)
  have hn := mul_nonneg (exp_pos t).le (mul_nonneg hp.le (M_nn S H a z))
  have hz := mul_nonneg (exp_pos t).le (div_nonneg hd hp.le)
  have hw := mul_nonneg (exp_pos t).le (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) S.card))
  have hb := mul_nonneg hp.le (extra_nn S H s t c)
  have hg := mul_nonneg E_pos.le (main_nn s t S H c)
  have ht' := mul_nonneg hp.le hg
  unfold flux at he
  unfold Cmain
  simp only [val,extra,normalized,W,div_eq_mul_inv,a,z] at he hs hx hn hz hw hb ht' ⊢
  linarith only [he,hs,hx,hn,hz,hw,hb,ht']

lemma W_est (s : ℝ) (ht : t ≤ 0) (S : Finset α) (H : Family α) (c : α → ℝ) :
    Est S H c t (normalized W) (4*late t*(E*val S H c t (main s))) := by
  apply ((drift_W S H c t).mono (Werr S H (exp_pos t) (noise H c t))).est.weaken
  have hh := mul_le_mul_of_nonneg_left (main_VM s ht S H c) (show 0 ≤ late t from (exp_pos _).le)
  have hx := congrArg (fun p => p*(exp t*(V S H (exp t) (noise H c t)+M S H (exp t) (noise H c t)))) (late_sq t)
  linarith only [hh,hx]

lemma core_est (s : ℝ) (ht : t ≤ 0) (h : UniformOn 3 S H) (hl : PairBound H) (c : α → ℝ) :
    Est S H c t (normalized core)
      (4*late t*(E*val S H c t (main s)) + (26000*psi s t*(E*val S H c t (main s)) +
        val S H c t (extra s))) := by
  have he := (drift_V h hl c ht (show 0 < late t from exp_pos _) (late_sq t) (psi_lo s t)).est
  have hw := W_est s ht S H c
  obtain ⟨v,hv,hh⟩ := hw
  obtain ⟨u,hu,hh'⟩ := he
  have hd : HasDerivAt (fun r => val S H c r (normalized core)) (v+u) t := by
    simpa only [val,normalized,core,mul_add] using hv.fun_add hu
  refine ⟨_,hd,?_⟩
  have hx := main_V s ht S H c
  have hp := psi_pos s t
  have h₁ := mul_le_mul_of_nonneg_left hx hp.le
  have h₂ := mul_le_mul_of_nonneg_left (A_Dterm S H (exp t) (noise H c t))
    (show 0 ≤ exp t * (psi s t)⁻¹ by positivity)
  have h₃ := mul_nonneg (mul_nonneg (exp_pos t).le hp.le) (M_nn S H (exp t) (noise H c t))
  have h₄ := mul_nonneg (mul_nonneg (exp_pos t).le (inv_pos.mpr hp).le) (A_nn S H (exp t) (noise H c t))
  unfold trail at hh hh' ⊢
  simp only [val,normalized,core,mul_add,jump_add,extra,div_eq_mul_inv] at hh hh' h₁ ⊢
  linarith only [hh,hh',h₁,h₂,h₃,h₄]

end Greedy.Triple
end
