module

public import Greedy.Variation
public import Greedy.Moments

@[expose] public section

/-!
# An integrating factor for triples and the initial state
-/

noncomputable section
namespace Greedy.Triple
open Finset Real
def slow (s t : ℝ) := exp ((s-t)/4)
def late (t : ℝ) := exp (1/2*t)
def psi (s t : ℝ) := slow s t + late t
def integral (s t : ℝ) := 4*(slow s t-slow s 0)+2*(1-late t)
def psi' (s t : ℝ) := -slow s t/4+late t/2
lemma psi_pos (s t : ℝ) : 0 < psi s t := add_pos (exp_pos _) (exp_pos _)
lemma psi_lo (s t : ℝ) : late t ≤ psi s t := le_add_of_nonneg_left (exp_pos _).le
lemma late_sq (t : ℝ) : late t^2 = exp t := by rw [late,sq,← exp_add]; congr 1; ring
lemma psi_sq (s t : ℝ) : exp t ≤ psi s t ^ 2 := by
  rw [← late_sq t]
  exact pow_le_pow_left₀ (exp_pos _).le (psi_lo s t) 2
lemma psi_time (s : ℝ) {t : ℝ} (ht : t ≤ 0) : exp t ≤ psi s t :=
  (exp_le_exp.mpr (show t ≤ 1/2*t by linarith)).trans (psi_lo s t)

lemma slow_D (s t : ℝ) : HasDerivAt (slow s) (-slow s t/4) t := by
  have hd := (((hasDerivAt_id' t).const_sub s).div_const 4).exp
  unfold slow
  convert hd using 1
  ring

lemma late_D (t : ℝ) : HasDerivAt late (late t/2) t := by
  unfold late
  convert expD (1/2) t using 1
  ring

lemma psi_D (s t : ℝ) : HasDerivAt (psi s) (psi' s t) t :=
  (slow_D s t).fun_add (late_D t)

lemma psi'_bound (s t : ℝ) : -psi s t/2 ≤ psi' s t ∧ psi' s t ≤ psi s t/2 := by
  unfold psi' psi slow late
  constructor <;> linarith only [exp_pos ((s-t)/4),exp_pos (1/2*t)]

lemma integral_D (s t : ℝ) : HasDerivAt (integral s) (-psi s t) t := by
  have hd := (((slow_D s t).sub_const (slow s 0)).const_mul 4).fun_add
    (((late_D t).const_sub 1).const_mul 2)
  unfold integral psi
  convert hd using 1
  ring

lemma reciprocal_D (s t : ℝ) :
    HasDerivAt (fun t => 24/psi s t) (-24*psi' s t/psi s t^2) t := by
  convert (hasDerivAt_const t (24:ℝ)).fun_div (psi_D s t) (psi_pos s t).ne' using 1
  ring

def adjust (s C t : ℝ) := exp (t+C*integral s t)
lemma adjust_D (s C t : ℝ) :
    HasDerivAt (adjust s C) (adjust s C t*(1-C*psi s t)) t := by
  have hd := ((hasDerivAt_id' t).fun_add ((integral_D s t).const_mul C)).exp
  unfold adjust
  convert hd using 1
  ring

variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
  {c : α → ℝ} {t b d : ℝ} {F G₁ : ℝ → Obs α}

def Timed (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ)
    (F : ℝ → Obs α) (b : ℝ) : Prop :=
  ∃ v, HasDerivAt (fun s => F s S H (exp s) (noise H c s)) v t ∧
    F t S H (exp t) (noise H c t) + v + flux (F t) S H (exp t) (noise H c t) ≤ b

lemma Timed.plus (hf : Timed S H c t F b) (hg : Timed S H c t G₁ d) :
    Timed S H c t (fun s V K a z => F s V K a z + G₁ s V K a z) (b+d) := by
  obtain ⟨v,hv,h⟩ := hf
  obtain ⟨w,hw,j⟩ := hg
  refine ⟨_,hv.fun_add hw,?_⟩
  unfold flux at *
  rw [jump_add]
  linarith only [h,j]

lemma Timed.mono (hf : Timed S H c t F b) (hd : b ≤ d) : Timed S H c t F d := by
  obtain ⟨v,hv,h⟩ := hf
  exact ⟨v,hv,h.trans hd⟩

lemma weighted {U : Obs α} {w : ℝ → ℝ} {w' : ℝ} (hf : Drift S H c t U b)
    (hd : HasDerivAt w w' t) (hw : 0 ≤ w t) :
    Timed S H c t (fun s V K a z => w s * U V K a z)
      (w t*b+w'*U S H (exp t) (noise H c t)) := by
  obtain ⟨v,hv,h⟩ := hf
  refine ⟨_,hd.fun_mul hv,?_⟩
  unfold flux at *
  rw [jump_scale]
  linarith only [mul_le_mul_of_nonneg_left h hw]

lemma rec_bound {a w v D R : ℝ}
    (ha : a ≤ w^2) (hw : 0 < w) (hv : -w/2 ≤ v) (hD : 0 ≤ D) (hR : 0 ≤ R) :
    24/w*(-3/4*D+124000*a*R)+(-24*v/w^2)*D ≤ -6*D/w+2976000*w*R := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hw.le hR),
    mul_le_mul_of_nonneg_right hv hD]

lemma m_bound {w v M W c : ℝ} (hv : v ≤ w/2) (hm : 0 ≤ M) :
    7000000*w*(-M+c*W) + 7000000*v*M ≤ -3500000*w*M+7000000*c*w*W := by
  linarith only [mul_le_mul_of_nonneg_right hv hm]

def Cmain := 3100000 + 7000000*Cmom
lemma cm_nn : 0 ≤ Cmom := by unfold Cmom; positivity
lemma cmain_nn : 0 ≤ Cmain :=
  add_nonneg (by norm_num) (mul_nonneg (by norm_num) cm_nn)

lemma bookkeeping {w V M W D A c : ℝ}
    (hw : 0 < w) (hv : 0 ≤ V) (hm : 0 ≤ M) (hn : 0 ≤ W) (hd : 0 ≤ A)
    (had : A ≤ D) (hc : 0 ≤ c) :
    (2*w*(V+M) + (26000*w*(V+M)+5*A/w)) + (-6*D/w+2976000*w*(V+M)) +
    (-3500000*w*M+7000000*c*w*W) ≤
    (3100000+7000000*c)*w*(W+V+24/w*D+7000000*w*M) := by
  have hh : 5*A/w-6*D/w ≤ 0 := by
    rw [← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  have hd' := hd.trans had
  have hz := mul_nonneg (show 0 ≤ (3100000+7000000*c)*w by positivity)
    (show 0 ≤ 24/w*D+7000000*w*M by positivity)
  simp only [div_eq_mul_inv] at hh hz ⊢
  linarith only [hh,hz,mul_nonneg hw.le hv,mul_nonneg hw.le hm,mul_nonneg hw.le hn,
    mul_nonneg hc (mul_nonneg hw.le hv)]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {t : ℝ}

def Dterm : Obs α := fun S H a z => A S H a z+24*Gamma S H a z
def Y (s t : ℝ) : Obs α := fun S H a z =>
  W S H a z + V S H a z + 24/psi s t * Dterm S H a z + 7000000*psi s t*M S H a z

lemma A_Dterm (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :
    A S H a z ≤ Dterm S H a z := le_add_of_nonneg_right
  (mul_nonneg (by norm_num) (g_nn (sq_nonneg a) S H))

lemma Y_lb (s t : ℝ) (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :
    (S.card:ℝ) ≤ Y s t S H a z := by
  have hd := (A_nn S H a z).trans (A_Dterm _ _ _ _)
  have hp := psi_pos s t
  have hm := M_nn S H a z
  exact le_trans (le_add_of_nonneg_right (V_nn S H a z))
    (le_trans (le_add_of_nonneg_right (show 0 ≤ 24/psi s t * Dterm S H a z by positivity))
    (le_add_of_nonneg_right (show 0 ≤ 7000000*psi s t*M S H a z by positivity)))

lemma drift_D (h : UniformOn 3 S H) (hl : PairBound H) (c : α → ℝ) (ht : t ≤ 0) :
    Drift S H c t Dterm (-3/4*Dterm S H (exp t) (noise H c t) +
      124000*exp t*(V S H (exp t) (noise H c t)+M S H (exp t) (noise H c t))) := by
  refine ((drift_A h hl c ht).add ((drift_G h hl c ht).scale 24 (by norm_num))).mono ?_
  unfold Dterm Gamma
  linarith only [A_nn S H (exp t) (noise H c t)]

lemma drift_Y (h : UniformOn 3 S H) (hl : PairBound H) (s : ℝ) (c : α → ℝ) (ht : t ≤ 0) :
    Timed S H c t (Y s) (Cmain*psi s t*Y s t S H (exp t) (noise H c t)) := by
  let a := exp t
  let z := noise H c t
  have hp := psi_pos s t
  have hv := V_nn S H a z
  have hm := M_nn S H a z
  have ha := A_nn S H a z
  have hd := A_Dterm S H a z
  have hL := add_nonneg hv hm
  have hw := (drift_W S H c t).mono ((Werr S H (exp_pos t) z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (psi_time s ht)
      (by norm_num : (0:ℝ) ≤ 2)) hL))
  have h₁ := hw.add (drift_V h hl c ht (show 0 < late t from exp_pos _) (late_sq t) (psi_lo s t))
  have hWV : Timed S H c t (fun _ S H a z => W S H a z + V S H a z)
      (2*psi s t*(V S H a z + M S H a z) +
       (26000*psi s t*(V S H a z+M S H a z)+5*A S H a z/psi s t)) := h₁
  have hD := (weighted (drift_D h hl c ht) (reciprocal_D s t) (by positivity)).mono
    (rec_bound (psi_sq s t) hp (psi'_bound s t).1 (ha.trans hd) hL)
  have hM := (weighted (drift_M hl h c ht) ((psi_D s t).const_mul 7000000)
    (by positivity)).mono (m_bound (psi'_bound s t).2 hm)
  exact ((hWV.plus hD).plus hM).mono (bookkeeping hp hv hm (Nat.cast_nonneg S.card) ha hd cm_nn)

def barrierF (s : ℝ) (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ) :=
  adjust s Cmain t*Y s t S H (exp t) (noise H c t)

lemma tripleBarrier (s : ℝ) : Barrier (α := α) 3 s 0 2 (barrierF s) where
  terminal S H _ _ c := by
    have he : adjust s Cmain 0 = 1 := by simp [adjust,integral,late]
    rw [barrierF,he,one_mul]
    exact Y_lb _ _ _ _ _ _
  drift S H h hl c t ht := by
    obtain ⟨v,hv,hb⟩ := drift_Y h hl s c ht.2
    let z := noise H c t
    let next := fun g => encode (after H g) (exp t) (post H (exp t) z g)
    refine ⟨_,next,(adjust_D s Cmain t).fun_mul hv,?_⟩
    have he (g : Finset α) : noise (after H g) (next g) t = post H (exp t) z g := decode _ _ _
    have hr : exp (2*t) = exp t ^ 2 := by rw [two_mul,exp_add,sq]
    unfold barrierF
    simp_rw [he,hr,jump_scale]
    have hp : 0 ≤ adjust s Cmain t := (exp_pos _).le
    unfold flux at hb
    linarith only [mul_le_mul_of_nonneg_left hb hp]

end Greedy.Triple
end

noncomputable section
namespace Greedy
open Finset Real
namespace Triple
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {s : ℝ}

lemma ini_Y (h : UniformOn 3 S H) (hl : PairBound H) (hs : s ≤ 0)
    (hy : ∀ i ∈ S, y H (exp s ^ 2) i = 1) :
    Y s s S H (exp s) (fun _ => 0) ≤ 30000000*S.card := by
  let a := exp s
  let z : α → ℝ := fun _ => 0
  have hm : M S H a z = (2:ℝ)*S.card := by
    unfold M
    have hh (i) (hi : i ∈ S) : 1+y H (a^2) i^12+z i^12 = 2 := by
      unfold a z
      rw [hy i hi]
      norm_num
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_comm]
  have hv : V S H a z = 0 := by
    have hu (i) (hi : i ∈ S) : f (u H a z i) = 0 := by
      simp [u,x,z,a,hy i hi,f]
    rw [V,sum_eq_zero hu,zero_div]
  have hA : A S H a z = 0 := by simp [A,C,z,esum]
  have hg : G S H (a^2) ≤ 48*S.card := by linarith only [g_bound h hl a z,hm]
  have hp : 1 ≤ psi s s ∧ psi s s ≤ 2 := by
    simp only [psi,slow,sub_self,zero_div,exp_zero,late]
    constructor <;> linarith only [exp_pos (1/2*s),exp_le_one_iff.mpr (by linarith : 1/2*s ≤ 0)]
  have hD : Dterm S H a z ≤ 1152*S.card := by
    rw [Dterm,hA,Gamma]
    linarith only [hg]
  have h₁ := mul_le_mul (div_le_self (by norm_num : (0:ℝ) ≤ 24) hp.1) hD
    ((A_nn _ _ _ _).trans (A_Dterm _ _ _ _)) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right hp.2 (M_nn S H a z)
  rw [hm] at h₂
  change (S.card:ℝ)+V S H a z + 24/psi s s*Dterm S H a z + 7000000*psi s s*M S H a z ≤ _
  rw [hm,hv]
  linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) S.card]

lemma ini_factor (s : ℝ) :
    adjust s Cmain s ≤ exp (6*Cmain)*exp s := by
  have hi : integral s s ≤ 6 := by
    simp only [integral,slow,sub_self,zero_div,exp_zero,late]
    linarith only [exp_pos ((s-0)/4),exp_pos (1/2*s)]
  rw [adjust,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hi cmain_nn]

lemma ini (h : UniformOn 3 S H) (hl : PairBound H) {D : ℝ} (hd : 1 ≤ D)
    (reg : ∀ i ∈ S, degree H i = D) :
    barrierF (start D 2) S H (encode H (exp (start D 2)) (fun _ => 0)) (start D 2) ≤
      (30000000*exp (6*Cmain))*S.card*(D:ℝ)^(-1/(2:ℝ)) := by
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hp : (0:ℝ) < D := by linarith
  have hy (i) (hi : i ∈ S) : y H (exp (start D 2)^2) i = 1 := by
    rw [y,reg i hi,sq,← exp_add,← two_mul,start_rate hp (by norm_num : (0:ℝ) < 2)]
  rw [barrierF,decode,← start_scale _ _ hp]
  refine (mul_le_mul (ini_factor _) (ini_Y h hl (start_le hd' (by norm_num)) hy)
    ((Nat.cast_nonneg _).trans (Y_lb _ _ _ _ _ _)) (by positivity)).trans_eq ?_
  ring

theorem three_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : Type) [DecidableEq α] [Weights α] (S : Finset α) (H : Family α)
      (D : ℝ), 1 ≤ D → UniformOn 3 S H → PairBound H → (∀ i ∈ S, degree H i = D) →
      expectedLeave S H ≤ K * S.card * (D:ℝ)^(-1/(2:ℝ)) := by
  refine ⟨30000000*exp (6*Cmain),by positivity,?_⟩
  intro α _ _ S H D hd h hl reg
  have hs := start_le (show (1:ℝ) ≤ D by exact_mod_cast hd) (by norm_num : (0:ℝ)<2)
  exact ((tripleBarrier (start D 2)).bound (by decide) (by norm_num) h hl
    (encode H (exp (start D 2)) (fun _ => 0)) ⟨le_rfl,hs⟩).trans (ini h hl hd reg)

end Triple

end Greedy
end
