module

public import Greedy.Incidence
public import Greedy.Convex

@[expose] public section

/-!
# Noise coordinates and bounds on sums over incidences
-/

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α]

/-- Parameterization between selections. Here a = exp t, r = a². -/
def noise (H : Family α) (c : α → ℝ) (t : ℝ) (i : α) :=
  (exp t)^3 * B H 1 i / 4 + c i / exp t

def encode (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :=
  a*(z i - a^3 * B H 1 i / 4)

def post (H : Family α) (a : ℝ) (z : α → ℝ) (g : Finset α) (i : α) :=
  z i - loss H (a^2) i g / a

def u (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) := x H (a^2) i - a*z i

lemma decode (H : Family α) (t : ℝ) (z : α → ℝ) :
    noise H (encode H (exp t) z) t = z := by
  ext i
  rw [noise,encode,mul_div_cancel_left₀ _ (exp_pos _).ne']
  ring

lemma post_u (H : Family α) {a : ℝ} (ha : 0 < a) (z : α → ℝ) (g : Finset α) :
    u (after H g) a (post H a z g) = u H a z := by
  ext i
  rw [u,post,mul_sub,mul_div_cancel₀ _ ha.ne',u,x,x,loss]
  ring

lemma B_scale (H : Family α) (a : ℝ) (i : α) :
    B H (a^2) i = a^4*B H 1 i := by
  unfold B loss y
  simp_rw [← mul_sub,← mule,one_mul]
  ring

lemma noise_D (H : Family α) (c : α → ℝ) (t : ℝ) (i : α) :
    HasDerivAt (fun s => noise H c s i) (B H ((exp t)^2) i / exp t - noise H c t i) t := by
  have hd := ((((hasDerivAt_exp t).fun_pow 3).mul_const (B H 1 i)).div_const 4).fun_add
    ((hasDerivAt_const t (c i)).fun_div (hasDerivAt_exp t) (exp_pos _).ne')
  rw [B_scale]
  unfold noise
  convert hd using 1
  norm_num
  field_simp
  ring

lemma y_D (H : Family α) (t : ℝ) (i : α) :
    HasDerivAt (fun s => y H ((exp s)^2) i) (2*y H ((exp t)^2) i) t := by
  unfold y
  convert ((hasDerivAt_exp t).fun_pow 2).mul_const (degree H i : ℝ) using 1
  norm_num
  ring

lemma u_D (H : Family α) (c : α → ℝ) (t : ℝ) (i : α) :
    HasDerivAt (fun s => u H (exp s) (noise H c s) i)
      (2*y H ((exp t)^2) i - B H ((exp t)^2) i) t := by
  have hd := ((y_D H t i).sub_const 1).fun_sub ((hasDerivAt_exp t).fun_mul (noise_D H c t i))
  unfold u x
  convert hd using 1
  field_simp
  ring

abbrev Obs (α : Type) := Finset α → Family α → ℝ → (α → ℝ) → ℝ

def flux (F : Obs α) (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :=
  jump H (a^2) (F S H a z) (fun g => F (S \ g) (after H g) a (post H a z g))

/-- Drift with the relative growth of exp t included. -/
def Drift (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ)
    (F : Obs α) (b : ℝ) : Prop :=
  ∃ v, HasDerivAt (fun s => F S H (exp s) (noise H c s)) v t ∧
    F S H (exp t) (noise H c t) + v + flux F S H (exp t) (noise H c t) ≤ b

variable {S : Finset α} {H : Family α} {c : α → ℝ} {t b d : ℝ} {F G : Obs α}

lemma Drift.mono (hf : Drift S H c t F b) (hb : b ≤ d) : Drift S H c t F d := by
  obtain ⟨v,hv,h⟩ := hf
  exact ⟨v,hv,h.trans hb⟩

lemma Drift.add (hf : Drift S H c t F b) (hg : Drift S H c t G d) :
    Drift S H c t (fun V K a z => F V K a z + G V K a z) (b+d) := by
  obtain ⟨v,hv,h⟩ := hf
  obtain ⟨w,hw,j⟩ := hg
  refine ⟨_,hv.fun_add hw,?_⟩
  unfold flux at *
  rw [jump_add]
  linarith only [h,j]

lemma Drift.scale (hf : Drift S H c t F b) (d : ℝ) (hd : 0 ≤ d) :
    Drift S H c t (fun V K a z => d*F V K a z) (d*b) := by
  obtain ⟨v,hv,h⟩ := hf
  refine ⟨_,hv.const_mul d,?_⟩
  unfold flux at *
  rw [jump_scale]
  linarith only [mul_le_mul_of_nonneg_left h hd]

def W : Obs α := fun S _ _ _ => S.card
def V : Obs α := fun S H a z => (∑ i ∈ S, f (u H a z i)) / a^2
def M : Obs α := fun S H a z => ∑ i ∈ S, (1 + y H (a^2) i ^ 12 + z i ^ 12)
def A : Obs α := fun S H a z => ∑ i ∈ S, C H (a^2) z i ^ 2

lemma drift_W (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ) :
    Drift S H c t W (∑ i ∈ S, -x H ((exp t)^2) i) := by
  refine ⟨_,hasDerivAt_const t (S.card : ℝ),?_⟩
  unfold flux W x
  rw [jump_W, add_zero]
  simp only [neg_sub, sum_sub_distrib,sum_neg_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [sub_eq_add_neg]

lemma V_D (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ) :
    HasDerivAt (fun s => V S H (exp s) (noise H c s))
      ((∑ i ∈ S, fp (u H (exp t) (noise H c t) i) *
      (2*y H ((exp t)^2) i - B H ((exp t)^2) i)) / (exp t)^2 -
        2 * V S H (exp t) (noise H c t)) t := by
  have hd := HasDerivAt.fun_sum (u := S)
    (A := fun i s => f (u H (exp s) (noise H c s) i))
    (A' := fun i => fp (u H (exp t) (noise H c t) i) *
      (2*y H ((exp t)^2) i - B H ((exp t)^2) i))
    (fun i _ => (fD _).comp t (u_D H c t i))
  unfold V
  convert hd.fun_div ((hasDerivAt_exp t).fun_pow 2) (by positivity) using 1
  norm_num
  field_simp

lemma flux_V (S : Finset α) (H : Family α) {a : ℝ} (ha : 0 < a) (z : α → ℝ) :
    flux V S H a z = (∑ i ∈ S, -y H (a^2) i * f (u H a z i)) / a^2 := by
  unfold flux V
  simp_rw [post_u H ha,div_eq_inv_mul]
  rw [jump_scale,bracket H S _ (fun i => f (u H a z i)) (fun _ i => f (u H a z i))]
  simp

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {r a : ℝ}

def J (H : Family α) (r : ℝ) (b : α → ℝ) (i : α) :=
  r * ∑ᵂ e ∈ star H i, ∑ j ∈ e, b j

lemma J_exchange (h : UniformOn 3 S H) (r : ℝ) (b c : α → ℝ) :
    ∑ i ∈ S, b i*J H r c i = r*∑ᵂ e ∈ H, (∑ i ∈ e, b i)*(∑ j ∈ e, c j) := by
  rw [← incidence h (fun i e => b i*(∑ j ∈ e, c j)) |>.trans
    (econgr fun e _ => (sum_mul e b _).symm)]
  unfold J
  simp_rw [mul_left_comm _ r, ← mule, ← mul_sum]

lemma J_symm (h : UniformOn 3 S H) (r : ℝ) (b c : α → ℝ) :
    ∑ i ∈ S, b i*J H r c i = ∑ i ∈ S, c i*J H r b i := by
  rw [J_exchange h,J_exchange h]
  exact congrArg (r*·) (econgr fun _ _ => mul_comm _ _)

lemma J_const (h : UniformOn 3 S H) (r : ℝ) (i : α) :
    J H r (fun _ => 1) i = 3*y H r i := by
  have hc (e) (he : e ∈ star H i) : (∑ _j ∈ e, (1:ℝ)) = 3 := by
    simp [(h e (mem_star.mp he).1).2]
  rw [J,econgr hc,econst]
  unfold y degree star
  ring

lemma J_sum (h : UniformOn 3 S H) (r : ℝ) (b : α → ℝ) :
    ∑ i ∈ S, J H r b i = 3*∑ i ∈ S, y H r i*b i := by
  have hh := J_symm h r (fun _ => 1) b
  simp_rw [one_mul,J_const h] at hh
  rw [hh,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma J_nn (hr : 0 ≤ r) {b : α → ℝ} (hb : ∀ i, 0 ≤ b i) (H : Family α) (i : α) :
    0 ≤ J H r b i :=
  mul_nonneg hr (enn fun _ _ => sum_nonneg fun j _ => hb j)

lemma J_mono (hr : 0 ≤ r) {b c : α → ℝ} (hbc : ∀ i, b i ≤ c i) (H : Family α) (i : α) :
    J H r b i ≤ J H r c i :=
  mul_le_mul_of_nonneg_left (ele fun _ _ => sum_le_sum fun j _ => hbc j) hr

lemma C_J (hr : 0 ≤ r) {b c : α → ℝ} (hbc : ∀ i, b i ≤ c i) (hc : ∀ i, 0 ≤ c i)
    (H : Family α) (i : α) : C H r b i ≤ J H r c i := by
  apply mul_le_mul_of_nonneg_left _ hr
  apply ele
  intro e _
  exact (sum_le_sum fun j _ => hbc j).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => hc j))

lemma sum_sq {β : Type} (s : Finset β) (b : β → ℝ) :
    (∑ i ∈ s, b i)^2 ≤ s.card * ∑ i ∈ s, b i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) b

omit [DecidableEq α] in
lemma esq (H : Family α) (b : Finset α → ℝ) :
    (esum H b)^2 ≤ mass H * (∑ᵂ e ∈ H, b e^2) := by
  have h := ele (H := H) fun i _ => ele (H := H) fun j _ =>
    (show 2*b i*b j ≤ b i^2+b j^2 by linarith only [sq_nonneg (b i-b j)])
  simp_rw [eadd,econst,← mule,← emul,← mule] at h
  linarith only [h]

lemma J_sq (h : UniformOn 3 S H) (r : ℝ) (b : α → ℝ) (i : α) :
    J H r b i ^ 2 ≤ 3*y H r i*J H r (fun j => b j ^ 2) i := by
  have h₁ := esq (star H i) (fun e => ∑ j ∈ e, b j)
  have h₂ : (∑ᵂ e ∈ star H i, (∑ j ∈ e, b j)^2) ≤ 3*∑ᵂ e ∈ star H i, ∑ j ∈ e, b j^2 := by
    rw [mule]
    exact ele fun e he => by simpa [(h e (mem_star.mp he).1).2] using sum_sq e b
  have hb := h₁.trans (mul_le_mul_of_nonneg_left h₂ (mass_nn _))
  unfold J y degree
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg r)]

lemma J_pair (h : UniformOn 3 S H) (hr : 0 ≤ r) (b c d e : α → ℝ)
    (hp : ∀ i j, b i*c j ≤ d i + e j) :
    ∑ i ∈ S, b i*J H r c i ≤ 3*∑ i ∈ S, y H r i*(d i + e i) := by
  rw [J_exchange h, ← incidence_y h,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [mule]
  apply ele
  intro g hg
  rw [sum_mul_sum]
  apply (sum_le_sum (s := g) (fun i _ => sum_le_sum (s := g) fun j _ => hp i j)).trans_eq
  simp_rw [sum_add_distrib,sum_const,nsmul_eq_mul,(h g hg).2,Nat.cast_ofNat, ← mul_sum]
  ring

def m (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :=
  max (max 1 (y H (a^2) i)) |z i|
variable {z : α → ℝ}

lemma m_one (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) : 1 ≤ m H a z i :=
  (le_max_left _ _).trans (le_max_left _ _)
lemma m_nn (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) : 0 ≤ m H a z i :=
  zero_le_one.trans (m_one H a z i)
lemma m_y (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) : y H (a^2) i ≤ m H a z i :=
  (le_max_right _ _).trans (le_max_left _ _)
lemma m_z (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) : |z i| ≤ m H a z i :=
  le_max_right _ _

lemma m_u (ha : 0 < a) (ha' : a ≤ 1) (H : Family α) (z : α → ℝ) (i : α) :
    |u H a z i| ≤ 2*m H a z i := by
  have h₁ : |x H (a^2) i| ≤ m H a z i := by
    rw [x,abs_le]
    constructor <;> linarith [m_one H a z i,m_y H a z i,y_nn (sq_nonneg a) H i]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos ha,two_mul]
  exact add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) ha').trans (m_z _ _ _ _))

lemma m_pow (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :
    m H a z i^12 ≤ 1+y H (a^2) i ^ 12 + z i ^ 12 := by
  have hz : |z i|^12 = z i^12 := Even.pow_abs (by decide : Even 12) _
  have hy := y_nn (sq_nonneg a) H i
  unfold m
  rcases max_choice (max 1 (y H (a^2) i)) |z i| with h|h
  · rw [h]
    rcases max_choice 1 (y H (a^2) i) with h|h <;> rw [h] <;>
      linarith only [show 0 ≤ y H (a^2) i ^ 12 by positivity,show 0 ≤ z i ^ 12 by positivity]
  rw [h,hz]
  exact le_add_of_nonneg_left (by positivity)

lemma m_sum (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :
    ∑ i ∈ S, m H a z i^12 ≤ M S H a z :=
  sum_le_sum fun i _ => m_pow H a z i

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset

variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {r a : ℝ}

lemma finite_power {β : Type} {s : Finset β} {f : β → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (n : ℕ) :
    (∑ i ∈ s, f i)^(n+1) ≤ (s.card:ℝ)^n*∑ i ∈ s, f i^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
        f i^(n+1)*f j + f i*f j^(n+1) ≤ f i^(n+1+1) + f j^(n+1+1) := by
      rw [pow_succ _ (n+1),pow_succ _ (n+1)]
      rcases le_total (f i) (f j) with h|h
      · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ (hf i hi) h (n+1)))]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ (hf j hj) h (n+1)))]
    have he := sum_le_sum (s := s) fun i hi => sum_le_sum (s := s) (hh i hi)
    simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul] at he
    rw [pow_succ _ (n+1),pow_succ (s.card:ℝ) n]
    apply (mul_le_mul_of_nonneg_right ih (sum_nonneg hf)).trans
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [he]

omit [DecidableEq α] in
lemma epower {s : Family α} {f : Finset α → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (n : ℕ) :
    (∑ᵂ i ∈ s, f i)^(n+1) ≤ (mass s)^n*∑ᵂ i ∈ s, f i^(n+1) := by
  induction n with
  | zero => simp [esum]
  | succ n ih =>
    have hh (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
        f i^(n+1)*f j + f i*f j^(n+1) ≤ f i^(n+1+1) + f j^(n+1+1) := by
      rw [pow_succ _ (n+1),pow_succ _ (n+1)]
      rcases le_total (f i) (f j) with h|h
      · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ (hf i hi) h (n+1)))]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ (hf j hj) h (n+1)))]
    have he := ele (H := s) fun i hi => ele (H := s) (hh i hi)
    simp_rw [eadd,econst,← mule,← emul] at he
    rw [pow_succ _ (n+1),pow_succ (mass s) n]
    apply (mul_le_mul_of_nonneg_right ih (enn hf)).trans
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mass_nn _) _)
    linarith only [he]

lemma J_pow (h : UniformOn 3 S H) (hr : 0 ≤ r) {b : α → ℝ} (hb : ∀ i, 0 ≤ b i)
    (i : α) (n : ℕ) :
    J H r b i ^ (n+1) ≤ (3*y H r i)^n * J H r (fun j => b j ^ (n+1)) i := by
  have h₁ := epower (s := star H i) (f := fun e => ∑ j ∈ e, b j)
    (fun _ _ => sum_nonneg fun j _ => hb j) n
  have h₂ : (∑ᵂ e ∈ star H i, (∑ j ∈ e, b j)^(n+1)) ≤
      3^n*∑ᵂ e ∈ star H i, ∑ j ∈ e, b j^(n+1) := by
    rw [mule]
    exact ele fun e he => by
      simpa [(h e (mem_star.mp he).1).2] using
        finite_power (s := e) (f := b) (fun j _ => hb j) n
  have hb' := h₁.trans (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (mass_nn _) _))
  unfold J y degree star
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ r^(n+1))).trans_eq ?_
  unfold star
  simp only [mul_pow,pow_succ]
  ring

lemma product_powers {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : ℕ) :
    a^i*b^j ≤ a^(i+j)+b^(i+j) := by
  rw [pow_add,pow_add]
  rcases le_total a b with h|h
  · exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h _) (by positivity))
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h _) (by positivity)) (by positivity)

lemma J_moment (h : UniformOn 3 S H) {b : α → ℝ} (hr : 0 ≤ r)
    (hy : ∀ i, y H r i ≤ b i) (l k n : ℕ) :
    (∑ i ∈ S, b i^l*(J H r (fun j => b j^k) i)^(n+1)) ≤
      2*3^(n+1)*∑ i ∈ S, b i^(l+(k+1)*(n+1)) := by
  have hb (i) := (y_nn hr H i).trans (hy i)
  let N := l+n+k*(n+1)
  have hp : (∑ i ∈ S, b i^(l+n)*J H r (fun j => b j^(k*(n+1))) i) ≤
      3*∑ i ∈ S, y H r i*(b i^N + b i^N) :=
    J_pair h hr _ _ _ _ fun i j => product_powers (hb i) (hb j) _ _
  have he : l+(k+1)*(n+1) = N+1 := by unfold N; ring
  have hs : (∑ i ∈ S, y H r i*(b i^N + b i^N)) ≤ 2*∑ i ∈ S, b i^(N+1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have := hb i
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (hy i) (show 0 ≤ b i^N by positivity)]
  rw [he]
  refine le_trans (b := 3^n * (∑ i ∈ S, b i^(l+n)*J H r (fun j => b j^(k*(n+1))) i)) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    have h₁ := J_pow h hr (b := fun j => b j^k) (fun j => pow_nonneg (hb j) _) i n
    simp_rw [← pow_mul] at h₁
    have hi := hb i
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) (y_nn hr H i)) (mul_le_mul_of_nonneg_left
        (hy i) (by norm_num : (0:ℝ) ≤ 3)) n)
      (J_nn hr (b := fun j => b j^(k*(n+1))) (fun j => pow_nonneg (hb j) _) H i)
    refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) (pow_nonneg hi l)).trans_eq ?_
    rw [mul_pow,pow_add]
    ring
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (hp.trans
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3))) (show (0:ℝ) ≤ 3^n by positivity)]

lemma m_J (h : UniformOn 3 S H) (a : ℝ) (z : α → ℝ) (l k n : ℕ)
    (hn : l+(k+1)*(n+1) ≤ 12) :
    (∑ i ∈ S, m H a z i^l*(J H (a^2) (fun j => m H a z j^k) i)^(n+1)) ≤
      2*3^(n+1)*M S H a z := by
  apply (J_moment h (sq_nonneg a) (m_y H a z) l k n).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum fun i _ => pow_le_pow_right₀ (m_one H a z i) hn).trans (m_sum _ _ _ _)

lemma m_small (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) (n : ℕ) (hn : n ≤ 12) :
    ∑ i ∈ S, m H a z i^n ≤ M S H a z :=
  (sum_le_sum fun i _ => pow_le_pow_right₀ (m_one H a z i) hn).trans (m_sum _ _ _ _)

end Greedy.Triple
end
