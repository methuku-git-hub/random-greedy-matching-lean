module

public import Greedy.Bound
public import Greedy.Large

@[expose] public section

/-!
# The high moment and single-step estimates for triples
-/

/-! A higher moment used only to localize the probability estimate. -/
noncomputable section
namespace Greedy.Triple
open Real Finset

lemma power_rem {M z v : ℝ} (hm : 0 ≤ M) (hz : |z| ≤ M) (hv : |z-v| ≤ M) (n : ℕ) :
    |(z-v)^(n+2)-z^(n+2)+(n+2:ℕ)*z^(n+1)*v| ≤ ((n:ℝ)+2)^2*M^n*v^2 := by
  induction n with
  | zero =>
    rw [show (z-v)^(0+2)-z^(0+2)+(↑(0+2:ℕ):ℝ)*z^(0+1)*v = v^2 by norm_num; ring]
    norm_num [abs_of_nonneg (sq_nonneg v)]
    linarith [sq_nonneg v]
  | succ n ih =>
    let b := (z-v)^(n+2)-z^(n+2)+(n+2:ℕ)*z^(n+1)*v
    have he : (z-v)^(n+1+2)-z^(n+1+2)+(n+1+2:ℕ)*z^(n+1+1)*v =
        z*b - v*((z-v)^(n+2)-z^(n+2)) := by
      unfold b
      push_cast
      ring
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul hz ih (abs_nonneg _) hm
    have h₂ := abs_pow_sub_pow_le (z-v) z (n+2)
    rw [show z-v-z = -v by ring,abs_neg,show n+2-1=n+1 by omega] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (max_le hv hz) _) (by positivity))
    have h₄ := mul_le_mul_of_nonneg_left h₃ (abs_nonneg v)
    rw [← mul_assoc,← mul_assoc,← sq,sq_abs] at h₄
    refine (add_le_add h₁ h₄).trans ?_
    push_cast
    rw [pow_succ M n]
    linarith only [show 0 ≤ M*M^n*v^2 by positivity,show 0 ≤ (n:ℝ)*M*M^n*v^2 by positivity]

lemma big_rem {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 3) (z : ℝ) :
    (z-v)^32-z^32 ≤ -32*z^31*v + 10^24*(1+z^30)*v^2 := by
  let m := max 1 |z|
  have hm : 1 ≤ m := le_max_left _ _
  have hz : |z| ≤ m := le_max_right _ _
  have he : |z-v| ≤ 4*m := by linarith [abs_sub z v,abs_of_nonneg hv]
  have hp := (le_abs_self _).trans (power_rem (show 0 ≤ 4*m by linarith) (by linarith) he 30)
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd,mul_pow] at hp
  have hh : m^30 ≤ 1+z^30 := by
    rcases max_choice 1 |z| with h|h
    · unfold m; rw [h,one_pow]; exact le_add_of_nonneg_right (by positivity)
    unfold m; rw [h,Even.pow_abs (by decide : Even 30)]; linarith
  linarith only [hp,mul_le_mul_of_nonneg_right hh (sq_nonneg v),sq_nonneg v,
    show 0 ≤ z^30*v^2 by positivity]

lemma big_split (z b : ℝ) (hb : 0 ≤ b) :
    (3*10^24)*(1+z^30)*b ≤ 2*z^32+(10^43)^10*(1+b^16) := by
  have h : (3*10^24)*z^30*b ≤ z^32+(10^42)^10*b^16 := by
    rcases le_total ((3*10^24)*b) (z^2) with h|h
    · linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ z^30 by positivity), show 0 ≤ b^16 by positivity]
    have hi := pow_le_pow_left₀ (sq_nonneg z) h 15
    linarith only [mul_le_mul_of_nonneg_right hi hb,show 0 ≤ b^16 by positivity,show 0 ≤ z^32 by positivity]
  have hb' : b ≤ 1+b^16 := by
    rcases le_total b 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_of_le zero_le_one (by simpa using pow_le_pow_right₀ h (show 1 ≤ 16 by decide))
  linarith only [h,hb',show 0 ≤ b^16 by positivity,show 0 ≤ z^32 by positivity]

lemma big_absorb {y : ℝ} (hy : 0 ≤ y) :
    (66-y)*y^32+(10^44)^10*y^32 ≤ ((10^45)^10:ℝ)^33 := by
  rcases le_total y ((10^45)^10) with h|h
  · linarith only [pow_le_pow_left₀ hy h 32,show 0 ≤ y^33 by positivity]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ y^32 by positivity),
    show 0 ≤ y^32 by positivity]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {a : ℝ} {z : α → ℝ}

def highM : Obs α := fun S H a z => ∑ i ∈ S, (1 + y H (a^2) i ^ 32 + z i ^ 32)
lemma m_big (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :
    m H a z i^32 ≤ 1+y H (a^2) i ^ 32 + z i ^ 32 := by
  have hz : |z i|^32 = z i^32 := Even.pow_abs (by decide : Even 32) _
  have hy := y_nn (sq_nonneg a) H i
  unfold m
  rcases max_choice (max 1 (y H (a^2) i)) |z i| with h|h
  · rw [h]
    rcases max_choice 1 (y H (a^2) i) with h|h <;> rw [h] <;>
      linarith only [show 0 ≤ y H (a^2) i ^ 32 by positivity,show 0 ≤ z i ^ 32 by positivity]
  rw [h,hz]
  exact le_add_of_nonneg_left (by positivity)

lemma m_big_sum (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :
    ∑ i ∈ S, m H a z i^32 ≤ highM S H a z :=
  sum_le_sum fun i _ => m_big H a z i

lemma B_sixteen (hl : PairBound H) (h : UniformOn 3 S H) (a : ℝ) :
    ∑ i ∈ S, B H (a^2) i ^ 16 ≤ 86093442 * ∑ i ∈ S, y H (a^2) i ^ 32 := by
  refine (sum_le_sum fun i _ => pow_le_pow_left₀ (B_nn H a i) (B_le hl a i) 16).trans ?_
  rw [show (86093442:ℝ) = 2*3^16 by norm_num]
  simpa using J_moment h (sq_nonneg a) (b := y H (a^2)) (fun _ => le_rfl) 0 1 15

def dhighM (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :=
  64*y H (a^2) i ^32 + 32*z i ^ 31 * (B H (a^2) i / a - z i)

lemma highM_D (S : Finset α) (H : Family α) (c : α → ℝ) (t : ℝ) :
    HasDerivAt (fun s => highM S H (exp s) (noise H c s)) (∑ i ∈ S, dhighM H (exp t) (noise H c t) i) t := by
  unfold highM
  apply HasDerivAt.fun_sum (A := fun i s => 1+y H (exp s ^ 2) i ^ 32 + noise H c s i ^ 32)
  intro i _
  unfold dhighM
  convert (((y_D H t i).fun_pow 32).const_add 1).fun_add ((noise_D H c t i).fun_pow 32) using 1
  norm_num
  ring

lemma highM_jumps (hl : PairBound H) (h : UniformOn 3 S H) (ha : 0 < a) (ha' : a ≤ 1)
    (z : α → ℝ) (i : α) :
    a^2 * (∑ᵂ g ∈ miss H i, ((1 + y (after H g) (a^2) i^32 + post H a z g i^32)
        -(1 + y H (a^2) i^32 + z i^32))) ≤
      -32*z i^31*(B H (a^2) i / a) + (2*z i^32 + (10^43)^10*(1+B H (a^2) i^16)) := by
  have hj (g) (hg : g ∈ miss H i) :
      (1 + y (after H g) (a^2) i^32 + post H a z g i^32) -(1 + y H (a^2) i^32 + z i^32) ≤
      (-32*z i^31/a)*loss H (a^2) i g + (3*10^24)*(1+z i^30)*loss H (a^2) i g := by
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
    have hy := pow_le_pow_left₀ (y_nn (sq_nonneg a) (after H g) i) (sub_nonneg.mp hn) 32
    rw [post, div_mul_eq_mul_div]
    have hrem := big_rem hv hv' (z i)
    rw [← mul_div_assoc] at hrem
    linarith only [hy,hrem,mul_le_mul_of_nonneg_left hv₂
      (show 0 ≤ 10^24*(1+z i^30) by positivity)]
  refine (mul_le_mul_of_nonneg_left (ele hj) (sq_nonneg a)).trans ?_
  rw [eadd,← mule,← mule,mul_add, mul_left_comm (a^2),mul_left_comm (a^2)]
  change _ * B H (a^2) i + _ * B H (a^2) i ≤ _
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact add_le_add le_rfl (big_split _ _ (B_nn _ _ _))

def Cbig : ℝ := ((10^45)^10)^33+(10^43)^10+2

lemma drift_highM (hl : PairBound H) (h : UniformOn 3 S H) (c : α → ℝ) {t : ℝ} (ht : t ≤ 0) :
    Drift S H c t highM (-highM S H (exp t) (noise H c t) + Cbig*S.card) := by
  refine ⟨_, highM_D S H c t, ?_⟩
  let a := exp t
  let z := noise H c t
  let b := fun i => 1+y H (a^2) i^32+z i^32
  let p := fun g i => 1+y (after H g) (a^2) i^32+post H a z g i^32
  let L := fun i => -y H (a^2) i*b i + a^2*(∑ᵂ g ∈ miss H i, (p g i-b i))
  have hh (i) : b i + dhighM H a z i + L i ≤
      -b i + Cbig + (10^43)^10*(B H (a^2) i ^ 16-86093442*y H (a^2) i ^ 32) := by
    have hj := highM_jumps hl h (exp_pos t) (exp_le_one_iff.mpr ht) z i
    have hy := y_nn (sq_nonneg a) H i
    change a^2*(∑ᵂ g ∈ miss H i, (p g i-b i)) ≤
      -32*z i^31*(B H (a^2) i / a) + (2*z i^32 + (10^43)^10*(1+B H (a^2) i^16)) at hj
    unfold L dhighM b Cbig
    unfold b at hj
    simp only [div_eq_mul_inv] at hj ⊢
    linarith only [hj,big_absorb hy,hy,show 0 ≤ y H (a^2) i^32 by positivity,
      show 0 ≤ z i^32 by positivity,mul_nonneg hy (show 0 ≤ z i^32 by positivity)]
  have hj := sum_le_sum (s := S) fun i _ => hh i
  have hf : flux highM S H a z = ∑ i ∈ S, L i := bracket H S _ b p
  change (∑ i ∈ S,b i) + (∑ i ∈ S, dhighM H a z i) + flux highM S H a z ≤ -(∑ i ∈ S,b i) + Cbig*S.card
  rw [hf]
  simp only [sum_add_distrib,sum_neg_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib] at hj
  linarith only [hj,B_sixteen hl h a]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {H : Family α} {S g : Finset α}
  {r a p b : ℝ} {z : α → ℝ}

lemma loss_total (h : UniformOn 3 S H) (hr : 0 ≤ r)
    (hy : ∀ i ∈ S, y H r i ≤ b) (hg : g ∈ H) :
    ∑ i ∈ S, loss H r i g ≤ 9*b := by
  simp_rw [loss_edges]
  rw [← mul_sum,incidence h (fun _ e => hit g e)]
  have he (e) (he : e ∈ H) : (∑ _i ∈ e, hit g e) = 3*hit g e := by
    rw [sum_const,nsmul_eq_mul,(h e he).2,Nat.cast_ofNat]
  rw [econgr he,← mule,mul_left_comm]
  have hh := (kill_ub hr H g).trans (sum_le_sum (s := g) (fun i hi => hy i ((h _ hg).1 hi)))
  rw [sum_const,nsmul_eq_mul,(h _ hg).2,Nat.cast_ofNat] at hh
  unfold kill at hh
  have heq : hit g = fun e => hit e g := by funext e; unfold hit; simp only [disjoint_comm]
  rw [heq]
  linarith only [hh]

lemma C_abs (h : UniformOn 3 S H) (hr : 0 ≤ r) {z : α → ℝ}
    (hz : ∀ i ∈ S, |z i| ≤ b) (i : α) :
    |C H r z i| ≤ 2*b*y H r i := by
  have hh (e) (he : e ∈ star H i) : |∑ j ∈ e.erase i, z j| ≤ 2*b := by
    obtain ⟨he,hi⟩ := mem_star.mp he
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := e.erase i)
      (fun j hj => hz j ((h _ he).1 (mem_of_mem_erase hj)))).trans_eq ?_)
    simp [card_erase_of_mem hi,(h e he).2]
  rw [C,abs_mul,abs_of_nonneg hr]
  refine (mul_le_mul_of_nonneg_left ((eabs _ _).trans (ele hh)) hr).trans_eq ?_
  rw [econst,y,degree]; ring

lemma lost_abs (h : UniformOn 3 S H) (hr : 0 ≤ r) (hz : ∀ i ∈ S, |z i| ≤ b) (i : α) :
    |C H r z i-C (after H g) r z i| ≤ 2*b*loss H r i g := by
  rw [C_lost,abs_mul,abs_of_nonneg hr,loss_edges,mul_left_comm (2*b),mule (star H i) _ (2*b)]
  apply mul_le_mul_of_nonneg_left _ hr
  apply (eabs _ _).trans
  apply ele
  intro e he
  obtain ⟨he,hi⟩ := mem_star.mp he
  rw [abs_mul,abs_of_nonneg (hit_nn g e),mul_comm (2*b)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (s := e.erase i) fun j hj => hz j ((h _ he).1 (mem_of_mem_erase hj))).trans_eq ?_))
      (hit_nn g e)
  simp [card_erase_of_mem hi,(h e he).2]

omit [Weights α] in
lemma sum_diff (hg : g ⊆ S) (hc : g.card = 3) {u v : α → ℝ}
    (h : ∀ i ∈ S, |v i| ≤ b) :
    |(∑ i ∈ S \ g, u i) - ∑ i ∈ S, v i| ≤ (∑ i ∈ S, |u i-v i|) + 3*b := by
  rw [← sum_sdiff hg (f := v),← sub_sub,← sum_sub_distrib]
  refine (abs_sub _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => abs_nonneg _)))
    ((abs_sum_le_sum_abs _ _).trans ?_))
  simpa [hc] using (sum_le_sum (s := g) fun i hi => h i (hg hi))

lemma L_all (ha : 0 < a) (hp : a⁻¹ ≤ p) (H : Family α) (g : Finset α) (i : α) :
    L H a g i ≤ p*loss H (a^2) i g := by
  unfold L
  have hh := loss_nn (sq_nonneg a) H i g
  split
  · exact mul_nonneg ((inv_pos.mpr ha).le.trans hp) hh
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right hp hh

lemma delta_total (h : UniformOn 3 S H) (ha : 0 < a) (hp : a⁻¹ ≤ p)
    (hp' : 1 ≤ p) (hb : 1 ≤ b) (hm : ∀ i ∈ S, m H a z i ≤ b) (hg : g ∈ H) :
    ∑ i ∈ S, |delta H a z g i| ≤ 36*p*b^2 := by
  let r := a^2
  have hr := sq_nonneg a
  have hy (i) (hi : i ∈ S) := (m_y H a z i).trans (hm i hi)
  have hz (i) (hi : i ∈ S) := (m_z H a z i).trans (hm i hi)
  have hu : UniformOn 3 S (after H g) := fun e he => h e (mem_filter.mp he).1
  have hi (i : α) (_ : i ∈ S) :
      |delta H a z g i| ≤ 2*b*loss H r i g + C (after H g) r (L H a g) i := by
    rw [delta,post_C,sub_right_comm,← neg_sub (C H _ _ _) (C (after H g) _ _ _)]
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_of_nonneg (C_nn hr (L_nn H ha g) _ _)]
    exact add_le_add (lost_abs h hr hz i) le_rfl
  have hh := sum_le_sum hi
  rw [sum_add_distrib,← mul_sum,sum_C hu (q := 2) (by norm_num)] at hh
  have h₁ := sum_le_sum (s := S) fun i hi =>
    mul_le_mul ((sub_nonneg.mp (loss_nn hr H i g)).trans (hy i hi)) (L_all ha hp H g i)
      (L_nn H ha g i) (zero_le_one.trans hb)
  rw [← mul_sum,← mul_sum] at h₁
  have h₂ := loss_total h hr hy hg
  unfold r at hh
  linarith only [hh,h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ p*b by nlinarith),
    mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hb),
    mul_le_mul_of_nonneg_right hp' (sq_nonneg b)]

lemma A_change (h : UniformOn 3 S H) (ha : 0 < a) (hp : a⁻¹ ≤ p)
    (hp' : 1 ≤ p) (hb : 1 ≤ b) (hm : ∀ i ∈ S, m H a z i ≤ b) (hg : g ∈ H) :
    |A (S \ g) (after H g) a (post H a z g) - A S H a z| ≤ 300*(p*b)^4 := by
  have hb' := zero_le_one.trans hb
  have hp₀ := zero_le_one.trans hp'
  have hr := sq_nonneg a
  have hy (i) (hi : i ∈ S) := (m_y H a z i).trans (hm i hi)
  have hz (i) (hi : i ∈ S) := (m_z H a z i).trans (hm i hi)
  have hc (i) (hi : i ∈ S) : |C H (a^2) z i| ≤ 2*b^2 :=
    (C_abs h hr hz i).trans (by linarith only [mul_le_mul_of_nonneg_left (hy i hi) hb'])
  have hu : UniformOn 3 S (after H g) := fun e he => h e (mem_filter.mp he).1
  have hn (i) (hi : i ∈ S) : |post H a z g i| ≤ 2*p*b := by
    apply (abs_sub _ _).trans
    rw [div_eq_inv_mul,abs_of_nonneg (mul_nonneg (inv_pos.mpr ha).le (loss_nn hr H i g))]
    have hl : loss H (a^2) i g ≤ b := (sub_le_self _ (y_nn hr _ _)).trans (hy i hi)
    linarith only [hz i hi,mul_le_mul hp hl (loss_nn hr _ _ _) hp₀,mul_le_mul_of_nonneg_right hp' hb']
  have he (i) (hi : i ∈ S) : |C (after H g) (a^2) (post H a z g) i ^2 - C H (a^2) z i^2| ≤
      (6*p*b^2)*|delta H a z g i| := by
    have hx := (sub_nonneg.mp (loss_nn hr H i g)).trans (hy i hi)
    rw [sq_sub_sq,abs_mul,delta]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (abs_add_le _ _).trans
    refine (add_le_add ((C_abs hu hr hn i).trans (mul_le_mul_of_nonneg_left hx (by positivity))) (hc i hi)).trans ?_
    linarith only [
      mul_le_mul_of_nonneg_right hp' (sq_nonneg b)]
  have hd := sum_le_sum he
  rw [← mul_sum] at hd
  have hv (i) (hi : i ∈ S) : |C H (a^2) z i^2| ≤ 4*b^4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hc i hi) 2).trans_eq (by ring)
  refine (sum_diff (h _ hg).1 (h _ hg).2 hv).trans ?_
  have ht := mul_le_mul_of_nonneg_left (delta_total h ha hp hp' hb hm hg)
    (show 0 ≤ 6*p*b^2 by positivity)
  linarith only [hd,ht,mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 4) hp') (show 0 ≤ b^4 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp' (show 2 ≤ 4 by decide)) (show 0 ≤ b^4 by positivity),
    show 0 ≤ (p*b)^4 by positivity]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {H : Family α} {S g : Finset α}
  {r a p b : ℝ} {z : α → ℝ}

lemma G_change (h : UniformOn 3 S H) (hl : PairBound H) (hr : 0 ≤ r)
    (hb : 1 ≤ b) (hy : ∀ i ∈ S, y H r i ≤ b) (hg : g ∈ H) :
    |G (S \ g) (after H g) r - G S H r| ≤ 300*b^3 := by
  rw [G_after,abs_sub_comm,G,G,← mul_sub,abs_mul,abs_of_nonneg hr,← sum_sub_distrib]
  let P := paths S H r
  let d := fun i => loss H r i g
  have h₁ (i : α) (_ : i ∈ S) (j : α) (_ : j ∈ S) :
      |P i j ^2 - paths S (after H g) r i j ^2| ≤
      4*(P i j*d i) + 4*(P j i*d j) := by
    have hp : 0 ≤ P i j := paths_nn hr _ _ _ _
    obtain ⟨h₀,hh⟩ := paths_loss h hl hr g i j
    have he : P j i = P i j := paths_symm _ _ _ _ _
    rw [he,sq_sub_sq,abs_of_nonneg (mul_nonneg (add_nonneg hp (paths_nn hr _ _ _ _)) h₀)]
    have hu : P i j + paths S (after H g) r i j ≤ 2*P i j := by
      unfold P; linarith only [h₀]
    exact (mul_le_mul hu hh h₀ (by positivity)).trans_eq (by unfold d; ring)
  have hh (i) (hi : i ∈ S) : r*(∑ j ∈ S, P i j*d i) ≤ 4*b^2*d i := by
    rw [← sum_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (loss_nn hr _ _ _)
    rw [show r*(∑ j ∈ S,P i j) = 2*C H r (y H r) i from paths_sum h r i]
    have hc := C_abs h hr (fun j hj => (abs_of_nonneg (y_nn hr H j)).le.trans (hy j hj)) i
    linarith only [hc,le_abs_self (C H r (y H r) i),mul_le_mul_of_nonneg_left (hy i hi)
      (zero_le_one.trans hb)]
  have hx := sum_le_sum hh
  rw [← mul_sum,← mul_sum] at hx
  have ht := mul_le_mul_of_nonneg_left (loss_total h hr hy hg) (show 0 ≤ 4*b^2 by positivity)
  have hu := sum_le_sum (s := S) fun i hi =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (h₁ i hi))
  simp_rw [sum_add_distrib,← mul_sum] at hu
  rw [sum_comm (f := fun i j => P j i*d j)] at hu
  simp_rw [← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hu) hr).trans ?_
  unfold d at hx ⊢
  linarith only [hx,ht,pow_nonneg (zero_le_one.trans hb) 3]

def atom (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) := 1+y H (a^2) i^12+z i^12

lemma atom_jump {y d w z : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d) (hdy : d ≤ y)
    (hz : |z| ≤ b) (hy' : y ≤ b) (hp : 1 ≤ p) (hw : 0 ≤ w) (hw' : w ≤ p*d) :
    |(1+(y-d)^12+(z-w)^12)-(1+y^12+z^12)| ≤ 50000*(p*b)^11*(p*d) := by
  have hb := hy.trans hy'
  have hp' := zero_le_one.trans hp
  have hh : b ≤ p*b := le_mul_of_one_le_left hb hp
  have hd' := le_mul_of_one_le_left hd hp
  have h₁ : |y-d| ≤ 2*(p*b) := by rw [abs_of_nonneg (sub_nonneg.mpr hdy)]; linarith
  have h₂ : |z-w| ≤ 2*(p*b) := by linarith [abs_sub z w,abs_of_nonneg hw,mul_le_mul_of_nonneg_left (hdy.trans hy') hp']
  have hb' (x v : ℝ) (h : |x| ≤ b) (hv : 0 ≤ v) (hv' : v ≤ p*d) (hx : |x-v| ≤ 2*(p*b)) :
      |(x-v)^12-x^12| ≤ 25000*(p*b)^11*(p*d) := by
    have hl := abs_pow_sub_pow_le (x-v) x 12
    rw [show x-v-x = -v by ring,abs_neg,abs_of_nonneg hv] at hl
    refine hl.trans ?_
    have hm : max |x-v| |x| ≤ 2*(p*b) := max_le hx (by linarith)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (by positivity)).trans ?_
    norm_num
    linarith only [show 0 ≤ (p*b)^11*(p*d) by positivity]
  rw [add_sub_add_comm,add_sub_add_left_eq_sub]
  exact (abs_add_le _ _).trans ((add_le_add
    (hb' y d (by rwa [abs_of_nonneg hy]) hd hd' h₁) (hb' z w hz hw hw' h₂)).trans_eq (by ring))

lemma M_change (h : UniformOn 3 S H) (ha : 0 < a) (hp : a⁻¹ ≤ p) (hp' : 1 ≤ p)
    (hb : 1 ≤ b) (hm : ∀ i ∈ S, m H a z i ≤ b) (hg : g ∈ H) :
    |M (S \ g) (after H g) a (post H a z g) - M S H a z| ≤ 500000*(p*b)^12 := by
  have h₀ := zero_le_one.trans hb
  have h₀' := zero_le_one.trans hp'
  have hr := sq_nonneg a
  have hy (i) (hi : i ∈ S) := (m_y H a z i).trans (hm i hi)
  have hz (i) (hi : i ∈ S) := (m_z H a z i).trans (hm i hi)
  have hh (i) (hi : i ∈ S) : |atom H a z i| ≤ 3*b^12 := by
    have hn := y_nn hr H i
    unfold atom
    rw [abs_of_nonneg (by positivity)]
    have he := pow_le_pow_left₀ (abs_nonneg _) (hz i hi) 12
    rw [Even.pow_abs (by decide : Even 12)] at he
    linarith only [he,pow_le_pow_left₀ hn (hy i hi) 12,one_le_pow₀ (n := 12) hb]
  have hx (i) (hi : i ∈ S) :
      |atom (after H g) a (post H a z g) i - atom H a z i| ≤
        50000*(p*b)^11*(p*loss H (a^2) i g) := by
    have hd := loss_nn hr H i g
    have he := atom_jump (y_nn hr H i) hd (sub_le_self _ (y_nn hr _ _))
      (hz i hi) (hy i hi) hp' (div_nonneg hd ha.le)
      (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hp hd)
    simpa only [atom,post,loss,sub_sub_cancel] using he
  refine (sum_diff (h g hg).1 (h g hg).2 hh).trans ?_
  have he := sum_le_sum hx
  rw [← mul_sum,← mul_sum] at he
  have ht := mul_le_mul_of_nonneg_left (loss_total h hr hy hg)
    (show 0 ≤ 50000*(p*b)^11*p by positivity)
  unfold atom at he ⊢
  linarith only [he,ht,pow_le_pow_left₀ h₀ (le_mul_of_one_le_left h₀ hp') 12,show 0 ≤ b^12 by positivity]

lemma V_change (h : UniformOn 3 S H) (ha : 0 < a) (ha' : a ≤ 1) (hp : a⁻¹ ≤ p)
    (hb : 1 ≤ b) (hm : ∀ i ∈ S, m H a z i ≤ b) (hg : g ∈ H) :
    |V (S \ g) (after H g) a (post H a z g) - V S H a z| ≤ 60*(p*b)^2 := by
  rw [V,V,post_u H ha,← sub_div,abs_div,abs_of_nonneg (sq_nonneg a),div_eq_mul_inv,← inv_pow]
  have hh (i) (hi : i ∈ S) : |f (u H a z i)| ≤ 20*b^2 := by
    rw [abs_of_nonneg (f_nn _)]
    have hu := pow_le_pow_left₀ (abs_nonneg _) ((m_u ha ha' H z i).trans
      (mul_le_mul_of_nonneg_left (hm i hi) (by norm_num))) 2
    rw [sq_abs] at hu
    linarith only [hu,f_hi (u H a z i)]
  have he := sum_diff (u := fun i => f (u H a z i)) (h g hg).1 (h g hg).2 hh
  simp only [sub_self,abs_zero,sum_const_zero,zero_add] at he
  exact (mul_le_mul he (pow_le_pow_left₀ (by positivity) hp 2) (by positivity)
    (by positivity)).trans_eq (by ring)

end Greedy.Triple
end
