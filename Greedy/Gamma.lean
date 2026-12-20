module

public import Greedy.Energy
public import Greedy.Paths

@[expose] public section

/-!
# The fourth trace moment via pairs of two-step walks
-/

noncomputable section
namespace Greedy.Triple
open Finset
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {a r : ℝ}

lemma paths_row (h : UniformOn 3 S H) (hr : 0 ≤ r) (i : α) :
    r*∑ j ∈ S, paths S H r i j ≤ 2*J H r (y H r) i := by
  rw [paths_sum h]
  exact mul_le_mul_of_nonneg_left (C_J hr (fun _ => le_rfl) (y_nn hr H) H i) (by norm_num)

lemma Cauchy_x (S : Finset α) (H : Family α) (ha : 0 < a) (z b : α → ℝ) :
    (∑ i ∈ S, |x H (a^2) i| * b i) ≤
      a*(V S H a z+M S H a z+∑ i ∈ S, b i^2) := by
  have hh (i) : 2*a*(|x H (a^2) i| * b i) ≤ x H (a^2) i^2+a^2*b i^2 := by
    linarith only [sq_nonneg (|x H (a^2) i|-a*b i),sq_abs (x H (a^2) i)]
  have hs := sum_le_sum (s := S) fun i _ => hh i
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hs
  have hx := Xm S H ha z
  unfold X at hx
  apply le_of_mul_le_mul_left _ ha
  linarith only [hx,hs,mul_nonneg (sq_nonneg a)
    (sum_nonneg (s := S) (f := fun i => b i^2) (fun _ _ => sq_nonneg _))]

lemma bad_row (h : UniformOn 3 S H) (hl : PairBound H) (hr : 0 ≤ r) (i : α) :
    r * ∑ j ∈ S, bad S H r i j ≤
      r * (∑ᵂ e ∈ star H i, 2*(∑ v ∈ e, y H r v)*err H r e) + 6*r*y H r i := by
  unfold bad walk
  rw [← mul_sum,sum_comm]
  have hb (v) (_ : v ∈ S) :
      r * (∑ j ∈ S, ∑ᵂ e ∈ link H i v, ∑ᵂ f ∈ link H j v, fine H r e f) ≤
      ∑ᵂ e ∈ link H i v, (2*y H r v*err H r e+3*r) := by
    rw [vecomm,mule]
    exact ele fun e he => fine_sum h hl hr (link_iff.mp he).1.1 v
  rw [mul_sum S _ r]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hb) hr).trans ?_
  rw [links h i (fun v e => 2*y H r v*err H r e+3*r)]
  have he (e) (he : e ∈ star H i) : (∑ v ∈ e.erase i, (2*y H r v*err H r e+3*r)) ≤
      2*(∑ v ∈ e, y H r v)*err H r e+6*r := by
    obtain ⟨he,hi⟩ := mem_star.mp he
    have hc : ((e.erase i).card:ℝ) = 2 := by simp [card_erase_of_mem hi,(h _ he).2]
    rw [sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,hc,sum_erase_eq_sub hi]
    linarith only [mul_nonneg (y_nn hr H i) (err_nn H r e)]
  apply (mul_le_mul_of_nonneg_left (ele he) hr).trans_eq
  rw [eadd,econst]
  unfold y degree star
  ring

lemma bad_total (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (ha' : a ≤ 1) (z : α → ℝ) :
    a^2*(∑ i ∈ S, ∑ j ∈ S, paths S H (a^2) i j * bad S H (a^2) i j) ≤
      300*a*(V S H a z+M S H a z) := by
  let r := a^2
  let Y := y H r
  let b := fun e : Finset α => 2*(∑ v ∈ e,Y v)*err H r e
  have hr : 0 ≤ r := sq_nonneg a
  have hi (i) : r * (∑ j ∈ S, paths S H r i j * bad S H r i j) ≤
      r*(∑ᵂ e ∈ star H i, 2*Y i*b e)+12*r*Y i^2 := by
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (paths_le h hl hr i j) (bad_nn hr S H i j)) hr).trans
    rw [← mul_sum, mul_left_comm r, ← mule]
    refine (mul_le_mul_of_nonneg_left (bad_row h hl hr i)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (y_nn hr H i))).trans_eq ?_
    change 2*Y i*(r*(∑ᵂ e ∈ star H i, b e)+6*r*Y i) = _
    ring
  have hh := sum_le_sum (s := S) fun i _ => hi i
  rw [← mul_sum,sum_add_distrib,← mul_sum,incidence h,← mul_sum] at hh
  let m₂ := fun i => m H a z i ^ 2
  have he (e) (he : e ∈ H) : (∑ i ∈ e, 2*Y i*b e) ≤
      12*(err H r e * ∑ i ∈ e, m₂ i) := by
    have hx := sum_sq e Y
    rw [(h e he).2,Nat.cast_ofNat] at hx
    have hy : (∑ i ∈ e, Y i^2) ≤ ∑ i ∈ e, m₂ i :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (y_nn hr H i) (m_y H a z i) _
    rw [← sum_mul,← mul_sum]
    unfold b
    linarith only [mul_le_mul_of_nonneg_right
      (hx.trans (mul_le_mul_of_nonneg_left hy (by norm_num))) (err_nn H r e)]
  have hu := ele he
  rw [← mule] at hu
  have hj := Cauchy_x S H ha z (J H r m₂)
  rw [J_exchange h] at hj
  change r*(∑ᵂ e ∈ H, err H r e * ∑ i ∈ e, m₂ i) ≤ _ at hj
  have hj' : ∑ i ∈ S, J H r m₂ i ^ 2 ≤ 18*M S H a z := by
    simpa [m₂,r,show (2:ℝ)*3^2=18 by norm_num] using m_J h a z 0 2 1 (by decide)
  have hy : (∑ i ∈ S, Y i^2) ≤ M S H a z := by
    refine le_trans ?_ (m_small S H a z 2 (by decide))
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (y_nn hr H i) (m_y H a z i) _
  have hra : r ≤ a := by unfold r; linarith [mul_le_mul_of_nonneg_left ha' ha.le]
  have hm := M_nn S H a z
  have hv := V_nn S H a z
  change r*(∑ i ∈ S, ∑ j ∈ S, paths S H r i j * bad S H r i j) ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_left hu hr,hj,mul_le_mul_of_nonneg_left hj' ha.le,
    mul_le_mul_of_nonneg_left hy hr,mul_le_mul_of_nonneg_right hra hm,
    mul_nonneg ha.le hm,mul_nonneg ha.le hv]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {a r : ℝ}

def pJump (S : Finset α) (H : Family α) (r : ℝ) (i j : α) :=
  r*∑ᵂ g ∈ H, (paths S (after H g) r i j ^ 2 - paths S H r i j ^ 2)

lemma pair_step (h : UniformOn 3 S H) (hl : PairBound H) (hr : 0 ≤ r)
    (i j : α) {g} (hg : g ∈ H) :
    paths S (after H g) r i j ^ 2 - paths S H r i j ^ 2 ≤
    (12*r-2*paths S H r i j)*(paths S H r i j-paths S (after H g) r i j) +
      (ind g i+ind g j)*paths S H r i j ^2 := by
  obtain ⟨h₀,h₁⟩ := paths_loss h hl hr g i j
  have hp := paths_nn hr S H i j
  by_cases hi : i ∈ g
  · rw [paths_dead S H r hi,ind,ite_eq_left hi,ind]
    split <;> linarith only [mul_nonneg hr hp, sq_nonneg (paths S H r i j)]
  by_cases hj : j ∈ g
  · rw [paths_symm S (after H g),paths_dead S H r hj,ind,ite_eq_right hi,ind,ite_eq_left hj]
    linarith only [mul_nonneg hr hp]
  rw [ind,ite_eq_right hi,ind,ite_eq_right hj]
  have hb (v) (hv : v ∉ g) : loss H r v g ≤ 3*r := by
    simpa only [(h _ hg).2,Nat.cast_ofNat] using loss_le hl (mem_miss.mpr ⟨hg,hv⟩) hr
  have h₂ : paths S H r i j-paths S (after H g) r i j ≤ 12*r := by
    linarith only [h₁,hb i hi,hb j hj]
  linarith only [mul_le_mul_of_nonneg_right h₂ h₀]

lemma pair_drift (h : UniformOn 3 S H) (hl : PairBound H) (hr : 0 ≤ r) (i j : α) :
    7*paths S H r i j ^2 + pJump S H r i j ≤
    -paths S H r i j ^2 + 72*r*paths S H r i j ^2 + 60*r*paths S H r i j +
    (|x H r i| + |x H r j|) *paths S H r i j ^2 +
    2*paths S H r i j*(bad S H r i j+bad S H r j i) := by
  let P := paths S H r i j
  have hp : 0 ≤ P := paths_nn hr _ _ _ _
  have h₀ := add_nonneg (bad_nn hr S H i j) (bad_nn hr S H j i)
  have h₁ := mul_nonneg hp h₀
  have h₂ := mul_nonneg (add_nonneg (abs_nonneg (x H r i)) (abs_nonneg (x H r j))) (sq_nonneg P)
  have h₃ := mul_nonneg hr (sq_nonneg P)
  have h₄ := mul_nonneg hr hp
  rcases le_total P (6*r) with hP|hP
  · have hn : pJump S H r i j ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hr
      apply sum_nonpos
      intro g _
      apply mul_nonpos_of_nonneg_of_nonpos (wt_nn g)
      exact sub_nonpos.mpr (pow_le_pow_left₀ (paths_nn hr _ _ _ _)
        (sub_nonneg.mp (paths_loss h hl hr g i j).1) _)
    linarith only [h₁,h₂,h₃,h₄,hn,mul_le_mul_of_nonneg_right hP hp]
  have hj : pJump S H r i j ≤ (12*r-2*P)*lost S H r i j + (y H r i+y H r j)*P^2 := by
    apply (mul_le_mul_of_nonneg_left (ele fun _ hg => pair_step h hl hr i j hg) hr).trans_eq
    rw [eadd,← mule,← emul,eadd]
    rw [← ind_rate H r i,← ind_rate H r j,lost]
    unfold P
    ring
  have hlb := mul_le_mul_of_nonpos_left (lost_lb h hl hr i j)
    (show 12*r-2*P ≤ 0 by linarith)
  have hy : y H r i+y H r j ≤ 2+(|x H r i| + |x H r j|) := by
    unfold x
    linarith only [le_abs_self (y H r i-1),le_abs_self (y H r j-1)]
  linarith only [hj,hlb,mul_le_mul_of_nonneg_right hy (sq_nonneg P),
    mul_nonneg hr h₀,mul_nonneg (sq_nonneg r) hp]

def G (S : Finset α) (H : Family α) (r : ℝ) :=
  r*∑ i ∈ S, ∑ j ∈ S, paths S H r i j ^ 2

def mark (S : Finset α) (H : Family α) (r : ℝ) :=
  r*∑ i ∈ S, ∑ j ∈ S, |x H r i| * paths S H r i j ^ 2

lemma g_nn (hr : 0 ≤ r) (S : Finset α) (H : Family α) : 0 ≤ G S H r :=
  mul_nonneg hr (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma g_row (h : UniformOn 3 S H) (hl : PairBound H) (a : ℝ) (z : α → ℝ) (i : α) :
    a^2*(∑ j ∈ S, paths S H (a^2) i j^2) ≤ 4*(m H a z i*J H (a^2) (m H a z) i) := by
  have hr := sq_nonneg a
  have hj := J_mono hr (m_y H a z) H i
  have ht := (paths_row h hr i).trans (mul_le_mul_of_nonneg_left hj (by norm_num))
  have hb := sum_le_sum (s := S) fun j _ => mul_le_mul_of_nonneg_right
    ((paths_le h hl hr i j).trans (mul_le_mul_of_nonneg_left (m_y H a z i)
      (by norm_num))) (paths_nn hr S H i j)
  rw [← mul_sum] at hb
  simp only [sq (paths _ _ _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left hb hr,
    mul_le_mul_of_nonneg_left ht (m_nn H a z i)]

lemma g_bound (h : UniformOn 3 S H) (hl : PairBound H) (a : ℝ) (z : α → ℝ) :
    G S H (a^2) ≤ 24*M S H a z := by
  unfold G
  rw [mul_sum]
  apply (sum_le_sum fun i _ => g_row h hl a z i).trans
  rw [← mul_sum]
  have hh := m_J h a z 1 1 0 (by decide)
  simp only [zero_add, pow_one] at hh
  linarith only [hh]

lemma mark_bound (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (z : α → ℝ) :
    mark S H (a^2) ≤ 76*a*(V S H a z+M S H a z) := by
  have hm := m_J h a z 2 1 1 (by decide)
  let b := fun i => m H a z i * J H (a^2) (m H a z) i
  have hb : ∑ i ∈ S,b i^2 ≤ 18*M S H a z := by
    simpa only [b,mul_pow,pow_one,one_add_one_eq_two,show (2:ℝ)*3^2=18 by norm_num] using hm
  have hh := sum_le_sum (s := S) fun i _ =>
    mul_le_mul_of_nonneg_left (g_row h hl a z i) (abs_nonneg (x H (a^2) i))
  have h₀ : mark S H (a^2) ≤ 4 * ∑ i ∈ S, |x H (a^2) i| * b i := by
    unfold mark
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sum,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (g_row h hl a z i) (abs_nonneg _)).trans_eq (mul_left_comm _ _ _)
  linarith only [h₀,Cauchy_x S H ha z b,mul_le_mul_of_nonneg_left hb ha.le,
    mul_nonneg ha.le (V_nn S H a z)]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α} {a r : ℝ}

def Gamma : Obs α := fun S H a _ => G S H (a^2)

lemma G_scale (S : Finset α) (H : Family α) (a : ℝ) :
    G S H (a^2) = a^6*G S H 1 := by
  unfold G paths
  simp only [one_mul,mul_pow,← mul_sum]
  ring

lemma G_D (S : Finset α) (H : Family α) (t : ℝ) :
    HasDerivAt (fun s => G S H ((exp s)^2)) (6*G S H ((exp t)^2)) t := by
  simp_rw [G_scale]
  convert ((hasDerivAt_exp t).fun_pow 6).mul_const (G S H 1) using 1
  norm_num
  ring

lemma G_after (S : Finset α) (H : Family α) (r : ℝ) (g : Finset α) :
    G (S \ g) (after H g) r = G S (after H g) r := by
  unfold G
  simp_rw [paths_after]
  have he (i : α) : (∑ j ∈ S \ g, paths S (after H g) r i j^2) =
      ∑ j ∈ S, paths S (after H g) r i j^2 := by
    apply sum_subset sdiff_subset
    intro j hj hj'
    have hg : j ∈ g := by by_contra hn; exact hj' (mem_sdiff.mpr ⟨hj,hn⟩)
    rw [paths_symm,paths_dead S H r hg]
    norm_num
  simp_rw [he]
  congr 1
  apply sum_subset sdiff_subset
  intro i hi hi'
  have hg : i ∈ g := by by_contra hn; exact hi' (mem_sdiff.mpr ⟨hi,hn⟩)
  simp [paths_dead S H r hg]

lemma G_flux (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :
    flux Gamma S H a z = a^2 * ∑ i ∈ S, ∑ j ∈ S, pJump S H (a^2) i j := by
  unfold flux jump Gamma
  simp_rw [G_after]
  unfold G pJump
  simp_rw [← mul_sub,← sum_sub_distrib,← mule,← mul_sum]
  congr 2
  rw [evcomm]
  exact sum_congr rfl fun _ _ => evcomm

lemma G_drift (h : UniformOn 3 S H) (hl : PairBound H) (hr : 0 ≤ r) :
    7*G S H r + r*(∑ i ∈ S, ∑ j ∈ S,pJump S H r i j) ≤
    -G S H r + 72*r*G S H r + 60*r*(r*∑ i ∈ S, ∑ j ∈ S, paths S H r i j) +
    2*mark S H r + 4*(r*(∑ i ∈ S, ∑ j ∈ S, paths S H r i j*bad S H r i j)) := by
  have hs := sum_le_sum (s := S) fun i _ =>
    sum_le_sum (s := S) fun j _ => pair_drift h hl hr i j
  have hx : (∑ i ∈ S, ∑ j ∈ S, |x H r j| * paths S H r i j^2) =
      ∑ i ∈ S, ∑ j ∈ S, |x H r i| * paths S H r i j^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [paths_symm]
  have hb : (∑ i ∈ S, ∑ j ∈ S, paths S H r i j*bad S H r j i) =
      ∑ i ∈ S, ∑ j ∈ S, paths S H r i j*bad S H r i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [paths_symm]
  simp only [add_mul,mul_add, mul_assoc (2:ℝ) (paths _ _ _ _ _),
    sum_add_distrib,sum_neg_distrib] at hs
  unfold G mark
  simp only [← mul_sum] at hs hx hb ⊢
  rw [hx,hb] at hs
  linarith only [mul_le_mul_of_nonneg_left hs hr]

lemma paths_total (h : UniformOn 3 S H) (a : ℝ) (z : α → ℝ) :
    a^2*(∑ i ∈ S, ∑ j ∈ S, paths S H (a^2) i j) ≤ 12*M S H a z := by
  have hr := sq_nonneg a
  have hm := m_J h a z 0 1 0 (by decide)
  simp only [pow_zero,one_mul,zero_add,pow_one] at hm
  have he := sum_le_sum (s := S) fun i _ => (paths_row h hr i).trans
    (mul_le_mul_of_nonneg_left (J_mono hr (m_y H a z) H i) (by norm_num))
  rw [← mul_sum,← mul_sum] at he
  linarith only [he,hm]

lemma drift_G (h : UniformOn 3 S H) (hl : PairBound H) (c : α → ℝ) {t : ℝ} (ht : t ≤ 0) :
    Drift S H c t Gamma (-G S H ((exp t)^2)+4000*exp t*
      (V S H (exp t) (noise H c t)+M S H (exp t) (noise H c t))) := by
  refine ⟨_,G_D S H t,?_⟩
  rw [G_flux]
  unfold Gamma
  let a := exp t
  let z := noise H c t
  have ha : 0 < a := exp_pos _
  have ha' : a ≤ 1 := exp_le_one_iff.mpr ht
  have hm := M_nn S H a z
  have hv := V_nn S H a z
  have har : a^2 ≤ a := by linarith only [mul_le_mul_of_nonneg_left ha' ha.le]
  linarith only [G_drift h hl (sq_nonneg a),mark_bound h hl ha z,bad_total h hl ha ha' z,
    mul_le_mul_of_nonneg_left (g_bound h hl a z) (sq_nonneg a),
    mul_le_mul_of_nonneg_left (paths_total h a z) (sq_nonneg a),
    mul_le_mul_of_nonneg_right har hm,mul_nonneg ha.le hv,mul_nonneg ha.le hm]

end Greedy.Triple
end
