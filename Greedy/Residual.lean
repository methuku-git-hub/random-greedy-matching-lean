module

public import Greedy.Gamma

@[expose] public section

/-!
# Drift of the noise after applying the codegree matrix
-/

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S e g : Finset α} {H : Family α}
  {i j : α} {a r : ℝ}

/-- Magnitude of a noise jump, zero on covered vertices. -/
def L (H : Family α) (a : ℝ) (g : Finset α) (i : α) :=
  if i ∈ g then 0 else loss H (a^2) i g / a
def delta (H : Family α) (a : ℝ) (z : α → ℝ) (g : Finset α) (i : α) :=
  C (after H g) (a^2) (post H a z g) i - C H (a^2) z i

lemma L_nn (H : Family α) (ha : 0 < a) (g : Finset α) (i : α) : 0 ≤ L H a g i := by
  unfold L
  split
  · exact le_rfl
  exact div_nonneg (loss_nn (sq_nonneg _) _ _ _) ha.le

lemma L_le (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (hg : g ∈ H) (i : α) :
    L H a g i ≤ 3*a := by
  unfold L
  split
  · positivity
  next hi =>
    rw [div_le_iff₀ ha]
    have hb := loss_le hl (mem_miss.mpr ⟨hg,hi⟩) (sq_nonneg a)
    rw [(h _ hg).2,Nat.cast_ofNat] at hb
    linarith only [hb]

lemma L_sum (H : Family α) (a : ℝ) (i : α) :
    a^2 * ∑ᵂ g ∈ H, L H a g i = B H (a^2) i / a := by
  rw [B,miss,efilter,mul_div_assoc]
  simp only [L,ite_not,div_eq_mul_inv,emul,ite_mul,zero_mul]

lemma C_sub (H : Family α) (r : ℝ) (u v : α → ℝ) (i : α) :
    C H r (fun j => u j-v j) i = C H r u i - C H r v i := by
  simp only [C,esub,sum_sub_distrib,mul_sub]

lemma C_nn (hr : 0 ≤ r) {b : α → ℝ} (hb : ∀ i, 0 ≤ b i) (H : Family α) (i : α) :
    0 ≤ C H r b i :=
  mul_nonneg hr (enn fun _ _ => sum_nonneg fun j _ => hb j)

lemma post_C (H : Family α) (a : ℝ) (z : α → ℝ) (g : Finset α) (i : α) :
    C (after H g) (a^2) (post H a z g) i =
    C (after H g) (a^2) z i - C (after H g) (a^2) (L H a g) i := by
  rw [← C_sub]
  unfold C
  congr 1
  apply econgr
  intro e he
  apply sum_congr rfl
  intro j hj
  have hn : j ∉ g := fun h => disjoint_left.mp
    (mem_filter.mp (mem_star.mp he).1).2 h (mem_of_mem_erase hj)
  simp only [post,L,ite_eq_right hn]

lemma C_lost (H : Family α) (r : ℝ) (b : α → ℝ) (g : Finset α) (i : α) :
    C H r b i - C (after H g) r b i =
      r*∑ᵂ e ∈ star H i, hit g e * ∑ j ∈ e.erase i, b j := by
  have he : star (after H g) i = (star H i).filter (Disjoint g) := by
    ext
    simp [after,star,and_left_comm,and_comm]
  rw [C,C,he,efilter,← mul_sub,← esub]
  congr 1
  apply econgr
  intro e _
  unfold hit
  split <;> simp

lemma delta_eq (H : Family α) (a : ℝ) (z : α → ℝ) (g : Finset α) (i : α) :
    delta H a z g i + C H (a^2) (L H a g) i =
      a^2*∑ᵂ e ∈ star H i, hit g e *
        ((∑ j ∈ e.erase i, L H a g j)-(∑ j ∈ e.erase i, z j)) := by
  simp only [delta,post_C,mul_sub,esub]
  rw [← C_lost,← C_lost]
  ring

lemma driftC (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :
    3*C H (a^2) z i + C H (a^2) (B H (a^2)) i / a +
      a^2*(∑ᵂ g ∈ H, delta H a z g i) =
    a^2*∑ᵂ e ∈ star H i, ((3-kill H (a^2) e)*(∑ j ∈ e.erase i, z j) +
      a^2*∑ᵂ g ∈ H, hit g e*(∑ j ∈ e.erase i, L H a g j)) := by
  have he : a^2*(∑ᵂ g ∈ H, C H (a^2) (L H a g) i) = C H (a^2) (B H (a^2)) i / a := by
    have hb (e : Finset α) : a^2*(∑ᵂ g ∈ H, ∑ j ∈ e.erase i,L H a g j) =
        (∑ j ∈ e.erase i, B H (a^2) j) * a⁻¹ := by
      rw [evcomm,mul_sum,sum_mul]
      exact sum_congr rfl fun j _ => by rw [L_sum,div_eq_mul_inv]
    unfold C
    rw [← mule,ecomm (H := H),mule (star H i)]
    simp_rw [hb,← emul,div_eq_mul_inv,mul_assoc]
  have hh (e : Finset α) :
      (3-kill H (a^2) e)*(∑ j ∈ e.erase i, z j) +
        a^2*(∑ᵂ g ∈ H, hit g e*∑ j ∈ e.erase i, L H a g j) =
      3*(∑ j ∈ e.erase i, z j) + a^2*(∑ᵂ g ∈ H, hit g e *
        ((∑ j ∈ e.erase i,L H a g j) - (∑ j ∈ e.erase i,z j))) := by
    simp only [kill,mul_sub,esub,← emul]
    ring
  rw [← he,add_assoc,add_comm (a^2*∑ᵂ g ∈ H,C H (a^2) (L H a g) i),← mul_add,← eadd]
  simp_rw [delta_eq, hh]
  rw [← mule H, ecomm (H := H),eadd,← mule,← mule,C]
  ring

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S e g : Finset α} {H : Family α} {a r : ℝ}

def T (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) := J H (a^2) (m H a z) i
def K (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) := m H a z i^2 + T H a z i^2

lemma T_nn (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) : 0 ≤ T H a z i :=
  J_nn (sq_nonneg a) (m_nn H a z) _ _
lemma K_nn (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) : 0 ≤ K H a z i :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [DecidableEq α] in
lemma eabs (f : Finset α → ℝ) (H : Family α) : |esum H f| ≤ ∑ᵂ e ∈ H, |f e| := by
  simpa only [esum,abs_mul,abs_of_nonneg (wt_nn _)] using
    abs_sum_le_sum_abs (fun e => wt e * f e) H

lemma CY_T (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :
    |C H (a^2) z i| ≤ T H a z i := by
  apply le_trans _ (C_J (sq_nonneg a) (m_z H a z) (m_nn H a z) H i)
  rw [C,C,abs_mul,abs_of_nonneg (sq_nonneg a)]
  exact mul_le_mul_of_nonneg_left ((eabs _ _).trans
    (ele fun _ _ => abs_sum_le_sum_abs _ _)) (sq_nonneg a)

lemma T_power (h : UniformOn 3 S H) (a : ℝ) (z : α → ℝ) (n : ℕ) (hn : n ≤ 5) :
    ∑ i ∈ S, T H a z i^(n+1) ≤ 2*3^(n+1)*M S H a z := by
  simpa only [pow_zero,pow_one,one_mul,T] using m_J h a z 0 1 n (by omega)

lemma K_sum (h : UniformOn 3 S H) (a : ℝ) (z : α → ℝ) :
    ∑ i ∈ S, y H (a^2) i*K H a z i ≤ 19*M S H a z := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (m_y H a z i)
    (K_nn H a z i)).trans ?_
  have hT : (∑ i ∈ S, m H a z i * T H a z i ^ 2) ≤ 18*M S H a z := by
    simpa [T,show (2:ℝ)*3^2=18 by norm_num] using m_J h a z 1 1 1 (by decide)
  simp only [K,mul_add,sum_add_distrib, ← pow_succ']
  linarith only [hT,m_small S H a z 3 (by decide)]

lemma JK_sq (h : UniformOn 3 S H) (a : ℝ) (z : α → ℝ) :
    ∑ i ∈ S, J H (a^2) (K H a z) i ^ 2 ≤ 2952*M S H a z := by
  let m₂ := fun i => m H a z i^2
  let t₂ := fun i => T H a z i^2
  let t₄ := fun i => T H a z i^4
  have hm : ∑ i ∈ S, J H (a^2) m₂ i ^ 2 ≤ 18*M S H a z := by
    simpa [m₂,show (2:ℝ)*3^2=18 by norm_num] using m_J h a z 0 2 1 (by decide)
  have ht : ∑ i ∈ S, J H (a^2) t₂ i ^ 2 ≤ 1458*M S H a z := by
    have hh := sum_le_sum (s := S) fun i _ => J_sq h (a^2) t₂ i
    have he : (fun j => t₂ j ^ 2) = t₄ := by ext; unfold t₂ t₄; ring
    simp_rw [he,mul_assoc,← mul_sum,J_symm h (a^2) (y H (a^2)) t₄] at hh
    have hs : (∑ i ∈ S, t₄ i * J H (a^2) (y H (a^2)) i) ≤ ∑ i ∈ S, T H a z i^5 := by
      apply sum_le_sum
      intro i _
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (J_mono (sq_nonneg _) (m_y H a z) H i) (by unfold t₄; positivity)
    have hT := T_power h a z 4 (by decide)
    norm_num at hT
    linarith only [hh,hs,hT]
  have he (i) : J H (a^2) (K H a z) i = J H (a^2) m₂ i + J H (a^2) t₂ i := by
    simp only [J,K,m₂,t₂,eadd,sum_add_distrib,mul_add]
  have hl (i) : J H (a^2) (K H a z) i ^2 ≤ 2*J H (a^2) m₂ i^2 + 2*J H (a^2) t₂ i^2 := by
    rw [he]
    linarith only [sq_nonneg (J H (a^2) m₂ i - J H (a^2) t₂ i)]
  have hh := sum_le_sum (s := S) fun i _ => hl i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  linarith only [hh,hm,ht]

lemma MT (h : UniformOn 3 S H) (a : ℝ) (z : α → ℝ) (he : e ∈ H) :
    (∑ i ∈ e, m H a z i)*(∑ i ∈ e,T H a z i) ≤ 3*∑ i ∈ e,K H a z i := by
  have h₁ := sum_sq e (m H a z)
  have h₂ := sum_sq e (T H a z)
  rw [(h e he).2,Nat.cast_ofNat] at h₁ h₂
  simp only [K,sum_add_distrib]
  linarith only [h₁,h₂,sq_nonneg ((∑ i ∈ e,m H a z i)-(∑ i ∈ e,T H a z i)),
    sq_nonneg (∑ i ∈ e,m H a z i),sq_nonneg (∑ i ∈ e,T H a z i)]

lemma edge_abs (H : Family α) (a : ℝ) (z : α → ℝ) (e : Finset α) (i : α) :
    |∑ j ∈ e.erase i, z j| ≤ ∑ j ∈ e,m H a z j :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => m_z H a z j).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => m_nn H a z j)))

omit [Weights α] in
lemma hit_nn (g e : Finset α) : 0 ≤ hit g e := by unfold hit; split <;> norm_num

lemma kap (h : UniformOn 3 S H) (hl : PairBound H) (hr : 0 ≤ r) (he : e ∈ H) :
    |3-kill H r e| ≤ err H r e +9*r := by
  have hu := kill_approx hl hr e
  rw [(h e he).2,Nat.cast_ofNat] at hu
  have hb := sum_le_sum (s := e) fun j _ => le_abs_self (x H r j)
  unfold x at hb
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,(h e he).2,Nat.cast_ofNat] at hb
  rw [abs_le]
  unfold err at *
  unfold x at hu ⊢
  constructor <;> linarith only [hu,hb,kill_ub hr H e,hr]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset
variable {α : Type} [DecidableEq α] [Weights α] {S e g : Finset α} {H : Family α} {a r : ℝ}

def residual (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :=
  3*C H (a^2) z i + C H (a^2) (B H (a^2)) i / a + a^2*(∑ᵂ g ∈ H, delta H a z g i)

lemma jump_L (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (z : α → ℝ)
    (he : e ∈ H) (i : α) :
    a^2*(∑ᵂ g ∈ H, hit g e*(∑ j ∈ e.erase i, L H a g j)) ≤ 9*a*∑ j ∈ e,m H a z j := by
  have hh (g) (hg : g ∈ H) : (∑ j ∈ e.erase i,L H a g j) ≤ 9*a := by
    have h₀ := sum_le_card_nsmul e (L H a g) _ (fun j _ => L_le h hl ha hg j)
    rw [(h e he).2,nsmul_eq_mul,Nat.cast_ofNat] at h₀
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (f := L H a g) (fun j _ _ => L_nn H ha g j)).trans ?_
    linarith only [h₀]
  apply (mul_le_mul_of_nonneg_left (ele fun g hg =>
    mul_le_mul_of_nonneg_left (hh g hg) (hit_nn g e)) (sq_nonneg a)).trans
  rw [← emul,← mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_left ((kill_ub (sq_nonneg a) H e).trans
    (sum_le_sum fun i _ => m_y H a z i)) (by positivity)

lemma res_local (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (ha' : a ≤ 1)
    (z : α → ℝ) (i : α) :
    |residual H a z i| ≤
      a^2*∑ᵂ e ∈ star H i, (err H (a^2) e + 18*a)*(∑ j ∈ e,m H a z j) := by
  rw [residual,driftC,abs_mul,abs_of_nonneg (sq_nonneg a)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  apply (eabs _ _).trans
  apply ele
  intro e he
  have hm : 0 ≤ ∑ j ∈ e, m H a z j := sum_nonneg fun _ _ => m_nn _ _ _ _
  apply (abs_add_le _ _).trans
  have hp : 0 ≤ a^2*(∑ᵂ g ∈ H,hit g e*(∑ j ∈ e.erase i,L H a g j)) :=
    mul_nonneg (sq_nonneg a) (enn fun g _ => mul_nonneg (hit_nn g e)
      (sum_nonneg fun j _ => L_nn H ha g j))
  rw [abs_mul,abs_of_nonneg hp]
  have h₁ := mul_le_mul (kap h hl (sq_nonneg a) (mem_star.mp he).1)
    (edge_abs H a z e i) (abs_nonneg _) (add_nonneg (err_nn _ _ _) (by positivity))
  linarith only [h₁,jump_L h hl ha z (mem_star.mp he).1 i,
    mul_le_mul_of_nonneg_right (show a^2 ≤ a by linarith [mul_le_mul_of_nonneg_left ha' ha.le]) hm]

lemma res_sum (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (ha' : a ≤ 1)
    (z : α → ℝ) :
    ∑ i ∈ S, C H (a^2) z i*residual H a z i ≤
      13000*a*(V S H a z + M S H a z) := by
  let r := a^2
  let b := fun e : Finset α => (err H r e + 18*a)*(∑ j ∈ e,m H a z j)
  have hh (i) : C H r z i*residual H a z i ≤ r*∑ᵂ e ∈ star H i,b e*T H a z i := by
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm]
    refine (mul_le_mul (res_local h hl ha ha' z i) (CY_T H a z i)
      (abs_nonneg _) ((abs_nonneg _).trans (res_local h hl ha ha' z i))).trans_eq ?_
    rw [← emul,mul_assoc]
  have hs := sum_le_sum (s := S) fun i _ => hh i
  rw [← mul_sum,incidence h] at hs
  have he (e) (he : e ∈ H) :
      (∑ i ∈ e, b e*T H a z i) ≤
        3*(err H r e*(∑ i ∈ e,K H a z i)) + 54*a*(∑ i ∈ e,K H a z i) := by
    rw [← mul_sum]
    unfold b
    linarith only [mul_le_mul_of_nonneg_left (MT h a z he)
      (add_nonneg (err_nn H r e) (show 0 ≤ 18*a by positivity))]
  have hf := ele he
  rw [eadd,← mule,← mule] at hf
  have h₁ := Cauchy_x S H ha z (J H r (K H a z))
  rw [J_exchange h] at h₁
  change r*(∑ᵂ e ∈ H, err H r e*(∑ i ∈ e, K H a z i)) ≤ _ at h₁
  have h₂ := K_sum h a z
  rw [← incidence_y h] at h₂
  have hr : 0 ≤ r := sq_nonneg a
  linarith only [hs,mul_le_mul_of_nonneg_left hf hr,h₁,mul_le_mul_of_nonneg_left h₂ ha.le,
    mul_le_mul_of_nonneg_left (JK_sq h a z) ha.le,mul_nonneg ha.le (M_nn S H a z),
    mul_nonneg ha.le (V_nn S H a z)]

lemma res_diag (h : UniformOn 3 S H) (ha : 0 < a) (z : α → ℝ) :
    ∑ i ∈ S, x H (a^2) i*(C H (a^2) z i)^2 ≤
      163*a*(V S H a z+M S H a z) := by
  have hi (i) : x H (a^2) i * C H (a^2) z i^2 ≤ |x H (a^2) i| * T H a z i^2 := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) (CY_T H a z i) 2
    rw [sq_abs] at hp
    exact mul_le_mul (le_abs_self _) hp (sq_nonneg _) (abs_nonneg _)
  have hh := Cauchy_x S H ha z (fun i => T H a z i^2)
  simp only [← pow_mul] at hh
  have ht := T_power h a z 3 (by decide)
  norm_num at hh ht
  linarith only [sum_le_sum (s := S) fun i _ => hi i,hh,mul_le_mul_of_nonneg_left ht ha.le,
    mul_nonneg ha.le (V_nn S H a z)]

end Greedy.Triple
end
