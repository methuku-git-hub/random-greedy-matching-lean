module

public import Greedy.Residual

@[expose] public section

/-!
# Jump variance and the bound for A
-/

noncomputable section
namespace Greedy.Triple
open Finset
variable {α : Type} [DecidableEq α] [Weights α] {S e g : Finset α} {H : Family α} {a r : ℝ} {i : α}

def nearCost (H : Family α) (a : ℝ) (z : α → ℝ) (g : Finset α) (i : α) :=
  9*a^2*(a^2*∑ᵂ e ∈ star H i, hit g e*(∑ j ∈ e,m H a z j^2))

lemma near_nn (H : Family α) (a : ℝ) (z : α → ℝ) (g : Finset α) (i : α) :
    0 ≤ nearCost H a z g i := by
  apply mul_nonneg (by positivity)
  exact mul_nonneg (sq_nonneg _) (enn fun e _ =>
    mul_nonneg (hit_nn g e) (sum_nonneg fun _ _ => sq_nonneg _))

lemma near_jump (h : UniformOn 3 S H) (hl : PairBound H) (a : ℝ) (z : α → ℝ)
    (hg : g ∈ miss H i) :
    (C H (a^2) z i-C (after H g) (a^2) z i)^2 ≤ nearCost H a z g i := by
  let D := (star H i).filter (fun e => ¬Disjoint g e)
  have hd : a^2 * mass D ≤ 3*a^2 := by
    have hh := loss_le hl hg (sq_nonneg a)
    rw [loss_edges,(h g (mem_miss.mp hg).1).2,Nat.cast_ofNat] at hh
    have he : (∑ᵂ e ∈ star H i, hit g e) = mass D := by
      rw [show mass D = mass D * 1 by rw [mul_one],← econst]
      unfold D
      rw [efilter]
      simp [hit]
    rwa [he] at hh
  have hd' (b : Finset α → ℝ) : (∑ᵂ e ∈ star H i, hit g e*b e) = ∑ᵂ e ∈ D,b e := by
    unfold D
    rw [efilter]
    simp [hit,ite_mul]
  rw [C_lost,nearCost,hd',hd',mul_pow]
  let F := fun e : Finset α => ∑ j ∈ e.erase i,z j
  let U := fun e : Finset α => ∑ j ∈ e,m H a z j^2
  have hb (e) (he : e ∈ D) : F e^2 ≤ 3*U e := by
    have hf := pow_le_pow_left₀ (abs_nonneg _) (edge_abs H a z e i) 2
    rw [sq_abs] at hf
    exact hf.trans (by simpa [(h e (mem_star.mp (mem_filter.mp he).1).1).2,U] using sum_sq e (m H a z))
  have hx := ele hb
  rw [← mule] at hx
  have hu : 0 ≤ ∑ᵂ e ∈ D,U e := enn fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hn := (esq D F).trans (mul_le_mul_of_nonneg_left hx (mass_nn _))
  exact (mul_le_mul_of_nonneg_left hn (sq_nonneg (a^2))).trans (by
    linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg a) hu)])

lemma edge_y_m (h : UniformOn 3 S H) (a : ℝ) (z : α → ℝ) (he : e ∈ H) :
    kill H (a^2) e * (∑ j ∈ e,m H a z j^2) ≤ 6*(∑ j ∈ e,m H a z j^3) := by
  apply (mul_le_mul_of_nonneg_right ((kill_ub (sq_nonneg a) H e).trans
    (sum_le_sum fun j _ => m_y H a z j)) (sum_nonneg fun _ _ => sq_nonneg _)).trans
  rw [sum_mul_sum]
  have hh (i j : α) : m H a z i * m H a z j ^ 2 ≤ m H a z i ^3 + m H a z j ^3 := by
    simpa using product_powers (m_nn H a z i) (m_nn H a z j) 1 2
  apply (sum_le_sum (s := e) (fun i _ => sum_le_sum (s := e) fun j _ => hh i j)).trans_eq
  simp_rw [sum_add_distrib,sum_const,nsmul_eq_mul,(h _ he).2,Nat.cast_ofNat,← mul_sum]
  ring

lemma near_sum (h : UniformOn 3 S H) (a : ℝ) (z : α → ℝ) :
    a^2 * (∑ i ∈ S, ∑ᵂ g ∈ H,nearCost H a z g i) ≤ 162*a^2*M S H a z := by
  let r := a^2
  let U := fun e : Finset α => ∑ j ∈ e,m H a z j^2
  have he (i) : r * (∑ᵂ g ∈ H,nearCost H a z g i) =
      9*r*(r*∑ᵂ e ∈ star H i,kill H r e*U e) := by
    unfold nearCost
    simp_rw [← mule]
    rw [ecomm]
    simp only [← emul,kill,mul_assoc,← mule]
    unfold U r
    ring
  have hu : r*∑ᵂ e ∈ H, (kill H r e*U e) ≤ 6*M S H a z := by
    have hr : 0 ≤ r := sq_nonneg _
    apply (mul_le_mul_of_nonneg_left (ele fun e he => edge_y_m h a z he) hr).trans
    rw [← mule, mul_left_comm,incidence_y h]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (m_small S H a z 4 (by decide))
    apply sum_le_sum
    intro i _
    rw [pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_right (m_y H a z i) (pow_nonneg (m_nn H a z i) 3)
  change r * _ ≤ 162*r*_
  rw [mul_sum]
  simp_rw [he,← mul_sum]
  rw [incidence h (fun _ e => kill H r e*U e)]
  have he' (e) (he : e ∈ H) : (∑ _i ∈ e, kill H r e*U e) = 3*(kill H r e*U e) := by
    rw [sum_const,nsmul_eq_mul,(h _ he).2,Nat.cast_ofNat]
  rw [econgr he',← mule]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ r from sq_nonneg a)]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset
variable {α : Type} [DecidableEq α] [Weights α] {S e g : Finset α} {H : Family α} {a r : ℝ} {i : α}

def farCost (S : Finset α) (H : Family α) (a : ℝ) (g : Finset α) (i : α) :=
  3*a^2*(∑ j ∈ g, paths S H (a^2) i j ^ 2)

lemma far_nn (S : Finset α) (H : Family α) (a : ℝ) (g : Finset α) (i : α) :
    0 ≤ farCost S H a g i :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

lemma L_N (_h : UniformOn 3 S H) (_hl : PairBound H) (ha : 0 < a) (hg : g ∈ H) (v : α) :
    L H a g v ≤ a * ∑ j ∈ g, N H j v := by
  unfold L
  split
  · exact mul_nonneg ha.le (sum_nonneg fun _ _ => N_nn _ _ _)
  next hv =>
    rw [div_le_iff₀ ha]
    simp_rw [N_symm H _ v]
    exact (loss_N (mem_miss.mpr ⟨hg,hv⟩) (sq_nonneg a)).trans_eq (by ring)

lemma far_jump (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (hg : g ∈ H) (i : α) :
    C (after H g) (a^2) (L H a g) i ^2 ≤ farCost S H a g i := by
  have hu : UniformOn 3 S (after H g) := fun e he => h _ (mem_filter.mp he).1
  have hr := sq_nonneg a
  have hh : C (after H g) (a^2) (L H a g) i ≤ a * ∑ j ∈ g, paths S H (a^2) i j := by
    rw [← N_C hu]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := S) fun v _ =>
      mul_le_mul (N_antitone H g i v) (L_N h hl ha hg v) (L_nn H ha g v) (N_nn H i v)) hr).trans_eq
    unfold paths
    simp_rw [mul_left_comm (N H i _) a, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine (pow_le_pow_left₀ (C_nn hr (L_nn H ha g) _ _) hh 2).trans ?_
  have hb := sum_sq g (paths S H (a^2) i)
  rw [(h g hg).2,Nat.cast_ofNat] at hb
  unfold farCost
  linarith only [mul_le_mul_of_nonneg_left hb hr]

lemma far_sum (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (z : α → ℝ) :
    a^2*(∑ i ∈ S, ∑ᵂ g ∈ H,farCost S H a g i) ≤
      3*G S H (a^2)+228*a*(V S H a z+M S H a z) := by
  let r := a^2
  have hi (i) : r*(∑ᵂ g ∈ H,farCost S H a g i) =
      3*r*∑ j ∈ S,y H r j*paths S H r i j^2 := by
    unfold farCost
    rw [← mule,mul_left_comm r,incidence_y h]
  have hh : r*(∑ i ∈ S, ∑ᵂ g ∈ H,farCost S H a g i) =
      3*r*∑ i ∈ S, ∑ j ∈ S, y H r i*paths S H r i j^2 := by
    rw [mul_sum,sum_congr rfl fun i _ => hi i,← mul_sum,sum_comm]
    exact congrArg (3*r*·) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [paths_symm])
  have hb (i j : α) : y H r i * paths S H r i j ^ 2 ≤
      paths S H r i j ^ 2 + |x H r i| * paths S H r i j ^ 2 := by
    rw [x]
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self (y H r i-1)) (sq_nonneg (paths S H r i j))]
  have he := sum_le_sum (s := S) fun i _ => sum_le_sum (s := S) fun j _ => hb i j
  simp only [sum_add_distrib] at he
  have hm := mark_bound h hl ha z
  unfold mark at hm
  rw [hh,G]
  linarith only [hm,mul_le_mul_of_nonneg_left he (show 0 ≤ r from sq_nonneg a)]

omit [DecidableEq α] in
lemma esubset {F : Family α} {b : Finset α → ℝ} (h : F ⊆ H)
    (hb : ∀ g ∈ H, g ∉ F → 0 ≤ b g) : esum F b ≤ esum H b :=
  sum_le_sum_of_subset_of_nonneg h (fun g hg hg' => mul_nonneg (wt_nn g) (hb g hg hg'))

lemma delta_sq (h : UniformOn 3 S H) (hl : PairBound H) (ha : 0 < a) (ha' : a ≤ 1) (z : α → ℝ) :
    a^2 * (∑ i ∈ S, ∑ᵂ g ∈ miss H i, delta H a z g i ^2) ≤
      6*G S H (a^2)+800*a*(V S H a z+M S H a z) := by
  have hi (i) : (∑ᵂ g ∈ miss H i, delta H a z g i ^2) ≤
      ∑ᵂ g ∈ H, (2*nearCost H a z g i+2*farCost S H a g i) := by
    refine le_trans ?_ (esubset (filter_subset (i ∉ ·) H) (fun g _ _ =>
      add_nonneg (mul_nonneg (by norm_num) (near_nn H a z g i)) (mul_nonneg (by norm_num) (far_nn S H a g i))))
    apply ele
    intro g hg
    rw [delta,post_C]
    linarith only [near_jump h hl a z hg,far_jump h hl ha (mem_miss.mp hg).1 i,
      sq_nonneg (C H (a^2) z i-C (after H g) (a^2) z i-C (after H g) (a^2) (L H a g) i)]
  have hh := sum_le_sum (s := S) fun i _ => hi i
  simp only [eadd, ← mule,sum_add_distrib, ← mul_sum] at hh
  have hm := M_nn S H a z
  have hv := V_nn S H a z
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg a),near_sum h a z,far_sum h hl ha z,
    mul_le_mul_of_nonneg_right (show a^2 ≤ a by linarith [mul_le_mul_of_nonneg_left ha' ha.le]) hm,
    mul_nonneg ha.le hm,mul_nonneg ha.le hv]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset Real
variable {α : Type} [DecidableEq α] [Weights α] {S e g : Finset α} {H : Family α} {a r : ℝ} {i : α}

def dC (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :=
  C H (a^2) z i + C H (a^2) (B H (a^2)) i / a

lemma C_D (h : UniformOn 3 S H) (c : α → ℝ) (t : ℝ) (i : α) :
    HasDerivAt (fun s => C H ((exp s)^2) (noise H c s) i) (dC H (exp t) (noise H c t) i) t := by
  have hd := HasDerivAt.fun_sum (u := S) (A := fun j s => N H i j*noise H c s j)
    (A' := fun j => N H i j*(B H (exp t^2) j/exp t-noise H c t j))
    (fun j _ => (noise_D H c t j).const_mul (N H i j))
  unfold dC
  simp_rw [← N_C h]
  convert ((hasDerivAt_exp t).fun_pow 2).fun_mul hd using 1
  simp only [mul_sub,sum_sub_distrib,div_eq_mul_inv,← mul_assoc (N H i _),← sum_mul]
  norm_num
  ring

lemma A_D (h : UniformOn 3 S H) (c : α → ℝ) (t : ℝ) :
    HasDerivAt (fun s => A S H (exp s) (noise H c s))
      (∑ i ∈ S, 2*C H (exp t^2) (noise H c t) i*dC H (exp t) (noise H c t) i) t := by
  unfold A
  apply HasDerivAt.fun_sum (A := fun i s => C H (exp s^2) (noise H c s) i ^ 2)
  intro i _
  simpa using (C_D h c t i).fun_pow 2

lemma delta_cover (H : Family α) (a : ℝ) (z : α → ℝ) (i : α) :
    (∑ᵂ g ∈ H,delta H a z g i) =
      (degree H i:ℝ)*(-C H (a^2) z i) + ∑ᵂ g ∈ miss H i,delta H a z g i := by
  rw [← esplit H (fun g => i ∈ g),degree,← econst]
  apply congrArg (· + (∑ᵂ g ∈ miss H i,delta H a z g i))
  apply econgr
  intro g hg
  have he : star (after H g) i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨he,hi⟩ := mem_star.mp he
    exact disjoint_left.mp (mem_filter.mp he).2 (mem_filter.mp hg).2 hi
  simp [delta,C,he]

lemma A_exact (S : Finset α) (H : Family α) (a : ℝ) (z : α → ℝ) :
    A S H a z + (∑ i ∈ S,2*C H (a^2) z i*dC H a z i)+flux A S H a z =
    -2*A S H a z + (∑ i ∈ S,x H (a^2) i*(C H (a^2) z i)^2) +
      2*(∑ i ∈ S,C H (a^2) z i*residual H a z i) +
      a^2*(∑ i ∈ S,∑ᵂ g ∈ miss H i,delta H a z g i^2) := by
  unfold A flux
  rw [bracket H S _ (fun i => C H (a^2) z i ^ 2)
    (fun g i => C (after H g) (a^2) (post H a z g) i ^ 2)]
  rw [mul_sum S _ (-2:ℝ),mul_sum S _ (2:ℝ),mul_sum S _ (a^2)]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hh (g : Finset α) : C (after H g) (a^2) (post H a z g) i^2-C H (a^2) z i^2 =
      2*C H (a^2) z i * delta H a z g i + delta H a z g i ^ 2 := by
    unfold delta
    ring
  simp_rw [hh,eadd,← mule]
  rw [residual,delta_cover,dC,x,y]
  ring

lemma drift_A (h : UniformOn 3 S H) (hl : PairBound H) (c : α → ℝ) {t : ℝ} (ht : t ≤ 0) :
    Drift S H c t A (-2*A S H (exp t) (noise H c t) + 6*G S H (exp t^2)+
      28000*exp t*(V S H (exp t) (noise H c t)+M S H (exp t) (noise H c t))) := by
  refine ⟨_,A_D h c t,?_⟩
  rw [A_exact]
  have ha := exp_pos t
  have ha' := exp_le_one_iff.mpr ht
  let z := noise H c t
  linarith only [delta_sq h hl ha ha' z,res_sum h hl ha ha' z,res_diag h ha z,
    mul_nonneg ha.le (add_nonneg (V_nn S H (exp t) z) (M_nn S H (exp t) z))]

end Greedy.Triple
end
