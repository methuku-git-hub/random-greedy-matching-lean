module

public import Greedy.Incidence

@[expose] public section

/-!
# Two-step walks, their survival rates and repeated edges
-/

noncomputable section
namespace Greedy.Triple
open Finset

variable {α : Type} [DecidableEq α] {S e g : Finset α} {H : Family α}
  {i j : α} {r : ℝ}

def link (H : Family α) (i j : α) := (star H i).filter (j ∈ Finset.erase · i)
def N (H : Family α) (i j : α) : ℝ := (link H i j).card

lemma link_iff : e ∈ link H i j ↔ (e ∈ H ∧ i ∈ e) ∧ j ≠ i ∧ j ∈ e := by
  simp [link]

lemma N_symm (H : Family α) (i j : α) : N H i j = N H j i := by
  have he : link H i j = link H j i := by ext; rw [link_iff,link_iff]; grind
  rw [N,N,he]

lemma N_nn (H : Family α) (i j : α) : 0 ≤ N H i j := Nat.cast_nonneg _

lemma N_le (hl : Linear H) (i j : α) : N H i j ≤ 1 := by
  have hh : (link H i j).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he g hg
    rw [link_iff] at he hg
    exact hl.pair he.1.1 he.1.2 he.2.2 hg.1.1 hg.1.2 hg.2.2 he.2.1
  unfold N
  exact_mod_cast hh

lemma N_antitone (H : Family α) (g : Finset α) (i j : α) : N (after H g) i j ≤ N H i j := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  rw [link_iff] at he ⊢
  exact ⟨⟨(mem_filter.mp he.1.1).1,he.1.2⟩,he.2⟩

lemma N_dead (H : Family α) (hi : i ∈ g) (j : α) : N (after H g) i j = 0 := by
  have he : link (after H g) i j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    rw [link_iff] at he
    exact disjoint_left.mp (mem_filter.mp he.1.1).2 hi he.1.2
  simp [N,he]

lemma links (h : UniformOn 3 S H) (i : α) (F : α → Finset α → ℝ) :
    ∑ j ∈ S, ∑ e ∈ link H i j, F j e =
    ∑ e ∈ star H i, ∑ j ∈ e.erase i, F j e := by
  apply sum_comm'
  intro j e
  simp only [link,mem_filter]
  exact ⟨fun t => t.2.symm,fun t => ⟨(h e (mem_star.mp t.2).1).1
    (mem_of_mem_erase t.1),t.symm⟩⟩

lemma N_dot (h : UniformOn 3 S H) (i : α) (b : α → ℝ) :
    ∑ j ∈ S, N H i j*b j = ∑ e ∈ star H i, ∑ j ∈ e.erase i, b j := by
  simpa only [N,sum_const,nsmul_eq_mul] using links h i (fun j _ => b j)

lemma N_C (h : UniformOn 3 S H) (r : ℝ) (i : α) (b : α → ℝ) :
    r * ∑ j ∈ S, N H i j*b j = C H r b i := by rw [N_dot h,C]

lemma N_sum (h : UniformOn 3 S H) (r : ℝ) (i : α) :
    r * ∑ j ∈ S, N H i j = 2*y H r i := by
  have hn := N_dot h i (fun _ => 1)
  simp only [mul_one] at hn
  have hh (e) (he : e ∈ star H i) : (∑ _j ∈ e.erase i, (1:ℝ)) = 2 := by
    obtain ⟨he,hi⟩ := mem_star.mp he
    simp [card_erase_of_mem hi,(h e he).2]
  rw [hn,sum_congr rfl hh,sum_const,nsmul_eq_mul]
  unfold star y degree
  ring

lemma loss_N (h : UniformOn 3 S H) (hl : Linear H) (hg : g ∈ miss H i) (r : ℝ) :
    loss H r i g = r*∑ j ∈ g, N H i j := by
  rw [loss_count hl hg]
  let b := fun j => if j ∈ g then r else 0
  rw [← N_dot h i b]
  have he (j) : N H i j*b j = if j ∈ g then N H i j*r else 0 := by simp [b]
  simp_rw [he]
  rw [sum_ite_mem,inter_eq_right.mpr (h _ (mem_miss.mp hg).1).1,← sum_mul,mul_comm]

def paths (S : Finset α) (H : Family α) (r : ℝ) (i j : α) :=
  r*∑ v ∈ S, N H i v * N H j v

lemma paths_symm (S : Finset α) (H : Family α) (r : ℝ) (i j : α) :
    paths S H r i j = paths S H r j i := by
  unfold paths
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma paths_nn (hr : 0 ≤ r) (S : Finset α) (H : Family α) (i j : α) :
    0 ≤ paths S H r i j :=
  mul_nonneg hr (sum_nonneg fun _ _ => mul_nonneg (N_nn _ _ _) (N_nn _ _ _))

lemma paths_le (h : UniformOn 3 S H) (hl : Linear H) (hr : 0 ≤ r) (i j : α) :
    paths S H r i j ≤ 2*y H r i := by
  rw [← N_sum h]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ =>
    mul_le_of_le_one_right (N_nn H i v) (N_le hl j v)) hr

lemma paths_sum (h : UniformOn 3 S H) (r : ℝ) (i : α) :
    r*∑ j ∈ S, paths S H r i j = 2*C H r (y H r) i := by
  unfold paths
  rw [← mul_sum,sum_comm]
  have hs (v : α) : r * ∑ j ∈ S, N H i v*N H j v = N H i v*(2*y H r v) := by
    simp_rw [N_symm H _ v, ← mul_sum]
    rw [mul_left_comm, N_sum h]
  rw [mul_sum S _ r, sum_congr rfl (fun v _ => hs v),← N_C h]
  rw [mul_left_comm 2, mul_sum S _ 2]
  exact congrArg (r*·) (sum_congr rfl fun v _ => by ring)

lemma paths_after (S : Finset α) (H : Family α) (r : ℝ) (g : Finset α) (i j : α) :
    paths (S \ g) (after H g) r i j = paths S (after H g) r i j := by
  unfold paths
  congr 1
  refine sum_subset sdiff_subset ?_
  intro v hv hv'
  have hvg : v ∈ g := by by_contra hn; exact hv' (mem_sdiff.mpr ⟨hv,hn⟩)
  rw [N_symm _ i v,N_dead H hvg,zero_mul]

lemma paths_dead (S : Finset α) (H : Family α) (r : ℝ) (hi : i ∈ g) (j : α) :
    paths S (after H g) r i j = 0 := by simp [paths,N_dead H hi]

lemma paths_loss (h : UniformOn 3 S H) (hl : Linear H) (hr : 0 ≤ r)
    (g : Finset α) (i j : α) :
    0 ≤ paths S H r i j - paths S (after H g) r i j ∧
    paths S H r i j - paths S (after H g) r i j ≤ 2*(loss H r i g + loss H r j g) := by
  have hi (v : α) := N_antitone H g i v
  have hj (v : α) := N_antitone H g j v
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ =>
      mul_le_mul (hi v) (hj v) (N_nn _ _ _) (N_nn _ _ _)) hr)
  have hs (v : α) :
      N H i v*N H j v-N (after H g) i v*N (after H g) j v ≤
        N H i v-N (after H g) i v + (N H j v-N (after H g) j v) := by
    linarith only [mul_le_mul_of_nonneg_right (N_le hl j v) (sub_nonneg.mpr (hi v)),
      mul_le_mul_of_nonneg_right ((hi v).trans (N_le hl i v)) (sub_nonneg.mpr (hj v))]
  have hh (k : α) : r*∑ v ∈ S, (N H k v - N (after H g) k v) = 2*loss H r k g := by
    have hu : UniformOn 3 S (after H g) := fun e he => h e (mem_filter.mp he).1
    rw [sum_sub_distrib,mul_sub,N_sum h,N_sum hu,loss,mul_sub]
  unfold paths
  rw [← mul_sub,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => hs v) hr).trans_eq ?_
  rw [sum_add_distrib,mul_add,hh,hh,mul_add]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset
variable {α : Type} [DecidableEq α] {S e f g T : Finset α} {H : Family α}
  {i j : α} {r : ℝ}

def hit (g T : Finset α) : ℝ := if Disjoint g T then 0 else 1
def ind (g : Finset α) (i : α) : ℝ := if i ∈ g then 1 else 0
def kill (H : Family α) (r : ℝ) (T : Finset α) := r*∑ g ∈ H, hit g T
def err (H : Family α) (r : ℝ) (T : Finset α) := ∑ i ∈ T, |x H r i|

lemma ind_rate (H : Family α) (r : ℝ) (i : α) : r * ∑ g ∈ H, ind g i = y H r i := by
  simp [ind,y,degree,sum_boole]

lemma count_sum (H : Family α) (r : ℝ) (T : Finset α) :
    r * (∑ g ∈ H, ∑ i ∈ T, ind g i) = ∑ i ∈ T, y H r i := by
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i _ => ind_rate H r i

lemma hit_ub (g T : Finset α) : hit g T ≤ ∑ i ∈ T, ind g i := by
  have hn (i) (_ : i ∈ T) : 0 ≤ ind g i := by unfold ind; split <;> norm_num
  unfold hit
  split
  · exact sum_nonneg hn
  next h =>
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h
    simpa only [ind,ite_eq_left hi] using single_le_sum hn hi'

lemma kill_ub (hr : 0 ≤ r) (H : Family α) (T : Finset α) :
    kill H r T ≤ ∑ i ∈ T, y H r i := by
  rw [← count_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => hit_ub _ _) hr

lemma hit_lb (g T : Finset α) :
    ∑ j ∈ T, ind g j ≤ hit g T + ∑ i ∈ T, ∑ j ∈ T, (if j ∈ g.erase i ∧ i ∈ g then (1:ℝ) else 0) := by
  unfold hit
  split
  next hd =>
    have hh : ∑ j ∈ T, ind g j = 0 :=
      sum_eq_zero fun _ hj => ite_eq_right (fun h => disjoint_left.mp hd h hj)
    rw [hh,zero_add]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  next hd =>
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hd
    have hx := single_le_sum (s := T) (f := fun k => ∑ j ∈ T,
      (if j ∈ g.erase k ∧ k ∈ g then (1:ℝ) else 0)) (fun _ _ =>
        sum_nonneg fun _ _ => by split <;> norm_num) hi'
    apply le_trans _ (add_le_add le_rfl hx)
    rw [← add_sum_erase T (ind g) hi',show ind g i = 1 from ite_eq_left hi]
    apply add_le_add le_rfl
    rw [← add_sum_erase T (fun j => if j ∈ g.erase i ∧ i ∈ g then (1:ℝ) else 0) hi',
        ite_eq_right (by simp),zero_add]
    exact sum_le_sum fun j hj => by simp [ind,hi,(mem_erase.mp hj).1]

lemma kill_lb (hl : Linear H) (hr : 0 ≤ r) (T : Finset α) :
    ∑ i ∈ T, y H r i ≤ kill H r T + r*T.card^2 := by
  rw [← count_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := H) fun g _ => hit_lb g T) hr).trans ?_
  rw [sum_add_distrib,mul_add,kill]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hr
  rw [sum_comm,sq,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  have hb : (T.card:ℝ) = ∑ _j ∈ T, (1:ℝ) := by simp
  rw [hb]
  apply sum_le_sum
  intro j _
  have he : H.filter (fun g => j ∈ g.erase i ∧ i ∈ g) = link H i j := by
    ext
    simp [link_iff,and_comm,and_left_comm,and_assoc]
  rw [sum_boole,he]
  exact N_le hl i j

lemma kill_approx (hl : Linear H) (hr : 0 ≤ r) (T : Finset α) :
    T.card - err H r T - r*T.card^2 ≤ kill H r T := by
  have hh := sum_le_sum (s := T) fun i _ =>
    (show 1-|x H r i| ≤ y H r i by
      have hb := neg_le_abs (x H r i)
      unfold x at *
      linarith only [hb])
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
  exact sub_le_iff_le_add.mpr (hh.trans (kill_lb hl hr T))

lemma err_nn (H : Family α) (r : ℝ) (T : Finset α) : 0 ≤ err H r T :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma kill_union (h : UniformOn 3 S H) (hl : Linear H) (hr : 0 ≤ r)
    (he : e ∈ H) (hf : f ∈ H) :
    5-err H r e-err H r f-36*r-(if e = f then (2:ℝ) else 0) ≤ kill H r (e ∪ f) := by
  have hu := card_union_add_card_inter e f
  rw [(h e he).2,(h f hf).2] at hu
  have hc : ((e ∪ f).card : ℝ) ≤ 6 := by exact_mod_cast (show (e ∪ f).card ≤ 6 by omega)
  have ht : 5 - (if e = f then (2:ℝ) else 0) ≤ ((e ∪ f).card : ℝ) := by
    split
    next h' => subst f; rw [union_idempotent,(h e he).2]; norm_num
    next h' =>
      have hi := hl _ he _ hf h'
      rw [sub_zero]
      exact_mod_cast (show 5 ≤ (e ∪ f).card by omega)
  have hd : err H r (e ∪ f) ≤ err H r e+err H r f := by
    have hh := sum_union_inter (s₁ := e) (s₂ := f) (f := fun i => |x H r i|)
    unfold err
    exact le_trans (le_add_of_nonneg_right (err_nn H r (e ∩ f))) hh.le
  linarith only [ht,hd,kill_approx hl hr (e ∪ f),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) hr]

end Greedy.Triple
end

noncomputable section
namespace Greedy.Triple
open Finset
variable {α : Type} [DecidableEq α] {S e g : Finset α} {H : Family α}
  {i j : α} {r : ℝ}

def walk (S : Finset α) (H : Family α) (r : ℝ) (i j : α)
    (F : Finset α → Finset α → ℝ) :=
  r*∑ v ∈ S, ∑ e ∈ link H i v, ∑ f ∈ link H j v, F e f

lemma walk_const (S : Finset α) (H : Family α) (r : ℝ) (i j : α) (c : ℝ) :
    walk S H r i j (fun _ _ => c) = c*paths S H r i j := by
  unfold walk paths N
  simp only [sum_const,nsmul_eq_mul]
  rw [mul_left_comm c,mul_sum S _ c]
  exact congrArg (r*·) (sum_congr rfl fun _ _ => by ring)

lemma walk_flip (S : Finset α) (H : Family α) (r : ℝ) (i j : α)
    (F : Finset α → Finset α → ℝ) :
    walk S H r i j (fun e f => F f e) = walk S H r j i F :=
  congrArg (r*·) (sum_congr rfl fun _ _ => sum_comm)

lemma walk_mono (S : Finset α) (hr : 0 ≤ r) (i j : α)
    {F G : Finset α → Finset α → ℝ} (h : ∀ e ∈ H, ∀ f ∈ H, F e f ≤ G e f) :
    walk S H r i j F ≤ walk S H r i j G :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum fun e he =>
    sum_le_sum fun f hf => h e (link_iff.mp he).1.1 f (link_iff.mp hf).1.1) hr

lemma walk_sub (S : Finset α) (H : Family α) (r : ℝ) (i j : α)
    (F G : Finset α → Finset α → ℝ) :
    walk S H r i j (fun e f => F e f-G e f) = walk S H r i j F - walk S H r i j G := by
  simp only [walk,sum_sub_distrib,mul_sub]

lemma walk_loss (S : Finset α) (H : Family α) (r : ℝ) (i j : α) (g : Finset α) :
    paths S H r i j - paths S (after H g) r i j =
    walk S H r i j (fun e f => hit g (e ∪ f)) := by
  have hh (k v) : link (after H g) k v = (link H k v).filter (Disjoint g) := by
    ext
    simp only [link_iff,mem_filter,after]
    tauto
  have hn (k v) : N (after H g) k v = ∑ e ∈ link H k v, if Disjoint g e then (1:ℝ) else 0 := by
    rw [sum_boole,N,hh]
  have hc (k v) : N H k v = ∑ _e ∈ link H k v, (1:ℝ) := by simp [N]
  unfold paths walk
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [hn,hn,hc,hc,sum_mul_sum,sum_mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  simp only [hit,disjoint_union_right]
  split_ifs <;> first | tauto | norm_num

def lost (S : Finset α) (H : Family α) (r : ℝ) (i j : α) :=
  r * ∑ g ∈ H, (paths S H r i j - paths S (after H g) r i j)

lemma lost_eq (S : Finset α) (H : Family α) (r : ℝ) (i j : α) :
    lost S H r i j = walk S H r i j (fun e f => kill H r (e ∪ f)) := by
  unfold lost
  simp_rw [walk_loss,walk,kill,← mul_sum]
  congr 2
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def fine (H : Family α) (r : ℝ) (e f : Finset α) :=
  err H r e + (if e = f then 1 else 0)
def bad (S : Finset α) (H : Family α) (r : ℝ) (i j : α) :=
  walk S H r i j (fine H r)

lemma lost_lb (h : UniformOn 3 S H) (hl : Linear H) (hr : 0 ≤ r) (i j : α) :
    (5-36*r)*paths S H r i j-bad S H r i j-bad S H r j i ≤ lost S H r i j := by
  unfold bad
  rw [lost_eq,← walk_const,← walk_flip S H r i j (fine H r),← walk_sub,← walk_sub]
  apply walk_mono S hr i j
  intro e he f hf
  have hh := kill_union h hl hr he hf
  unfold fine
  split_ifs at * <;> first | linarith only [hh] | grind

lemma bad_nn (hr : 0 ≤ r) (S : Finset α) (H : Family α) (i j : α) :
    0 ≤ bad S H r i j :=
  mul_nonneg hr (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (err_nn _ _ _) (by split <;> norm_num))

lemma fine_sum (h : UniformOn 3 S H) (hr : 0 ≤ r) (he : e ∈ H) (v : α) :
    r * ∑ j ∈ S, ∑ f ∈ link H j v, fine H r e f ≤
    2*y H r v*err H r e+3*r := by
  have heq (j) : link H j v = link H v j := by ext; rw [link_iff,link_iff]; grind
  simp_rw [heq,fine,sum_add_distrib]
  rw [mul_add]
  apply add_le_add
  · simp only [sum_const,nsmul_eq_mul,← sum_mul,← mul_assoc]
    exact le_of_eq (by rw [← N_sum h]; rfl)
  rw [links h v (fun _ f => if e = f then 1 else 0)]
  simp only [sum_const,nsmul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq]
  split
  · have hi : ((e.erase v).card : ℝ) ≤ 3 := by
      exact_mod_cast (card_le_card (erase_subset v e)).trans_eq (h e he).2
    linarith only [mul_le_mul_of_nonneg_left hi hr]
  · linarith

end Greedy.Triple
end
