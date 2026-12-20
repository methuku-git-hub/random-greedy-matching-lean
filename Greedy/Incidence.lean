module

public import Greedy.Game

@[expose] public section

/-!
# Counting edge losses and squared jumps
-/

noncomputable section
namespace Greedy
open Finset
variable {α : Type} [DecidableEq α] [Weights α] {S e g : Finset α} {H : Family α}
    {v i : α} {k : ℕ} {r q : ℝ}

def y (H : Family α) (r : ℝ) (v : α) := r * degree H v
def x (H : Family α) (r : ℝ) (v : α) := y H r v - 1
def loss (H : Family α) (r : ℝ) (v : α) (g : Finset α) := y H r v - y (after H g) r v
def B (H : Family α) (r : ℝ) (v : α) := r * ∑ᵂ g ∈ miss H v, loss H r v g
def C (H : Family α) (r : ℝ) (f : α → ℝ) (v : α) :=
  r * ∑ᵂ e ∈ star H v, ∑ i ∈ e.erase v, f i

omit [Weights α] in
@[simp] lemma mem_star : e ∈ star H v ↔ e ∈ H ∧ v ∈ e := mem_filter
omit [Weights α] in
@[simp] lemma mem_miss : e ∈ miss H v ↔ e ∈ H ∧ v ∉ e := mem_filter

lemma y_nn (hr : 0 ≤ r) (H : Family α) (i : α) : 0 ≤ y H r i := mul_nonneg hr (mass_nn _)

lemma y_pos (hr : 0 < r) (he : e ∈ H) (hv : v ∈ e) : 0 < y H r v :=
  mul_pos hr (mass_pos ⟨e,mem_filter.mpr ⟨he,hv⟩⟩)

lemma incidence (h : UniformOn k S H) (f : α → Finset α → ℝ) :
    ∑ v ∈ S, ∑ᵂ e ∈ star H v, f v e = ∑ᵂ e ∈ H, ∑ v ∈ e, f v e := by
  simp only [esum,mul_sum]
  apply sum_comm'
  intro v e
  simp only [mem_star]
  exact ⟨fun t => t.2.symm, fun t => ⟨(h e t.2).1 t.1, t.symm⟩⟩

lemma incidence_y (h : UniformOn k S H) (r : ℝ) (f : α → ℝ) :
    r * (∑ᵂ e ∈ H, ∑ v ∈ e, f v) = ∑ v ∈ S, y H r v * f v := by
  rw [← incidence h (fun v _ => f v),mul_sum]
  simp only [econst,y,degree,mul_assoc]

def link (H : Family α) (i j : α) := (star H i).filter (j ∈ Finset.erase · i)
def N (H : Family α) (i j : α) : ℝ := mass (link H i j)

variable {j : α}
omit [Weights α] in
lemma link_iff : e ∈ link H i j ↔ (e ∈ H ∧ i ∈ e) ∧ j ≠ i ∧ j ∈ e := by
  simp [link]

lemma N_symm (H : Family α) (i j : α) : N H i j = N H j i := by
  have he : link H i j = link H j i := by ext; rw [link_iff,link_iff]; grind
  rw [N,N,he]

lemma N_nn (H : Family α) (i j : α) : 0 ≤ N H i j := mass_nn _

lemma N_le (hl : PairBound H) (i j : α) : N H i j ≤ 1 := by
  by_cases hj : j = i
  · subst j; simp [N,link,mass]
  apply le_trans _ (hl i j hj)
  apply mass_mono
  exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,(link_iff.mp he).2.2⟩

def hit (g T : Finset α) : ℝ := if Disjoint g T then 0 else 1
def ind (g : Finset α) (i : α) : ℝ := if i ∈ g then 1 else 0
def kill (H : Family α) (r : ℝ) (T : Finset α) := r*∑ᵂ g ∈ H, hit g T
def err (H : Family α) (r : ℝ) (T : Finset α) := ∑ i ∈ T, |x H r i|

lemma ind_rate (H : Family α) (r : ℝ) (i : α) : r * ∑ᵂ g ∈ H, ind g i = y H r i := by
  simp only [ind,← efilter,econst,mul_one,y,degree,star]

lemma count_sum (H : Family α) (r : ℝ) (T : Finset α) :
    r * (∑ᵂ g ∈ H, ∑ i ∈ T, ind g i) = ∑ i ∈ T, y H r i := by
  rw [evcomm,mul_sum]
  exact sum_congr rfl fun i _ => ind_rate H r i

omit [Weights α] in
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
  exact mul_le_mul_of_nonneg_left (ele fun _ _ => hit_ub _ _) hr

omit [Weights α] in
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

lemma kill_lb (hl : PairBound H) (hr : 0 ≤ r) (T : Finset α) :
    ∑ i ∈ T, y H r i ≤ kill H r T + r*T.card^2 := by
  rw [← count_sum]
  refine (mul_le_mul_of_nonneg_left (ele (H := H) fun g _ => hit_lb g T) hr).trans ?_
  rw [eadd,mul_add,kill]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hr
  rw [evcomm,sq,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [evcomm]
  have hb : (T.card:ℝ) = ∑ _j ∈ T, (1:ℝ) := by simp
  rw [hb]
  apply sum_le_sum
  intro j _
  have he : H.filter (fun g => j ∈ g.erase i ∧ i ∈ g) = link H i j := by
    ext
    simp [link_iff,and_comm,and_left_comm,and_assoc]
  rw [← efilter,he,econst,mul_one]
  exact N_le hl i j

lemma loss_edges (H : Family α) (r : ℝ) (v : α) (g : Finset α) :
    loss H r v g = r * ∑ᵂ e ∈ star H v, hit g e := by
  have he : star (after H g) v = (star H v).filter (Disjoint g) := by
    ext e
    simp [after,star,and_left_comm,and_comm]
  have hy (K : Family α) : degree K v = ∑ᵂ _e ∈ star K v, (1:ℝ) := by rw [econst,mul_one]; rfl
  rw [loss,y,y,hy,hy,he,efilter,← mul_sub,← esub]
  apply congrArg (r * ·)
  exact econgr fun e _ => by unfold hit; split <;> simp

lemma loss_nn (hr : 0 ≤ r) (H : Family α) (v : α) (g : Finset α) :
    0 ≤ loss H r v g := by
  rw [loss_edges]
  exact mul_nonneg hr (enn fun _ _ => by unfold hit; split <;> norm_num)

lemma loss_N (hg : g ∈ miss H v) (hr : 0 ≤ r) :
    loss H r v g ≤ r * ∑ j ∈ g, N H v j := by
  rw [loss_edges]
  apply mul_le_mul_of_nonneg_left _ hr
  have hi (e) (_ : e ∈ star H v) : hit g e ≤ ∑ j ∈ g, ind e j := by
    simpa only [hit,disjoint_comm] using hit_ub e g
  refine (ele hi).trans ?_
  · rw [evcomm]
    apply sum_le_sum
    intro j hj
    have hne : j ≠ v := by rintro rfl; exact (mem_miss.mp hg).2 hj
    simp only [ind, ← efilter, econst,mul_one,N,link,mem_erase]
    exact mass_mono (fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,hne,(mem_filter.mp he).2⟩)

lemma loss_le (hl : PairBound H) (hg : g ∈ miss H v) (hr : 0 ≤ r) :
    loss H r v g ≤ g.card * r := by
  apply (loss_N hg hr).trans
  rw [mul_comm (g.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hr
  simpa using sum_le_sum (s := g) fun j _ => N_le hl v j

lemma loss_rate (H : Family α) (r : ℝ) (v : α) :
    B H r v = r * ∑ᵂ e ∈ star H v, (kill H r e - y H r v) := by
  unfold B
  simp_rw [loss_edges,← mule]
  rw [ecomm,mule (star H v)]
  have h (e) (he : e ∈ star H v) :
      r * (∑ᵂ g ∈ miss H v, hit g e) = kill H r e - y H r v := by
    have ha : (∑ᵂ g ∈ star H v, hit g e) = degree H v := by
      rw [show degree H v = mass (star H v) * 1 by rw [mul_one]; rfl,← econst]
      apply econgr
      intro g hg
      exact ite_eq_right (not_disjoint_iff.mpr ⟨v,(mem_star.mp hg).2,(mem_star.mp he).2⟩)
    rw [kill,← esplit H (fun g => v ∈ g)]
    change _ = r*((∑ᵂ g ∈ star H v, hit g e)+(∑ᵂ g ∈ miss H v, hit g e))-_
    rw [ha,y]; ring
  rw [econgr h]

lemma B_upper (hr : 0 ≤ r) (H : Family α) (v : α) :
    B H r v ≤ C H r (y H r) v := by
  rw [loss_rate,C]
  apply mul_le_mul_of_nonneg_left _ hr
  apply ele
  intro e he
  rw [sum_erase_eq_sub (mem_star.mp he).2]
  exact sub_le_sub (kill_ub hr H e) le_rfl

def excess (H : Family α) (r : ℝ) (v : α) := C H r (y H r) v - B H r v

lemma excess_bounds (hl : PairBound H) (h : UniformOn k S H) (hr : 0 ≤ r) (v : α) :
    0 ≤ excess H r v ∧ excess H r v ≤ k^2*r*y H r v := by
  refine ⟨sub_nonneg.mpr (B_upper hr H v),?_⟩
  rw [excess,loss_rate,C,← mul_sub,← esub]
  have hh : (k:ℝ)^2*r*y H r v = r*(∑ᵂ _e ∈ star H v, r*k^2) := by
    rw [econst,y,degree]; ring
  rw [hh]
  apply mul_le_mul_of_nonneg_left _ hr
  apply ele
  intro e he
  rw [sum_erase_eq_sub (mem_star.mp he).2,← (h e (mem_star.mp he).1).2]
  linarith only [kill_lb hl hr e]

lemma rate_shift (h : UniformOn k S H) (hk : (k : ℝ) = q+1)
    (r : ℝ) (v : α) : q * y H r v - B H r v = -C H r (x H r) v + excess H r v := by
  have hh (e) (he : e ∈ star H v) : (∑ i ∈ e.erase v, x H r i) =
      (∑ i ∈ e.erase v, y H r i) - q := by
    obtain ⟨he,hv⟩ := mem_star.mp he
    simp only [x,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hv,
      (h e he).2]
    rw [Nat.cast_sub (show 1 ≤ k by rw [← (h e he).2]; exact card_pos.mpr ⟨v,hv⟩),hk,Nat.cast_one,add_sub_cancel_right]
  unfold excess C
  rw [econgr hh,esub,econst]
  unfold y degree
  ring

lemma sum_C (h : UniformOn k S H) (hk : (k : ℝ) = q+1) (r : ℝ) (f : α → ℝ) :
    ∑ v ∈ S, C H r f v = q * ∑ i ∈ S, y H r i * f i := by
  unfold C
  rw [← mul_sum,incidence h, ← incidence_y h, mul_left_comm q, mule H _ q]
  congr 1
  apply econgr
  intro e he
  rw [sum_congr rfl (fun i hi => sum_erase_eq_sub (f := f) hi),sum_sub_distrib,
      sum_const,nsmul_eq_mul,(h e he).2,hk]
  ring

end Greedy
end

noncomputable section
namespace Greedy
open Finset
variable {α : Type} [DecidableEq α] [Weights α] {S : Finset α} {H : Family α}
    {k : ℕ} {r q : ℝ}

lemma bracket (H : Family α) (S : Finset α) (r : ℝ)
    (b : α → ℝ) (a : Finset α → α → ℝ) :
    jump H r (∑ i ∈ S, b i) (fun g => ∑ i ∈ S \ g, a g i) =
    ∑ i ∈ S, (-y H r i*b i + r * ∑ᵂ g ∈ miss H i, (a g i - b i)) := by
  unfold jump
  simp_rw [sdiff_eq_filter, sum_filter, ← sum_sub_distrib]
  rw [evcomm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← esplit H (fun g => i ∈ g)]
  have h₁ : (∑ᵂ g ∈ H.filter (fun g => i ∈ g), ((if i ∉ g then a g i else 0) - b i)) =
      degree H i * (-b i) := by
    rw [degree,← econst]
    exact econgr fun g hg => by simp [(mem_filter.mp hg).2]
  have h₂ : (∑ᵂ g ∈ H.filter (fun g => i ∉ g), ((if i ∉ g then a g i else 0) - b i)) =
      ∑ᵂ g ∈ miss H i, (a g i - b i) :=
    econgr fun g hg => by rw [ite_eq_left (mem_filter.mp hg).2]
  rw [h₁,h₂,y]
  ring

def variance (H : Family α) (r : ℝ) (i : α) :=
  r * ∑ᵂ g ∈ miss H i, loss H r i g ^ 2

lemma variance_le (hl : PairBound H) (h : UniformOn k S H) (hr : 0 ≤ r) (i : α) :
    variance H r i ≤ k*r*B H r i := by
  unfold variance B
  rw [mul_left_comm (k*r : ℝ), mule (miss H i) _ (k*r : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hr
  apply ele
  intro g hg
  have hb := loss_le hl hg hr
  rw [(h g (mem_miss.mp hg).1).2] at hb
  rw [sq]
  exact mul_le_mul_of_nonneg_right hb (loss_nn hr _ _ _)

lemma variance_sum (hl : PairBound H) (h : UniformOn k S H) (hk : (k:ℝ) = q+1)
    (_hq : 0 ≤ q) (hr : 0 ≤ r) :
    ∑ i ∈ S, variance H r i ≤ ∑ i ∈ S, (k*r*q*y H r i^2) := by
  refine (sum_le_sum (s := S) fun i _ => variance_le hl h hr i).trans ?_
  refine (sum_le_sum (s := S) fun i _ => mul_le_mul_of_nonneg_left (B_upper hr H i)
    (show 0 ≤ (k:ℝ)*r by positivity)).trans_eq ?_
  rw [← mul_sum, sum_C h hk, ← mul_assoc,mul_sum]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq α] in
lemma jump_scale (H : Family α) (r w b : ℝ) (a : Finset α → ℝ) :
    jump H r (w*b) (fun g => w*a g) = w*jump H r b a := by
  unfold jump
  simp_rw [← mul_sub, ← mule]
  ring

omit [DecidableEq α] in
lemma jump_add (H : Family α) (r b c : ℝ) (a d : Finset α → ℝ) :
    jump H r (b+c) (fun g => a g + d g) = jump H r b a + jump H r c d := by
  unfold jump
  simp_rw [add_sub_add_comm, eadd, mul_add]

def X (S : Finset α) (H : Family α) (r : ℝ) := ∑ v ∈ S, x H r v ^ 2

lemma jump_W (S : Finset α) (H : Family α) (r : ℝ) :
    jump H r S.card (fun g => (↑(S \ g).card : ℝ)) = ∑ i ∈ S, -y H r i := by
  simpa using bracket H S r (fun _ => 1) (fun _ _ => 1)

lemma jump_X (S : Finset α) (H : Family α) (r : ℝ) :
    jump H r (X S H r) (fun g => X (S \ g) (after H g) r) =
    ∑ i ∈ S, (-y H r i * x H r i^2 - 2*x H r i*B H r i + variance H r i) := by
  unfold X
  rw [bracket H S r (fun i => x H r i^2) (fun g i => x (after H g) r i ^ 2)]
  apply sum_congr rfl
  intro i _
  have hj (g : Finset α) : x (after H g) r i ^ 2 - x H r i ^ 2 =
      -2*x H r i*loss H r i g + loss H r i g ^ 2 := by
    unfold x loss
    ring
  simp_rw [hj,eadd, ← mule]
  unfold B variance
  ring

end Greedy
end
