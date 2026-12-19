module

public import Greedy.Game

@[expose] public section

/-!
# Counting edge losses and squared jumps
-/

noncomputable section
namespace Greedy
open Finset
variable {α : Type} [DecidableEq α] {S e g : Finset α} {H : Family α}
    {v i : α} {k : ℕ} {r q : ℝ}

def star (H : Family α) (v : α) := H.filter (v ∈ ·)
def miss (H : Family α) (v : α) := H.filter (v ∉ ·)
def y (H : Family α) (r : ℝ) (v : α) := r * degree H v
def x (H : Family α) (r : ℝ) (v : α) := y H r v - 1
def loss (H : Family α) (r : ℝ) (v : α) (g : Finset α) := y H r v - y (after H g) r v
def B (H : Family α) (r : ℝ) (v : α) := r * ∑ g ∈ miss H v, loss H r v g
def C (H : Family α) (r : ℝ) (f : α → ℝ) (v : α) :=
  r * ∑ e ∈ star H v, ∑ i ∈ e.erase v, f i

@[simp] lemma mem_star : e ∈ star H v ↔ e ∈ H ∧ v ∈ e := mem_filter
@[simp] lemma mem_miss : e ∈ miss H v ↔ e ∈ H ∧ v ∉ e := mem_filter

lemma y_nn (hr : 0 ≤ r) (H : Family α) (i : α) : 0 ≤ y H r i := by unfold y; positivity

lemma y_pos (hr : 0 < r) (he : e ∈ H) (hv : v ∈ e) : 0 < y H r v :=
  mul_pos hr (Nat.cast_pos.mpr (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩⟩))

lemma incidence (h : UniformOn k S H) (f : α → Finset α → ℝ) :
    ∑ v ∈ S, ∑ e ∈ star H v, f v e = ∑ e ∈ H, ∑ v ∈ e, f v e := by
  apply sum_comm'
  intro v e
  simp only [mem_star]
  exact ⟨fun t => t.2.symm, fun t => ⟨(h e t.2).1 t.1, t.symm⟩⟩

lemma incidence_y (h : UniformOn k S H) (r : ℝ) (f : α → ℝ) :
    r * (∑ e ∈ H, ∑ v ∈ e, f v) = ∑ v ∈ S, y H r v * f v := by
  rw [← incidence h (fun v _ => f v),mul_sum]
  simp only [sum_const,nsmul_eq_mul,y,degree,star,mul_assoc]

lemma Linear.pair (hl : Linear H) (he : e ∈ H) (hve : v ∈ e) (hie : i ∈ e)
    (hg : g ∈ H) (hvg : v ∈ g) (hig : i ∈ g) (hne : i ≠ v) : e = g := by
  by_contra h
  exact hne (card_le_one.mp (hl e he g hg h) _ (mem_inter.mpr ⟨hie,hig⟩)
    _ (mem_inter.mpr ⟨hve,hvg⟩))

lemma loss_edges (H : Family α) (r : ℝ) (v : α) (g : Finset α) :
    loss H r v g = ∑ e ∈ star H v, if Disjoint g e then 0 else r := by
  have he : star (after H g) v = (star H v).filter (Disjoint g) := by
    ext e
    simp [after,and_left_comm,and_comm]
  have hy (K : Family α) : y K r v = ∑ _e ∈ star K v, r := by
    simp [y,degree,star,mul_comm]
  rw [loss,hy,hy,he,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  split <;> simp

lemma loss_count (hl : Linear H) (hg : g ∈ miss H v) (r : ℝ) :
    loss H r v g = ∑ e ∈ star H v, ∑ i ∈ e.erase v, if i ∈ g then r else 0 := by
  obtain ⟨hg,hv⟩ := mem_miss.mp hg
  rw [loss_edges]
  apply sum_congr rfl
  intro e he
  obtain ⟨he,hve⟩ := mem_star.mp he
  split
  next hd =>
    symm
    exact sum_eq_zero fun i hi => ite_eq_right (fun h => disjoint_left.mp hd h (mem_of_mem_erase hi))
  next hd =>
    obtain ⟨i,hi,hie⟩ := not_disjoint_iff.mp hd
    have hne : g ≠ e := by rintro rfl; contradiction
    rw [sum_eq_single_of_mem i (mem_erase.mpr ⟨by rintro rfl; contradiction,hie⟩),ite_eq_left hi]
    intro j hj hji
    exact ite_eq_right fun hjg => hji (card_le_one.mp (hl g hg e he hne) _
      (mem_inter.mpr ⟨hjg,mem_of_mem_erase hj⟩) _ (mem_inter.mpr ⟨hi,hie⟩))

lemma loss_nn (hr : 0 ≤ r) (H : Family α) (v : α) (g : Finset α) :
    0 ≤ loss H r v g := by
  rw [loss_edges]
  exact sum_nonneg fun _ _ => by split <;> first | assumption | exact le_rfl

lemma loss_le (hl : Linear H) (hg : g ∈ miss H v) (hr : 0 ≤ r) :
    loss H r v g ≤ g.card * r := by
  rw [loss_count hl hg, ← nsmul_eq_mul, ← sum_const]
  have hn : v ∉ g := (mem_miss.mp hg).2
  have hx (e : Finset α) : (∑ i ∈ e.erase v, if i ∈ g then r else 0) =
      ∑ i ∈ g, if i ∈ e then r else 0 := by
    rw [sum_erase e (f := fun i => if i ∈ g then r else 0) (ite_eq_right hn)]
    simp only [sum_ite_mem,inter_comm]
  simp_rw [hx]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  have hp : ((star H v).filter (i ∈ ·)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter,mem_star] at ha hb
    exact hl.pair ha.1.1 ha.1.2 ha.2 hb.1.1 hb.1.2 hb.2 (by rintro rfl; contradiction)
  exact mul_le_of_le_one_left hr (by exact_mod_cast hp)

lemma loss_rate (hl : Linear H) (r : ℝ) (v : α) :
    B H r v = C H r (fun i => y H r i - r) v := by
  unfold B C
  congr 1
  rw [sum_congr rfl (fun _ hg => loss_count hl hg r),sum_comm]
  apply sum_congr rfl
  intro e he
  obtain ⟨he,hve⟩ := mem_star.mp he
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hne,hie⟩ := mem_erase.mp hi
  have hs : (miss H v).filter (i ∈ ·) = (star H i).erase e := by
    ext g
    simp only [mem_filter,mem_miss,mem_erase,mem_star]
    exact ⟨fun h => ⟨by rintro rfl; exact h.1.2 hve,h.1.1,h.2⟩,
      fun h => ⟨⟨h.2.1, fun hv => h.1 (hl.pair h.2.1 hv h.2.2 he hve hie hne)⟩, h.2.2⟩⟩
  rw [← sum_filter,hs,sum_erase_eq_sub (mem_star.mpr ⟨he,hie⟩)]
  simp [star,y,degree,mul_comm]

lemma rate_shift (hl : Linear H) (h : UniformOn k S H) (hk : (k : ℝ) = q+1)
    (r : ℝ) (v : α) : q * y H r v - B H r v = -C H r (x H r) v + q*r*y H r v := by
  rw [loss_rate hl]
  have hh (e) (he : e ∈ star H v) : (∑ i ∈ e.erase v, (y H r i - r)) =
      (∑ i ∈ e.erase v, x H r i) + q*(1-r) := by
    obtain ⟨he,hv⟩ := mem_star.mp he
    have hc : ((e.erase v).card : ℝ) = q := by
      rw [card_erase_of_mem hv,Nat.cast_sub (card_pos.mpr ⟨v,hv⟩), (h e he).2, hk,Nat.cast_one]
      ring
    rw [← hc, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold x; ring
  unfold C
  rw [sum_congr rfl hh,sum_add_distrib,sum_const,nsmul_eq_mul]
  unfold y degree star
  ring

lemma sum_C (h : UniformOn k S H) (hk : (k : ℝ) = q+1) (r : ℝ) (f : α → ℝ) :
    ∑ v ∈ S, C H r f v = q * ∑ i ∈ S, y H r i * f i := by
  unfold C
  rw [← mul_sum,incidence h, ← incidence_y h, mul_left_comm q, mul_sum H _ q]
  congr 1
  apply sum_congr rfl
  intro e he
  rw [sum_congr rfl (fun i hi => sum_erase_eq_sub (f := f) hi),sum_sub_distrib,
      sum_const,nsmul_eq_mul,(h e he).2,hk]
  ring

end Greedy
end

noncomputable section
namespace Greedy
open Finset
variable {α : Type} [DecidableEq α] {S : Finset α} {H : Family α}
    {k : ℕ} {r q : ℝ}

lemma bracket (H : Family α) (S : Finset α) (r : ℝ)
    (b : α → ℝ) (a : Finset α → α → ℝ) :
    jump H r (∑ i ∈ S, b i) (fun g => ∑ i ∈ S \ g, a g i) =
    ∑ i ∈ S, (-y H r i*b i + r * ∑ g ∈ miss H i, (a g i - b i)) := by
  unfold jump
  simp_rw [sdiff_eq_filter, sum_filter, ← sum_sub_distrib]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter_add_sum_filter_not H (fun g => i ∈ g)]
  have h₁ : (∑ g ∈ H with i ∈ g, ((if i ∉ g then a g i else 0) - b i)) =
      degree H i * (-b i) := by
    rw [show degree H i = (star H i).card from rfl,← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun g hg => by simp [(mem_filter.mp hg).2]
  have h₂ : (∑ g ∈ H with i ∉ g, ((if i ∉ g then a g i else 0) - b i)) =
      ∑ g ∈ miss H i, (a g i - b i) :=
    sum_congr rfl fun g hg => by rw [ite_eq_left (mem_filter.mp hg).2]
  rw [h₁,h₂,y]
  ring

def variance (H : Family α) (r : ℝ) (i : α) :=
  r * ∑ g ∈ miss H i, loss H r i g ^ 2

lemma variance_le (hl : Linear H) (h : UniformOn k S H) (hr : 0 ≤ r) (i : α) :
    variance H r i ≤ k*r*B H r i := by
  unfold variance B
  rw [mul_left_comm (k*r : ℝ), mul_sum (miss H i) _ (k*r : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hr
  apply sum_le_sum
  intro g hg
  have hb := loss_le hl hg hr
  rw [(h g (mem_miss.mp hg).1).2] at hb
  rw [sq]
  exact mul_le_mul_of_nonneg_right hb (loss_nn hr _ _ _)

lemma variance_sum (hl : Linear H) (h : UniformOn k S H) (hk : (k:ℝ) = q+1)
    (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ∑ i ∈ S, variance H r i ≤ ∑ i ∈ S, (k*r*q*y H r i^2) := by
  refine (sum_le_sum (s := S) fun i _ => variance_le hl h hr i).trans ?_
  simp_rw [loss_rate hl, ← mul_sum, sum_C h hk]
  rw [← mul_assoc, mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_nonneg (y_nn hr H i) hr]

omit [DecidableEq α] in
lemma jump_scale (H : Family α) (r w b : ℝ) (a : Finset α → ℝ) :
    jump H r (w*b) (fun g => w*a g) = w*jump H r b a := by
  unfold jump
  simp_rw [← mul_sub, ← mul_sum]
  ring

omit [DecidableEq α] in
lemma jump_add (H : Family α) (r b c : ℝ) (a d : Finset α → ℝ) :
    jump H r (b+c) (fun g => a g + d g) = jump H r b a + jump H r c d := by
  unfold jump
  simp_rw [add_sub_add_comm, sum_add_distrib, mul_add]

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
  simp_rw [hj,sum_add_distrib, ← mul_sum]
  unfold B variance
  ring

end Greedy
end
