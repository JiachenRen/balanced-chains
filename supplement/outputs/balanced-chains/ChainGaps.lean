import ChainMean
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Gaps in an interval partition. Interior cuts only. -/
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 600000

namespace ChainGaps
abbrev Marks := Finset ℕ
variable {C D : Marks} {x y i j d : ℕ}

def valid (d : ℕ) (C : Marks) := ∀ x ∈ C, 0 < x ∧ x < d

def lo (C : Marks) (i : ℕ) :=
  (insert 0 (C.filter (· ≤ i))).max' (insert_nonempty _ _)

def hi (d : ℕ) (C : Marks) (i : ℕ) :=
  (insert d (C.filter (i < ·))).min' (insert_nonempty _ _)

theorem left (C : Marks) (i : ℕ) : (lo C i = 0 ∨ lo C i ∈ C) ∧ lo C i ≤ i := by
  have h : lo C i ∈ insert 0 (C.filter (· ≤ i)) := max'_mem _ _
  rw [mem_insert,mem_filter] at h
  rcases h with a|⟨a,b⟩
  · exact ⟨.inl a, by omega⟩
  · exact ⟨.inr a,b⟩

theorem right (C : Marks) (a : i < d) :
    (hi d C i = d ∨ hi d C i ∈ C) ∧ i < hi d C i ∧ hi d C i ≤ d := by
  have h : hi d C i ∈ insert d (C.filter (i < ·)) := min'_mem _ _
  have u : hi d C i ≤ d := min'_le _ _ (mem_insert_self _ _)
  rw [mem_insert,mem_filter] at h
  rcases h with b|⟨b,c⟩
  · exact ⟨.inl b,by omega,u⟩
  · exact ⟨.inr b,c,u⟩

theorem lower (a : x ∈ C) (b : x ≤ i) : x ≤ lo C i :=
  le_max' (insert 0 (C.filter (· ≤ i))) _ (mem_insert_of_mem (mem_filter.mpr ⟨a,b⟩))

theorem upper (a : x ∈ C) (b : i < x) : hi d C i ≤ x :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨a,b⟩))

theorem lt_next (a : i < d) (b : j < d) :
    j < hi d C i ↔ lo C j ≤ i := by
  constructor
  · intro h
    by_contra e
    rcases (left C j).1 with z|z
    · omega
    · have := upper (d := d) z (by omega : i < lo C j)
      have := (left C j).2
      omega
  · intro h
    by_contra e
    rcases (right C a).1 with z|z
    · omega
    · have := lower z (by omega : hi d C i ≤ j)
      have lt := (right C a).2.1
      omega

theorem fiber (a : i < d) (b : j < d) (z : i = 0 ∨ i ∈ C) :
    lo C j = i ↔ i ≤ j ∧ j < hi d C i := by
  rw [lt_next a b]
  have := (left C j).2
  constructor
  · intro; omega
  · rintro ⟨h,h'⟩
    rcases z with rfl|z
    · omega
    exact le_antisymm h' (lower z h)

theorem same (C : Marks) (i j : ℕ) :
    lo C i = lo C j ↔ ∀ x ∈ C, (x ≤ i ↔ x ≤ j) := by
  have aux (p q) (h : ∀ x ∈ C, x ≤ p → x ≤ q) : lo C p ≤ lo C q := by
    rcases (left C p).1 with z|z
    · omega
    · exact lower z (h _ z (left C p).2)
  constructor
  · intro h x hx
    have := (left C i).2
    have := (left C j).2
    exact ⟨fun a => (lower hx a).trans (by omega),fun a => (lower hx a).trans (by omega)⟩
  · intro h
    exact le_antisymm (aux i j fun x hx => (h x hx).mp) (aux j i fun x hx => (h x hx).mpr)

theorem lo_union (C D : Marks) (i : ℕ) :
    lo (C ∪ D) i = max (lo C i) (lo D i) := by
  apply le_antisymm
  · rcases (left (C ∪ D) i).1 with z|z
    · omega
    rcases mem_union.mp z with a|a
    · exact le_max_of_le_left (lower a (left _ _).2)
    · exact le_max_of_le_right (lower a (left _ _).2)
  · apply max_le
    · rcases (left C i).1 with z|z
      · omega
      exact lower (mem_union_left _ z) (left _ _).2
    · rcases (left D i).1 with z|z
      · omega
      exact lower (mem_union_right _ z) (left _ _).2

theorem hi_union (C D : Marks) (a : i < d) :
    hi d (C ∪ D) i = min (hi d C i) (hi d D i) := by
  have u := (right (C ∪ D) a).2.2
  apply le_antisymm
  · apply le_min
    · rcases (right C a).1 with z|z
      · omega
      exact upper (mem_union_left _ z) (right _ a).2.1
    · rcases (right D a).1 with z|z
      · omega
      exact upper (mem_union_right _ z) (right _ a).2.1
  · rcases (right (C ∪ D) a).1 with z|z
    · have := (right C a).2.2
      omega
    rcases mem_union.mp z with f|f
    · exact min_le_of_left_le (upper f (right _ a).2.1)
    · exact min_le_of_right_le (upper f (right _ a).2.1)

def length (d : ℕ) (C : Marks) (i : ℕ) := hi d C i - i
def factor (d : ℕ) (C : Marks) (i : ℕ) := (length d C i : ℝ)+1
def mass (d : ℕ) (C : Marks) := ∏ x ∈ insert 0 C, factor d C x
theorem mass_pos (d : ℕ) (C : Marks) : 0 < mass d C :=
  prod_pos fun _ _ => add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos

def gain (a b : ℕ) : ℝ := ((a:ℝ)+1)*((b:ℝ)+1)/((a:ℝ)+b+1)

theorem gain_pos (a b : ℕ) : 0 < gain a b := by unfold gain; positivity

theorem split (h : 0 < x) (hd : x < d) (f : x ∉ C) :
    mass d (insert x C) = mass d C * gain (x-lo C x) (hi d C x-x) := by
  let l := lo C x
  have zl : l ∈ insert 0 C := mem_insert.mpr (left C x).1
  have lx : l < x := by
    have a := (left C x).2
    have b : l ≠ x := by intro e; rw [e,mem_insert] at zl; simp [f,h.ne'] at zl
    exact lt_of_le_of_ne a b
  have u := (right C hd).2.1
  have ud := (right C hd).2.2
  have old : hi d C l = hi d C x := by
    apply le_antisymm
    · rcases (right C hd).1 with z|z
      · have := (right C (lx.trans hd)).2.2; omega
      exact upper z (lx.trans u)
    · have t := right C (lx.trans hd)
      rcases t.1 with z|z
      · omega
      have gt : x < hi d C l := by
        by_contra! no
        have : hi d C l ≤ l := lower z no
        omega
      exact upper z gt
  have new : hi d (insert x C) l = x := by
    refine le_antisymm (upper (mem_insert_self _ _) lx) ?_
    rcases (right (insert x C) (lx.trans hd)).1 with z|z
    · omega
    rcases mem_insert.mp z with eq|a
    · omega
    have := upper (d := d) a (right (insert x C) (lx.trans hd)).2.1
    omega
  have rest (i) (ne : i ≠ l) (m : i ∈ insert 0 C ∨ i = x) :
      factor d (insert x C) i = factor d C i := by
    suffices hi d (insert x C) i = hi d C i by simp [factor,length,this]
    by_cases small : i < x
    · have lt : i < l := by
        rcases m with m|m
        · rcases mem_insert.mp m with z|z
          · omega
          have : i ≤ l := lower z small.le
          omega
        omega
      have c : l ∈ C := (mem_insert.mp zl).resolve_left (by omega)
      have a : hi d C i ≤ l := upper c lt
      apply le_antisymm
      · rcases (right C (small.trans hd)).1 with z|z
        · omega
        exact upper (mem_insert_of_mem z) (right C (small.trans hd)).2.1
      · rcases (right (insert x C) (small.trans hd)).1 with z|z
        · omega
        rcases mem_insert.mp z with z|z
        · omega
        exact upper z (right _ (small.trans hd)).2.1
    · simp [hi,filter_insert,small]
  have e : (∏ i ∈ (insert 0 C).erase l, factor d (insert x C) i) =
      ∏ i ∈ (insert 0 C).erase l, factor d C i :=
    prod_congr rfl fun i hi => rest _ (mem_erase.mp hi).1 (.inl (mem_erase.mp hi).2)
  unfold mass
  rw [show insert 0 (insert x C) = insert x (insert 0 C) by ext; simp [or_left_comm],prod_insert (show x ∉ insert 0 C by simp [h.ne',f]),
    rest x lx.ne' (.inr rfl), ← mul_prod_erase _ (factor d (insert x C)) zl, e,
    ← mul_prod_erase _ (factor d C) zl]
  have eq : (hi d C x - l : ℕ) = (x-l)+(hi d C x-x) := by omega
  change _ = _ * gain (x-l) _
  unfold factor length gain
  rw [old,new,eq,Nat.cast_add]
  rw [← mul_div_assoc,eq_div_iff (by positivity)]
  ring


theorem shift (d : ℕ) (C D : Marks) (x : ℕ) (p : 0 < x) (q : x < d)
    (f : x ∉ C) (g : x ∉ D) (K : ℝ)
    (b : gain (x-lo C x) (hi d C x-x) ≤
      K * gain (x-lo (C ∪ D) x) (hi d (C ∪ D) x-x)) :
    mass d (insert x C) * mass d D / mass d (insert x C ∪ D) ≤
      K * (mass d C * mass d D / mass d (C ∪ D)) := by
  rw [insert_union, split p q f, split p q (show x ∉ C ∪ D by simp [f,g])]
  rw [div_le_iff₀ (mul_pos (mass_pos _ _) (gain_pos _ _))]
  rw [mul_assoc K (_ / _) _,← mul_assoc (_ / _) (mass _ _) _,div_mul_cancel₀ _ (mass_pos _ _).ne']
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left b (mul_pos (mass_pos d C) (mass_pos d D)).le

theorem first_cost {a b r H : ℕ} (ha : a ≤ H) (hb : b ≤ H) (hr : a ≤ r ∨ H ≤ 3*r) :
    gain a b ≤ 2 * gain r b := by
  have h := ChainMean.crop_first a b r H (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by exact_mod_cast ha) (by exact_mod_cast hb) (by
      rcases hr with h|h
      · exact min_le_of_left_le (by exact_mod_cast h)
      · exact min_le_of_right_le (by rw [div_le_iff₀ (by norm_num),mul_comm];exact_mod_cast h))
  unfold gain
  rw [← mul_div_assoc, div_le_div_iff (by positivity) (by positivity)]
  simpa only [mul_left_comm,mul_comm,mul_assoc] using
    mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ b+1 by positivity)

theorem joint_cost {a b r s H : ℕ} (ha : a ≤ H) (hb : b ≤ H)
    (hr : a ≤ r ∨ H ≤ 3*r) (hs : b ≤ s ∨ 2*H ≤ 3*s) :
    gain a b ≤ (9/4) * gain r s := by
  have h := ChainMean.crop_joint a b r s H (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast ha) (by exact_mod_cast hb) (by
      rcases hr with h|h
      · exact min_le_of_left_le (by exact_mod_cast h)
      · exact min_le_of_right_le (by rw [div_le_iff₀ (by norm_num),mul_comm];exact_mod_cast h)) (by
      rcases hs with h|h
      · exact min_le_of_left_le (by exact_mod_cast h)
      · exact min_le_of_right_le (by rw [div_le_iff₀ (by norm_num),mul_comm _ (3:ℝ)];exact_mod_cast h))
  unfold gain
  rw [div_mul_div_comm,div_le_div_iff (by positivity) (by positivity)]
  linarith only [h]

theorem gain_swap (a b) : gain a b = gain b a := by unfold gain; ring

end ChainGaps
end
