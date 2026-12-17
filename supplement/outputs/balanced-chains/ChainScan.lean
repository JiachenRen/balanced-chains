import ChainLayout
import ChainGrid

/-! The overlap tree on the actual slot axes. Number a nonroot vertex
by the time at which its block first appears. Unused times get empty
vertices. This avoids arbitrary choices of a traversal or edge order. -/
noncomputable section
namespace ChainScan
open Equiv Finset ChainGaps ChainSchedules ChainSchedules.Tree ChainSides ChainGrid ChainDraw
open ChainSwaps (Block depth)
open scoped Classical
set_option maxHeartbeats 650000

variable {d : ℕ} {l r : Tree} {C D : Marks} {a b : ℕ}
def start (C : Marks) (i : Fin d) : Fin d := ⟨lo C i,lt_of_le_of_lt (left _ _).2 i.isLt⟩
def L (C : Marks) (i : Fin d) : Block d :=
  if lo C i = 0 then none else some (start C i)
def R (D : Marks) (i : Fin d) : Block d := some (start D i)
def apart (C D : Marks) := 0 ∉ C ∧ ∀ i ∈ C, i ∉ D

theorem agreeL (i j : Fin d) : L C i = L C j ↔ lo C i = lo C j := by
  unfold L
  split <;> split <;> simp_all [start,Fin.ext_iff]; omega

theorem agreeR (i j : Fin d) : R D i = R D j ↔ lo D i = lo D j := by
  simp [R,start,Fin.ext_iff]

theorem zeroL (i : Fin d) : L C i = none ↔ lo C i = 0 := by simp [L]
theorem someL (i j : Fin d) :
    L C i = some j ↔ lo C i = j.val ∧ j.val ≠ 0 := by
  unfold L
  split <;> simp_all [start,Fin.ext_iff]; omega
theorem someR (i j : Fin d) :
    R D i = some j ↔ lo D i = j.val := by simp [R,start,Fin.ext_iff]

theorem unequal (h : apart C D) (i j : Fin d) : L C i ≠ R D j := by
  intro e
  obtain ⟨p,q⟩ := (someL i (start D j)).mp e
  change lo C i = lo D j at p
  change lo D j ≠ 0 at q
  exact h.2 _ ((left C i).1.resolve_left (by omega))
    (by rw [p];exact (left D j).1.resolve_left q)

theorem earlyR (i : Fin d) :
    depth (R D i) < depth (L C i) ↔ lo D i < lo C i := by
  unfold L
  split <;> simp_all [R,start,depth]

theorem earlyL (h : apart C D) (i : Fin d) :
    depth (L C i) < depth (R D i) ↔ lo C i ≤ lo D i := by
  have a := unequal h i i
  unfold L R at *
  split <;> simp_all [depth,start,Fin.ext_iff]; omega

theorem earlier (i : Fin d) (p : lo D i ≤ lo C i) :
    lo D (start C i) = lo D i := by
  apply (same D _ _).mpr
  intro x hx
  change x ≤ lo C i ↔ _
  exact ⟨fun e => e.trans (left C i).2,fun e => (lower hx e).trans p⟩

variable (hl : width l = d) (hr : width r = d)

def la := axis (Equiv.refl (Fin d)) l hl
def ra := axis (Equiv.refl (Fin d)) r hr

def label (hl : width l = d) (hr : width r = d) (C D : Marks) :
    Slot l ⊕ Slot r → Block d := Sum.elim (L C ∘ la hl) (R D ∘ ra hr)

theorem right_flip (x : Slot l) : label hl hr C D (cross l r hl hr (Sum.inl x)) =
    R D (la hl x) := by simp [label,cross,la,ra]

theorem left_flip (x : Slot r) : label hl hr C D (cross l r hl hr (Sum.inr x)) =
    L C (ra hr x) := by simp [label,cross,la,ra]

theorem parent (h : apart C D) (z : Slot l ⊕ Slot r) (i : Fin d)
    (e : label hl hr C D z = some i)
    (p : depth (label hl hr C D (cross l r hl hr z)) < depth (label hl hr C D z)) :
    label hl hr C D (cross l r hl hr z) = if i.val ∈ C then R D i else L C i := by
  cases z with
  | inl x =>
    rw [right_flip] at p ⊢
    change L C (la hl x) = some i at e
    have w := (someL _ _).mp e
    have eq : i = start C (la hl x) := Fin.ext w.1.symm
    have m : i.val ∈ C := by
      rw [← w.1]
      exact (left _ _).1.resolve_left (by omega)
    rw [if_pos m,eq,agreeR]
    exact (earlier _ ((earlyR _).mp p).le).symm
  | inr x =>
    rw [left_flip] at p ⊢
    change R D (ra hr x) = some i at e
    have w := (someR _ _).mp e
    have eq : i = start D (ra hr x) := Fin.ext w.symm
    have m : i.val ∉ C := by
      intro a
      rcases (left D (ra hr x)).1 with y|y
      · exact h.1 (by simpa only [← w,y] using a)
      · exact h.2 _ a (by rw [← w];exact y)
    rw [if_neg m,eq,agreeL]
    exact (earlier _ ((earlyL h _).mp p)).symm

theorem shape (h : apart C D) : ChainLayout.Shape (label hl hr C D) (cross l r hl hr) := by
  constructor
  · intro z
    cases z <;> simp [cross]
  · intro z
    have ne (i : Fin d) : depth (L C i) ≠ depth (R D i) := by
      rcases lt_or_ge (lo D i) (lo C i) with a|a
      · exact ((earlyR i).mpr a).ne'
      · exact ((earlyL h i).mpr a).ne
    cases z with
    | inl x => rw [right_flip]; exact (ne (la hl x)).symm
    | inr x => rw [left_flip]; exact ne (ra hr x)
  · intro i
    let p := if i.val ∈ C then R D i else L C i
    by_cases e : depth p < depth (some i)
    · exact ⟨p,e,fun z a b => parent hl hr h z i a b⟩
    refine ⟨none,by simp [depth],?_⟩
    intro z a b
    rw [parent hl hr h _ _ a b,a] at b
    exact (e b).elim

def pop (d : ℕ) (C : Marks) (i : ℕ) := ∑ z : Fin d, if lo C z = i then 1 else (0:ℕ)

theorem missing (d : ℕ) (e : a ∉ insert 0 C) : pop d C a = 0 := by
  apply sum_eq_zero
  intro i _
  exact if_neg (fun h => e (by rw [← h]; exact mem_insert.mpr (left _ _).1))

theorem population (p : a < d) (e : a ∈ insert 0 C) :
    pop d C a = ChainGaps.length d C a := by
  let Z := {i : Fin d // lo C i = a}
  have h (z : Z) : a ≤ z.val.val ∧ z.val.val < hi d C a :=
    (fiber p z.val.isLt (mem_insert.mp e)).mp z.property
  let n := ChainGaps.length d C a
  have u := (right C p).2.2
  let f : Z ≃ Fin n :=
    { toFun := fun z => ⟨z.val.val-a,by
        have := h z
        change _ < hi d C a - a
        omega⟩
      invFun := fun i => by
        have b : i.val < hi d C a - a := i.isLt
        let j : Fin d := ⟨a+i.val,by omega⟩
        exact ⟨j,(fiber p j.isLt (mem_insert.mp e)).mpr
          (by change a ≤ a+i.val ∧ a+i.val < _;omega)⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply Fin.ext
        exact Nat.add_sub_of_le (h i).1
      right_inv := by
        intro i
        apply Fin.ext
        exact Nat.add_sub_cancel_left _ _ }
  have e := Fintype.card_congr f
  change Fintype.card {i : Fin d // lo C i = a} = Fintype.card (Fin n) at e
  rw [Fintype.card_subtype,Fintype.card_fin] at e
  unfold pop
  rw [sum_boole]
  exact e

theorem weights (p : 0 < d) (g : valid d C) :
    (∏ i : Fin d, ((pop d C i : ℝ)+1)) = mass d C := by
  rw [Fin.prod_univ_eq_prod_range (fun i => (pop d C i : ℝ)+1)]
  have h : insert 0 C ⊆ range d := by
    intro i m
    rw [mem_range]
    rcases mem_insert.mp m with rfl|m
    · exact p
    · exact (g _ m).2
  rw [← prod_subset h (fun i _ n => by simp [missing d n])]
  exact prod_congr rfl (fun i m => by rw [population (mem_range.mp (h m)) m]; rfl)

theorem tally2 {B : Type} [DecidableEq B] (f : Slot l ⊕ Slot r → B) (b : B)
    (u w : Fin d → ℕ)
    (p : ∀ x, (if f (Sum.inl x) = b then 1 else (0:ℕ)) = u (la hl x))
    (q : ∀ x, (if f (Sum.inr x) = b then 1 else (0:ℕ)) = w (ra hr x)) :
    ChainWords.size f b = ∑ i, (u i + w i) := by
  letI := Fintype.ofFinite (Slot l)
  letI := Fintype.ofFinite (Slot r)
  rw [ChainSwaps.tally,Fintype.sum_sum_type,sum_add_distrib]
  exact congrArg₂ Nat.add (Fintype.sum_equiv (la hl) _ _ p) (Fintype.sum_equiv (ra hr) _ _ q)

theorem root_count (C D : Marks) : ChainWords.size (label hl hr C D) none = pop d C 0 := by
  rw [tally2 hl hr _ _ (fun i => if lo C i = 0 then 1 else 0) (fun _ => 0)]
  · simp [pop]
  · intro x; simp [label,zeroL]
  · intro x; simp [label,R]

theorem count_sides (C D : Marks) (i : Fin d) :
    ChainWords.size (label hl hr C D) (some i) =
      (if i.val = 0 then 0 else pop d C i) + pop d D i := by
  rw [tally2 hl hr _ _
    (fun j => if lo C j = i.val ∧ i.val ≠ 0 then 1 else 0)
    (fun j => if lo D j = i.val then 1 else 0)]
  · by_cases z : i.val = 0 <;> simp [pop,z,sum_add_distrib]
  · intro x; simp only [label,Sum.elim_inl,Function.comp_apply,someL]
  · intro x; simp only [label,Sum.elim_inr,Function.comp_apply,someR]

theorem count_overlap (h : apart C D) (i : Fin d) :
    ChainLayout.K (label hl hr C D) (cross l r hl hr) i = pop d (C ∪ D) i := by
  unfold ChainLayout.K
  rw [tally2 hl hr _ _
    (fun j => if lo C j = i.val ∧ i.val ≠ 0 ∧ lo D j < lo C j then 1 else 0)
    (fun j => if lo D j = i.val ∧ lo C j ≤ lo D j then 1 else 0)]
  · refine sum_congr rfl fun j _ => ?_
    rw [lo_union]
    split_ifs <;> omega
  · intro x
    simp only [ChainLayout.tag,Prod.mk.injEq,decide_eq_true_eq,right_flip]
    change (if L C (la hl x) = some i ∧ depth (R D (la hl x)) < depth (L C (la hl x)) then 1 else (0:ℕ)) = _
    simp only [someL,earlyR,and_assoc]
  · intro x
    simp only [ChainLayout.tag,Prod.mk.injEq,decide_eq_true_eq,left_flip]
    change (if R D (ra hr x) = some i ∧ depth (L C (ra hr x)) < depth (R D (ra hr x)) then 1 else (0:ℕ)) = _
    simp only [someR,earlyL h]


theorem vertices (p : 0 < d) (h : apart C D) (a : valid d C) (b : valid d D) :
    ((ChainWords.size (label hl hr C D) none : ℝ)+1) *
      (∏ i, ((ChainWords.size (label hl hr C D) (some i) : ℝ)+1)) =
        mass d C * mass d D := by
  let z : Fin d := ⟨0,p⟩
  let f (i : Fin d) : ℝ := if i = z then 1 else (pop d C i : ℝ)+1
  have sub : (∏ i : Fin d, ((pop d C i : ℝ)+1)) = ((pop d C 0 : ℝ)+1)* ∏ i, f i := by
    rw [← mul_prod_erase _ _ (mem_univ z),← mul_prod_erase _ f (mem_univ z)]
    rw [show f z = 1 by simp [f],one_mul]
    exact congrArg (((pop d C 0 : ℝ)+1) * ·) (prod_congr rfl fun i hi =>
      (show f i = _ from if_neg (mem_erase.mp hi).1).symm)
  rw [← weights p a,← weights p b,root_count,sub,mul_assoc,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [count_sides]
  by_cases iz : i.val = 0
  · simp [f,show i = z from Fin.ext iz,z]
  have ne : i ≠ z := fun e => iz (congrArg Fin.val e)
  by_cases ic : i.val ∈ C
  · have id : i.val ∉ insert 0 D := fun u => (mem_insert.mp u).elim iz (h.2 _ ic)
    simp [f,iz,ne,missing d id]
  · have id : i.val ∉ insert 0 C := by simp [iz,ic]
    simp [f,iz,ne,missing d id]

theorem edges (p : 0 < d) (h : apart C D) (a : valid d C) (b : valid d D) :
    (∏ i, ((ChainLayout.K (label hl hr C D) (cross l r hl hr) i : ℝ)+1)) =
      mass d (C ∪ D) := by
  simp_rw [count_overlap hl hr h]
  exact weights p fun x hx => (mem_union.mp hx).elim (a x) (b x)

end ChainScan
end
