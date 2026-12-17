import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.SetTheory.Cardinal.Finite

/-! Two schedules in one store, with all option indices fixed first. For each
option a full permutation assigns labels to the two child slot sets. Include
every child tape, even when two permutations give the same division of labels.
Terminal tapes give the independent leaf shuffles of the two schedules. -/
namespace ChainSchedules

open Equiv
noncomputable section

variable {D E S T : Type} {b : ℕ}

/-- All randomness splits bijectively into the tuple of relative permutations
on the stopping blocks, and a remainder independent of that tuple. -/
structure Law (a c : D → Perm S) where
  Blocks : Type
  Rest : Type
  action : Blocks ↪ Perm S
  split : D ≃ Blocks × Rest
  spec : ∀ d, action (split d).1 = (a d)⁻¹ * c d

/-- Replacing the fresh permutation p by a⁻¹ p z is a change of coordinates. -/
def change (a z : Perm S) : Perm S ≃ Perm S where
  toFun p := a⁻¹ * (p * z)
  invFun r := a * r * z⁻¹
  left_inv p := by simp [mul_assoc]
  right_inv r := by simp [mul_assoc]

def terminal (S : Type) : Law (Prod.fst : Perm S × Perm S → Perm S) Prod.snd where
  Blocks := Perm S
  Rest := Perm S
  action := Function.Embedding.refl _
  split := (prodComm _ _).trans (prodCongrLeft fun p => change p 1)
  spec d := by change d.1⁻¹ * (d.2 * 1) = _; rw [mul_one]

def join (a : D → Perm S) (c : E → Perm T) (d : D × E) : Perm (S ⊕ T) :=
  Equiv.sumCongr (a d.1) (c d.2)

def independent {a c : D → Perm S} {f g : E → Perm T}
    (l : Law a c) (r : Law f g) : Law (join a f) (join c g) where
  Blocks := l.Blocks × r.Blocks
  Rest := l.Rest × r.Rest
  action := ⟨fun x => Equiv.sumCongr (l.action x.1) (r.action x.2), by
    intro x y h
    have eq : (l.action x.1, r.action x.2) = (l.action y.1, r.action y.2) :=
      Perm.sumCongrHom_injective h
    exact Prod.ext (l.action.injective (congrArg Prod.fst eq))
      (r.action.injective (congrArg Prod.snd eq))⟩
  split := (prodCongr l.split r.split).trans (prodProdProdComm _ _ _ _)
  spec d := by
    change Equiv.sumCongr (l.action (l.split d.1).1) (r.action (r.split d.2).1) = _
    rw [l.spec, r.spec]
    simp only [join, Perm.sumCongr_inv, Perm.sumCongr_mul]

abbrev Store (b : ℕ) (S D : Type) := (Fin b → Perm S) × (Fin b → D)

def read (i : Fin b) (a : D → Perm S) (d : Store b S D) : Perm S :=
  d.1 i * a (d.2 i)

/-- At the first disagreement leave all other permutations and *all* child
tapes unchanged. This does not condition on the values of the two divisions. -/
def different (i j : Fin b) (h : i ≠ j) (a c : D → Perm S) : Law (read i a) (read j c) where
  Blocks := Perm S
  Rest := ({k : Fin b // k ≠ j} → Perm S) × (Fin b → D)
  action := Function.Embedding.refl _
  split := ((prodCongr (funSplitAt j (Perm S)) (Equiv.refl (Fin b → D))).trans
      (prodAssoc _ _ _)).trans (prodCongrLeft fun d =>
        change (d.1 ⟨i, h⟩ * a (d.2 i)) (c (d.2 j)))
  spec _ := rfl

/-- At a common index all parent permutations, including the selected
permutation, and all unselected child tapes remain in the remainder. -/
def common (i : Fin b) {a c : D → Perm S} (l : Law a c) :
    Law (read i a) (read i c) where
  Blocks := l.Blocks
  Rest := l.Rest × ({k : Fin b // k ≠ i} → D) × (Fin b → Perm S)
  action := l.action
  split := (prodComm _ _).trans <|
    (prodCongr ((funSplitAt i D).trans (prodCongr l.split (Equiv.refl _)))
      (Equiv.refl _)).trans <|
      (prodAssoc _ _ _).trans (prodAssoc _ _ _)
  spec d := by
    change l.action (l.split (d.2 i)).1 = _
    rw [l.spec]
    simp [read, mul_assoc]

/-- Recursive shapes, independent of the choices of the two schedules. -/
inductive Tree where
  | tip (n : ℕ)
  | fork (l r : Tree)

open Tree

def Slot : Tree → Type
  | tip n => Fin n
  | fork l r => Slot l ⊕ Slot r

def Tape (b : ℕ) : Tree → Type
  | tip n => Perm (Fin n) × Perm (Fin n)
  | fork l r => Store b (Slot l ⊕ Slot r) (Tape b l × Tape b r)

def Plan (b : ℕ) : Tree → Type
  | tip _ => Unit
  | fork l r => Fin b × Plan b l × Plan b r

def order (side : Bool) : (t : Tree) → Plan b t → Tape b t → Perm (Slot t)
  | tip _, _ => if side then Prod.snd else Prod.fst
  | fork l r, p => read p.1 (join (order side l p.2.1) (order side r p.2.2))

def schedule : (t : Tree) → (p q : Plan b t) → Law (order false t p) (order true t q)
  | tip n, _, _ => terminal (Fin n)
  | fork l r, p, q =>
    if h : p.1 = q.1 then
      let law := independent (schedule l p.2.1 q.2.1) (schedule r p.2.2 q.2.2)
      (show Law (read p.1 (join (order false l p.2.1) (order false r p.2.2)))
          (read q.1 (join (order true l q.2.1) (order true r q.2.2))) from
        by rw [h]; exact common q.1 law)
    else
      different p.1 q.1 h (join (order false l p.2.1) (order false r p.2.2))
        (join (order true l q.2.1) (order true r q.2.2))

/-- Product of factorials of the stopping block sizes. -/
def volume : (t : Tree) → Plan b t → Plan b t → ℕ
  | tip n, _, _ => n.factorial
  | fork l r, p, q =>
    if p.1 = q.1 then volume l p.2.1 q.2.1 * volume r p.2.2 q.2.2
    else (Nat.card (Slot l ⊕ Slot r)).factorial

instance finiteSlot (t : Tree) : Finite (Slot t) := by
  induction t with
  | tip n => change Finite (Fin n); infer_instance
  | fork l r hl hr => change Finite (Slot l ⊕ Slot r); infer_instance

instance finiteTape (b : ℕ) (t : Tree) : Finite (Tape b t) := by
  classical
  induction t with
  | tip n => change Finite (Perm (Fin n) × Perm (Fin n)); infer_instance
  | fork l r hl hr =>
    letI := Fintype.ofFinite (Slot l)
    letI := Fintype.ofFinite (Slot r)
    letI := Fintype.ofFinite (Tape b l)
    letI := Fintype.ofFinite (Tape b r)
    change Finite (Store b (Slot l ⊕ Slot r) (Tape b l × Tape b r))
    unfold Store
    infer_instance

theorem tape_inhabited (b : ℕ) (t : Tree) : Nonempty (Tape b t) := by
  induction t with
  | tip n => exact ⟨1, 1⟩
  | fork l r hl hr =>
    obtain ⟨x⟩ := hl
    obtain ⟨y⟩ := hr
    exact ⟨fun _ => 1, fun _ => (x, y)⟩

theorem count_perm (S : Type) [Finite S] : Nat.card (Perm S) = (Nat.card S).factorial := by
  classical
  letI := Fintype.ofFinite S
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm]

theorem count_blocks (t : Tree) (p q : Plan b t) :
    Nat.card (schedule t p q).Blocks = volume t p q := by
  induction t with
  | tip n =>
    change Nat.card (Perm (Fin n)) = n.factorial
    rw [count_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  | fork l r hl hr =>
    obtain ⟨i, pl, pr⟩ := p
    obtain ⟨j, ql, qr⟩ := q
    by_cases h : i = j
    · subst j
      rw [schedule, volume, dif_pos (by rfl), if_pos (by rfl)]
      change Nat.card ((schedule l pl ql).Blocks × (schedule r pr qr).Blocks) = _
      rw [Nat.card_prod, hl, hr]
    · rw [schedule, volume, dif_neg h, if_neg h]
      exact count_perm (Slot l ⊕ Slot r)

namespace Law

variable {a c : D → Perm S} (l : Law a c)

/-- Any observation decidable from the remainder is permitted. This includes
all common parent shuffles. A different-index division must remain free. -/
def restricted (ok : l.Rest → Prop) :
    {d : D // ok (l.split d).2} ≃ l.Blocks × {r : l.Rest // ok r} where
  toFun d := ((l.split d).1, ⟨(l.split d).2, d.2⟩)
  invFun x := ⟨l.split.symm (x.1, x.2.1), by simp only [apply_symm_apply]; exact x.2.2⟩
  left_inv d := by apply Subtype.ext; simp
  right_inv x := by apply Prod.ext <;> simp

def fiber (ok : l.Rest → Prop) (g : l.Blocks) :
    {d : D // ok (l.split d).2 ∧ (a d)⁻¹ * c d = l.action g} ≃ {r : l.Rest // ok r} where
  toFun d := ⟨(l.split d).2, d.2.1⟩
  invFun r := ⟨l.split.symm (g, r.1), by
    rw [← l.spec, apply_symm_apply]
    exact ⟨r.2, rfl⟩⟩
  left_inv d := by
    have he := l.action.injective ((l.spec d.1).trans d.2.2)
    apply Subtype.ext
    change l.split.symm (g, (l.split d.1).2) = d.1
    exact (congrArg (fun z => l.split.symm (z, (l.split d.1).2)) he.symm).trans
      (l.split.symm_apply_apply d.1)
  right_inv r := by apply Subtype.ext; simp

theorem uniform (ok : l.Rest → Prop) (g : l.Blocks) :
    Nat.card l.Blocks *
      Nat.card {d : D // ok (l.split d).2 ∧ (a d)⁻¹ * c d = l.action g} =
    Nat.card {d : D // ok (l.split d).2} := by
  rw [Nat.card_congr (l.fiber ok g), Nat.card_congr (l.restricted ok), Nat.card_prod]

/-- Relative permutations outside the indicated block subgroup never occur. -/
theorem support (d : D) : ∃! g, l.action g = (a d)⁻¹ * c d :=
  ⟨(l.split d).1, l.spec d, fun _ h => l.action.injective (h.trans (l.spec d).symm)⟩

end Law

/-- Exact counts for two lists. They may have different branching factors.
Block coordinates are independent and uniform jointly. -/
theorem two_grids {b' : ℕ} (t u : Tree) (p q : Plan b t) (v w : Plan b' u)
    (ok : (independent (schedule t p q) (schedule u v w)).Rest → Prop)
    (x : (schedule t p q).Blocks) (y : (schedule u v w).Blocks) :
    let l := independent (schedule t p q) (schedule u v w)
    let A := join (order false t p) (order false u v)
    let B := join (order true t q) (order true u w)
    volume t p q * volume u v w *
      Nat.card {d : Tape b t × Tape b' u //
        ok (l.split d).2 ∧ (A d)⁻¹ * B d =
          Equiv.sumCongr ((schedule t p q).action x) ((schedule u v w).action y)} =
      Nat.card {d : Tape b t × Tape b' u // ok (l.split d).2} := by
  have h := (independent (schedule t p q) (schedule u v w)).uniform ok (x, y)
  rw [← count_blocks, ← count_blocks, ← Nat.card_prod]
  exact h

/-- Membership in the block subgroup, defined directly from the two index arrays.
At a fork the two children are separate blocks only if both choose the same index. -/
def Within : (t : Tree) → Plan b t → Plan b t → Perm (Slot t) → Prop
  | tip _, _, _, _ => True
  | fork l r, p, q, z =>
    if p.1 = q.1 then
      ∃ x y, Within l p.2.1 q.2.1 x ∧ Within r p.2.2 q.2.2 y ∧ Equiv.sumCongr x y = z
    else True

theorem within_iff (t : Tree) (p q : Plan b t) (z : Perm (Slot t)) :
    Within t p q z ↔ ∃ x, (schedule t p q).action x = z := by
  induction t with
  | tip n =>
    exact ⟨fun _ => ⟨z, rfl⟩, fun _ => trivial⟩
  | fork l r hl hr =>
    obtain ⟨i, pl, pr⟩ := p
    obtain ⟨j, ql, qr⟩ := q
    by_cases h : i = j
    · subst j
      rw [schedule, Within, dif_pos (by rfl), if_pos (by rfl)]
      constructor
      · rintro ⟨x, y, hx, hy, rfl⟩
        obtain ⟨s, rfl⟩ := (hl pl ql x).mp hx
        obtain ⟨u, rfl⟩ := (hr pr qr y).mp hy
        exact ⟨(s, u), rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(schedule l pl ql).action x.1, (schedule r pr qr).action x.2,
          (hl pl ql _).mpr ⟨x.1, rfl⟩, (hr pr qr _).mpr ⟨x.2, rfl⟩, rfl⟩
    · rw [schedule, Within, dif_neg h, if_neg h]
      exact ⟨fun _ => ⟨z, rfl⟩, fun _ => trivial⟩

theorem stays (t : Tree) (p q : Plan b t) (d : Tape b t) :
    Within t p q ((order false t p d)⁻¹ * order true t q d) := by
  apply (within_iff t p q _).mpr
  exact ⟨_, (schedule t p q).spec d⟩

theorem positive_volume (t : Tree) (p q : Plan b t) : 0 < volume t p q := by
  induction t with
  | tip n => exact Nat.factorial_pos _
  | fork l r hl hr =>
    rw [volume]
    split
    · exact Nat.mul_pos (hl _ _) (hr _ _)
    · exact Nat.factorial_pos _

/-- No conditioning and no auxiliary types in this statement. -/
theorem exact_count (t : Tree) (p q : Plan b t) (z : Perm (Slot t)) [Decidable (Within t p q z)] :
    volume t p q *
      Nat.card {d : Tape b t // (order false t p d)⁻¹ * order true t q d = z} =
    if Within t p q z then Nat.card (Tape b t) else 0 := by
  by_cases h : Within t p q z
  · rw [if_pos h]
    obtain ⟨x, rfl⟩ := (within_iff t p q z).mp h
    have result := (schedule t p q).uniform (fun _ => True) x
    rw [count_blocks] at result
    simpa only [true_and, Nat.card_congr (Equiv.subtypeUnivEquiv (α := Tape b t)
      (p := fun _ => True) (fun _ => trivial))] using result
  · rw [if_neg h]
    haveI : IsEmpty {d : Tape b t // (order false t p d)⁻¹ * order true t q d = z} :=
      ⟨fun d => h (d.property ▸ stays t p q d.1)⟩
    rw [Nat.card_of_isEmpty, mul_zero]

/-- The comparison partition remembers the cuts and forgets the indices. -/
inductive Cuts where
  | stop
  | pair (l r : Cuts)

def cuts : (t : Tree) → Plan b t → Plan b t → Cuts
  | tip _, _, _ => Cuts.stop
  | fork l r, p, q =>
    if p.1 = q.1 then Cuts.pair (cuts l p.2.1 q.2.1) (cuts r p.2.2 q.2.2)
    else Cuts.stop

theorem same_cuts (t : Tree) (p q p' q' : Plan b t)
    (h : cuts t p q = cuts t p' q') :
    volume t p q = volume t p' q' ∧ ∀ z, Within t p q z ↔ Within t p' q' z := by
  induction t with
  | tip n => exact ⟨rfl, fun _ => Iff.rfl⟩
  | fork l r hl hr =>
    rw [cuts, cuts] at h
    by_cases a : p.1 = q.1 <;> by_cases c : p'.1 = q'.1 <;>
      simp only [a, c, if_pos, if_neg, ↓reduceIte, Cuts.pair.injEq, reduceCtorEq] at h
    · obtain ⟨vl, wl⟩ := hl _ _ _ _ h.1
      obtain ⟨vr, wr⟩ := hr _ _ _ _ h.2
      constructor
      · rw [volume, volume, if_pos a, if_pos c, vl, vr]
      · intro z
        rw [Within, Within, if_pos a, if_pos c]
        simp only [wl, wr]
    · constructor
      · rw [volume, volume, if_neg a, if_neg c]
      · intro z
        rw [Within, Within, if_neg a, if_neg c]

/-- Exact averaging over ANY family of plan pairs giving the prescribed
partition. Weights on the plan pairs cannot depend on the store tape. -/
theorem conditional {I : Type} [Fintype I] (t : Tree) (p q : Plan b t)
    (a c : I → Plan b t) (weight : I → ℕ)
    (same : ∀ i, cuts t (a i) (c i) = cuts t p q)
    (z : Perm (Slot t)) [Decidable (Within t p q z)] :
    volume t p q *
      (∑ i : I, weight i *
        Nat.card {d : Tape b t // (order false t (a i) d)⁻¹ * order true t (c i) d = z}) =
      if Within t p q z then (∑ i : I, weight i) * Nat.card (Tape b t) else 0 := by
  classical
  rw [Finset.mul_sum]
  split
  next h =>
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hv, hz⟩ := same_cuts t (a i) (c i) p q (same i)
    rw [← hv, mul_left_comm, exact_count, if_pos ((hz z).mpr h)]
  next h =>
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨hv, hz⟩ := same_cuts t (a i) (c i) p q (same i)
    rw [← hv, mul_left_comm, exact_count, if_neg (mt (hz z).mp h), mul_zero]

end
end ChainSchedules
