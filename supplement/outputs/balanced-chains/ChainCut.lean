import ChainCopies

/-! One uniform shuffle suffices for the fixed-histogram inequality.
The permutation outside that block is completely arbitrary. -/
namespace ChainCut
noncomputable section
open Equiv Finset ChainWords ChainCopies
open scoped Classical

variable {t q : ℕ} {A : Type}
abbrev Point (t : ℕ) (A : Type) := Fin t ⊕ A
abbrev Text (q t : ℕ) (A : Type) := Point t A → Fin q
variable (p : Perm (Point t A))

/-- Stop at the first point of the chosen block. There is no rule
that takes a step from a point of that block. -/
inductive Hits : Point t A → Fin t → Prop
  | stop (i) : Hits (.inl i) i
  | step (a : A) (i) : Hits (p (.inr a)) i → Hits (.inr a) i

def link (z y : Point t A) := ∃ a : A, z = .inr a ∧ y = p (.inr a)
def Pieces := Quot (link p)
def piece (z : Point t A) : Pieces p := Quot.mk _ z
def port (i : Fin t) := piece p (.inl i)

theorem joined (a : A) : piece p (.inr a) = piece p (p (.inr a)) :=
  Quot.sound (r := link p) ⟨a, rfl, rfl⟩

def endsAt : Pieces p → Fin t → Prop :=
  Quot.lift (Hits p) (by
    rintro _ _ ⟨a, rfl, rfl⟩
    funext i
    apply propext
    exact ⟨fun h => by cases h with | step _ _ e => exact e, Hits.step a i⟩)

theorem separate : Function.Injective (port p) := by
  intro i j h
  have e : endsAt p (port p i) i := Hits.stop i
  rw [h] at e
  change Hits p (.inl j) i at e
  cases e
  rfl

def Away := {b : Pieces p // b ∉ Set.range (port p)}

def parts : Fin t ⊕ Away p ≃ Pieces p :=
  (Equiv.sumCongr (Equiv.ofInjective _ (separate p)) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (port p)))

def index (z : Point t A) := (parts p).symm (piece p z)

theorem at_port (i : Fin t) : index p (.inl i) = .inl i :=
  (parts p).symm_apply_apply (.inl i)

theorem at_step (a : A) : index p (p (.inr a)) = index p (.inr a) := by
  rw [index, index, joined]

theorem onto : Function.Surjective (index p) := by
  intro b
  obtain ⟨z,h⟩ := Quot.exists_rep (parts p b)
  exact ⟨z, (parts p).symm_apply_eq.mpr h⟩

def Stable (x : Text q t A) := ∀ a : A, x (p (.inr a)) = x (.inr a)

def unpack (x : Text q t A) (h : Stable p x) : Fin t ⊕ Away p → Fin q :=
  (Quot.lift x (by rintro _ _ ⟨a, rfl, rfl⟩; exact (h a).symm) : Pieces p → Fin q) ∘ parts p

theorem recover (x : Text q t A) (h : Stable p x) (z : Point t A) :
    unpack p x h (index p z) = x z := by
  unfold unpack index
  rw [Function.comp_apply, apply_symm_apply]
  rfl

abbrev Draw (p : Perm (Point t A)) (q : ℕ) := Perm (Fin t) × (Away p → Fin q)

def origin (d : Draw p q) (z : Point t A) : Fin t ⊕ Fin q :=
  Sum.map d.1 d.2 (index p z)

def paint (d : Draw p q) (r : Sym (Fin q) t) := ChainHistogram.paint (origin p d) r

def head (x : Text q t A) (i : Fin t) := x (.inl i)

theorem kept (d : Draw p q) (i : Fin t) : ∃ a, origin p d a = Sum.inl i := by
  refine ⟨.inl (d.1.symm i), ?_⟩
  simp [origin, at_port]

theorem at_head (d : Draw p q) (r : Sym (Fin q) t) (i : Fin t) :
    ChainHistogram.word r (d.1 i) = head (paint p d r) i := by
  simp [head, paint, ChainHistogram.paint, origin, at_port]

theorem static (d : Draw p q) (r : Sym (Fin q) t) : Stable p (paint p d r) := by
  intro a
  unfold paint ChainHistogram.paint origin
  rw [at_step]

def Fiber (x : Text q t A) :=
  {a : Draw p q × Sym (Fin q) t // paint p a.1 a.2 = x}

theorem away_letter (x : Text q t A) (h : Stable p x) (a : Fiber p x) (b : Away p) :
    unpack p x h (.inr b) = a.val.1.2 b := by
  obtain ⟨z, hz⟩ := onto p (.inr b)
  rw [← hz, recover]
  have e := congrFun a.property z
  unfold paint ChainHistogram.paint origin at e
  rw [hz] at e
  exact e.symm

def fiberStart (x : Text q t A) (h : Stable p x) : Fiber p x ≃ Start (head x) where
  toFun a := ⟨(a.val.2, a.val.1.1), fun i =>
    (at_head p a.val.1 a.val.2 i).trans
      (congrArg (fun w => head w i) a.property)⟩
  invFun s := ⟨((s.val.2, fun b => unpack p x h (.inr b)), s.val.1), by
    funext z
    rw [← recover p x h z]
    unfold paint ChainHistogram.paint origin
    cases index p z with
    | inl i =>
      have e := recover p x h (.inl i)
      rw [at_port] at e
      exact (s.property i).trans e.symm
    | inr _ => rfl⟩
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext (Prod.ext rfl (funext (away_letter p x h a))) rfl
  right_inv _ := rfl

def shifted (u : Perm (Fin t)) : Perm (Point t A) :=
  (Perm.sumCongr u (Equiv.refl A)).trans p

def Fixes (u : Perm (Fin t)) (x : Text q t A) := ∀ z, x (shifted p u z) = x z

def arrival (x : Text q t A) (i : Fin t) := x (p (.inl i))

def fixingEquiv (x : Text q t A) (h : Stable p x) :
    {u : Perm (Fin t) // Fixes p u x} ≃ Match (head x) (arrival p x) where
  toFun a := ⟨a.val, fun i => a.property (.inl i)⟩
  invFun m := ⟨m.val, by rintro (i|a); exact m.property i; exact h a⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A]

instance : Fintype (Pieces p) :=
  letI := Finite.of_surjective (piece p) (fun z => Quot.exists_rep z)
  Fintype.ofFinite _

instance : Fintype (Away p) := by unfold Away; infer_instance

theorem count_in (x : Text q t A) (h : Stable p x) :
    size (head x) = size (arrival p x) := by
  funext c
  have e := Equiv.sum_comp p (fun z => if x z = c then (1 : ℕ) else 0)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at e
  unfold Stable at h
  simp only [h] at e
  unfold size
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  simp only [sum_boole, Nat.cast_id] at e
  exact (Nat.add_right_cancel e).symm

theorem multiplicity (x : Text q t A) :
    Nat.card {u : Perm (Fin t) // Fixes p u x} = Nat.card (Fiber p x) := by
  by_cases h : Stable p x
  · rw [Nat.card_congr (fixingEquiv p x h), count_match _ _ (count_in p x h),
      Nat.card_congr (fiberStart p x h), start_count]
  · haveI : IsEmpty {u : Perm (Fin t) // Fixes p u x} :=
      ⟨fun u => h (fun a => u.property (.inr a))⟩
    haveI : IsEmpty (Fiber p x) := ⟨fun a => h (a.property ▸ static p a.val.1 a.val.2)⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

theorem regroup (f : Text q t A → ℕ) :
    (∑ u, ∑ x, if Fixes p u x then f x else 0) = ∑ d, ∑ r, f (paint p d r) := by
  let gen := fun a : Draw p q × Sym (Fin q) t => paint p a.1 a.2
  have h := Finset.sum_fiberwise' univ gen f
  rw [Fintype.sum_prod_type] at h
  rw [sum_comm]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro x _
  have e := multiplicity p x
  unfold Fiber at e
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype] at e
  rw [← sum_filter, sum_const, sum_const, e]

def histogram (x : Text q t A) := univ.val.map x
def words (q : ℕ) (u : Perm (Fin t)) := Nat.card {x : Text q t A // Fixes p u x}
def withCounts (u : Perm (Fin t)) (a : Multiset (Fin q)) :=
  Nat.card {x : Text q t A // Fixes p u x ∧ histogram x = a}

theorem all_counts (q : ℕ) :
    (∑ u, words p q u) = ∑ _ : Draw p q, ∑ _ : Sym (Fin q) t, 1 := by
  have h := regroup p (fun _ : Text q t A => 1)
  simp only [words, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [sum_boole, Nat.cast_id] using h

theorem conditional (a : Multiset (Fin q)) :
    (∑ u, withCounts p u a) =
    ∑ d, ∑ r, if ChainHistogram.hist (origin p d) r = a then 1 else 0 := by
  have h := regroup p (fun x : Text q t A => if histogram x = a then 1 else 0)
  simp only [withCounts, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [← ite_and, sum_boole, Nat.cast_id, ChainHistogram.hist, histogram, paint] using h

/-- A single full uniform shuffle against any fixed permutation. -/
theorem single_block (a : Multiset (Fin q)) :
    (q+t-1).choose t * (∑ u, withCounts p u a) ≤ ∑ u, words p q u := by
  rw [all_counts, conditional]
  exact ChainHistogram.weighted (origin p) (kept p) (fun _ => 1) a

theorem volume (q : ℕ) :
    (∑ u, words p q u) = (q+t-1).choose t * t.factorial * q ^ Fintype.card (Away p) := by
  rw [all_counts]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_id, Sym.card_sym_eq_choose,
    Draw, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun]
  ac_rfl

def rotate (u : Perm (Fin t)) : Perm (Perm (Point t A)) where
  toFun p := shifted p u
  invFun p := shifted p u.symm
  left_inv p := by
    ext z
    cases z <;> simp [shifted, Perm.sumCongr]
  right_inv p := by
    ext z
    cases z <;> simp [shifted, Perm.sumCongr]

def Invariant (w : Perm (Point t A) → ℕ) :=
  ∀ p u, w (shifted p u) = w p

theorem average (w f : Perm (Point t A) → ℕ) (hw : Invariant w) :
    (∑ p, w p * ∑ u, f (shifted p u)) = t.factorial * ∑ p, w p * f p := by
  have e (u : Perm (Fin t)) :
      (∑ p, w p * f (shifted p u)) = ∑ p, w p * f p :=
    Fintype.sum_equiv (rotate u) _ _ (fun p => by
      change _ = w (shifted p u) * f (shifted p u)
      rw [hw])
  simp only [mul_sum]
  rw [sum_comm]
  simp only [e, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_perm,
    Fintype.card_fin, mul_sum]

def fixed (q : ℕ) := Nat.card {x : Text q t A // ∀ z, x (p z) = x z}

def prescribed (a : Multiset (Fin q)) :=
  Nat.card {x : Text q t A // (∀ z, x (p z) = x z) ∧ histogram x = a}

/-- A law invariant under shuffling just one block. There is no assumption
on the other cycles or on any representation by independent choices. -/
theorem invariant_bound (w : Perm (Point t A) → ℕ) (hw : Invariant w)
    (a : Multiset (Fin q)) :
    (q+t-1).choose t * (∑ p, w p * prescribed p a) ≤ ∑ p, w p * fixed p q := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  rw [mul_left_comm, ← average w (fun p => prescribed p a) hw,
    ← average w (fun p => fixed p q) hw, mul_sum]
  apply sum_le_sum
  intro p _
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left (w p) (single_block p a)

end
end ChainCut
