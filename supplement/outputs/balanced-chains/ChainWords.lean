import ChainHistogram
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-! Counting words on a rooted forest. All identities are integer counts. -/
namespace ChainWords
noncomputable section
open Equiv Finset ChainHistogram
variable {A B C : Type} {q n : ℕ}

/-- Bijections between the two slot sets that preserve the assigned colors. -/
def Match (f : A → C) (g : B → C) := {p : A ≃ B // ∀ a, g (p a) = f a}

def byColor (f : A → C) (g : B → C) :
    Match f g ≃ (∀ c, {a // f a = c} ≃ {b // g b = c}) where
  toFun p c := p.val.subtypeEquiv fun a => by rw [p.property a]
  invFun e := ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  left_inv p := by
    apply Subtype.ext
    exact Equiv.ext fun _ => rfl
  right_inv e := by
    funext c
    ext ⟨a, h⟩
    subst c
    rfl

def size (f : A → C) (c : C) := Nat.card {a // f a = c}

theorem no_match (f : A → C) (g : B → C) (h : size f ≠ size g) :
    Nat.card (Match f g) = 0 := by
  haveI : IsEmpty (Match f g) :=
    ⟨fun p => h (funext fun c => Nat.card_congr (byColor f g p c))⟩
  exact Nat.card_of_isEmpty

theorem count_match [Finite A] [Finite B] [Fintype C]
    (f : A → C) (g : B → C) (h : size f = size g) :
    Nat.card (Match f g) = ∏ c, (size f c).factorial := by
  classical
  rw [Nat.card_congr (byColor f g), Nat.card_pi]
  apply prod_congr rfl
  intro c _
  letI := Fintype.ofFinite {a // f a = c}
  letI := Fintype.ofFinite {b // g b = c}
  have hc := congrFun h c
  unfold size at hc ⊢
  simp only [Nat.card_eq_fintype_card] at hc ⊢
  exact Fintype.card_equiv (Fintype.equivOfCardEq hc)

abbrev Word (q : ℕ) := List (Fin q)
def hist (w : Word q) (c : Fin q) : ℕ := w.count c

theorem get_size (w : Word q) : size w.get = hist w := by
  funext c
  unfold size hist
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Fin.card_filter_univ_eq_vector_get_eq_count c ⟨w, rfl⟩

def waysToMatch (x y : Word q) : ℕ := Nat.card (Match x.get y.get)

theorem matches_of_eq (x y : Word q) (h : hist x = hist y) : waysToMatch x y = mass x := by
  rw [waysToMatch, count_match x.get y.get (by rw [get_size, get_size, h]), get_size]
  rfl

theorem matches_of_ne (x y : Word q) (h : hist x ≠ hist y) : waysToMatch x y = 0 :=
  no_match _ _ (by rw [get_size, get_size]; exact h)

/-- A child gets a bijection of the exchanged slots, then a continuation
of its urn. The number of successful choices is the entire block mass. -/
theorem child (seed offer rest : Word q) (h : hist seed = hist offer) :
    waysToMatch seed offer * good seed rest = mass (rest ++ seed) := by
  rw [matches_of_eq seed offer h, mul_comm, continuations]

abbrev Blocks (q n : ℕ) := Fin n → Word q

/-- A parent pointer either points strictly backward or identifies a root. -/
def kids (p : Fin n → Fin n) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => p j = i ∧ j ≠ i)

def equalCounts (x y : Blocks q n) := ∀ i, hist (x i) = hist (y i)

/-- For a fixed word let before, after be its local words on either side of
the simultaneous swaps. At node i, seed i is sent up and offer i arrives
from above. On an edge to child j the roles are reversed. -/
def exchange (p : Fin n → Fin n) (before after seed offer : Blocks q n) : Prop :=
  ∀ i c, hist (after i) c + hist (seed i) c + (∑ j ∈ kids p i, hist (offer j) c) =
    hist (before i) c + hist (offer i) c + (∑ j ∈ kids p i, hist (seed j) c)

/-- A nonzero transfer would have a last vertex with nonzero transfer. -/
theorem no_transfer (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (before after seed offer : Blocks q n) (he : exchange p before after seed offer) :
    equalCounts before after ↔ equalCounts seed offer := by
  classical
  constructor
  · intro h
    by_contra bad
    unfold equalCounts at bad
    push_neg at bad
    let s := univ.filter (fun i => hist (seed i) ≠ hist (offer i))
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := bad
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let i := s.max' hs
    have hi : hist (seed i) ≠ hist (offer i) := (mem_filter.mp (s.max'_mem hs)).2
    apply hi
    funext c
    have eq : (∑ j ∈ kids p i, hist (offer j) c) =
        ∑ j ∈ kids p i, hist (seed j) c := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨hji, hne⟩ := (mem_filter.mp hj).2
      have hij : i < j := lt_of_le_of_ne (hji ▸ hp j) (Ne.symm hne)
      have hsame : hist (seed j) = hist (offer j) := by
        by_contra hh
        have hj' : j ∈ s := mem_filter.mpr ⟨mem_univ _, hh⟩
        exact (not_le_of_gt hij) (s.le_max' j hj')
      exact congrFun hsame.symm c
    have at_i := he i c
    rw [eq, h i] at at_i
    exact Nat.add_left_cancel (Nat.add_right_cancel at_i)
  · intro h i
    funext c
    have at_i := he i c
    unfold equalCounts at h
    simp only [h] at at_i
    exact (Nat.add_right_cancel (Nat.add_right_cancel at_i)).symm

def perms (before after : Blocks q n) := ∏ i, waysToMatch (before i) (after i)

def choices (seed offer rest : Blocks q n) :=
  ∏ i, waysToMatch (seed i) (offer i) * good (seed i) (rest i)

def assemble (seed rest : Blocks q n) : Blocks q n := fun i => rest i ++ seed i

/-- Per-word identity on any finite rooted forest, including the incompatible
case. A root has empty seed and offer in the application. -/
theorem per_word (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i)
    (seed offer rest after : Blocks q n)
    (he : exchange p (assemble seed rest) after seed offer) :
    perms (assemble seed rest) after = choices seed offer rest := by
  have compat := no_transfer p hp _ _ _ _ he
  by_cases h : equalCounts seed offer
  · apply prod_congr rfl
    intro i _
    exact (matches_of_eq _ _ (compat.mpr h i)).trans
      (child (seed i) (offer i) (rest i) (h i)).symm
  · have hn := mt compat.mp h
    unfold equalCounts at h hn
    push_neg at h hn
    obtain ⟨u, hu⟩ := h
    obtain ⟨v, hv⟩ := hn
    have bad : perms (assemble seed rest) after = 0 :=
      prod_eq_zero (mem_univ v) (matches_of_ne _ _ hv)
    rw [bad, choices]
    symm
    apply prod_eq_zero (mem_univ u)
    rw [matches_of_ne _ _ hu, zero_mul]

/-- A successful draw uses the token of the requested color, or a specific
earlier slot carrying it. These are distinct, even with repeated letters. -/
def Draws (seed : Word q) : Word q → Type
  | [] => Unit
  | c :: l => Option {i : Fin (l ++ seed).length // (l ++ seed).get i = c} × Draws seed l

theorem draws_card (seed w : Word q) : Nat.card (Draws seed w) = good seed w := by
  induction w with
  | nil => simp [Draws, good]
  | cons c l ih =>
    rw [Draws, Nat.card_prod, ih, good]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
    exact Nat.add_comm _ _

/-- Unexchanged letters plus the segments belonging to children. -/
def segments (p : Fin n → Fin n) (idle out : Blocks q n) : Blocks q n :=
  fun i => idle i ++ (kids p i).toList.bind out

theorem segment_hist (p : Fin n → Fin n) (idle out : Blocks q n) (i : Fin n) (c : Fin q) :
    hist (segments p idle out i) c = hist (idle i) c +
      ∑ j ∈ kids p i, hist (out j) c := by
  unfold hist segments
  rw [List.count_append, List.count_bind, Finset.sum_to_list]
  rfl

/-- In the unswapped word a block has the offers to its children and its
own seed. After swapping, it has the children's seeds and its parent's offer. -/
theorem exchange_slots (p : Fin n → Fin n) (idle seed offer : Blocks q n) :
    exchange p (assemble seed (segments p idle offer))
      (assemble offer (segments p idle seed)) seed offer := by
  intro i c
  have ha (x y : Blocks q n) : hist (assemble x y i) c = hist (y i) c + hist (x i) c :=
    List.count_append c (y i) (x i)
  rw [ha, ha, segment_hist, segment_hist]
  ac_rfl

def BlockBijections (before after : Blocks q n) :=
  ∀ i, Match (before i).get (after i).get

def UrnChoices (seed offer rest : Blocks q n) :=
  ∀ i, Match (seed i).get (offer i).get × Draws (seed i) (rest i)

/-- No compatibility assumption. For actual swaps take seed and offer of
equal length on each edge and both empty at a root. The more general count
allows arbitrary segment lengths. -/
theorem slot_counts (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (idle seed offer : Blocks q n) :
    Nat.card (BlockBijections (assemble seed (segments p idle offer))
      (assemble offer (segments p idle seed))) =
    Nat.card (UrnChoices seed offer (segments p idle offer)) := by
  unfold BlockBijections UrnChoices
  rw [Nat.card_pi, Nat.card_pi]
  simp only [Nat.card_prod, draws_card]
  exact per_word p hp _ _ _ _ (exchange_slots p idle seed offer)

/-- Forgetting the order within either child of one full shuffle is a
uniform division. Prescribing the two color classes costs the same number
of shuffles for every admissible division. -/
theorem division [Finite A] [Finite B]
    (side : A → Bool) (assignment : B → Bool) (h : size side = size assignment) :
    Nat.card (Match side assignment) =
      (size side true).factorial * (size side false).factorial := by
  rw [count_match side assignment h, Fintype.prod_bool]

instance finiteMatch [Finite A] [Finite B] (f : A → C) (g : B → C) : Finite (Match f g) := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  unfold Match
  infer_instance

instance finiteDraws (seed rest : Word q) : Finite (Draws seed rest) := by
  induction rest with
  | nil => change Finite Unit; infer_instance
  | cons c l ih =>
    letI := Fintype.ofFinite (Draws seed l)
    rw [Draws]
    infer_instance

instance finiteBlock (before after : Blocks q n) : Finite (BlockBijections before after) := by
  classical
  unfold BlockBijections
  haveI (i : Fin n) := Fintype.ofFinite (Match (before i).get (after i).get)
  infer_instance

instance finiteUrn (seed offer rest : Blocks q n) : Finite (UrnChoices seed offer rest) := by
  classical
  unfold UrnChoices
  haveI (i : Fin n) := Fintype.ofFinite (Match (seed i).get (offer i).get)
  haveI (i : Fin n) := Fintype.ofFinite (Draws (seed i) (rest i))
  infer_instance

theorem witness_iff (p : Fin n → Fin n) (hp : ∀ i, p i ≤ i) (idle seed offer : Blocks q n) :
    Nonempty (BlockBijections (assemble seed (segments p idle offer))
      (assemble offer (segments p idle seed))) ↔
    Nonempty (UrnChoices seed offer (segments p idle offer)) := by
  have pos (α : Type) [Finite α] : Nonempty α ↔ 0 < Nat.card α := by
    rw [Nat.card_pos_iff]
    exact ⟨fun h => ⟨h, inferInstance⟩, And.left⟩
  rw [pos, pos, slot_counts p hp]

end
end ChainWords
