import ChainCopies
import Mathlib.Algebra.BigOperators.Fin

/-! Fixed words for a block shuffle composed with a fixed pattern of
disjoint exchanges along a rooted tree. All weights are derived by counting. -/
namespace ChainSwaps
noncomputable section
open Finset Equiv ChainWords ChainCopies
open scoped Classical

variable {q t n : ℕ} {k r : Fin n → ℕ} {A : Type}

theorem tally {C : Type} [Fintype A] [DecidableEq C] (f : A → C) (c : C) :
    size f c = ∑ a, if f a = c then 1 else 0 := by
  rw [size, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole]
  rfl

theorem tally_sum {B : Type} [Fintype A] [Fintype B]
    (f : A → Fin q) (g : B → Fin q) (c : Fin q) :
    size (Sum.elim f g) c = size f c + size g c := by
  rw [tally, Fintype.sum_sum_type, tally f, tally g]
  rfl

def first {m : ℕ} (w : Fin m → Fin q) (i : Fin m) (j : Fin i.val) :=
  w ⟨j.val, lt_trans j.isLt i.isLt⟩

def factor [Fintype A] {m : ℕ} (f : A → Fin q) (w : Fin m → Fin q) (i : Fin m) :=
  size (Sum.elim f (first w i)) (w i) + 1

def volume [Fintype A] (f : A → Fin q) := ∏ c, (size f c).factorial

theorem add_last [Fintype A] {m : ℕ} (f : A → Fin q) (w : Fin (m+1) → Fin q) :
    volume (Sum.elim f (w ∘ Fin.castSucc)) * factor f w (Fin.last m) =
      volume (Sum.elim f w) := by
  let g := Sum.elim f (w ∘ Fin.castSucc)
  let a := w (Fin.last m)
  have step (c : Fin q) :
      size (Sum.elim f w) c = size g c + (if a = c then 1 else 0) := by
    dsimp only [g, a]
    rw [tally_sum, tally_sum, tally w, Fin.sum_univ_castSucc, tally (w ∘ _), add_assoc]
    rfl
  change (∏ c, (size g c).factorial) * (size g a + 1) = ∏ c, (size (Sum.elim f w) c).factorial
  rw [← prod_erase_mul univ (fun c => (size g c).factorial) (mem_univ a),
      ← prod_erase_mul univ (fun c => (size (Sum.elim f w) c).factorial) (mem_univ a),
      mul_assoc]
  congr 1
  · apply prod_congr rfl
    intro c hc
    rw [step, if_neg (Ne.symm (mem_erase.mp hc).1), add_zero]
  · rw [step, if_pos rfl, Nat.factorial_succ, mul_comm]

/-- Group the earlier-slot factors without assuming the colors are different. -/
theorem continuation [Fintype A] {m : ℕ} (f : A → Fin q) (w : Fin m → Fin q) :
    volume f * (∏ i, factor f w i) = volume (Sum.elim f w) := by
  induction m with
  | zero =>
    have h (c : Fin q) : size w c = 0 := by simp [tally]
    simp [volume, tally_sum, h]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc, ← add_last f w, ← ih (w ∘ Fin.castSucc)]
    rfl

abbrev Seeds (k : Fin n → ℕ) (b : Fin n) := Fin (k b)
abbrev Singles (r : Fin n → ℕ) := Σ b, Fin (r b)
abbrev Slot (t : ℕ) (k r : Fin n → ℕ) := Place t (Seeds k) (Singles r)
abbrev Text (q t : ℕ) (k r : Fin n → ℕ) := Slot t k r → Fin q
abbrev Block (n : ℕ) := Option (Fin n)

def up (b : Fin n) (j : Fin (k b)) : Slot t k r := .inr (.inl ⟨b, j⟩)
def other (b : Fin n) (j : Fin (r b)) : Slot t k r := .inr (.inr ⟨b, j⟩)

def owner : Slot t k r → Block n
  | .inl _ => none
  | .inr (.inl ⟨b, _⟩) => some b
  | .inr (.inr ⟨b, _⟩) => some b

def depth : Block n → ℕ
  | none => 0
  | some b => b.val + 1

def initial : Slot t k r → Prop
  | .inr (.inl _) => True
  | _ => False

/-- Every exchanged pair consists of a child seed and a position
in its parent. Block 0 in depth order is the distinguished root. -/
structure Tree (t : ℕ) (k r : Fin n → ℕ) where
  parent : Fin n → Block n
  lt : ∀ b, depth (parent b) < depth (some b)
  v : Perm (Slot t k r)
  invol : ∀ z, v (v z) = z
  edge : ∀ b (j : Fin (k b)), owner (v (up b j)) = parent b
  pairs : ∀ z, ¬initial z → v z = z ∨ initial (v z)

variable (G : Tree t k r)

def offset : Slot t k r → ℕ
  | .inr (.inr ⟨_, j⟩) => j.val + 1
  | _ => 0

def height (z : Slot t k r) := depth (owner z) * (univ.sup r + 1) + offset z

theorem offset_bound (z : Slot t k r) : offset z < univ.sup r + 1 := by
  rcases z with _ | (⟨_, _⟩ | ⟨b, j⟩)
  · exact Nat.succ_pos _
  · exact Nat.succ_pos _
  · exact Nat.succ_lt_succ (lt_of_lt_of_le j.isLt (le_sup (f := r) (mem_univ b)))

def Earlier (k r : Fin n → ℕ) (i : Singles r) := Fin (k i.1) ⊕ Fin i.2.val

def previous (i : Singles r) : Earlier k r i → Slot t k r :=
  Sum.elim (up i.1) fun a => other i.1 ⟨a.val, lt_trans a.isLt i.2.isLt⟩

instance (i : Singles r) : Fintype (Earlier k r i) := by
  unfold Earlier
  infer_instance

def layout : Layout t (Seeds k) (Earlier k r) where
  send b j := G.v (up b j)
  source := previous
  height := height
  down := by
    intro b j h
    change height (G.v (up b j)) < height (up b h : Slot t k r)
    unfold height
    rw [G.edge]
    have h' := Nat.mul_le_mul_right (univ.sup r + 1) (G.lt b)
    rw [Nat.succ_mul] at h'
    exact lt_of_lt_of_le (Nat.add_lt_add_left (offset_bound _) _) h'
  earlier := by
    rintro ⟨b, j⟩ (a|a)
    · exact Nat.add_lt_add_left (Nat.succ_pos j.val) _
    · exact Nat.add_lt_add_left (Nat.succ_lt_succ a.isLt) _

def branch (x : Text q t k r) (b : Fin n) := Sum.elim (seed x b) (fun j : Fin (r b) => x (other b j))

def observed (x : Text q t k r) (z : Slot t k r) := (owner z, x z)

def turned (x : Text q t k r) := x ∘ G.v

theorem sum_fibers {B : A → Type} {M : Type} [Fintype A] [∀ a, Fintype (B a)]
    [AddCommMonoid M] (f : (Σ a, B a) → M) :
    (∑ z, f z) = ∑ a, ∑ b, f ⟨a, b⟩ := Finset.sum_sigma univ (fun _ => univ) f

theorem root_size (x : Text q t k r) (c : Fin q) :
    size (observed x) (none, c) = size (root x) c := by
  rw [tally, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_fibers, sum_fibers, tally]
  simp [observed, owner, root]

theorem branch_size (x : Text q t k r) (b : Fin n) (c : Fin q) :
    size (observed x) (some b, c) = size (branch x b) c := by
  rw [tally, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_fibers, sum_fibers,
    branch, tally_sum, tally, tally]
  simp [observed, owner, other, seed, ite_and, sum_ite_irrel]

def bit (x : Text q t k r) (c : Fin q) (z : Slot t k r) : ℤ :=
  if x z = c then 1 else 0

theorem bit_total {C : Type} [Fintype A] [DecidableEq C] (f : A → C) (c : C) :
    (∑ a, if f a = c then (1 : ℤ) else 0) = (size f c : ℤ) := by
  rw [sum_boole, size, Nat.card_eq_fintype_card, Fintype.card_subtype]

def flux (x : Text q t k r) (c : Fin q) (b : Fin n) : ℤ :=
  (size (seed x b) c : ℤ) - size (offered (layout G) x b) c

theorem flux_sum (x : Text q t k r) (c : Fin q) (b : Fin n) :
    (∑ j : Fin (k b), (bit x c (up b j) - bit x c (G.v (up b j)))) = flux G x c b := by
  rw [sum_sub_distrib, flux, ← bit_total, ← bit_total]
  rfl

def signed (x : Text q t k r) (i : Block n) (c : Fin q) (z : Slot t k r) : ℤ :=
  if owner z = i then bit x c z - bit x c (G.v z) else 0

theorem signed_total (x : Text q t k r) (i : Block n) (c : Fin q) :
    (∑ z, signed G x i c z) =
      (size (observed x) (i,c) : ℤ) - size (observed (turned G x)) (i,c) := by
  rw [← bit_total, ← bit_total, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : owner z = i <;> simp [signed, observed, bit, h, turned]

theorem paired (b : Fin n) (j : Fin (k b)) : ¬initial (G.v (up b j)) := by
  generalize hv : G.v (up b j) = z
  have hc := G.edge b j
  rw [hv] at hc
  have hinv := G.invol (up b j)
  rw [hv] at hinv
  rcases z with _ | (⟨d, l⟩ | _)
  · exact id
  · have hd := G.edge d l
    change G.v (up d l) = up b j at hinv
    rw [hinv] at hd
    have ha := G.lt b
    have hb := G.lt d
    rw [← hc] at ha
    rw [← hd] at hb
    exact fun _ => (lt_asymm ha hb)
  · exact id

/-- Sum only over seeds by charging the other endpoint to its unique mate. -/
theorem pair_sum (x : Text q t k r) (i : Block n) (c : Fin q) :
    (∑ z, signed G x i c z) =
      ∑ b, ∑ j : Fin (k b), (signed G x i c (up b j) + signed G x i c (G.v (up b j))) := by
  let f := signed G x i c
  let rest := fun z => if initial z then 0 else f z
  have h (z : Slot t k r) : rest (G.v z) = if initial z then f (G.v z) else 0 := by
    by_cases hz : initial z
    · rw [if_pos hz]
      rcases z with _ | (⟨b, j⟩ | _)
      · exact False.elim hz
      · exact if_neg (paired G b j)
      · exact False.elim hz
    · rw [if_neg hz]
      rcases G.pairs z hz with hfix | hv
      · simp [rest, f, signed, hfix]
      · exact if_pos hv
  have split : (∑ z, f z) = (∑ z, if initial z then f z else 0) + ∑ z, rest z := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases hz : initial z <;> simp [rest, hz]
  rw [← Equiv.sum_comp G.v rest] at split
  simp only [h, ← sum_add_distrib, ← ite_add_ite, add_zero] at split
  rw [split, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_fibers, sum_fibers]
  simp [initial, f, up]

/-- The net change at a block is its outgoing flux less the incoming sum. -/
theorem balance (x : Text q t k r) (i : Block n) (c : Fin q) :
    (size (observed x) (i,c) : ℤ) - size (observed (turned G x)) (i,c) =
    ∑ b, ((if some b = i then flux G x c b else 0) -
      (if G.parent b = i then flux G x c b else 0)) := by
  rw [← signed_total, pair_sum]
  apply sum_congr rfl
  intro b _
  have pull (p : Prop) [Decidable p] :
      (if p then flux G x c b else 0) =
      ∑ j : Fin (k b), if p then bit x c (up b j) - bit x c (G.v (up b j)) else 0 := by
    by_cases h : p <;> simp [h, ← flux_sum]
  rw [pull, pull, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold signed
  rw [G.edge, G.invol]
  change ((if some b = i then _ else _) + _ = _)
  split_ifs <;> omega

theorem conservation (x : Text q t k r) :
    size (observed x) = size (observed (turned G x)) ↔
      ∀ b, size (seed x b) = size (offered (layout G) x b) := by
  constructor
  · intro eq
    by_contra bad
    push_neg at bad
    let s := univ.filter (fun b => size (seed x b) ≠ size (offered (layout G) x b))
    have hs : s.Nonempty := by
      obtain ⟨b,h⟩ := bad
      exact ⟨b, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    let b := s.max' hs
    apply (mem_filter.mp (s.max'_mem hs)).2
    funext c
    have at_b := balance G x (some b) c
    have incoming : (∑ d, if G.parent d = some b then flux G x c d else 0) = 0 := by
      apply sum_eq_zero
      intro d hd
      split
      next h =>
        have lt := G.lt d
        rw [h] at lt
        have ident : size (seed x d) = size (offered (layout G) x d) := by
          by_contra hne
          have hle : d ≤ b := s.le_max' d (mem_filter.mpr ⟨hd, hne⟩)
          exact not_lt_of_ge (Nat.succ_le_succ hle) lt
        rw [flux, ident, sub_self]
      next => rfl
    rw [eq, sub_self, sum_sub_distrib, incoming, sub_zero] at at_b
    simp only [Option.some.injEq, Fintype.sum_ite_eq', flux] at at_b
    change size (seed x b) c = size (offered (layout G) x b) c
    omega
  · intro h
    funext ⟨i,c⟩
    have eq := balance G x i c
    simp [flux, h] at eq
    omega

def shuffleMass (x : Text q t k r) :=
  volume (root x) * ∏ b, volume (branch x b)

theorem shuffle_size (x : Text q t k r) (h : size (observed x) = size (observed (turned G x))) :
    Nat.card (Match (observed x) (observed (turned G x))) = shuffleMass x := by
  rw [count_match _ _ h, Fintype.prod_prod_type, Fintype.prod_option]
  simp only [root_size, branch_size, shuffleMass, volume]

def singleCount (x : Text q t k r) (i : Singles r) :=
  Nat.card {j : Earlier k r i // x (previous i j) = letter x i} + 1

theorem single_factor (x : Text q t k r) (b : Fin n) (i : Fin (r b)) :
    singleCount x ⟨b, i⟩ = factor (seed x b) (fun j : Fin (r b) => x (other b j)) i := by
  unfold singleCount factor size
  congr 2
  apply congrArg
  funext j
  rcases j with a|a <;> rfl

theorem group_mass (x : Text q t k r) (b : Fin n)
    (h : size (seed x b) = size (offered (layout G) x b)) :
    Nat.card (Match (seed x b) (offered (layout G) x b)) *
      (∏ i : Fin (r b), singleCount x ⟨b,i⟩) = volume (branch x b) := by
  rw [count_match _ _ h]
  simp only [single_factor]
  exact continuation _ _

theorem independent (x : Text q t k r) :
    weight (layout G) x = volume (root x) *
      ∏ b, Nat.card (Match (seed x b) (offered (layout G) x b)) *
        (∏ i : Fin (r b), singleCount x ⟨b,i⟩) := by
  rw [prod_mul_distrib]
  exact congrArg (fun y => volume (root x) *
    ((∏ b, Nat.card (Match (seed x b) (offered (layout G) x b))) * y))
    (Finset.prod_sigma univ (fun _ => univ) (singleCount x))

/-- The two models count the same outcomes for every prescribed word,
including zero when a single edge carries unbalanced colors. -/
theorem per_text (x : Text q t k r) :
    Nat.card (Match (observed x) (observed (turned G x))) = weight (layout G) x := by
  rw [independent]
  by_cases h : size (observed x) = size (observed (turned G x))
  · rw [shuffle_size G x h, shuffleMass]
    congr 1
    apply prod_congr rfl
    intro b _
    exact (group_mass G x b ((conservation G x).mp h b)).symm
  · rw [no_match _ _ h]
    have bad := mt (conservation G x).mpr h
    push_neg at bad
    obtain ⟨b, hb⟩ := bad
    symm
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ b)
    rw [no_match _ _ hb, zero_mul]

def Shuffles (t : ℕ) (k r : Fin n → ℕ) :=
  {u : Perm (Slot t k r) // ∀ z, owner (u z) = owner z}

instance : Fintype (Shuffles t k r) := by unfold Shuffles; infer_instance

def moves (u : Shuffles t k r) : Perm (Slot t k r) := u.val.trans G.v

def Fixed (u : Shuffles t k r) (x : Text q t k r) : Prop :=
  ∀ z, x (moves G u z) = x z

def preserved (x : Text q t k r) :
    {u : Shuffles t k r // Fixed G u x} ≃ Match (observed x) (observed (turned G x)) where
  toFun a := ⟨a.val.val, fun z => Prod.ext (a.val.property z) (a.property z)⟩
  invFun m := ⟨⟨m.val, fun z => congrArg Prod.fst (m.property z)⟩,
    fun z => congrArg Prod.snd (m.property z)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixing (x : Text q t k r) :
    (∑ u, if Fixed G u x then 1 else 0) = weight (layout G) x := by
  rw [← per_text, ← Nat.card_congr (preserved G x), Nat.card_eq_fintype_card,
    Fintype.card_subtype, sum_boole]
  rfl

theorem double_count (f : Text q t k r → ℕ) :
    (∑ u, ∑ x, if Fixed G u x then f x else 0) = ∑ x, weight (layout G) x * f x := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← fixing, sum_mul]
  simp only [ite_mul, one_mul, zero_mul]

def Orbit (u : Shuffles t k r) :=
  Quot (fun z y => moves G u z = y)

instance (u : Shuffles t k r) : Finite (Orbit G u) := by
  exact Finite.of_surjective (Quot.mk (fun z y => moves G u z = y)) (fun z => Quot.exists_rep z)

def cycles (u : Shuffles t k r) := Nat.card (Orbit G u)

def orbitColors (q : ℕ) (u : Shuffles t k r) :
    {x : Text q t k r // Fixed G u x} ≃ (Orbit G u → Fin q) where
  toFun x := Quot.lift x.val (by
    intro z y h
    exact (x.property z).symm.trans (congrArg x.val h))
  invFun f := ⟨fun z => f (Quot.mk _ z),
    fun z => congrArg f (Quot.sound (r := fun z y => moves G u z = y) rfl).symm⟩
  left_inv _ := rfl
  right_inv f := by
    funext z
    obtain ⟨a, rfl⟩ := Quot.exists_rep z
    rfl

theorem fixed_total (q : ℕ) (u : Shuffles t k r) :
    (∑ x : Text q t k r, if Fixed G u x then 1 else 0) = q ^ cycles G u := by
  have h := Nat.card_congr (orbitColors G q u)
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  rw [sum_boole]
  exact h

def fixedWith (u : Shuffles t k r) (a : Multiset (Fin q)) :=
  Nat.card {x : Text q t k r // Fixed G u x ∧ total x = a}

theorem with_count (u : Shuffles t k r) (a : Multiset (Fin q)) :
    fixedWith G u a =
      ∑ x : Text q t k r, if Fixed G u x then (if total x = a then 1 else 0) else 0 := by
  simp only [fixedWith, Nat.card_eq_fintype_card, Fintype.card_subtype, ← ite_and, sum_boole]
  rfl

theorem total_mass (q : ℕ) :
    (∑ u : Shuffles t k r, q ^ cycles G u) =
      ∑ x : Text q t k r, weight (layout G) x := by
  have h := double_count G (fun _ : Text q t k r => 1)
  simpa only [fixed_total, mul_one] using h

/-- Quantifying over the full finset avoids dependence on a particular
choice of decidable equality used in listing functions. -/
theorem on_full {B I : Type} {S : B → Type} {P : I → Type}
    [Fintype B] [Fintype I] [∀ i, Fintype (P i)] [∀ b, Fintype (S b)]
    (l : Layout t S P) (a : Multiset (Fin q)) (s : Finset (Output q t S I))
    (hs : ∀ x, x ∈ s) :
    (q + t - 1).choose t * (∑ x ∈ s, if total x = a then weight l x else 0)
      ≤ ∑ x ∈ s, weight l x := by
  rw [show s = univ from Finset.eq_univ_of_forall hs]
  exact concentration l a

/-- Equation (9) for any fixed set of exchanges along the rooted tree.
Both sums are over the same block-preserving permutations. -/
theorem by_histogram (a : Multiset (Fin q)) :
    (q + t - 1).choose t * (∑ u, fixedWith G u a) ≤ ∑ u, q ^ cycles G u := by
  rw [total_mass]
  simp only [with_count]
  rw [double_count G (fun x => if total x = a then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  apply on_full (layout G) a
  exact fun x => mem_univ x

theorem owner_root :
    size (owner : Slot t k r → Block n) none = t := by
  rw [tally, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_fibers, sum_fibers]
  simp [owner]

theorem owner_branch (b : Fin n) :
    size (owner : Slot t k r → Block n) (some b) = k b + r b := by
  rw [tally, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_fibers, sum_fibers]
  simp [owner, sum_ite_irrel]

theorem shuffles_card (t : ℕ) (k r : Fin n → ℕ) :
    Nat.card (Shuffles t k r) = t.factorial * ∏ b, (k b + r b).factorial := by
  change Nat.card (Match (owner : Slot t k r → Block n) owner) = _
  rw [count_match _ _ rfl, Fintype.prod_option, owner_root]
  simp only [owner_branch]

theorem full_total {B I : Type} {S : B → Type} {P : I → Type}
    [Fintype B] [Fintype I] [∀ i, Fintype (P i)] [∀ b, Fintype (S b)]
    (l : Layout t S P) (s : Finset (Output q t S I)) (hs : ∀ x, x ∈ s) :
    (∑ x ∈ s, weight l x) =
    (q + t - 1).choose t * t.factorial *
        (∏ b, (Fintype.card (S b)).factorial) * (∏ i, (q + Fintype.card (P i))) := by
  rw [show s = univ from Finset.eq_univ_of_forall hs]
  exact normalization l

theorem counted (q : ℕ) :
    (∑ u, q ^ cycles G u) =
    (q + t - 1).choose t * t.factorial * (∏ b, (k b).factorial) *
      (∏ b, ∏ j : Fin (r b), (q + (k b + j.val))) := by
  rw [total_mass, full_total (layout G) _ (fun x => mem_univ x)]
  have card (i : Singles r) : Fintype.card (Earlier k r i) = k i.1 + i.2.val := by
    unfold Earlier
    simp
  simp only [Seeds, Fintype.card_fin, card]
  congr 1
  exact Finset.prod_sigma univ (fun _ => univ) _

def types (q m : ℕ) := (q+m-1).choose m

theorem growing (q s d : ℕ) :
    (types (q+1) s * s.factorial) * (∏ j : Fin d, (q+1 + (s + j.val))) =
      types (q+1) (s+d) * (s+d).factorial := by
  have step (m : ℕ) : types (q+1) m * m.factorial = ChainHistogram.tapes q m := by
    rw [ChainHistogram.normalization, types, show q+1+m-1 = q+m by omega]
  rw [step, step]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    simp only [Fin.coe_castSucc, Fin.val_last, ih]
    rw [← Nat.add_assoc s d 1, ChainHistogram.tapes, mul_comm]

/-- Fixed-swap identity preceding the average in (4). The denominator
of each edge depends on the number of exchanges, even when this is zero. -/
theorem product_identity (q : ℕ) (hq : 0 < q) :
    (∑ u, q ^ cycles G u) * (∏ b, types q (k b)) =
      Nat.card (Shuffles t k r) * (types q t * ∏ b, types q (k b + r b)) := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [hp, Nat.succ_eq_add_one]
  have e := prod_congr (s₁ := univ) (s₂ := univ) rfl
    (fun b (_ : b ∈ (univ : Finset (Fin n))) => growing p (k b) (r b))
  simp only [prod_mul_distrib] at e
  rw [counted, shuffles_card]
  unfold types at *
  calc
    _ = (p+1+t-1).choose t * t.factorial *
        (((∏ b, (p+1+k b-1).choose (k b)) * (∏ b, (k b).factorial)) *
          (∏ b, ∏ j : Fin (r b), (p+1 + (k b + j.val)))) := by ac_rfl
    _ = _ := by rw [e]; ac_rfl

end
end ChainSwaps
