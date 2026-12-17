import ChainWords

/-! A finite acyclic copying process with one sorted, shuffled root.
Inputs to later slots can be selected in groups by independent permutations
or singly by choosing an earlier position or a fixed color. -/
namespace ChainCopies
noncomputable section
open Finset Equiv
open scoped Classical

variable {q t : ℕ} {B I : Type} {S : B → Type} {P : I → Type}

abbrev Place (t : ℕ) (S : B → Type) (I : Type) := Fin t ⊕ (Σ b, S b) ⊕ I
abbrev Tape (q t : ℕ) (S : B → Type) (P : I → Type) :=
  Perm (Fin t) × (∀ b, Perm (S b)) × (∀ i, Fin q ⊕ P i)

structure Layout (t : ℕ) (S : B → Type) (P : I → Type) where
  send : ∀ b, S b → Place t S I
  source : ∀ i, P i → Place t S I
  height : Place t S I → ℕ
  down : ∀ b u v, height (send b u) < height (.inr (.inl ⟨b, v⟩))
  earlier : ∀ i j, height (source i j) < height (.inr (.inr i))

abbrev Output (q t : ℕ) (S : B → Type) (I : Type) := Place t S I → Fin q

variable (l : Layout t S P)

def origin (d : Tape q t S P) : Place t S I → Fin t ⊕ Fin q
  | .inl a => .inl (d.1 a)
  | .inr (.inl ⟨b, v⟩) => origin d (l.send b (d.2.1 b v))
  | .inr (.inr i) =>
    match d.2.2 i with
    | .inl c => .inr c
    | .inr j => origin d (l.source i j)
termination_by a => l.height a
decreasing_by
  · exact l.down _ _ _
  · exact l.earlier _ _

theorem retained (d : Tape q t S P) (i : Fin t) :
    ∃ a, origin l d a = Sum.inl i := by
  refine ⟨.inl (d.1.symm i), ?_⟩
  rw [origin, apply_symm_apply]

def value (d : Tape q t S P) (r : Sym (Fin q) t) : Output q t S I :=
  ChainHistogram.paint (origin l d) r

def root (x : Output q t S I) (a : Fin t) := x (.inl a)
def seed (x : Output q t S I) (b : B) (j : S b) := x (.inr (.inl ⟨b, j⟩))
def offered (x : Output q t S I) (b : B) (j : S b) := x (l.send b j)
def letter (x : Output q t S I) (i : I) := x (.inr (.inr i))
def read (x : Output q t S I) (i : I) := Sum.elim id (fun j : P i => x (l.source i j))

def Valid (x : Output q t S I) (d : Tape q t S P) (r : Sym (Fin q) t) : Prop :=
  (∀ a, ChainHistogram.word r (d.1 a) = root x a) ∧
  (∀ b j, offered l x b (d.2.1 b j) = seed x b j) ∧
  ∀ i, read l x i (d.2.2 i) = letter x i

theorem generated (d : Tape q t S P) (r : Sym (Fin q) t) :
    Valid l (value l d r) d r := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    unfold root value ChainHistogram.paint
    rw [origin]
    rfl
  · intro b j
    unfold seed offered value ChainHistogram.paint
    rw [origin.eq_2]
  · intro i
    unfold letter read value ChainHistogram.paint
    rw [origin.eq_3]
    cases d.2.2 i <;> rfl

theorem compatible (x : Output q t S I) (d : Tape q t S P) (r : Sym (Fin q) t) :
    value l d r = x ↔ Valid l x d r := by
  constructor
  · rintro rfl
    exact generated l d r
  · intro h
    have hv := generated l d r
    funext a
    induction a using (measure l.height).wf.induction with
    | h a ih =>
      cases a with
      | inl j => exact (hv.1 j).symm.trans (h.1 j)
      | inr i =>
        cases i with
        | inl bs =>
          obtain ⟨b, j⟩ := bs
          exact (hv.2.1 b j).symm.trans
            ((ih (l.send b (d.2.1 b j)) (l.down b _ j)).trans (h.2.1 b j))
        | inr i =>
          refine (hv.2.2 i).symm.trans (Eq.trans ?_ (h.2.2 i))
          cases d.2.2 i with
          | inl c => rfl
          | inr j => exact ih (l.source i j) (l.earlier i j)

def packet (f : Fin t → Fin q) : Sym (Fin q) t :=
  ⟨univ.val.map f, by simp⟩

theorem sorted_packet (r : Sym (Fin q) t) : packet (ChainHistogram.word r) = r := by
  let w := Multiset.sort (· ≤ ·) r.val
  have hw : w.length = t := (Multiset.length_sort _).trans r.property
  have he : List.ofFn (ChainHistogram.word r) = w :=
    (List.ofFn_congr hw w.get).symm.trans (List.ofFn_get w)
  apply Subtype.ext
  change univ.val.map (ChainHistogram.word r) = r.val
  rw [Fin.univ_val_map, he]
  exact Multiset.sort_eq _ _

theorem packet_size (f : Fin t → Fin q) (c : Fin q) :
    (packet f).val.count c = ChainWords.size f c := by
  change Multiset.count c (univ.val.map f) = _
  rw [Multiset.count_map, ChainWords.size, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [eq_comm (a := c)]
  rfl

def Start (x : Fin t → Fin q) :=
  {u : Sym (Fin q) t × Perm (Fin t) // ∀ i, ChainHistogram.word u.1 (u.2 i) = x i}

theorem forced (x : Fin t → Fin q) (s : Start x) : packet x = s.val.1 := by
  have same : packet x = packet (ChainHistogram.word s.val.1) := by
    apply Subtype.ext
    apply Multiset.ext'
    intro c
    rw [packet_size, packet_size]
    exact Nat.card_congr (ChainWords.byColor x (ChainHistogram.word s.val.1)
      ⟨s.val.2, s.property⟩ c)
  exact same.trans (sorted_packet _)

def startEquiv (x : Fin t → Fin q) :
    Start x ≃ ChainWords.Match x (ChainHistogram.word (packet x)) where
  toFun s := ⟨s.val.2, by rw [forced x s]; exact s.property⟩
  invFun m := ⟨(packet x, m.val), m.property⟩
  left_inv s := by
    apply Subtype.ext
    exact Prod.ext (forced x s) rfl
  right_inv _ := rfl

theorem start_count (x : Fin t → Fin q) :
    Nat.card (Start x) = ∏ c, (ChainWords.size x c).factorial := by
  rw [Nat.card_congr (startEquiv x)]
  apply ChainWords.count_match
  funext c
  rw [← packet_size, ← packet_size, sorted_packet]

/-- Independent local choices that give a prescribed output. -/
def Certificates (x : Output q t S I) :=
  Start (root x) × (∀ b, ChainWords.Match (seed x b) (offered l x b)) ×
    ∀ i, {u : Fin q ⊕ P i // read l x i u = letter x i}

def preimages (x : Output q t S I) :
    {a : Tape q t S P × Sym (Fin q) t // value l a.1 a.2 = x} ≃ Certificates l x where
  toFun a :=
    let h := (compatible l x a.val.1 a.val.2).mp a.property
    (⟨(a.val.2, a.val.1.1), h.1⟩, (fun b => ⟨a.val.1.2.1 b, h.2.1 b⟩),
      fun i => ⟨a.val.1.2.2 i, h.2.2 i⟩)
  invFun z :=
    ⟨((z.1.val.2, (fun b => (z.2.1 b).val), fun i => (z.2.2 i).val), z.1.val.1),
      (compatible l x _ _).mpr ⟨z.1.property, (fun b => (z.2.1 b).property),
        fun i => (z.2.2 i).property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def letterChoices (x : Output q t S I) (i : I) :
    {u : Fin q ⊕ P i // read l x i u = letter x i} ≃
      Option {j : P i // x (l.source i j) = letter x i} where
  toFun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr j, h⟩ => some ⟨j, h⟩
  invFun
    | none => ⟨.inl (letter x i), rfl⟩
    | some j => ⟨.inr j.val, j.property⟩
  left_inv u := by
    rcases u with ⟨c | j, h⟩
    · change c = letter x i at h
      subst c
      rfl
    · rfl
  right_inv u := by cases u <;> rfl

variable [Fintype B] [Fintype I] [∀ i, Fintype (P i)]

def weight (x : Output q t S I) : ℕ :=
  (∏ c, (ChainWords.size (root x) c).factorial) *
  ((∏ b, Nat.card (ChainWords.Match (seed x b) (offered l x b))) *
    ∏ i, (Nat.card {j : P i // x (l.source i j) = letter x i} + 1))

theorem multiplicity (x : Output q t S I) :
    Nat.card {a : Tape q t S P × Sym (Fin q) t // value l a.1 a.2 = x} = weight l x := by
  rw [Nat.card_congr (preimages l x)]
  unfold Certificates weight
  rw [Nat.card_prod, Nat.card_prod, Nat.card_pi, Nat.card_pi, start_count]
  congr 2
  apply prod_congr rfl
  intro i _
  rw [Nat.card_congr (letterChoices l x i), Nat.card_eq_fintype_card, Fintype.card_option,
      Nat.card_eq_fintype_card]

variable [∀ b, Fintype (S b)]

theorem regroup (f : Output q t S I → ℕ) :
    (∑ x, weight l x * f x) = ∑ d, ∑ r, f (value l d r) := by
  let gen := fun a : Tape q t S P × Sym (Fin q) t => value l a.1 a.2
  have h := Finset.sum_fiberwise' univ gen f
  rw [Fintype.sum_prod_type] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro x _
  rw [← multiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_const,
    nsmul_eq_mul]
  rfl

def total (x : Output q t S I) := univ.val.map x

/-- The weight is computed using only the letters, earlier positions and
allowed block bijections. No hypothesis about a sampling law is required. -/
theorem concentration (target : Multiset (Fin q)) :
    (q + t - 1).choose t *
      (∑ x : Output q t S I, if total x = target then weight l x else 0)
      ≤ ∑ x : Output q t S I, weight l x := by
  have h := ChainHistogram.weighted (origin (q := q) l) (retained l) (fun _ => 1) target
  have a := regroup l (fun x : Output q t S I => if total x = target then 1 else 0)
  have b := regroup l (fun _ : Output q t S I => 1)
  simp only [mul_ite, mul_one, mul_zero] at a b
  rw [a, b]
  exact h

theorem normalization :
    (∑ x : Output q t S I, weight l x) =
      (q + t - 1).choose t * t.factorial *
        (∏ b, (Fintype.card (S b)).factorial) *
        (∏ i, (q + Fintype.card (P i))) := by
  have h := regroup l (fun _ : Output q t S I => 1)
  simp only [mul_one] at h
  rw [h]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Sym.card_sym_eq_choose, Tape,
    Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin, Fintype.card_sum, Nat.cast_id]
  ac_rfl

theorem atom (hq : 0 < q) (target : Multiset (Fin q)) :
    (∑ x : Output q t S I, if total x = target then weight l x else 0)
      ≤ t.factorial * (∏ b, (Fintype.card (S b)).factorial) *
        (∏ i, (q + Fintype.card (P i))) := by
  have h := concentration l target
  rw [normalization, mul_assoc, mul_assoc] at h
  rw [mul_assoc]
  exact Nat.le_of_mul_le_mul_left h (Nat.choose_pos (by omega))

end
end ChainCopies
