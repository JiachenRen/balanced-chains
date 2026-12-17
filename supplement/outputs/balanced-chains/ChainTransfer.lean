import ChainCut
import ChainSchedules

/-! Apply the one-block estimate to the actual relative permutation on a
shared tape, with any fixed final permutation of the slots. -/
namespace ChainTransfer
noncomputable section
open Equiv Finset ChainCut ChainSchedules
open scoped Classical

variable {D S A : Type} {t q b : ℕ}
variable {a c : D → Perm S}

def inside (e : Point t A ≃ S) (u : Perm (Fin t)) : Perm S :=
  e.symm.trans ((Perm.sumCongr u (Equiv.refl A)).trans e)

def view (e : Point t A ≃ S) (v g : Perm S) : Perm (Point t A) :=
  e.trans (g.trans (v.trans e.symm))

theorem view_shift (e : Point t A ≃ S) (v g : Perm S) (u : Perm (Fin t)) :
    view e v (g * inside e u) = shifted (view e v g) u := by
  ext z
  simp [view, inside, shifted]

def Closed (l : Law a c) (e : Point t A ≃ S) :=
  ∀ (u : Perm (Fin t)) (y : l.Blocks), ∃ z, l.action z = l.action y * inside e u

def sample (a c : D → Perm S) (e : Point t A ≃ S) (v : Perm S) (d : D) :=
  view e v ((a d)⁻¹ * c d)

variable (l : Law a c) (e : Point t A ≃ S) (v : Perm S)

theorem reindex [Finite D] (h : Closed l e) (u : Perm (Fin t)) :
    ∃ f : Perm D, ∀ d, (l.split (f d)).2 = (l.split d).2 ∧
      sample a c e v (f d) = shifted (sample a c e v d) u := by
  choose g hg using h u
  let f (d : D) := l.split.symm (g (l.split d).1, (l.split d).2)
  have eq (d : D) : l.split (f d) = (g (l.split d).1, (l.split d).2) :=
    l.split.apply_symm_apply _
  have hinj : Function.Injective f := by
    intro x y hf
    have hs := congrArg l.split hf
    rw [eq, eq] at hs
    apply l.split.injective
    refine Prod.ext ?_ ?_
    · apply l.action.injective
      have he : g (l.split x).1 = g (l.split y).1 := congrArg Prod.fst hs
      have hm := congrArg l.action he
      rw [hg, hg] at hm
      exact mul_right_cancel hm
    · have h2 := congrArg Prod.snd hs
      exact h2
  refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj), ?_⟩
  intro d
  change (l.split (f d)).2 = _ ∧ sample a c e v (f d) = _
  unfold sample
  rw [← l.spec, ← l.spec, eq]
  exact ⟨rfl, by dsimp only; rw [hg, view_shift]⟩

theorem average [Fintype D] (h : Closed l e) (w : l.Rest → ℕ)
    (f : Perm (Point t A) → ℕ) :
    (∑ d, w (l.split d).2 * ∑ u, f (shifted (sample a c e v d) u)) =
      t.factorial * ∑ d, w (l.split d).2 * f (sample a c e v d) := by
  have hv (u : Perm (Fin t)) :
      (∑ d, w (l.split d).2 * f (shifted (sample a c e v d) u)) =
      ∑ d, w (l.split d).2 * f (sample a c e v d) := by
    obtain ⟨m, hm⟩ := reindex l e v h u
    apply Fintype.sum_equiv m
    intro d
    rw [(hm d).1, (hm d).2]
  simp only [mul_sum]
  rw [sum_comm]
  simp only [hv, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_perm,
    Fintype.card_fin, mul_sum]

theorem from_law [Fintype D] [Fintype A] (h : Closed l e) (w : l.Rest → ℕ)
    (target : Multiset (Fin q)) :
    (q+t-1).choose t * (∑ d, w (l.split d).2 * prescribed (sample a c e v d) target)
      ≤ ∑ d, w (l.split d).2 * fixed (sample a c e v d) q := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  rw [mul_left_comm, ← average l e v h w (fun p => prescribed p target),
    ← average l e v h w (fun p => fixed p q), mul_sum]
  apply sum_le_sum
  intro d _
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (single_block _ _)

theorem within_mul (s : Tree) (i j : Plan b s) (u v : Perm (Slot s))
    (hu : Within s i j u) (hv : Within s i j v) : Within s i j (u * v) := by
  induction s with
  | tip _ => trivial
  | fork s s' hl hr =>
    rw [Within] at hu hv ⊢
    by_cases h : i.1 = j.1 <;> simp only [h, ↓reduceIte] at hu hv ⊢
    · obtain ⟨x, y, hx, hy, rfl⟩ := hu
      obtain ⟨x', y', hx', hy', rfl⟩ := hv
      exact ⟨x*x', y*y', hl _ _ _ _ hx hx', hr _ _ _ _ hy hy', (Perm.sumCongr_mul _ _ _ _).symm⟩

theorem unit_within (s : Tree) (i j : Plan b s) : Within s i j 1 := by
  induction s with
  | tip _ => trivial
  | fork s s' hl hr =>
    rw [Within]
    split
    · refine ⟨1, 1, hl _ _, hr _ _, ?_⟩
      ext z
      cases z <;> rfl
    · trivial

variable {T : Type}

def parallel (F : Perm S → Prop) (H : Perm T → Prop) (g : Perm (S ⊕ T)) :=
  ∃ x y, F x ∧ H y ∧ Equiv.sumCongr x y = g

/-- A concrete set of t positions on which every shuffle is allowed. -/
structure Room (t : ℕ) (F : Perm S → Prop) where
  rest : Type
  fin : Finite rest
  chart : Point t rest ≃ S
  allows : ∀ u, F (inside chart u)

variable {F : Perm S → Prop} {H : Perm T → Prop}

def whole (S : Type) [Finite S] : Room (Nat.card S) (fun _ : Perm S => True) where
  rest := Empty
  fin := inferInstance
  chart := by
    letI := Fintype.ofFinite S
    exact (Equiv.sumEmpty _ Empty).trans (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  allows _ := trivial

def left [Finite T] (d : Room t F) (h : H 1) : Room t (parallel F H) where
  rest := d.rest ⊕ T
  fin := by haveI := d.fin; infer_instance
  chart := (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr d.chart (Equiv.refl T))
  allows u := by
    refine ⟨_, 1, d.allows u, h, ?_⟩
    ext z
    rcases z with z|z
    · simp [inside]
      cases d.chart.symm z <;> rfl
    · rfl

def right [Finite S] (g : F 1) (d : Room t H) : Room t (parallel F H) where
  rest := d.rest ⊕ S
  fin := by haveI := d.fin; infer_instance
  chart := ((Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr d.chart (Equiv.refl S))).trans (Equiv.sumComm T S)
  allows u := by
    refine ⟨1, _, g, d.allows u, ?_⟩
    ext z
    rcases z with z|z
    · rfl
    · simp [inside]
      cases d.chart.symm z <;> rfl

def combine [Finite S] [Finite T] {m : ℕ} (g : F 1) (h : H 1)
    (d : Room t F) (d' : Room m H) : Room (max t m) (parallel F H) :=
  if e : m ≤ t then (max_eq_left e).symm ▸ left d h
  else (max_eq_right (le_of_not_ge e)).symm ▸ right g d'

def largest : (s : Tree) → Plan b s → Plan b s → ℕ
  | .tip m, _, _ => Nat.card (Fin m)
  | .fork l r, i, j =>
    if i.1 = j.1 then max (largest l i.2.1 j.2.1) (largest r i.2.2 j.2.2)
    else Nat.card (Slot l ⊕ Slot r)

def select (s : Tree) (i j : Plan b s) : Room (largest s i j) (Within s i j) := by
  induction s with
  | tip m => exact whole (Fin m)
  | fork l r hl hr =>
    rw [largest]
    by_cases h : i.1 = j.1
    · rw [if_pos h]
      have hw : Within (.fork l r) i j =
          parallel (Within l i.2.1 j.2.1) (Within r i.2.2 j.2.2) := by
        funext z
        rw [Within, if_pos h]
        rfl
      rw [hw]
      exact combine (unit_within _ _ _) (unit_within _ _ _) (hl _ _) (hr _ _)
    · rw [if_neg h]
      have hw : Within (.fork l r) i j = (fun _ => True) := by
        funext z
        rw [Within, if_neg h]
      rw [hw]
      exact whole (Slot l ⊕ Slot r)

variable {b' : ℕ} (s s' : Tree) (i j : Plan b s) (i' j' : Plan b' s')

def both := independent (schedule s i j) (schedule s' i' j')

def biggest :=
  combine (unit_within s i j) (unit_within s' i' j') (select s i j) (select s' i' j')

theorem available (m : ℕ)
    (d : Room m (parallel (Within s i j) (Within s' i' j'))) :
    Closed (both s s' i j i' j') d.chart := by
  intro u z
  obtain ⟨x,y,hx,hy,hu⟩ := d.allows u
  let g := (schedule s i j).action z.1
  let g' := (schedule s' i' j').action z.2
  have ha : Within s i j g := (within_iff _ _ _ _).mpr ⟨_,rfl⟩
  have hb : Within s' i' j' g' := (within_iff _ _ _ _).mpr ⟨_,rfl⟩
  obtain ⟨a,ea⟩ := (within_iff _ _ _ _).mp (within_mul _ _ _ _ _ ha hx)
  obtain ⟨c,ec⟩ := (within_iff _ _ _ _).mp (within_mul _ _ _ _ _ hb hy)
  refine ⟨(a,c), ?_⟩
  change Equiv.sumCongr ((schedule s i j).action a) ((schedule s' i' j').action c) =
    Equiv.sumCongr g g' * inside d.chart u
  rw [← hu, ea, ec]
  exact (Perm.sumCongr_mul _ _ _ _).symm

def rounds (s s' : Tree) (i j : Plan b s) (i' j' : Plan b' s')
    (v : Perm (Slot s ⊕ Slot s')) (d : Tape b s × Tape b' s') :=
  ((join (order false s i) (order false s' i') d)⁻¹ *
    join (order true s j) (order true s' j') d).trans v

def allWords (g : Perm S) (q : ℕ) :=
  Nat.card {x : S → Fin q // ∀ z, x (g z) = x z}

def oneType [Fintype S] (g : Perm S) (a : Multiset (Fin q)) :=
  Nat.card {x : S → Fin q // (∀ z, x (g z) = x z) ∧ univ.val.map x = a}

theorem equivalent (g : Perm S) (x : S → Fin q) :
    (∀ z, x ((g.trans v) z) = x z) ↔
    ∀ z, (x ∘ e) (view e v g z) = (x ∘ e) z := by
  simp only [Function.comp_apply, view, Equiv.trans_apply, apply_symm_apply]
  exact e.surjective.forall (p := fun z => x (v (g z)) = x z)

theorem all_relabel (g : Perm S) (q : ℕ) :
    allWords (g.trans v) q = fixed (view e v g) q := by
  exact Nat.card_congr ((Equiv.arrowCongr e.symm (Equiv.refl (Fin q))).subtypeEquiv
    (fun x => equivalent e v g x))

theorem one_relabel [Fintype S] [Fintype A] (g : Perm S) (target : Multiset (Fin q)) :
    oneType (g.trans v) target = prescribed (view e v g) target := by
  unfold oneType prescribed
  apply Nat.card_congr
  refine (Equiv.arrowCongr e.symm (Equiv.refl (Fin q))).subtypeEquiv ?_
  intro x
  apply and_congr (equivalent e v g x)
  change (univ.val.map x = target) ↔ univ.val.map (x ∘ e) = target
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

variable [Fintype (Slot s ⊕ Slot s')] [Fintype (Tape b s × Tape b' s')]

/-- Fixed-histogram estimate on two arbitrary schedules. After the relative
permutation any fixed permutation v of all slots can be applied. -/
theorem schedules (v : Perm (Slot s ⊕ Slot s')) (target : Multiset (Fin q))
    (w : (both s s' i j i' j').Rest → ℕ) :
    (q + max (largest s i j) (largest s' i' j') - 1).choose
        (max (largest s i j) (largest s' i' j')) *
      (∑ d, w ((both s s' i j i' j').split d).2 *
        oneType (rounds s s' i j i' j' v d) target) ≤
      ∑ d, w ((both s s' i j i' j').split d).2 *
        allWords (rounds s s' i j i' j' v d) q := by
  let u := biggest s s' i j i' j'
  letI := @Fintype.ofFinite _ u.fin
  simp only [rounds, one_relabel u.chart v, all_relabel u.chart v]
  exact from_law _ _ v (available s s' i j i' j' _ u) w target

theorem unweighted (v : Perm (Slot s ⊕ Slot s')) (target : Multiset (Fin q)) :
    (q + max (largest s i j) (largest s' i' j') - 1).choose
        (max (largest s i j) (largest s' i' j')) *
      (∑ d, oneType (rounds s s' i j i' j' v d) target) ≤
      ∑ d, allWords (rounds s s' i j i' j' v d) q := by
  simpa only [one_mul] using schedules s s' i j i' j' v target (fun _ => 1)

def stops : Cuts → ℕ
  | .stop => 1
  | .pair l r => stops l + stops r

theorem cap (s : Tree) (i j : Plan b s) :
    Nat.card (Slot s) ≤ stops (cuts s i j) * largest s i j := by
  induction s with
  | tip _ => rw [cuts, stops, largest, one_mul]; exact le_rfl
  | fork l r hl hr =>
    rw [cuts, largest]
    by_cases h : i.1 = j.1
    · rw [if_pos h, if_pos h, stops, add_mul]
      change Nat.card (Slot l ⊕ Slot r) ≤ _
      rw [Nat.card_sum]
      exact Nat.add_le_add ((hl _ _).trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
        ((hr _ _).trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
    · rw [if_neg h, if_neg h, stops, one_mul]
      exact le_rfl

omit [Fintype (Slot s ⊕ Slot s')] [Fintype (Tape b s × Tape b' s')] in
theorem total_slots :
    Nat.card (Slot s ⊕ Slot s') ≤
      (stops (cuts s i j) + stops (cuts s' i' j')) * max (largest s i j) (largest s' i' j') := by
  rw [Nat.card_sum, add_mul]
  exact Nat.add_le_add ((cap s i j).trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
    ((cap s' i' j').trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

theorem cycle_shift (g : Perm S) (x : S → Fin q) :
    (∀ z, x ((g.trans v) z) = x z) ↔
      ∀ z, (x ∘ v) ((v.trans g) z) = (x ∘ v) z := by
  exact v.surjective.forall (p := fun z => x (v (g z)) = x z)

theorem flip_all (g : Perm S) (q : ℕ) :
    allWords (g.trans v) q = allWords (v.trans g) q := by
  exact Nat.card_congr ((Equiv.arrowCongr v.symm (Equiv.refl (Fin q))).subtypeEquiv
    (fun x => cycle_shift v g x))

theorem flip_one [Fintype S] (g : Perm S) (target : Multiset (Fin q)) :
    oneType (g.trans v) target = oneType (v.trans g) target := by
  unfold oneType
  apply Nat.card_congr
  refine (Equiv.arrowCongr v.symm (Equiv.refl (Fin q))).subtypeEquiv ?_
  intro x
  apply and_congr (cycle_shift v g x)
  change (univ.val.map x = target) ↔ univ.val.map (x ∘ v) = target
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

end
end ChainTransfer
