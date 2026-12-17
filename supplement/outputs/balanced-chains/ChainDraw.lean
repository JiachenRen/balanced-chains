import ChainSides
import ChainMean
import ChainSwaps

noncomputable section
open Equiv Finset ChainSchedules ChainCover ChainTransfer ChainSides
open ChainSchedules.Tree
open scoped Classical
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace ChainDraw
variable {b d : ℕ}

-- Give every plan private uniform tip permutations even in the branches it
-- never visits. The book contains all the common internal permutations.
def Deck (b : ℕ) : Tree → Type
  | tip n => Perm (Fin n)
  | fork l r => Fin b → Deck b l × Deck b r

def route : (t : Tree) → Plan b t → Deck b t → Route b t
  | tip _, _, h => h
  | fork l r, p, h =>
    (p.1, route l p.2.1 (h p.1).1, route r p.2.2 (h p.1).2)

def merge (b : ℕ) : (t : Tree) → Book b t × Deck b t × Deck b t ≃ Tape b t
  | tip n => { toFun := Prod.snd, invFun := fun z => ((),z), left_inv := by intro z; rfl, right_inv := fun _ => rfl }
  | fork l r =>
    let m := merge b l
    let n := merge b r
    { toFun := fun ⟨a,x,y⟩ => (a.1,fun j =>
        (m ((a.2 j).1,(x j).1,(y j).1),n ((a.2 j).2,(x j).2,(y j).2)))
      invFun := fun a =>
        ((a.1,fun j => ((m.symm (a.2 j).1).1,(n.symm (a.2 j).2).1)),
          (fun j => ((m.symm (a.2 j).1).2.1,(n.symm (a.2 j).2).2.1)),
          fun j => ((m.symm (a.2 j).1).2.2,(n.symm (a.2 j).2).2.2))
      left_inv := by rintro ⟨⟨z,g⟩,x,y⟩; simp
      right_inv := by rintro ⟨z,g⟩; simp }

theorem read_deck (s : Bool) (t : Tree) (a : Book b t) (x y : Deck b t)
    (p : Plan b t) :
    order s t p (merge b t (a,x,y)) = play t a (route t p (if s then y else x)) := by
  induction t with
  | tip n => cases s <;> rfl
  | fork l r hl hr =>
    change a.1 p.1 * Equiv.sumCongr (order s l p.2.1 (merge b l ((a.2 p.1).1,
      (x p.1).1,(y p.1).1))) (order s r p.2.2 (merge b r ((a.2 p.1).2,
      (x p.1).2,(y p.1).2))) = _
    rw [hl,hr]
    cases s <;> rfl

attribute [local instance] ChainMean.plans
instance deckFin (b : ℕ) (t : Tree) : Finite (Deck b t) := by
  induction t with
  | tip n => exact inferInstanceAs (Finite (Perm (Fin n)))
  | fork l r hl hr => exact inferInstanceAs (Finite (Fin b → Deck b l × Deck b r))

instance bookFin (b : ℕ) (t : Tree) : Finite (Book b t) := by
  induction t with
  | tip _ => exact inferInstanceAs (Finite Unit)
  | fork l r hl hr =>
    exact inferInstanceAs (Finite ((Fin b → Perm (Slot l ⊕ Slot r)) ×
      (Fin b → Book b l × Book b r)))

variable (l r : Tree)
abbrev D := Book 7 l × Book 8 r
abbrev P := (Plan 7 l × Deck 7 l) × (Plan 8 r × Deck 8 r)
abbrev Run := ChainMean.Pair 7 l × ChainMean.Pair 8 r × Tape 7 l × Tape 8 r

def put : D l r × P l r × P l r ≃ Run l r where
  toFun z :=
    ((z.2.2.1.1,z.2.1.1.1),(z.2.1.2.1,z.2.2.2.1),
      merge 7 l (z.1.1,z.2.2.1.2,z.2.1.1.2), merge 8 r (z.1.2,z.2.1.2.2,z.2.2.2.2))
  invFun z :=
    let x := (merge 7 l).symm z.2.2.1
    let y := (merge 8 r).symm z.2.2.2
    ((x.1,y.1), ((z.1.2,x.2.2),(z.2.1.1,y.2.1)), ((z.1.1,x.2.1),(z.2.1.2,y.2.2)))
  left_inv z := by simp
  right_inv z := by simp

variable (hl : width l = d) (hr : width r = d)

def cross : Perm (Slot l ⊕ Slot r) :=
  let e := (axis (Equiv.refl _) l hl).trans (axis (Equiv.refl _) r hr).symm
  (e.sumCongr e.symm).trans (sumComm _ _)

def matchPerm (z : D l r) (i : P l r) : Perm (Fin d) :=
  (lay (Equiv.refl _) l hl z.1 (route l i.1.1 i.1.2)).symm.trans
    (lay (Equiv.refl _) r hr z.2 (route r i.2.1 i.2.2))

def measured (a : Run l r) :=
  rounds l r a.1.1 a.1.2 a.2.1.1 a.2.1.2 (cross l r hl hr) a.2.2

theorem transport {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (u : Perm A) (v : Perm B) (comm : ∀ a, e (u a) = v (e a)) (h : Multiset (Fin 2)) :
    oneType v h = oneType u h := by
  unfold oneType
  apply Nat.card_congr
  refine (Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))).subtypeEquiv ?_
  intro x
  change ((∀ z, x (v z) = x z) ∧ univ.val.map x = h) ↔
      (∀ z, x (e (u z)) = x (e z)) ∧ univ.val.map (x ∘ e) = h
  simp only [comm, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  exact and_congr (e.surjective.forall (p := fun z => x (v z) = x z)) Iff.rfl

variable [Fintype (Slot l ⊕ Slot r)]
theorem compare (a : D l r) (i j : P l r) (h : Multiset (Fin 2)) :
    oneType ((matchPerm l r hl hr a i)⁻¹ * matchPerm l r hl hr a j) h ≤
      oneType (measured l r hl hr (put l r (a,i,j))) (h+h) := by
  unfold matchPerm
  rw [rotate]
  refine (lift_type _ _ _).trans (le_of_eq ?_)
  refine transport ((axis (Equiv.refl _) l hl).sumCongr
    (axis (Equiv.refl _) r hr)) _ _ ?_ _
  intro z
  simp only [measured,rounds,join,Perm.sumCongr_inv,Perm.sumCongr_mul]
  simp only [put,Equiv.coe_fn_mk,read_deck]
  cases z <;> simp [cross,exchange,lay,Perm.mul_apply, Perm.inv_def]


variable [Fintype (Tape 7 l × Tape 8 r)]
def GridEstimate : Prop :=
  ∀ x y, ChainMean.unrestricted l r (cross l r hl hr) x y ≤
    ((Nat.card (Slot l) : ℝ)+1) * (Fintype.card (Tape 7 l × Tape 8 r) : ℝ) *
    ChainMean.price 2 (cuts l x.1 x.2) * ChainMean.price (9/4) (cuts r y.1 y.2)

variable [Fintype (D l r)] [Fintype (P l r)]
theorem moment_bound (good : GridEstimate l r hl hr) (h : Multiset (Fin 2)) :
    moment (matchPerm l r hl hr) h ≤
      10 * (Fintype.card (D l r) * Fintype.card (P l r)^2) := by
  let f (u : Run l r) := oneType (measured l r hl hr u) (h+h)
  have eq : (∑ a, ∑ i, ∑ j, f (put l r (a,i,j))) = ∑ u, f u := by
    rw [← Fintype.sum_equiv (put l r) (fun z => f (put l r z)) f (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
  unfold moment
  apply le_trans (sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun j _ =>
    compare l r hl hr a i j h)
  change (∑ a, ∑ i, ∑ j, f (put l r (a,i,j))) ≤ _
  rw [eq]
  have e : Fintype.card (D l r) * Fintype.card (P l r)^2 =
      Fintype.card (ChainMean.Pair 7 l) * (Fintype.card (ChainMean.Pair 8 r) *
      Fintype.card (Tape 7 l × Tape 8 r)) := by
    rw [sq,← Fintype.card_prod,← Fintype.card_prod,Fintype.card_congr (put l r)]
    unfold Run
    rw [Fintype.card_prod]
    exact congrArg (Fintype.card (ChainMean.Pair 7 l) * ·) (Fintype.card_prod _ _)
  have regroup : (∑ u, f u) = ∑ x, ∑ y, ∑ z, f (x,y,z) := by
    unfold Run at *
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [regroup,e]
  have H := ChainMean.bound l r (cross l r hl hr) (h+h) (Fintype.card (Tape 7 l × Tape 8 r)) (Nat.cast_nonneg _) good
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_sum, Nat.cast_mul,Nat.cast_ofNat]
  simp only [ChainMean.byType, Nat.cast_sum] at H
  refine H.trans (le_of_eq ?_)
  unfold ChainMean.N
  ring

def Promise (d h : ℕ) : Prop :=
  ∃ F : Finset (Finset (Fin d ⊕ Fin d)), F.card ≤ 5120*(2*d+1)^2*56^h ∧
    ∀ x y : Fin d → Fin 2, hist x = hist y → ∃ u v : Perm (Fin d),
      (∀ z, y (v z) = x (u z)) ∧ Monotone (cut (Equiv.refl _) u v) ∧
      ∀ n ≤ 2*d, cut (Equiv.refl _) u v n ∈ F ∧ (cut (Equiv.refl _) u v n).card = n

theorem plans_pos (t : Tree) (hb : 0 < b) : Nonempty (Plan b t) := by
  induction t with
  | tip _ => exact ⟨()⟩
  | fork _ _ a c => exact ⟨⟨0,hb⟩,a.some,c.some⟩

theorem build (k : ℕ) (sl : small l k) (sr : small r (k+1))
    (good : GridEstimate l r hl hr) : Promise d k := by
  letI := Fintype.ofFinite (D l r)
  letI := Fintype.ofFinite (P l r)
  haveI : Nonempty (Run l r) := by
    haveI := plans_pos l (by decide : 0 < 7)
    haveI := plans_pos r (by decide : 0 < 8)
    haveI := tape_inhabited 7 l
    haveI := tape_inhabited 8 r
    unfold Run ChainMean.Pair
    infer_instance
  let z := (put l r).symm (Classical.arbitrary _)
  haveI : Nonempty (D l r) := ⟨z.1⟩
  haveI : Nonempty (P l r) := ⟨z.2.1⟩
  exact binary_family (Equiv.refl _) l r hl hr k sl sr (D := D l r) (P := P l r)
    Prod.fst Prod.snd (fun i => route l i.1.1 i.1.2) (fun i => route r i.2.1 i.2.2)
    (fun x => moment_bound l r hl hr good (hist x))
end ChainDraw
end
