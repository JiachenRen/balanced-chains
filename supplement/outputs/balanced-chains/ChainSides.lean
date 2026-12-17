import ChainCover
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChainSides
noncomputable section
open Equiv Finset ChainSchedules ChainCover ChainTransfer
open ChainSchedules.Tree
open scoped Classical
variable {S D P : Type} {b d q : ℕ}

/- A book contains only the internal permutations. A route makes all
discrete choices, including one free permutation at each terminal. -/
def width : Tree → ℕ
  | tip n => n
  | fork l r => width l + width r

def index : (t : Tree) → Slot t ≃ Fin (width t)
  | tip _ => Equiv.refl _
  | fork l r => (Equiv.sumCongr (index l) (index r)).trans finSumFinEquiv

def Book (b : ℕ) : Tree → Type
  | tip _ => Unit
  | fork l r => Store b (Slot l ⊕ Slot r) (Book b l × Book b r)

def Route (b : ℕ) : Tree → Type
  | tip n => Perm (Fin n)
  | fork l r => Fin b × Route b l × Route b r

def play : (t : Tree) → Book b t → Route b t → Perm (Slot t)
  | tip _, _, i => i
  | fork l r, a, i => a.1 i.1 * Equiv.Perm.sumCongr
      (play l (a.2 i.1).1 i.2.1) (play r (a.2 i.1).2 i.2.2)

def small : Tree → ℕ → Prop
  | tip n, _ => n ≤ 3
  | fork _ _, 0 => False
  | fork l r, h+1 => small l h ∧ small r h

def front (t : Tree) (n : ℕ) : Set (Slot t) := {z | (index t z).val < n}

theorem early (l r : Tree) (n : ℕ) (h : n ≤ width l)
    (u : Perm (Slot l)) (v : Perm (Slot r)) :
    (u.sumCongr v) '' front (fork l r) n = Sum.inl '' (u '' front l n) := by
  ext z
  simp only [Set.mem_image, front, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | inl x => exact ⟨u x,⟨x,hi,rfl⟩,rfl⟩
    | inr x =>
      change width l + (index r x).val < n at hi
      omega
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨Sum.inl x,hx,rfl⟩

theorem late (l r : Tree) (n : ℕ) (h : width l ≤ n)
    (u : Perm (Slot l)) (v : Perm (Slot r)) :
    (u.sumCongr v) '' front (fork l r) n =
    Set.range Sum.inl ∪ Sum.inr '' (v '' front r (n-width l)) := by
  ext z
  simp only [Set.mem_image, front, Set.mem_setOf_eq, Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | inl x => exact Or.inl ⟨u x,rfl⟩
    | inr x =>
      change width l + (index r x).val < n at hi
      exact Or.inr ⟨v x,⟨x,by omega,rfl⟩,rfl⟩
  · rintro (⟨x,rfl⟩ | ⟨_,⟨x,hx,rfl⟩,rfl⟩)
    · obtain ⟨w,rfl⟩ := u.surjective x
      exact ⟨Sum.inl w,lt_of_lt_of_le (index l w).isLt h,rfl⟩
    · refine ⟨Sum.inr x,?_,rfl⟩
      change width l + (index r x).val < n
      omega

theorem budget (hb : 0 < b) (t : Tree) (h : ℕ) (ht : small t h) (a : Book b t) (n : ℕ) :
    ∃ F : Finset (Set (Slot t)), F.card ≤ 8*b^h ∧
      ∀ i, (play t a i) '' front t n ∈ F := by
  induction t generalizing h n with
  | tip x =>
    change x ≤ 3 at ht
    letI : Fintype (Slot (tip x)) := inferInstanceAs (Fintype (Fin x))
    refine ⟨univ,?_,fun _ => mem_univ _⟩
    rw [card_univ,Fintype.card_set]
    change 2 ^ Fintype.card (Fin x) ≤ _
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans
      (Nat.le_mul_of_pos_right _ (by exact Nat.pow_pos (by omega)))
  | fork l r hl hr =>
    cases h with
    | zero => exact False.elim ht
    | succ k =>
      change small l k ∧ small r k at ht
      suffices ∀ j : Fin b, ∃ F : Finset (Set (Slot l ⊕ Slot r)),
          F.card ≤ 8*b^k ∧ ∀ x : Route b l, ∀ y : Route b r,
          (play (fork l r) a (j,x,y)) '' front (fork l r) n ∈ F by
        choose f hcard hall using this
        refine ⟨univ.biUnion f,card_biUnion_le.trans ?_,?_⟩
        · refine (sum_le_sum fun j _ => hcard j).trans ?_
          rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pow_succ]
          exact le_of_eq (by ring)
        · rintro ⟨j,x,y⟩
          exact mem_biUnion.mpr ⟨j,mem_univ _,hall j x y⟩
      intro j
      rcases le_total n (width l) with he | he
      · obtain ⟨f,hf,H⟩ := hl k ht.1 (a.2 j).1 n
        refine ⟨f.image (fun X => (a.1 j) '' (Sum.inl '' X)),card_image_le.trans hf,?_⟩
        intro x y
        rw [play,Perm.coe_mul,Set.image_comp]
        exact mem_image.mpr ⟨_,H x,congrArg (fun X : Set (Slot l ⊕ Slot r) => (a.1 j) '' X)
          (early l r n he (play l (a.2 j).1 x) (play r (a.2 j).2 y)).symm⟩
      · obtain ⟨f,hf,H⟩ := hr k ht.2 (a.2 j).2 (n-width l)
        refine ⟨f.image (fun X => (a.1 j) '' (Set.range Sum.inl ∪ Sum.inr '' X)),
          card_image_le.trans hf,?_⟩
        intro x y
        rw [play,Perm.coe_mul,Set.image_comp]
        exact mem_image.mpr ⟨_,H y,congrArg (fun X : Set (Slot l ⊕ Slot r) => (a.1 j) '' X)
          (late l r n he (play l (a.2 j).1 x) (play r (a.2 j).2 y)).symm⟩

section
variable [Fintype S] [Fintype D] [Fintype P] (e : S ≃ Fin d)

/-- Put a tree on the common time axis. -/
def axis (t : Tree) (h : width t = d) : Slot t ≃ S :=
  (index t).trans ((finCongr h).trans e.symm)

def lay (t : Tree) (h : width t = d) (a : Book b t) (i : Route b t) : Perm S :=
  (axis e t h).symm.trans ((play t a i).trans (axis e t h))

theorem front_axis (t : Tree) (h : width t = d) (n : ℕ) :
    (axis e t h).symm '' (↑(initial e n) : Set S) = front t n := by
  ext x
  have H : (axis e t h x) ∈ initial e n ↔ x ∈ front t n := by
    simp [axis,initial,front]
  constructor
  · rintro ⟨y,hy,rfl⟩
    apply H.mp
    rw [apply_symm_apply]
    exact hy
  · intro hx
    exact ⟨_,H.mpr hx,symm_apply_apply _ _⟩

theorem presentations (t : Tree) (h : width t = d) (a : Book b t) (n k : ℕ)
    (hb : 0 < b) (ht : small t k) (u : Perm S) :
    ∃ F : Finset (Finset S), F.card ≤ 8*b^k ∧
      ∀ i, (initial e n).map ((lay e t h a i).trans u).toEmbedding ∈ F := by
  obtain ⟨f,hf,all⟩ := budget hb t k ht a n
  let pack (X : Set (Slot t)) := (u '' (axis e t h '' X)).toFinset
  refine ⟨f.image pack,card_image_le.trans hf,fun i => ?_⟩
  refine mem_image.mpr ⟨_,all i,?_⟩
  apply coe_injective
  rw [coe_map]
  simp only [pack, Set.coe_toFinset, lay, coe_toEmbedding, coe_trans, Set.image_comp]
  rw [front_axis]

def paired (A B : D → P → Perm S) (a : D) (i : P) := (A a i).symm.trans (B a i)

theorem simultaneous_orders [Nonempty D] [Nonempty P] (A B : D → P → Perm S)
    (C k : ℕ) (pos : 0 < C) (cnt : q^(2 * Fintype.card S) < 2^k)
    (bd : ∀ x : S → Fin q, moment (paired A B) (hist x) ≤
      C * (Fintype.card D * (Fintype.card P)^2)) :
    ∃ ts : Finset (Trial D S), ts.card ≤ k*C ∧ ∀ x y : S → Fin q, hist x = hist y →
      ∃ t ∈ ts, ∃ i, ∀ z, y (t.2.2 (B t.1 i z)) = x (t.2.1 (A t.1 i z)) := by
  obtain ⟨ts,h,f⟩ := simultaneous (paired A B) C k pos cnt bd
  refine ⟨ts,h,fun x y he => ?_⟩
  obtain ⟨t,ht,i,hi⟩ := f x y he
  exact ⟨t,ht,i,fun z => by simpa [paired] using hi (A t.1 i z)⟩

theorem family [Nonempty D] [Nonempty P] (A B : D → P → Perm S)
    (C k U V : ℕ) (pos : 0 < C) (cnt : q^(2 * Fintype.card S) < 2^k)
    (bd : ∀ x : S → Fin q, moment (paired A B) (hist x) ≤
      C * (Fintype.card D * (Fintype.card P)^2))
    (left : ∀ a n (u : Perm S), ∃ F : Finset (Finset S), F.card ≤ U ∧
      ∀ i, (initial e n).map ((A a i).trans u).toEmbedding ∈ F)
    (right : ∀ a n (v : Perm S), ∃ F : Finset (Finset S), F.card ≤ V ∧
      ∀ i, (initial e n).map ((B a i).trans v).toEmbedding ∈ F) :
    ∃ F : Finset (Finset (S ⊕ S)), F.card ≤ k*C*((2*d+1)*(U*V)) ∧
      ∀ x y : S → Fin q, hist x = hist y → ∃ u v : Perm S,
      (∀ z, y (v z) = x (u z)) ∧ Monotone (cut e u v) ∧
      ∀ n ≤ 2*d, cut e u v n ∈ F ∧ (cut e u v n).card = n := by
  obtain ⟨ts,hs,matchAll⟩ := simultaneous_orders A B C k pos cnt bd
  choose L lc lh using left
  choose R rc rh using right
  let sectionAt (t : Trial D S) (n : ℕ) :=
    ((L t.1 ((n+1)/2) t.2.1) ×ˢ (R t.1 (n/2) t.2.2)).image
      fun z => z.1.disjSum z.2
  let bundle (t : Trial D S) := (range (2*d+1)).biUnion (sectionAt t)
  have cap (t) : (bundle t).card ≤ (2*d+1)*(U*V) := by
    have h (n) : (sectionAt t n).card ≤ U*V :=
      card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul (lc _ _ _) (rc _ _ _))
    refine card_biUnion_le.trans ((sum_le_sum (fun n _ => h n)).trans ?_)
    rw [sum_const,card_range,smul_eq_mul]
  refine ⟨ts.biUnion bundle,card_biUnion_le.trans ?_,fun x y he => ?_⟩
  · refine (sum_le_sum (fun t _ => cap t)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hs
  · obtain ⟨t,ht,i,hi⟩ := matchAll x y he
    refine ⟨(A t.1 i).trans t.2.1,(B t.1 i).trans t.2.2,hi,
      fun _ _ h => prefix_mono e _ _ h,fun n hn => ⟨?_,prefix_size e _ _ n hn⟩⟩
    exact mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),
      mem_image.mpr ⟨((initial e ((n+1)/2)).map ((A t.1 i).trans t.2.1).toEmbedding,
        (initial e (n/2)).map ((B t.1 i).trans t.2.2).toEmbedding),mem_product.mpr ⟨lh _ _ _ i,rh _ _ _ i⟩,rfl⟩⟩⟩

end

/-- Express the relative matching in the two independent block coordinates. -/
theorem rotate [Fintype S] (a b c f : Perm S) (h : Multiset (Fin q)) :
    oneType ((a.symm.trans b)⁻¹ * c.symm.trans f) h =
    oneType ((c⁻¹ * a) * (b⁻¹ * f)) h := by
  have r := flip_one (c⁻¹) (a * (b⁻¹ * f)) h
  rw [show (a.symm.trans b)⁻¹ * c.symm.trans f =
    (c⁻¹ : Perm S).trans (a * (b⁻¹ * f)) by ext; rfl]
  rw [← r]
  rfl

def exchange (u v : Perm S) := (u.sumCongr v).trans (Equiv.sumComm S S)

def doubled (u : Perm S) (x : S → Fin q) : S ⊕ S → Fin q :=
  Sum.elim (x ∘ u) x

theorem exchange_fixed (u v : Perm S) (x : S → Fin q) :
    fixed (doubled u x) (exchange u v) ↔ fixed x (u*v) := by
  constructor
  · intro h z
    exact h (Sum.inr z)
  · intro h z
    cases z with
    | inl a => rfl
    | inr a => exact h a

theorem exchange_hist [Fintype S] (u : Perm S) (x : S → Fin q) :
    hist (doubled u x) = hist x + hist x := by
  have H := perm_hist x u
  rw [hist, ← univ_disjSum_univ, val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map,Multiset.map_map]
  exact congrArg (fun a => a + hist x) H

theorem doubled_inj (u : Perm S) :
    Function.Injective (doubled (q := q) u) := by
  intro x y h
  exact funext fun z => congrFun h (Sum.inr z)

theorem lift_type [Fintype S] (u v : Perm S) (h : Multiset (Fin q)) :
    oneType (u*v) h ≤ oneType (exchange u v) (h+h) := by
  unfold oneType
  apply Nat.card_le_card_of_injective
    (fun x => ⟨doubled u x.val,(exchange_fixed u v x.val).mpr x.property.1,
      (exchange_hist u x.val).trans (congrArg (fun a => a+a) x.property.2)⟩)
  exact fun _ _ he => Subtype.ext (doubled_inj u (congrArg Subtype.val he))

theorem total (u v : Perm S) (q : ℕ) :
    allWords (exchange u v) q = allWords (u*v) q := by
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x => ⟨doubled u x.val,
    (exchange_fixed u v x.val).mpr x.property⟩) ⟨?_,?_⟩
  · exact fun _ _ he => Subtype.ext (doubled_inj u (congrArg Subtype.val he))
  · intro y
    let x := y.val ∘ Sum.inr
    have E : doubled u x = y.val := by
      funext z
      cases z with
      | inl a => exact y.property (Sum.inl a)
      | inr a => rfl
    exact ⟨⟨x,(exchange_fixed u v x).mp (E.symm ▸ y.property)⟩,Subtype.ext E⟩

/-- One finite version of the final binary bound. The store and plan
types can include unused choices. Only the normalized moment is an input. -/
theorem binary_family [Fintype S] [Fintype D] [Fintype P] [Nonempty D] [Nonempty P]
    (e : S ≃ Fin d) (l r : Tree) (hl : width l = d) (hr : width r = d)
    (h : ℕ) (sl : small l h) (sr : small r (h+1))
    (a : D → Book 7 l) (b' : D → Book 8 r)
    (p : P → Route 7 l) (p' : P → Route 8 r)
    (bd : ∀ x : S → Fin 2,
      moment (paired (fun o i => lay e l hl (a o) (p i))
        (fun o i => lay e r hr (b' o) (p' i))) (hist x) ≤
       10 * (Fintype.card D * (Fintype.card P)^2)) :
    ∃ F : Finset (Finset (S ⊕ S)), F.card ≤ 5120*(2*d+1)^2*56^h ∧
      ∀ x y : S → Fin 2, hist x = hist y → ∃ u v : Perm S,
      (∀ z, y (v z) = x (u z)) ∧ Monotone (cut e u v) ∧
      ∀ n ≤ 2*d, cut e u v n ∈ F ∧ (cut e u v n).card = n := by
  have cnt : 2^(2 * Fintype.card S) < (2:ℕ)^(2*d+1) := by
    rw [Fintype.card_congr e, Fintype.card_fin, pow_succ]
    have : 0 < (2:ℕ)^(2*d) := pow_pos (by decide) _
    omega
  have H := family e _ _ 10 _ (8*7^h) (8*8^(h+1)) (by decide) cnt bd
    (fun o n u => by
      obtain ⟨f,H,mem⟩ := presentations e l hl (a o) n h (by decide) sl u
      exact ⟨f,H,fun i => mem (p i)⟩)
    (fun o n u => by
      obtain ⟨f,H,mem⟩ := presentations e r hr (b' o) n (h+1) (by decide) sr u
      exact ⟨f,H,fun i => mem (p' i)⟩)
  obtain ⟨F,hF,ha⟩ := H
  refine ⟨F,hF.trans (le_of_eq ?_),ha⟩
  rw [show (56:ℕ)^h = 7^h*8^h by rw [← mul_pow]; rfl, pow_succ]
  ring

end
end ChainSides
