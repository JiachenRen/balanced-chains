import ChainSwaps
import ChainMean
import Mathlib.Tactic.Positivity

/-! Transport the abstract rooted exchange identity to the two actual
schedules. The hypotheses below concern only the block labels of slots. -/
noncomputable section
namespace ChainLayout
open Equiv Finset ChainSwaps ChainWords ChainTransfer
open scoped Classical
set_option maxHeartbeats 700000

variable {S D : Type} {n t : ℕ} {k r : Fin n → ℕ}
variable (c : S → Block n) (v : Perm S)

def tag (x : S) := (c x,decide (depth (c (v x)) < depth (c x)))

def K (i : Fin n) := size (tag c v) (some i,true)
def R (i : Fin n) := size (tag c v) (some i,false)

def color (x : Slot t k r) : Block n × Bool := (owner x,decide (initial x))

theorem color_size (i : Fin n) (t : ℕ) (k r : Fin n → ℕ) (b : Bool) :
    size (color : Slot t k r → _) (some i,b) = if b then k i else r i := by
  rw [tally,Fintype.sum_sum_type,Fintype.sum_sum_type,sum_fibers,sum_fibers]
  cases b <;> simp [color,owner,initial,sum_ite_irrel]

theorem root_tag [Finite S] (b : Bool) : size (tag c v) (none,b) =
    if b then 0 else size c none := by
  letI := Fintype.ofFinite S
  cases b
  · rw [tally,tally]
    apply sum_congr rfl
    intro a _
    cases h : c a <;> simp [tag,h,depth]
  · rw [tally]
    apply sum_eq_zero
    intro a _
    cases h : c a <;> simp [tag,h,depth]

theorem color_root (t : ℕ) (k r : Fin n → ℕ) (b : Bool) :
    size (color : Slot t k r → _) (none,b) = if b then 0 else t := by
  rw [tally,Fintype.sum_sum_type,Fintype.sum_sum_type,sum_fibers,sum_fibers]
  cases b <;> simp [color,owner,initial]

variable [Finite S]
abbrev Space := Slot (size c none) (K c v) (R c v)

def encode : Match (color : Space c v → _) (tag c v) :=
  (byColor _ _).symm (fun p => by
    classical
    letI := Fintype.ofFinite S
    apply Fintype.equivOfCardEq
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    change size _ _ = size _ _
    obtain ⟨i,b⟩ := p
    cases i with
    | none => rw [color_root,root_tag]
    | some i => rw [color_size]; cases b <;> rfl)

def E := (encode c v).val

theorem label (x : Space c v) : c (E c v x) = owner x :=
  congrArg Prod.fst ((encode c v).property x)

theorem marked (x : Space c v) :
    depth (c (v (E c v x))) < depth (c (E c v x)) ↔ initial x := by
  have eq := congrArg Prod.snd ((encode c v).property x)
  change decide (depth (c (v (E c v x))) < depth (c (E c v x))) = decide (initial x) at eq
  simpa using (show (decide (depth (c (v (E c v x))) < depth (c (E c v x))) = true) ↔ decide (initial x) = true by rw [eq])

theorem full (i : Fin n) : K c v i + R c v i = size c (some i) := by
  rw [← owner_branch (t := size c none)]
  exact Nat.card_congr ((E c v).subtypeEquiv fun a => by rw [label c v])

structure Shape : Prop where
  flip : ∀ z, v (v z) = z
  diff : ∀ z, depth (c (v z)) ≠ depth (c z)
  prior : ∀ i : Fin n, ∃ p : Block n, depth p < depth (some i) ∧
    ∀ z, c z = some i → depth (c (v z)) < depth (c z) → c (v z) = p

def tree (h : Shape c v) : Tree (size c none) (K c v) (R c v) where
  parent i := (h.prior i).choose
  lt i := (h.prior i).choose_spec.1
  v := (E c v).symm.permCongr v
  invol z := by simp [h.flip]
  edge i j := by
    rw [← label c v,permCongr_apply,apply_symm_apply,symm_symm]
    exact (h.prior i).choose_spec.2 _ (label c v (up i j)) ((marked c v _).mpr trivial)
  pairs z nz := by
    right
    have e := mt (marked c v z).mp nz
    apply (marked c v _).mp
    simp only [permCongr_apply,symm_symm,apply_symm_apply,h.flip]
    exact lt_of_le_of_ne (le_of_not_gt e) (h.diff _).symm


variable {a b : D → Perm S} (f : ChainSchedules.Law a b)
def blocks := ∀ u, (∃ x, f.action x = u) ↔ ∀ z, c (u z) = c z

abbrev A := Shuffles (size c none) (K c v) (R c v)

def rename (h : blocks c f) : f.Blocks ≃ A c v := by
  let g : f.Blocks → A c v := fun i => ⟨(E c v).symm.permCongr (f.action i),by
    intro z
    rw [← label c v,permCongr_apply,apply_symm_apply,symm_symm]
    exact ((h _).mp ⟨i,rfl⟩ _).trans (label c v _)⟩
  apply Equiv.ofBijective g
  constructor
  · intro x y e
    exact f.action.injective ((E c v).symm.permCongr.injective (congrArg Subtype.val e))
  · intro u
    obtain ⟨x,eq⟩ := (h ((E c v).permCongr u.val)).mpr (by
      intro z
      obtain ⟨w,rfl⟩ := (E c v).surjective z
      simp only [permCongr_apply,symm_apply_apply,label c v,u.property])
    refine ⟨x,Subtype.ext ?_⟩
    change (E c v).symm.permCongr (f.action x) = _
    rw [eq,← permCongr_symm,symm_apply_apply]

def productMap (h : blocks c f) : D ≃ A c v × f.Rest :=
  f.split.trans (prodCongr (rename c v f h) (Equiv.refl _))

theorem counted (h : blocks c f) (t : Shape c v) (d : D) :
    allWords (((a d)⁻¹ * b d).trans v) 2 =
      2 ^ cycles (tree c v t) (productMap c v f h d).1 := by
  let w := (productMap c v f h d).1
  let e := E c v
  have link (z) : e (moves (tree c v t) w z) = v (((a d)⁻¹ * b d) (e z)) := by
    change e ((e.symm.permCongr v) ((e.symm.permCongr (f.action (f.split d).1)) z)) = _
    simp only [permCongr_apply,symm_symm,apply_symm_apply,f.spec]
  have turn : allWords (((a d)⁻¹ * b d).trans v) 2 =
      Nat.card {x : Text 2 (size c none) (K c v) (R c v) // Fixed (tree c v t) w x} := by
    apply Nat.card_congr
    refine (Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))).subtypeEquiv ?_
    intro x
    change (∀ z, x (v (((a d)⁻¹ * b d) z)) = x z) ↔
      ∀ z, x (e (moves (tree c v t) w z)) = x (e z)
    simp only [link]
    exact e.surjective.forall (p := fun z => x (v (((a d)⁻¹ * b d) z)) = x z)
  rw [turn,Nat.card_congr (orbitColors (tree c v t) 2 w),Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin 2),Fintype.card_fin]
  rfl

theorem value [Fintype D] (h : blocks c f) (t : Shape c v) :
    (↑(∑ d, allWords (((a d)⁻¹ * b d).trans v) 2) : ℝ) =
    (Fintype.card D : ℝ) * (((size c none : ℝ)+1) *
      ∏ i, ((size c (some i) : ℝ)+1)) / ∏ i, ((K c v i : ℝ)+1) := by
  let g := productMap c v f h
  let u : A c v := ⟨1,fun _ => rfl⟩
  haveI : Finite f.Rest := Finite.of_injective (fun z => g.symm (u,z))
    (fun _ _ e => (Prod.mk.inj (g.symm.injective e)).2)
  letI := Fintype.ofFinite f.Rest
  let w (z : A c v) := 2 ^ cycles (tree c v t) z
  have eq : (∑ d, allWords (((a d)⁻¹ * b d).trans v) 2) =
      Fintype.card f.Rest * ∑ z, w z := by
    rw [Fintype.sum_equiv g _ (fun z => w z.1) (counted c v f h t),Fintype.sum_prod_type]
    simp only [sum_const,card_univ,smul_eq_mul,mul_sum]
  have p := product_identity (tree c v t) 2 (by decide)
  have aux (m) : types 2 m = m+1 := by
    rw [types,show 2+m-1=m+1 by omega,Nat.choose_succ_self_right]
  simp only [aux,full c v,Nat.card_eq_fintype_card] at p
  have q := congrArg (Nat.cast (R := ℝ)) p
  simp only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] at q
  rw [eq,Fintype.card_congr g,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
    eq_div_iff (prod_pos fun i _ => add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos).ne',
    mul_assoc,q]
  ring

end ChainLayout
end
