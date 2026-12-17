import ChainCover
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChainMean
noncomputable section
open Equiv Finset ChainSchedules ChainCover ChainTransfer
open ChainSchedules.Tree
open scoped Classical
variable {S D P : Type} {b d q : ℕ}

/- Sum over two exhaustive plans of the same tree. The splits of the
comparison are exactly those in ChainSchedules.cuts. -/
def plans (b : ℕ) : (t : Tree) → Fintype (Plan b t)
  | tip _ => inferInstanceAs (Fintype Unit)
  | fork l r =>
    letI := plans b l
    letI := plans b r
    inferInstanceAs (Fintype (Fin b × Plan b l × Plan b r))

attribute [local instance] plans

abbrev Pair (b : ℕ) (t : Tree) := Plan b t × Plan b t

def split (b : ℕ) (l r : Tree) :
    Pair b (fork l r) ≃ (Fin b × Fin b) × Pair b l × Pair b r where
  toFun x := ((x.1.1,x.2.1),(x.1.2.1,x.2.2.1),(x.1.2.2,x.2.2.2))
  invFun x := ((x.1.1,x.2.1.1,x.2.2.1),(x.1.2,x.2.1.2,x.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def total (b : ℕ) (t : Tree) (w : Cuts → ℝ) : ℝ :=
  ∑ p : Pair b t, w (cuts t p.1 p.2)

def N (b : ℕ) (t : Tree) : ℝ := Fintype.card (Pair b t)

theorem npos (b : ℕ) (t : Tree) : 0 ≤ N b t := Nat.cast_nonneg _

theorem fork_size (b : ℕ) (l r : Tree) :
    N b (fork l r) = (b:ℝ)^2 * (N b l*N b r) := by
  unfold N
  rw [Fintype.card_congr (split b l r), Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem diag (b : ℕ) (f : ℝ) :
    ∑ i : Fin b × Fin b, (if i.1=i.2 then f else 1) =
      (b:ℝ)*((b:ℝ)-1)+(b:ℝ)*f := by
  rw [Fintype.sum_prod_type]
  have inner (i : Fin b) : ∑ j : Fin b, (if i=j then f else 1) = (b:ℝ) - 1 + f := by
    calc
      _ = ∑ j : Fin b, ((if i=j then f-1 else 0)+1) := by
        refine sum_congr rfl fun j _ => ?_
        split <;> ring
      _ = _ := by rw [sum_add_distrib,Fintype.sum_ite_eq,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul]; ring
  simp only [inner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem step (b : ℕ) (l r : Tree) (w : Cuts → ℝ) (hw : w .stop = 1) :
    total b (fork l r) w = (b:ℝ)*((b:ℝ)-1)*(N b l*N b r) + b *
      ∑ x : Pair b l, ∑ y : Pair b r, w (.pair (cuts l x.1 x.2) (cuts r y.1 y.2)) := by
  unfold total
  rw [← Equiv.sum_comp (split b l r).symm, Fintype.sum_prod_type, sum_comm]
  simp only [split, Equiv.coe_fn_symm_mk, cuts, apply_ite w, hw]
  simp_rw [diag, Fintype.sum_prod_type, sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul, N, Pair, Fintype.card_prod, Nat.cast_mul]
  ring

def price (c : ℝ) : Cuts → ℝ
  | .stop => 1
  | .pair l r => c * price c l * price c r

def fee (c : ℝ) (x : Cuts) := (stops x : ℝ) * price c x

theorem price_pos (c : ℝ) (hc : 0 ≤ c) (x : Cuts) : 0 ≤ price c x := by
  induction x with
  | stop => exact zero_le_one
  | pair l r hl hr => exact mul_nonneg (mul_nonneg hc hl) hr

theorem cost (b : ℕ) (l r : Tree) (c : ℝ) :
    total b (fork l r) (price c) =
    (b:ℝ)*((b:ℝ)-1)*(N b l*N b r) +
    b * (c * total b l (price c) * total b r (price c)) := by
  rw [step b l r _ (by rfl)]
  simp only [price, total, mul_sum, sum_mul]
  rw [sum_comm]

theorem charged (b : ℕ) (l r : Tree) (c : ℝ) :
    total b (fork l r) (fee c) =
    (b:ℝ)*((b:ℝ)-1)*(N b l*N b r) + b * (c *
    (total b l (fee c) * total b r (price c) +
      total b l (price c) * total b r (fee c))) := by
  rw [step b l r _ (by simp [fee,stops,price])]
  apply congrArg (fun z : ℝ => (b:ℝ)*((b:ℝ)-1)*(N b l*N b r) + b*z)
  simp only [total, sum_mul_sum]
  simp only [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [fee,stops,price,Nat.cast_add]
  ring

theorem terminal (b n : ℕ) (w : Cuts → ℝ) (hw : w .stop = 1) :
    total b (tip n) w = N b (tip n) := by
  simp only [total,cuts,hw,sum_const,card_univ,nsmul_eq_mul,N,mul_one]

theorem estimate (b : ℕ) (c u v : ℝ) (hc : 0 ≤ c)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (a : (b:ℝ)-1+c*u*u ≤ b*u) (a' : (b:ℝ)-1+c*(v*u+u*v) ≤ b*v)
    (t : Tree) :
    total b t (price c) ≤ u*N b t ∧ total b t (fee c) ≤ v*N b t := by
  have pos (s : Tree) : 0 ≤ total b s (price c) :=
    sum_nonneg fun _ _ => price_pos c hc _
  have pfee (s : Tree) : 0 ≤ total b s (fee c) :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (price_pos c hc _)
  induction t with
  | tip n =>
    rw [terminal _ _ _ rfl, terminal _ _ _ (by simp [fee,stops,price])]
    exact ⟨le_mul_of_one_le_left (npos _ _) hu,le_mul_of_one_le_left (npos _ _) hv⟩
  | fork l r hl hr =>
    rw [cost,charged,fork_size]
    have hb : (0:ℝ) ≤ b := Nat.cast_nonneg _
    have pn := mul_nonneg hb (mul_nonneg (npos b l) (npos b r))
    have pp := mul_le_mul hl.1 hr.1 (pos r) ((pos l).trans hl.1)
    have lp := mul_le_mul hl.2 hr.1 (pos r) ((pfee l).trans hl.2)
    have rp := mul_le_mul hl.1 hr.2 (pfee r) ((pos l).trans hl.1)
    constructor
    · linarith only [mul_le_mul_of_nonneg_left a pn,
        mul_le_mul_of_nonneg_left pp (mul_nonneg hb hc)]
    · linarith only [mul_le_mul_of_nonneg_left a' pn,
        mul_le_mul_of_nonneg_left (add_le_add lp rp) (mul_nonneg hb hc)]

theorem average (l r : Tree) :
    total 7 l (fee 2) * total 8 r (price (9/4)) ≤
      10 * (N 7 l * N 8 r) := by
  have L := (estimate 7 2 (3/2) 6 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) l).2
  have R := (estimate 8 (9/4) (14/9) 7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) r).1
  have h : 0 ≤ total 8 r (price (9/4)) :=
    sum_nonneg fun _ _ => price_pos _ (by norm_num) _
  refine (mul_le_mul L R h (mul_nonneg (by norm_num) (npos _ _))).trans ?_
  linarith only [mul_nonneg (npos 7 l) (npos 8 r)]

section
variable (l r : Tree) [Fintype (Slot l ⊕ Slot r)]
  [Fintype (Tape 7 l × Tape 8 r)]

def byType (v : Perm (Slot l ⊕ Slot r)) (h : Multiset (Fin 2))
    (x : Pair 7 l) (y : Pair 8 r) : ℝ :=
  ((∑ a, oneType (rounds l r x.1 x.2 y.1 y.2 v a) h : ℕ) : ℝ)

def unrestricted (v : Perm (Slot l ⊕ Slot r)) (x : Pair 7 l) (y : Pair 8 r) : ℝ :=
  ((∑ a, allWords (rounds l r x.1 x.2 y.1 y.2 v a) 2 : ℕ) : ℝ)

/-- Apply the actual schedule inequality. Only the unrestricted tree
estimate is assumed, before imposing any constraint on the histogram. -/
theorem local_bound (v : Perm (Slot l ⊕ Slot r)) (h : Multiset (Fin 2))
    (x : Pair 7 l) (y : Pair 8 r) (n : ℝ)
    (tree : unrestricted l r v x y ≤
       ((Nat.card (Slot l) : ℝ)+1) * n * price 2 (cuts l x.1 x.2) *
         price (9/4) (cuts r y.1 y.2)) :
    byType l r v h x y ≤ n * fee 2 (cuts l x.1 x.2) * price (9/4) (cuts r y.1 y.2) := by
  let t := max (largest l x.1 x.2) (largest r y.1 y.2)
  let s := stops (cuts l x.1 x.2)
  have hs : 1 ≤ s := by
    have H (c : Cuts) : 1 ≤ stops c := by
      induction c with
      | stop => exact le_rfl
      | pair i j hi hj => rw [stops]; omega
    exact H _
  have cap' : Nat.card (Slot l) + 1 ≤ s * (t+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add ((cap l x.1 x.2).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))) hs
  have capR : (Nat.card (Slot l) : ℝ) + 1 ≤ s * ((t:ℝ)+1) := by exact_mod_cast cap'
  have tt := unweighted l r x.1 x.2 y.1 y.2 v h
  change (2+t-1).choose t * _ ≤ _ at tt
  rw [show 2+t-1=t+1 by omega, Nat.choose_succ_self_right] at tt
  have bound : ((t:ℝ)+1) * byType l r v h x y ≤ unrestricted l r v x y := by
    unfold byType unrestricted
    exact_mod_cast tt
  have hpos : 0 ≤ byType l r v h x y := Nat.cast_nonneg _
  have p : 0 < (Nat.card (Slot l) : ℝ)+1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.card (Slot l))]
  apply le_of_mul_le_mul_left _ p
  have J := mul_le_mul_of_nonneg_left (bound.trans tree) (Nat.cast_nonneg (α := ℝ) s)
  unfold fee
  change _ ≤ _ * (n * ((s:ℝ) * _) * _)
  linarith only [J,mul_le_mul_of_nonneg_right capR hpos]

theorem bound (v : Perm (Slot l ⊕ Slot r)) (h : Multiset (Fin 2)) (n : ℝ)
    (hn : 0 ≤ n)
    (tree : ∀ x y, unrestricted l r v x y ≤
       ((Nat.card (Slot l) : ℝ)+1) * n * price 2 (cuts l x.1 x.2) *
         price (9/4) (cuts r y.1 y.2)) :
    ∑ x, ∑ y, byType l r v h x y ≤ n * (10 * (N 7 l * N 8 r)) := by
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    local_bound l r v h x y n (tree x y)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (average l r) hn)
  simp only [total,sum_mul_sum]
  simp only [mul_sum, mul_assoc]
  exact le_rfl
end

/- Clipped intersection lengths. These inequalities use only the distances
to previous boundaries on the opposite grid. -/
theorem crop_first (a b r H : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (al : a ≤ H) (bl : b ≤ H) (near : min a (H/3) ≤ r) :
    (a+1)*(r+b+1) ≤ 2*(r+1)*(a+b+1) := by
  rcases le_total a r with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) hb, mul_nonneg hr ha,
      mul_nonneg hr hb]
  · by_cases ar : a = r
    · subst r; nlinarith [mul_nonneg ha hb]
    have h3 : H ≤ 3*r := by
      rcases min_le_iff.mp near with p | p
      · exact (ar (le_antisymm p h)).elim
      · linarith
    have h2 : 3*((a-r)*b) ≤ 2*a*b := by
      linarith [mul_le_mul_of_nonneg_right (al.trans h3) hb]
    have z : 2*a*b ≤ H*(a+b) := by
      linarith [mul_le_mul_of_nonneg_right al hb, mul_le_mul_of_nonneg_right bl ha]
    linarith [mul_le_mul_of_nonneg_right h3 (add_nonneg ha hb)]

theorem crop_second (a b s H : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (al : 3*a ≤ H) (bl : b ≤ H) (near : min b (2*H/3) ≤ s) :
    8*(b+1)*(a+s+1) ≤ 9*(s+1)*(a+b+1) := by
  rcases min_le_iff.mp near with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) ha, mul_nonneg hs hb, mul_nonneg hs ha]
  · have h3 : 2*H ≤ 3*s := by linarith
    have h2 : 3*((b-s)*a) ≤ a*b := by
      linarith [mul_le_mul_of_nonneg_right h3 ha, mul_le_mul_of_nonneg_right bl ha]
    have z : 4*a*b ≤ H*(a+b) := by
      linarith [mul_le_mul_of_nonneg_right al hb, mul_le_mul_of_nonneg_right bl ha]
    linarith [mul_le_mul_of_nonneg_right h3 (add_nonneg ha hb)]

theorem crop_joint (a b r s H : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (al : a ≤ H) (bl : b ≤ H) (ar : min a (H/3) ≤ r) (bs : min b (2*H/3) ≤ s) :
    4*(a+1)*(b+1)*(r+s+1) ≤ 9*(a+b+1)*(r+1)*(s+1) := by
  let t := min a (H/3)
  have ht : 0 ≤ t := le_min ha (by linarith)
  have hu : 3*t ≤ H := by linarith [show t ≤ H/3 from min_le_right _ _]
  have x := crop_first a b t H ha hb ht al bl le_rfl
  have y := crop_second t b s H ht hb hs hu bl bs
  have pos : 0 < t+b+1 := by linarith
  have p : 0 < t+1 := by linarith
  have tb : 4*(a+1)*(b+1)*(t+s+1) ≤ 9*(a+b+1)*(t+1)*(s+1) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [mul_le_mul_of_nonneg_right x (mul_nonneg (show 0 ≤ b+1 by linarith)
      (show 0 ≤ t+s+1 by linarith)),mul_le_mul_of_nonneg_left y (mul_nonneg p.le
        (show 0 ≤ a+b+1 by linarith))]
  have m : (r+s+1)*(t+1) ≤ (t+s+1)*(r+1) := by
    nlinarith [mul_le_mul_of_nonneg_right (show t ≤ r from ar) hs]
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_right tb (show 0 ≤ r+1 by linarith),
    mul_le_mul_of_nonneg_left m (mul_nonneg (show 0 ≤ a+1 by linarith)
      (show 0 ≤ b+1 by linarith))]

end
end ChainMean
