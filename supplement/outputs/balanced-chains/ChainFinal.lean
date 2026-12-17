import ChainAssembly
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity

/-! The signed, prescribed-side existence and size theorem.
The witness consists of all prefix sets, with the actual insertions. -/
noncomputable section
namespace ChainFinal
open Equiv Finset ChainCover ChainDraw
open scoped Classical
set_option maxHeartbeats 800000
variable {X : Type} {d m : ℕ}
section
variable [Fintype X] [DecidableEq X]

def bit (x : ℤ) : Fin 2 := if x = 1 then 1 else 0

theorem bit_eq {a b : ℤ} (x : a = 1 ∨ a = -1) (y : b = 1 ∨ b = -1)
    (h : bit (-b) = bit a) : a + b = 0 := by
  rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> norm_num [bit] at *

theorem measure (a : Fin d → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1) (c : Fin 2) :
    2 * ((hist (fun i => bit (a i))).count c : ℤ) =
    (d:ℤ) + (if c = 1 then 1 else -1) * ∑ i, a i := by
  let f (i : Fin d) := if bit (a i) = c then (1:ℤ) else 0
  have e : ((hist (fun i => bit (a i))).count c : ℤ) = ∑ i, f i := by
    simp only [hist,Multiset.count_map,f,sum_boole,card,filter_val]
    simp [eq_comm]
  have h (i) : 2 * f i = 1 + (if c = 1 then 1 else -1) * a i := by
    have q : c = 0 ∨ c = 1 := by omega
    rcases q with rfl|rfl <;> rcases ha i with q|q <;> norm_num [f,bit,q]
  rw [e,mul_sum]
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

omit [DecidableEq X] in
theorem translates (e : Fin d ⊕ Fin d ≃ X) (σ : X → ℤ)
    (unit : ∀ z, σ z = 1 ∨ σ z = -1) (zero : ∑ z, σ z = 0) :
    hist (fun i => bit (σ (e (.inl i)))) = hist (fun i => bit (-σ (e (.inr i)))) := by
  have s := Fintype.sum_equiv e (fun i => σ (e i)) σ (fun _ => rfl)
  rw [Fintype.sum_sum_type,zero] at s
  apply Multiset.ext.mpr
  intro c
  have x := measure (fun i => σ (e (.inl i))) (fun i => unit _) c
  have y := measure (fun i => -σ (e (.inr i)))
    (fun i => by change -σ (e (.inr i)) = 1 ∨ -σ (e (.inr i)) = -1;have := unit (e (.inr i));omega) c
  rw [sum_neg_distrib,← eq_neg_of_add_eq_zero_left s] at y
  omega

theorem arrange (L R : Finset X) (l : L.card = d) (r : R.card = d)
    (s : Disjoint L R) (u : L ∪ R = univ) :
    ∃ e : Fin d ⊕ Fin d ≃ X, (∀ i, e (Sum.inl i) ∈ L) ∧ (∀ j, e (Sum.inr j) ∈ R) := by
  let a := (Fintype.equivFinOfCardEq (α := L) (by simpa using l)).symm
  let b := (Fintype.equivFinOfCardEq (α := R) (by simpa using r)).symm
  let f : Fin d ⊕ Fin d → X := Sum.elim (fun i => (a i).val) (fun i => (b i).val)
  have h : Function.Bijective f := by
    constructor
    · rintro (i|i) (j|j) q
      · exact congrArg Sum.inl (a.injective (Subtype.ext q))
      · exact False.elim (disjoint_left.mp s (a i).property
          (show (a i).val ∈ R by rw [show (a i).val = (b j).val from q];exact (b j).property))
      · exact False.elim (disjoint_left.mp s (a j).property
          (show (a j).val ∈ R by rw [show (a j).val = (b i).val from q.symm];exact (b i).property))
      · exact congrArg Sum.inr (b.injective (Subtype.ext q))
    · intro x
      have m : x ∈ L ∪ R := by rw [u];exact mem_univ _
      rcases mem_union.mp m with z|z
      · exact ⟨.inl (a.symm ⟨x,z⟩),by simp [f]⟩
      · exact ⟨.inr (b.symm ⟨x,z⟩),by simp [f]⟩
  exact ⟨Equiv.ofBijective f h,fun i => (a i).property,fun j => (b j).property⟩

def seq (e : Fin d ⊕ Fin d ≃ X) (u v : Perm (Fin d)) (j : ℕ) :=
  (cut (Equiv.refl _) u v j).map e.toEmbedding

omit [Fintype X] [DecidableEq X] in
theorem seq_size (e : Fin d ⊕ Fin d ≃ X) (u v : Perm (Fin d)) (j : ℕ) (h : j ≤ 2*d) :
    (seq e u v j).card = j := by rw [seq,card_map,prefix_size _ _ _ _ h]

omit [Fintype X] [DecidableEq X] in
theorem grows (e : Fin d ⊕ Fin d ≃ X) (u v : Perm (Fin d)) :
    Monotone (seq e u v) := fun _ _ h => map_subset_map.mpr (prefix_mono _ _ _ h)

omit [Fintype X] [DecidableEq X] in
theorem occurs (e : Fin d ⊕ Fin d ≃ X) (u v : Perm (Fin d)) (i : Fin d) (j : ℕ) :
    (e (.inl (u i)) ∈ seq e u v j ↔ 2*i.val < j) ∧
    (e (.inr (v i)) ∈ seq e u v j ↔ 2*i.val+1 < j) := by
  simp [seq,cut,initial,mem_map]
  omega


omit [Fintype X] in
theorem advance {F : ℕ → Finset X} (p : Monotone F) {i : ℕ} {x : X}
    (a : x ∉ F i) (b : x ∈ F (i+1)) (c : (F i).card = i) (f : (F (i+1)).card = i+1) :
    F (i+1) = insert x (F i) := by
  symm
  apply eq_of_subset_of_card_le (insert_subset b (p (Nat.le_succ _)))
  rw [card_insert_of_not_mem a,c,f]

omit [Fintype X] in
theorem steps (e : Fin d ⊕ Fin d ≃ X) (u v : Perm (Fin d)) (i : Fin d) :
    let S := seq e u v
    let x := e (.inl (u i))
    let y := e (.inr (v i))
    x ∉ S (2*i.val) ∧ S (2*i.val+1) = insert x (S (2*i.val)) ∧
    y ∉ S (2*i.val+1) ∧ S (2*i.val+2) = insert y (S (2*i.val+1)) := by
  have x := (occurs e u v i (2*i.val)).1.not.mpr (lt_irrefl _)
  have y := (occurs e u v i (2*i.val+1)).2.not.mpr (lt_irrefl _)
  exact ⟨x,advance (grows e u v) x ((occurs e u v i _).1.mpr (by omega))
      (seq_size _ _ _ _ (by omega)) (seq_size _ _ _ _ (by omega)),y,
    advance (grows e u v) y ((occurs e u v i _).2.mpr (by omega))
      (seq_size _ _ _ _ (by omega)) (seq_size _ _ _ _ (by omega))⟩

omit [Fintype X] in
theorem prefixes (e : Fin d ⊕ Fin d ≃ X) (u v : Perm (Fin d)) (σ : X → ℤ)
    (unit : ∀ z, σ z = 1 ∨ σ z = -1)
    (matchAll : ∀ i, bit (-σ (e (.inr (v i)))) = bit (σ (e (.inl (u i)))))
    (n : ℕ) (hn : n ≤ 2*d) : |∑ z ∈ seq e u v n, σ z| ≤ 1 := by
  have even (j : ℕ) (hj : j ≤ d) : ∑ z ∈ seq e u v (2*j), σ z = 0 := by
    induction j with
    | zero =>
      rw [card_eq_zero.mp (seq_size e u v (2*0) (by omega)),sum_empty]
    | succ j ih =>
      obtain ⟨x,ex,y,ey⟩ := steps e u v ⟨j,by omega⟩
      rw [Nat.mul_succ,ey,sum_insert y,ex,sum_insert x,ih (by omega)]
      have pair := bit_eq (unit _) (unit _) (matchAll ⟨j,by omega⟩)
      rw [add_zero,add_comm]
      exact pair
  rcases Nat.even_or_odd n with ⟨k,eq⟩|⟨k,eq⟩
  · rw [show n = 2*k by omega,even k (by omega),abs_zero]
    decide
  · let i : Fin d := ⟨k,by omega⟩
    obtain ⟨x,ex,_⟩ := steps e u v i
    rw [eq,ex,sum_insert x,even i.val (by omega),add_zero]
    rcases unit (e (.inl (u i))) with a|a <;> rw [a] <;> decide

end
variable [Fintype X] [DecidableEq X]

/-- The signed simultaneous conclusion. Each odd insertion comes from L,
each even insertion comes from R. The prefix condition includes the endpoints. -/
def Balanced (L R : Finset X) (d : ℕ) (F : Finset (Finset X)) :=
  ∀ σ : X → ℤ, (∀ z, σ z = 1 ∨ σ z = -1) → (∑ z, σ z) = 0 →
    ∃ S : ℕ → Finset X, Monotone S ∧ S 0 = ∅ ∧ S (2*d) = univ ∧
      (∀ n ≤ 2*d, S n ∈ F ∧ (S n).card = n ∧ |∑ z ∈ S n, σ z| ≤ 1) ∧
      ∀ j < d, ∃ a ∈ L, ∃ b ∈ R,
        S (2*j+1) = insert a (S (2*j)) ∧ S (2*j+2) = insert b (S (2*j+1))

theorem signed (L R : Finset X) (l : L.card = d) (r : R.card = d)
    (s : Disjoint L R) (w : L ∪ R = univ) (p : 0 < d) (c : d ≤ 3*2^m) :
    ∃ F, F.card ≤ 5120*(2*d+1)^2*56^m ∧ Balanced L R d F := by
  obtain ⟨e,el,er⟩ := arrange L R l r s w
  obtain ⟨G,z,ready⟩ := ChainAssembly.finite_family m d p c
  refine ⟨G.image (fun t => t.map e.toEmbedding),card_image_le.trans z,?_⟩
  intro σ unit zero
  obtain ⟨u,v,h,_,all⟩ := ready _ _ (translates e σ unit zero)
  have n : Fintype.card X = 2*d := by
    rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin];omega
  refine ⟨seq e u v,grows e u v,card_eq_zero.mp (seq_size _ _ _ _ (by omega)),
    eq_univ_of_card _ ((seq_size _ _ _ _ le_rfl).trans n.symm),?_,?_⟩
  · intro j hj
    exact ⟨mem_image.mpr ⟨_,(all j hj).1,rfl⟩,seq_size _ _ _ _ hj,prefixes _ _ _ _ unit h j hj⟩
  · intro j hj
    have a := steps e u v ⟨j,hj⟩
    exact ⟨_,el (u ⟨j,hj⟩),_,er (v ⟨j,hj⟩),a.2.1,a.2.2.2⟩

theorem scale (p : 0 < d) : ∃ j : ℕ, 2^j ≤ d ∧ d ≤ 3*2^j := by
  have e : ∃ j : ℕ, d ≤ 3*2^j := by
    have upper (a : ℕ) : a+1 ≤ (2:ℕ)^a := by
      induction a with
      | zero => exact le_rfl
      | succ k ih => rw [pow_succ];omega
    exact ⟨d,by have := upper d;omega⟩
  let k := Nat.find e
  refine ⟨k,?_,Nat.find_spec e⟩
  cases eq : k with
  | zero => simpa
  | succ j =>
    have h : ¬d ≤ 3*2^j := Nat.find_min e (show j < k by omega)
    rw [pow_succ];omega

theorem growth (p : 0 < d) (a : 2^m ≤ d) :
    ((5120*(2*d+1)^2*56^m : ℕ) : ℝ) ≤
    20480 * (2*(d:ℝ)) ^ ((2:ℝ) + Real.logb 2 56) := by
  have md : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast p
  have h : (2:ℝ)^m ≤ 2*(d:ℝ) := by exact_mod_cast (show 2^m ≤ 2*d by omega)
  have bound : (56:ℝ)^m ≤ (2*(d:ℝ)) ^ Real.logb 2 56 := by
    have hh := Real.rpow_le_rpow (by positivity) h
      (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) ≤ 56))
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (m:ℝ),
      Real.rpow_mul_natCast (by norm_num),Real.rpow_logb (by norm_num) (by norm_num)
        (by norm_num)] at hh
    exact hh
  have bnd : 2*(d:ℝ)+1 ≤ 2*(2*(d:ℝ)) := by linarith
  push_cast
  rw [Real.rpow_add (by positivity),Real.rpow_two]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left (by positivity) bnd 2)
    (by norm_num : (0:ℝ) ≤ 5120)) bound (by positivity) (by positivity)).trans (le_of_eq ?_)
  ring

theorem exponent : (2:ℝ) + Real.logb 2 56 < 8 := by
  have a : Real.logb 2 56 < 6 :=
    (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 56)).mpr (by
      norm_num)
  linarith

/-- The existence and size assertions of Theorem 1. The family is chosen
before the signing. No schedule, partition, moment or sampling hypotheses. -/
theorem balanced_chains (L R : Finset X) (l : L.card = d) (r : R.card = d)
    (s : Disjoint L R) (w : L ∪ R = univ) (p : 0 < d) :
    ∃ F : Finset (Finset X),
      (F.card : ℝ) ≤ 20480 * (Fintype.card X : ℝ) ^ ((2:ℝ) + Real.logb 2 56) ∧
      Balanced L R d F := by
  obtain ⟨m,a,b⟩ := scale p
  obtain ⟨F,z,g⟩ := signed L R l r s w p b
  refine ⟨F,?_,g⟩
  have n : Fintype.card X = 2*d := by
    rw [← card_univ,← w,card_union_of_disjoint s,l,r]; omega
  rw [n,Nat.cast_mul,Nat.cast_ofNat]
  exact (Nat.cast_le.mpr z).trans (growth p a)

end ChainFinal
end
