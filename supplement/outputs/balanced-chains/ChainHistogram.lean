import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Fixed-count bound for a shared random tape. The tape describes every copy
by its origin, either a slot of the sorted root word or a fixed letter. -/

namespace ChainHistogram

open Finset
variable {q t : ℕ} {A Ω : Type*} [Fintype A] [Fintype Ω]

def word (r : Sym (Fin q) t) (i : Fin t) : Fin q :=
  (Multiset.sort (· ≤ ·) r.val).get
    ⟨i.val, by rw [Multiset.length_sort, r.property]; exact i.isLt⟩

theorem ordered (r : Sym (Fin q) t) : Monotone (word r) := by
  intro i j hij
  exact (Multiset.sort_sorted (· ≤ ·) r.val).rel_get_of_le
    (a := ⟨i.val, by rw [Multiset.length_sort, r.property]; exact i.isLt⟩)
    (b := ⟨j.val, by rw [Multiset.length_sort, r.property]; exact j.isLt⟩) hij

theorem recover : Function.Injective (@word q t) := by
  intro r s h
  have he : Multiset.sort (· ≤ ·) r.val = Multiset.sort (· ≤ ·) s.val := by
    apply List.ext_get
    · rw [Multiset.length_sort, Multiset.length_sort, r.property, s.property]
    · intro i hi _
      exact congrFun h ⟨i, by rw [Multiset.length_sort, r.property] at hi; exact hi⟩
  apply Subtype.ext
  rw [← Multiset.sort_eq (· ≤ ·) r.val, ← Multiset.sort_eq (· ≤ ·) s.val, he]

def paint (o : A → Fin t ⊕ Fin q) (r : Sym (Fin q) t) (a : A) : Fin q :=
  Sum.elim (word r) id (o a)

def hist (o : A → Fin t ⊕ Fin q) (r : Sym (Fin q) t) : Multiset (Fin q) :=
  univ.val.map (paint o r)

def marked (o : A → Fin t ⊕ Fin q) (r : Sym (Fin q) t) (c : Fin q) : Finset A :=
  univ.filter (fun a => paint o r a ≤ c)

theorem marks (o : A → Fin t ⊕ Fin q) (r : Sym (Fin q) t) (c : Fin q) :
    Multiset.card (Multiset.filter (fun x : Fin q => x ≤ c) (hist o r)) =
      (marked o r c).card := by
  rw [hist, Multiset.filter_map, Multiset.card_map]
  rfl

theorem strict (o : A → Fin t ⊕ Fin q) (kept : ∀ i, ∃ a, o a = Sum.inl i)
    (r s : Sym (Fin q) t) (i : Fin t) (hlt : word r i < word s i) :
    (marked o s (word r i)).card < (marked o r (word r i)).card := by
  apply card_lt_card
  constructor
  · intro a ha
    simp only [marked, mem_filter, mem_univ, true_and, paint] at ha ⊢
    cases ho : o a with
    | inr k => rw [ho] at ha; exact ha
    | inl j =>
      rw [ho] at ha
      change word s j ≤ word r i at ha
      rcases le_total j i with hj | hj
      · exact ordered r hj
      · exact False.elim ((not_le_of_gt hlt) ((ordered s hj).trans ha))
  · obtain ⟨a, ha⟩ := kept i
    intro bad
    have hmem : a ∈ marked o r (word r i) := by simp [marked, paint, ha]
    have impossible := bad hmem
    simp [marked, paint, ha, not_le_of_gt hlt] at impossible

theorem hist_injective (o : A → Fin t ⊕ Fin q) (kept : ∀ i, ∃ a, o a = Sum.inl i) :
    Function.Injective (hist o) := by
  intro r s he
  apply recover
  funext i
  rcases lt_trichotomy (word r i) (word s i) with h|h|h
  · have contra := strict o kept r s i h
    rw [← marks, ← marks, he] at contra
    exact False.elim ((lt_irrefl _) contra)
  · exact h
  · have contra := strict o kept s r i h
    rw [← marks, ← marks, he] at contra
    exact False.elim ((lt_irrefl _) contra)

/-- On any fixed tape there is at most one initial histogram giving the target. -/
theorem single (o : A → Fin t ⊕ Fin q) (kept : ∀ i, ∃ a, o a = Sum.inl i)
    (target : Multiset (Fin q)) (w : ℕ) :
    (∑ r : Sym (Fin q) t, if hist o r = target then w else 0) ≤ w := by
  by_cases h : ∃ r, hist o r = target
  · obtain ⟨s, rfl⟩ := h
    simp [(hist_injective o kept).eq_iff]
  · push_neg at h
    simp [h]

/-- Count outcomes with arbitrary natural multiplicities on the auxiliary tapes.
The sorted root is uniform and independent of the tape. -/
theorem weighted (origins : Ω → A → Fin t ⊕ Fin q)
    (kept : ∀ u i, ∃ a, origins u a = Sum.inl i)
    (w : Ω → ℕ) (target : Multiset (Fin q)) :
    (q + t - 1).choose t *
        (∑ u, ∑ r : Sym (Fin q) t, if hist (origins u) r = target then w u else 0)
      ≤ ∑ u, ∑ _r : Sym (Fin q) t, w u := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro u _
  rw [sum_const, card_univ, Sym.card_sym_eq_choose, Fintype.card_fin, nsmul_eq_mul]
  exact Nat.mul_le_mul_left _ (single (origins u) (kept u) target (w u))

/-! Counting the continuations of one urn, with previously exposed slots as seed.
The newest letter comes first in each list. -/

def ways (l : List (Fin q)) (c : Fin q) : ℕ :=
  1 + (univ.filter (fun i : Fin l.length => l.get i = c)).card

theorem ways_count (l : List (Fin q)) (c : Fin q) : ways l c = l.count c + 1 := by
  unfold ways
  rw [add_comm]
  exact congrArg (· + 1) (Fin.card_filter_univ_eq_vector_get_eq_count c ⟨l, rfl⟩)

def mass (l : List (Fin q)) : ℕ := ∏ c : Fin q, (l.count c).factorial

theorem mass_cons (l : List (Fin q)) (a : Fin q) :
    mass (a :: l) = ways l a * mass l := by
  rw [ways_count]
  unfold mass
  rw [← mul_prod_erase univ (fun c => ((a :: l).count c).factorial) (mem_univ a),
      ← mul_prod_erase univ (fun c => (l.count c).factorial) (mem_univ a)]
  have same : (∏ c ∈ univ.erase a, ((a :: l).count c).factorial) =
      ∏ c ∈ univ.erase a, (l.count c).factorial := by
    apply prod_congr rfl
    intro c hc
    have hca := (mem_erase.mp hc).1
    simp [List.count_cons, Ne.symm hca]
  rw [same]
  simp [List.count_cons, Nat.factorial_succ, mul_assoc]

def good (seed : List (Fin q)) : List (Fin q) → ℕ
  | [] => 1
  | a :: rest => ways (rest ++ seed) a * good seed rest

theorem continuations (seed rest : List (Fin q)) :
    good seed rest * mass seed = mass (rest ++ seed) := by
  induction rest with
  | nil => simp [good]
  | cons a rest ih => rw [good, mul_assoc, ih, List.cons_append, mass_cons]

theorem from_empty (l : List (Fin q)) : good [] l = mass l := by
  have h := continuations [] l
  simpa [mass] using h

/-- Total tape count for q+1 colors. Each draw can use a constant or an earlier slot. -/
def tapes (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (q + 1 + n) * tapes q n

theorem normalization (q n : ℕ) :
    tapes q n = (q + n).choose n * n.factorial := by
  have h : tapes q n * q.factorial = (q+n).factorial := by
    induction n with
    | zero => simp [tapes]
    | succ n ih =>
      rw [tapes, mul_assoc, ih, Nat.add_right_comm q 1 n, ← Nat.add_assoc q n 1,
        Nat.factorial_succ]
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos q)
  rw [h, Nat.mul_right_comm, Nat.add_choose_mul_factorial_mul_factorial]

end ChainHistogram
