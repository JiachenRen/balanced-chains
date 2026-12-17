import ChainTransfer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-! Top-level relabeling and covering. A store is shared by both plans. -/
namespace ChainCover
noncomputable section
open Equiv Finset
open scoped Classical
variable {S D P T A : Type} [Fintype S] [Fintype D] [Fintype P] [Fintype T] [Fintype A] {q : ℕ}

def hist (x : S → Fin q) := univ.val.map x

def mass (x : S → Fin q) := ∏ c, (ChainWords.size x c).factorial

theorem perm_hist (x : S → Fin q) (u : Perm S) : hist (x ∘ u) = hist x := by
  rw [hist, hist, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem sizes (x y : S → Fin q) (e : hist x = hist y) :
    ChainWords.size x = ChainWords.size y := by
  funext c
  have h := congrArg (Multiset.count c) e
  simp only [hist, Multiset.count_map] at h
  unfold ChainWords.size
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, card, card, filter_val, filter_val]
  simpa only [eq_comm] using h

omit [Fintype S] in
theorem mass_pos (x : S → Fin q) : 0 < mass x :=
  prod_pos fun _ _ => Nat.factorial_pos _

theorem count (x y : S → Fin q) (e : hist x = hist y) :
    ∑ u : Perm S, (if ∀ z, y (u z) = x z then 1 else 0 : ℕ) = mass y := by
  have h := ChainWords.count_match x y (sizes x y e)
  rw [sizes x y e] at h
  unfold ChainWords.Match at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [sum_boole, Nat.cast_id]
  exact h

def hit (x y : S → Fin q) (g u v : Perm S) := ∀ z, y (v (g z)) = x (u z)

theorem single (x y : S → Fin q) (h : hist x = hist y) (g u : Perm S) :
    ∑ v : Perm S, (if hit x y g u v then 1 else 0 : ℕ) = mass y := by
  rw [← count (x ∘ u) y ((perm_hist x u).trans h)]
  let E : Perm S ≃ Perm S := ⟨fun v => g.trans v, fun v => g.symm.trans v,
    fun v => by ext; simp, fun v => by ext; simp⟩
  exact Fintype.sum_equiv E _ _ fun v => by
    change (if hit x y g u v then (1 : ℕ) else 0) = _
    by_cases a : hit x y g u v
    · rw [if_pos a, if_pos]; exact a
    · rw [if_neg a, if_neg]; exact a

def fixed (x : S → Fin q) (g : Perm S) := ∀ z, x (g z) = x z

omit [Fintype S] in
theorem joint (x y : S → Fin q) (g j u v : Perm S) :
    (hit x y g u v ∧ hit x y j u v) ↔ hit x y g u v ∧ fixed (x ∘ u) (g⁻¹ * j) := by
  refine ⟨fun ⟨a,b⟩ => ⟨a,fun z => ?_⟩,fun ⟨a,b⟩ => ⟨a,fun z => ?_⟩⟩
  · simpa using (a (g.symm (j z))).symm.trans (by simpa using b z)
  · have r := a (g.symm (j z))
    simp only [apply_symm_apply] at r
    exact r.trans (b z)


/-- Each fixed word has the same number of lifts to an actual slot permutation.
No uniformity assertion for a schedule conditioned on a type is required. -/
theorem lifted (x : S → Fin q) (g : Perm S) :
    ∑ u : Perm S, (if fixed (x ∘ u) g then 1 else 0 : ℕ) =
      ChainTransfer.oneType g (hist x) * mass x := by
  let W := {w : S → Fin q // fixed w g ∧ hist w = hist x}
  let c (u : Perm S) (w : W) : ℕ := if ∀ z, x (u z) = w.val z then 1 else 0
  have row (u : Perm S) : (if fixed (x ∘ u) g then 1 else 0 : ℕ) = ∑ w, c u w := by
    split
    next a =>
      let z : W := ⟨x ∘ u,a,perm_hist x u⟩
      rw [sum_eq_single z]
      · exact (if_pos (show ∀ t, x (u t) = z.val t from fun _ => rfl)).symm
      · intro w _ h
        exact if_neg fun k => h (Subtype.ext (funext k).symm)
      · simp
    next a =>
      symm
      refine sum_eq_zero fun w _ => if_neg fun k => a ?_
      have hw : x ∘ u = w.val := funext k
      rw [hw]
      exact w.property.1
  simp_rw [row]
  rw [sum_comm]
  have col (w : W) : ∑ u, c u w = mass x := count w.val x w.property.2
  simp_rw [col]
  rw [sum_const, card_univ, smul_eq_mul]
  have eq : Fintype.card W = ChainTransfer.oneType g (hist x) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [eq]

theorem double (x y : S → Fin q) (e : hist x = hist y) (g j : Perm S) :
    ∑ u : Perm S, ∑ v : Perm S, (if hit x y g u v ∧ hit x y j u v then 1 else 0 : ℕ) =
      ChainTransfer.oneType (g⁻¹ * j) (hist x) * mass x * mass y := by
  rw [← lifted, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : fixed (x ∘ u) (g⁻¹ * j)
  · rw [if_pos h, one_mul, ← single x y e g u]
    refine sum_congr rfl fun v _ => ?_
    by_cases t : hit x y g u v
    · rw [if_pos ((joint x y g j u v).mpr ⟨t,h⟩), if_pos t]
    · rw [if_neg (fun a => t a.1), if_neg t]
  · rw [if_neg h, zero_mul]
    exact sum_eq_zero fun v _ => if_neg fun a => h ((joint x y g j u v).mp a).2

abbrev Trial (D S : Type) := D × Perm S × Perm S

def score (g : D → P → Perm S) (x y : S → Fin q) (t : Trial D S) : ℕ :=
  ∑ i, if hit x y (g t.1 i) t.2.1 t.2.2 then 1 else 0

def moment (g : D → P → Perm S) (h : Multiset (Fin q)) :=
  ∑ d, ∑ i, ∑ j, ChainTransfer.oneType ((g d i)⁻¹ * g d j) h

theorem first (g : D → P → Perm S) (x y : S → Fin q) (e : hist x = hist y) :
    ∑ t, score g x y t =
      Fintype.card D * (Fintype.card P * (Fintype.card (Perm S) * mass y)) := by
  rw [Fintype.sum_prod_type]
  have fact (d : D) : ∑ t : Perm S × Perm S, score g x y (d,t) =
      Fintype.card P * (Fintype.card (Perm S) * mass y) := by
    simp only [score]
    rw [sum_comm]
    simp_rw [Fintype.sum_prod_type, single x y e, sum_const, card_univ, smul_eq_mul]
  simp_rw [fact, sum_const, card_univ, smul_eq_mul]

theorem second (g : D → P → Perm S) (x y : S → Fin q) (e : hist x = hist y) :
    ∑ t, (score g x y t)^2 = moment g (hist x) * mass x * mass y := by
  rw [Fintype.sum_prod_type, moment, sum_mul, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  simp only [score, sq, sum_mul_sum]
  rw [sum_comm, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, ← double x y e]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases a : hit x y (g d i) u v <;> simp [a]

def successes (f : T → ℕ) := univ.filter (fun t => 0 < f t)

theorem cs (f : T → ℕ) :
    (∑ t, f t)^2 ≤ (successes f).card * ∑ t, (f t)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun t => if 0 < f t then 1 else 0) f
  have h1 (t : T) : (if 0 < f t then 1 else 0) * f t = f t := by
    split <;> simp only [one_mul, zero_mul]
    omega
  have h2 (t : T) : (if 0 < f t then (1 : ℕ) else 0)^2 = if 0 < f t then 1 else 0 := by
    split <;> simp
  simp_rw [h1, h2, sum_boole, Nat.cast_id] at h
  exact h

theorem fraction [Nonempty D] [Nonempty P] (g : D → P → Perm S) (x y : S → Fin q)
    (e : hist x = hist y) (C : ℕ)
    (bd : moment g (hist x) ≤ C * (Fintype.card D * (Fintype.card P)^2)) :
    Fintype.card (Trial D S) ≤ (successes (score g x y)).card * C := by
  have t := cs (score g x y)
  have m : mass x = mass y := by unfold mass; rw [sizes x y e]
  rw [first g x y e, second g x y e, m] at t
  have t' := t.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ bd)))
  apply Nat.le_of_mul_le_mul_right (c := Fintype.card D * (Fintype.card P)^2 * mass y * mass y)
  · simp only [Trial, Fintype.card_prod]
    convert t' using 1 <;> ring
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Fintype.card_pos
      (pow_pos Fintype.card_pos _)) (mass_pos y)) (mass_pos y)

/- A finite covering argument. We use only existence, without a claim that
the maximizing trial can be found efficiently. -/
section
omit [Fintype A]
variable (ok : A → T → Prop)

def remains (r : Finset A) (s : Finset T) :=
  r.filter fun a => ∀ t ∈ s, ¬ok a t

theorem subset (r : Finset A) (s : Finset T) : remains ok r s ⊆ r :=
  filter_subset _ _

theorem merge (r : Finset A) (s b : Finset T) :
    remains ok r (s ∪ b) = remains ok (remains ok r s) b := by
  ext
  simp only [remains, mem_filter, mem_union]
  exact ⟨fun ⟨h,f⟩ => ⟨⟨h,fun t ht => f t (.inl ht)⟩,fun t ht => f t (.inr ht)⟩,
    fun ⟨⟨h,f⟩,g⟩ => ⟨h,fun t ht => ht.elim (f t) (g t)⟩⟩

theorem choose [Nonempty T] (C : ℕ) (r : Finset A)
    (bd : ∀ a ∈ r, Fintype.card T ≤ (univ.filter (ok a)).card * C) :
    ∃ t, r.card ≤ (r.filter (fun a => ok a t)).card * C := by
  have h : ∑ _t : T, r.card ≤ ∑ t : T, (r.filter (fun a => ok a t)).card * C := by
    rw [sum_const, card_univ, smul_eq_mul, mul_comm, ← sum_mul]
    have E : ∑ t : T, (r.filter (fun a => ok a t)).card =
        ∑ a ∈ r, (univ.filter (ok a)).card := by
      simpa only [sum_boole, Nat.cast_id] using
        (sum_comm (s := (univ : Finset T)) (t := r) (f := fun t a =>
          if ok a t then (1 : ℕ) else 0))
    rw [E, sum_mul]
    simpa only [sum_const, smul_eq_mul] using sum_le_sum bd
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨t,ht⟩

theorem block [Nonempty T] (C k : ℕ) (r : Finset A)
    (bd : ∀ a ∈ r, Fintype.card T ≤ (univ.filter (ok a)).card * C) :
    ∃ s : Finset T, s.card ≤ k ∧ (remains ok r s).card * (C+k) ≤ r.card * C := by
  induction k generalizing r with
  | zero => exact ⟨∅, by simp [remains]⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := choose ok C r bd
    let r' := remains ok r {t}
    have sub : r' ⊆ r := subset ok _ _
    obtain ⟨s,hs,h⟩ := ih r' fun a ha => bd a (sub ha)
    refine ⟨{t} ∪ s, (card_union_le _ _).trans (by simp; omega), ?_⟩
    rw [merge, ← add_assoc, mul_add, mul_one]
    have left : (remains ok r' s).card ≤ r.card :=
      card_le_card ((subset ok _ _).trans sub)
    have split : r'.card + (r.filter (fun a => ok a t)).card = r.card := by
      simpa [r', remains, add_comm] using filter_card_add_filter_neg_card_eq_card
        (s := r) (fun a => ok a t)
    exact (Nat.add_le_add h (left.trans ht)).trans (by rw [← add_mul, split])

theorem amplify [Nonempty T] (C : ℕ) (pos : 0 < C) (k : ℕ) (r : Finset A)
    (bd : ∀ a ∈ r, Fintype.card T ≤ (univ.filter (ok a)).card * C) :
    ∃ s : Finset T, s.card ≤ k*C ∧ (remains ok r s).card * 2^k ≤ r.card := by
  induction k generalizing r with
  | zero => exact ⟨∅, by simp [remains]⟩
  | succ k ih =>
    obtain ⟨s,hs,h⟩ := block ok C C r bd
    have half : (remains ok r s).card * 2 ≤ r.card := by
      apply Nat.le_of_mul_le_mul_right _ pos
      convert h using 1
      ring
    obtain ⟨b,hb,h'⟩ := ih (remains ok r s) fun a ha => bd a (subset ok _ _ ha)
    refine ⟨s ∪ b, (card_union_le _ _).trans (by rw [Nat.succ_mul]; omega), ?_⟩
    rw [merge, pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right 2 h').trans half

theorem cover [Nonempty T] (C : ℕ) (pos : 0 < C) (k : ℕ) (r : Finset A)
    (bd : ∀ a ∈ r, Fintype.card T ≤ (univ.filter (ok a)).card * C)
    (count : r.card < 2^k) :
    ∃ s : Finset T, s.card ≤ k*C ∧ ∀ a ∈ r, ∃ t ∈ s, ok a t := by
  obtain ⟨s,h,l⟩ := amplify ok C pos k r bd
  refine ⟨s,h,fun a ha => ?_⟩
  by_contra! hn
  have am : a ∈ remains ok r s := mem_filter.mpr ⟨ha,hn⟩
  exact (not_lt_of_ge ((Nat.mul_le_mul_right (2^k) (card_pos.mpr ⟨a,am⟩)).trans l))
    (by simpa using count)
end

/-- One common menu of relabeled stores suffices for all types at once.
The input is the normalized version of (10), cleared of denominators. -/
theorem simultaneous [Nonempty D] [Nonempty P] (g : D → P → Perm S)
    (C k : ℕ) (pos : 0 < C) (count : q^(2 * Fintype.card S) < 2^k)
    (bd : ∀ x : S → Fin q, moment g (hist x) ≤
       C * (Fintype.card D * (Fintype.card P)^2)) :
    ∃ s : Finset (Trial D S), s.card ≤ k*C ∧ ∀ x y : S → Fin q, hist x = hist y →
      ∃ t ∈ s, ∃ i, hit x y (g t.1 i) t.2.1 t.2.2 := by
  let r := univ.filter (fun a : (S → Fin q) × (S → Fin q) => hist a.1 = hist a.2)
  let ok (a : (S → Fin q) × (S → Fin q)) (t : Trial D S) := 0 < score g a.1 a.2 t
  have size : r.card < 2^k := by
    apply lt_of_le_of_lt (card_le_univ _)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← sq, ← pow_mul, mul_comm]
    exact count
  have hd (a) (ha : a ∈ r) : Fintype.card (Trial D S) ≤ (univ.filter (ok a)).card * C :=
    fraction g a.1 a.2 (mem_filter.mp ha).2 C (bd _)
  obtain ⟨s,hs,all⟩ := cover ok C pos k r (by
    intro a ha
    convert hd a ha using 3
    ext
    simp) size
  refine ⟨s,hs,fun x y e => ?_⟩
  obtain ⟨t,ht,h⟩ := all (x,y) (mem_filter.mpr ⟨mem_univ _,e⟩)
  refine ⟨t,ht,?_⟩
  change 0 < score g x y t at h
  by_contra! he
  simp [score,he] at h


variable {d : ℕ} (e : S ≃ Fin d)

def initial (n : ℕ) := univ.filter fun z : S => (e z).val < n

theorem length (n : ℕ) (h : n ≤ d) : (initial e n).card = n := by
  let f : Fin n ↪ S := (Fin.castLEEmb h).trans e.symm.toEmbedding
  have eq : initial e n = univ.map f := by
    ext z
    simp only [initial, mem_filter, mem_univ, true_and, mem_map, f,
      Function.Embedding.trans_apply, coe_toEmbedding]
    constructor
    · intro a
      refine ⟨⟨(e z).val,a⟩,?_⟩
      apply e.injective
      rw [apply_symm_apply]
      rfl
    · rintro ⟨i,rfl⟩
      rw [apply_symm_apply]
      exact i.isLt
  rw [eq,card_map,card_univ,Fintype.card_fin]

def cut (u v : Perm S) (n : ℕ) :=
  ((initial e ((n+1)/2)).map u.toEmbedding).disjSum
   ((initial e (n/2)).map v.toEmbedding)

theorem prefix_size (u v : Perm S) (n : ℕ) (h : n ≤ 2*d) :
    (cut e u v n).card = n := by
  rw [cut, card_disjSum, card_map, card_map, length e _ (by omega), length e _ (by omega)]
  omega

theorem prefix_mono (u v : Perm S) {n m : ℕ} (h : n ≤ m) :
    cut e u v n ⊆ cut e u v m := by
  apply disjSum_mono <;> apply map_subset_map.mpr
  all_goals
    intro i hi
    simp only [initial, mem_filter, mem_univ, true_and] at hi ⊢
    omega

def panel (g : D → P → Perm S) (t : Trial D S) (n : ℕ) :=
  univ.image fun i => cut e t.2.1 ((g t.1 i).trans t.2.2) n

theorem assemble [Nonempty D] [Nonempty P] (g : D → P → Perm S)
    (C k B : ℕ) (pos : 0 < C) (cnt : q^(2 * Fintype.card S) < 2^k)
    (bd : ∀ x : S → Fin q, moment g (hist x) ≤ C * (Fintype.card D * (Fintype.card P)^2))
    (width : ∀ t n, n ≤ 2*d → (panel e g t n).card ≤ B) :
    ∃ F : Finset (Finset (S ⊕ S)), F.card ≤ k*C*((2*d+1)*B) ∧
      ∀ x y : S → Fin q, hist x = hist y → ∃ u v : Perm S,
        (∀ z, y (v z) = x (u z)) ∧ ∀ n ≤ 2*d, cut e u v n ∈ F := by
  obtain ⟨trials,ht,ha⟩ := simultaneous g C k pos cnt bd
  let family (t : Trial D S) := (range (2*d+1)).biUnion (panel e g t)
  have maxF (t) : (family t).card ≤ (2*d+1)*B := by
    refine card_biUnion_le.trans ?_
    convert sum_le_sum (s := range (2*d+1)) (f := fun n => (panel e g t n).card)
      (g := fun _ => B) (fun n h => width t n (Nat.le_of_lt_succ (mem_range.mp h))) using 1
    rw [sum_const, card_range, smul_eq_mul]
  refine ⟨trials.biUnion family, card_biUnion_le.trans ?_,fun x y eh => ?_⟩
  · refine (sum_le_sum (fun t _ => maxF t)).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ht
  · obtain ⟨t,h,i,m⟩ := ha x y eh
    refine ⟨t.2.1,(g t.1 i).trans t.2.2,m,fun n hn =>
      mem_biUnion.mpr ⟨t,h,mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),?_⟩⟩⟩
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

/-- The binary specialization needs no random choice of the two sides.
The right word is read with its two letters interchanged. -/
theorem binary [Nonempty D] [Nonempty P] (g : D → P → Perm S)
    (C B : ℕ) (pos : 0 < C)
    (bd : ∀ x : S → Fin 2, moment g (hist x) ≤ C * (Fintype.card D * (Fintype.card P)^2))
    (width : ∀ t n, n ≤ 2*d → (panel e g t n).card ≤ B) :
    ∃ F : Finset (Finset (S ⊕ S)), F.card ≤ (2*d+1)*C*((2*d+1)*B) ∧
      ∀ x y : S → Fin 2, hist x = hist y → ∃ u v : Perm S,
        (∀ z, y (v z) = x (u z)) ∧
        Monotone (cut e u v) ∧ ∀ n ≤ 2*d, cut e u v n ∈ F ∧ (cut e u v n).card = n := by
  have cnt : 2^(2 * Fintype.card S) < (2:ℕ)^(2*d+1) := by
    rw [Fintype.card_congr e, Fintype.card_fin, pow_succ]
    have : 0 < (2:ℕ)^(2*d) := pow_pos (by decide) _
    omega
  obtain ⟨F,hf,ha⟩ := assemble e g C _ B pos cnt bd width
  refine ⟨F,hf,fun x y h => ?_⟩
  obtain ⟨u,v,h1,h2⟩ := ha x y h
  exact ⟨u,v,h1,fun _ _ hnm => prefix_mono e u v hnm,
    fun n hn => ⟨h2 n hn,prefix_size e u v n hn⟩⟩

end
end ChainCover
