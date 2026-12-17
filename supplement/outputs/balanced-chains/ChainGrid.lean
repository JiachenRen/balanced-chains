import ChainScale
import ChainDraw
import Mathlib.GroupTheory.Perm.Finite

/-! Construct the clipped trees. Characterize their block subgroups on the
actual slot axis by exactly the internal boundaries retained by two plans. -/
noncomputable section
namespace ChainGrid
open Equiv Finset ChainGaps ChainSchedules ChainSchedules.Tree ChainSides ChainScale
open scoped Classical
set_option maxHeartbeats 600000

variable {d m L R o h x b : ℕ} {l r t : Tree} {C D : Marks}

def keep (L : ℕ) (C : Marks) (t : Tree) (g : Perm (Slot t)) : Prop :=
  ∀ z, ∀ a ∈ C, a ≤ L + (index t z).val ↔ a ≤ L + (index t (g z)).val

theorem decompose {A B : Type} [Finite A] [Finite B] (u : Perm (A ⊕ B))
    (good : ∀ z, ∃ y, u (Sum.inl z) = Sum.inl y) :
    ∃ v : Perm A, ∃ w : Perm B, v.sumCongr w = u := by
  obtain ⟨⟨v,w⟩,e⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (σ := u) (by
    rintro _ ⟨z,rfl⟩
    obtain ⟨y,h⟩ := good z
    exact ⟨y,h.symm⟩)
  exact ⟨v,w,e⟩

theorem keep_fork (a : grid m o L x C) (c : grid m o x R D) (w : L + width l = x)
    (g : Perm (Slot (fork l r))) :
    keep L (insert x (C ∪ D)) (fork l r) g ↔
    ∃ u v, keep L C l u ∧ keep x D r v ∧ Equiv.sumCongr u v = g := by
  have jl (z : Slot l) : L + (index (fork l r) (Sum.inl z)).val < x := by
    change L + (index l z).val < x
    have := (index l z).isLt
    omega
  have jr (z : Slot r) : L + (index (fork l r) (Sum.inr z)).val =
      x + (index r z).val := by
    change L + (width l + (index r z).val) = _
    omega
  constructor
  · intro p
    obtain ⟨u,v,rfl⟩ := decompose (A := Slot l) (B := Slot r) g (by
      intro z
      have h := p (Sum.inl z) x (mem_insert_self _ _)
      cases e : g (Sum.inl z) with
      | inl y => exact ⟨y,rfl⟩
      | inr y =>
        rw [e,jr] at h
        exact False.elim ((jl z).not_le (h.mpr (Nat.le_add_right _ _))))
    refine ⟨u,v,fun z t hz => p (Sum.inl z) t (mem_insert_of_mem (mem_union_left _ hz)),?_,rfl⟩
    intro z t hz
    have h := p (Sum.inr z) t (mem_insert_of_mem (mem_union_right _ hz))
    change t ≤ L + (index (fork l r) (Sum.inr z)).val ↔ t ≤ L + (index (fork l r) (Sum.inr (v z))).val at h
    rw [jr,jr] at h
    exact h
  · rintro ⟨u,v,hu,hv,rfl⟩ z t ht
    cases z with
    | inl z =>
      change t ≤ L + (index (fork l r) (Sum.inl z)).val ↔ t ≤ L + (index (fork l r) (Sum.inl (u z))).val
      have z1 := jl z
      have z2 := jl (u z)
      rcases mem_insert.mp ht with e|e
      · omega
      rcases mem_union.mp e with f|f
      · exact hu z t f
      · have := (c _ f).1; omega
    | inr z =>
      change t ≤ L + (index (fork l r) (Sum.inr z)).val ↔ t ≤ L + (index (fork l r) (Sum.inr (v z))).val
      rw [jr,jr]
      rcases mem_insert.mp ht with e|e
      · omega
      rcases mem_union.mp e with f|f
      · have := (a _ f).2.1; omega
      exact hv z t f

theorem spacing {x y j k} (a : point o x k) (b : point o y j)
    (lt : x < y) : min (H k) (H j) ≤ y - x := by
  have eq : y+o-(x+o) = y-x := by omega
  rcases le_total j k with v|v
  · apply min_le_of_right_le
    apply Nat.le_of_dvd (by omega)
    rw [← eq]
    exact Nat.dvd_sub (by omega) (multiple b) (dvd_trans (divides v) (multiple a))
  · apply min_le_of_left_le
    apply Nat.le_of_dvd (by omega)
    rw [← eq]
    exact Nat.dvd_sub (by omega) (dvd_trans (divides v) (multiple b)) (multiple a)

theorem combine (a : grid m o L x C) (c : grid m o x R D)
    (p : L < x) (q : x < R) (k : ℕ) (km : k ≤ m) (e : point o x k)
    (u : x ≤ L + H k) (v : R ≤ x + H k) :
    grid m o L R (insert x (C ∪ D)) := by
  intro y hy
  simp only [mem_insert,mem_union] at hy ⊢
  rcases hy with rfl|s|s
  · exact ⟨p,q,k,km,e,.inl u,.inl v⟩
  · obtain ⟨yl,yx,j,jm,jp,l,r⟩ := a _ s
    refine ⟨yl,yx.trans q,j,jm,jp,?_,?_⟩
    · tauto
    · rcases r with r|r
      · rcases eq_or_lt_of_le r with r|r
        · exact .inr (.inl r.symm)
        · -- Distinct midpoints cannot be closer than the smaller half-length.
          have := spacing jp e yx
          omega
      · tauto
  · obtain ⟨xy,yr,j,jm,jp,l,r⟩ := c _ s
    refine ⟨p.trans xy,yr,j,jm,jp,?_,?_⟩
    · rcases l with l|l
      · have := spacing e jp xy
        have : y - H j = x := by omega
        tauto
      · tauto
    · tauto


def Fits (m o L R : ℕ) (t : Tree) : Prop :=
  L + width t = R ∧ ∀ {b} (i j : Plan b t), ∃ C : Marks,
    grid m o L R C ∧ (∀ c, ChainMean.price c (cuts t i j) = c ^ C.card) ∧
    ∀ z, Within t i j z ↔ keep L C t z

theorem fork_ok (a : Fits m o L x l) (b : Fits m o x R r)
    (p : L < x) (q : x < R) (k : ℕ) (km : k ≤ m) (e : point o x k)
    (u : x ≤ L + H k) (v : R ≤ x + H k) :
    Fits m o L R (fork l r) := by
  refine ⟨by rw [width,← add_assoc,a.1,b.1],?_⟩
  intro n i j
  by_cases h : i.1 = j.1
  · obtain ⟨C,ac,uc,vc⟩ := a.2 i.2.1 j.2.1
    obtain ⟨D,ad,ud,vd⟩ := b.2 i.2.2 j.2.2
    refine ⟨_,combine ac ad p q k km e u v,?_,?_⟩
    · intro c
      have disj : Disjoint C D := disjoint_left.mpr fun y f g =>
        ((ac y f).2.1).asymm (ad y g).1
      have nx : x ∉ C ∪ D := by
        intro hx
        rcases mem_union.mp hx with z|z
        · exact lt_irrefl _ (ac _ z).2.1
        · exact lt_irrefl _ (ad _ z).1
      rw [cuts,if_pos h,ChainMean.price,uc,ud,card_insert_of_not_mem nx,
        card_union_of_disjoint disj,pow_succ,pow_add]
      ring
    · intro z
      rw [Within,if_pos h,keep_fork ac ad a.1]
      simp only [vc,vd]
  · exact ⟨∅,by simp [grid],by simp [cuts,h,ChainMean.price],by simp [Within,h,keep]⟩

theorem small_more (t : Tree) (j : ℕ) (h : small t j) : small t (j+1) := by
  induction t generalizing j with
  | tip _ => exact h
  | fork l r hl hr =>
    cases j with
    | zero => exact False.elim h
    | succ a => exact ⟨hl a h.1,hr a h.2⟩

theorem clipped (h : ℕ) (mh : h ≤ m+1) (lr : L < R) (P : ℕ)
    (aligned : H h ∣ P) (a : P ≤ L+o) (z : R+o ≤ P+H h) :
    ∃ t, small t h ∧ Fits m o L R t := by
  induction h generalizing L R P with
  | zero =>
    have cap : R-L ≤ 3 := by norm_num [H] at z; omega
    refine ⟨tip (R-L),cap,by rw [width]; omega,?_⟩
    intro b i j
    exact ⟨∅,by simp [grid],by simp [cuts,ChainMean.price],by simp [Within,keep]⟩
  | succ k ih =>
    rw [ChainScale.succ] at aligned z
    have al : H k ∣ P := dvd_trans (dvd_mul_right _ _) aligned
    have ar : H k ∣ P+H k := dvd_add al (dvd_refl _)
    by_cases s : P + H k ≤ L + o
    · obtain ⟨t,a,b⟩ := ih (by omega) lr (P+H k) ar s (by omega)
      exact ⟨t,small_more _ _ a,b⟩
    by_cases f : R+o ≤ P+H k
    · obtain ⟨t,a,b⟩ := ih (by omega) lr P al a f
      exact ⟨t,small_more _ _ a,b⟩
    let x := P + H k - o
    have xe : x + o = P + H k := Nat.sub_add_cancel (by omega)
    have p : L < x := by omega
    have q : x < R := by omega
    have pt : point o x k := by
      obtain ⟨i,e⟩ := aligned
      exact ⟨i,by rw [xe,e]; ring⟩
    obtain ⟨l,sl,hl⟩ := ih (by omega) p P al a xe.le
    obtain ⟨r,sr,hr⟩ := ih (by omega) q (P+H k) ar xe.ge (by omega)
    exact ⟨fork l r,⟨sl,sr⟩,fork_ok hl hr p q k (by omega) pt (by omega) (by omega)⟩

theorem grids (m : ℕ) (hd : 0 < d) (ub : d ≤ H m) :
    (∃ t, small t m ∧ Fits m 0 0 d t) ∧ (∃ t, small t (m+1) ∧ Fits m (2^m) 0 d t) := by
  refine ⟨clipped m (by omega) hd 0 (dvd_zero _) (by omega) (by omega),
    clipped (m+1) le_rfl hd 0 (dvd_zero _) (Nat.zero_le _) ?_⟩
  rw [ChainScale.succ]
  unfold H at ub ⊢
  omega

end ChainGrid
end
