import ChainScan

/-! Unconditional simultaneous matching with a finite size bound. -/
noncomputable section
namespace ChainAssembly
open Equiv Finset ChainSchedules ChainSchedules.Tree ChainGaps ChainSides ChainDraw ChainGrid ChainScan
open scoped Classical
set_option maxHeartbeats 1200000

variable {d m b : ℕ} {C D : Marks} {l r : Tree} {o : ℕ}

theorem preserving (hl : width l = d) (x : Perm (Slot l)) :
    keep 0 C l x ↔ ∀ i, lo C (la hl (x i)) = lo C (la hl i) := by
  have e (i : Slot l) : (la hl i).val = (index l i).val := rfl
  simp only [keep,e,zero_add,same]
  exact ⟨fun h i t ht => (h i t ht).symm,fun h i t ht => (h i t ht).symm⟩

theorem block_law (hl : width l = d) (hr : width r = d)
    (p q : Plan 7 l) (s t : Plan 8 r)
    (lc : ∀ z, Within l p q z ↔ keep 0 C l z)
    (rc : ∀ z, Within r s t z ↔ keep 0 D r z)
    (h : apart C D) :
    ChainLayout.blocks (label hl hr C D) (independent (schedule l p q) (schedule r s t)) := by
  have lx (u : Perm (Slot l)) : (∃ a, (schedule l p q).action a = u) ↔
      ∀ i, L C (la hl (u i)) = L C (la hl i) := by
    simp only [← within_iff,lc,preserving hl,agreeL]
  have rx (u : Perm (Slot r)) : (∃ a, (schedule r s t).action a = u) ↔
      ∀ i, R D (ra hr (u i)) = R D (ra hr i) := by
    simp only [← within_iff,rc,preserving hr,agreeR]
    rfl
  intro u
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩ (z|z)
    · exact (lx _).mp ⟨x,rfl⟩ z
    · exact (rx _).mp ⟨y,rfl⟩ z
  · intro hu
    obtain ⟨v,w,rfl⟩ := decompose u (by
      intro z
      have e := hu (Sum.inl z)
      cases a : u (Sum.inl z) with
      | inl i => exact ⟨_,rfl⟩
      | inr i =>
        rw [a] at e
        exact False.elim (unequal h (la hl z) (ra hr i) e.symm))
    obtain ⟨i,rfl⟩ := (lx v).mpr fun x => hu (Sum.inl x)
    obtain ⟨j,rfl⟩ := (rx w).mpr fun x => hu (Sum.inr x)
    exact ⟨(i,j),rfl⟩

attribute [local instance] ChainMean.plans
variable (hl : width l = d) (hr : width r = d)
  [Fintype (Tape 7 l × Tape 8 r)]

theorem expectation (p : 0 < d)
    (x : ChainMean.Pair 7 l) (y : ChainMean.Pair 8 r)
    (lc : ∀ z, Within l x.1 x.2 z ↔ keep 0 C l z)
    (rc : ∀ z, Within r y.1 y.2 z ↔ keep 0 D r z)
    (h : apart C D) (a : valid d C) (b : valid d D) :
    ChainMean.unrestricted l r (cross l r hl hr) x y =
      (Fintype.card (Tape 7 l × Tape 8 r) : ℝ) * (mass d C * mass d D / mass d (C ∪ D)) := by
  have z := ChainLayout.value _ _ _ (block_law hl hr _ _ _ _ lc rc h) (shape hl hr h)
  rw [vertices hl hr p h a b,edges hl hr p h a b,mul_div_assoc] at z
  exact z

theorem estimate (p : 0 < d) (a : Fits m 0 0 d l) (b : Fits m (2^m) 0 d r) :
    GridEstimate l r hl hr := by
  intro x y
  obtain ⟨C,g,u,w⟩ := a.2 x.1 x.2
  obtain ⟨D,f,v,z⟩ := b.2 y.1 y.2
  have gc : valid d C := fun i h => ⟨(g _ h).1,(g _ h).2.1⟩
  have fd : valid d D := fun i h => ⟨(f _ h).1,(f _ h).2.1⟩
  have sep : apart C D := ⟨fun h => lt_irrefl _ (gc _ h).1,fun _ => ChainScale.separate g f⟩
  rw [expectation hl hr p x y w z sep gc fd,u,v,
    Nat.card_congr (la hl),Nat.card_eq_fintype_card,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (ChainScale.product g f)
    (Nat.cast_nonneg (Fintype.card (Tape 7 l × Tape 8 r)))).trans (le_of_eq ?_)
  ring

theorem finite_family (m d : ℕ) (p : 0 < d) (cap : d ≤ 3*2^m) : Promise d m := by
  obtain ⟨⟨l,sl,a⟩,⟨r,sr,b⟩⟩ := grids m p cap
  have hl : width l = d := by simpa only [zero_add] using a.1
  have hr : width r = d := by simpa only [zero_add] using b.1
  letI := Fintype.ofFinite (Slot l ⊕ Slot r)
  letI := Fintype.ofFinite (Tape 7 l × Tape 8 r)
  letI := Fintype.ofFinite (ChainDraw.D l r)
  letI := Fintype.ofFinite (ChainDraw.P l r)
  exact build l r hl hr m sl sr (estimate hl hr p a b)

end ChainAssembly
end
