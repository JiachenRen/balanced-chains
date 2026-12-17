import ChainGaps
import Mathlib.Data.Nat.Prime.Basic

/-! Retained midpoints on two staggered grids and the global product. -/
noncomputable section
open Finset ChainGaps
open scoped Classical
set_option maxHeartbeats 650000
namespace ChainScale

variable {d m k j x y z o w L R : ℕ} {C D : Marks}

def H (k : ℕ) := 3*2^k
theorem pos (k : ℕ) : 0 < H k := by unfold H; positivity
theorem succ (k : ℕ) : H (k+1) = H k * 2 := by simp [H,pow_succ,mul_assoc]
theorem divides (e : k ≤ j) : H k ∣ H j := Nat.mul_dvd_mul_left 3 (pow_dvd_pow 2 e)

def point (o x k : ℕ) := ∃ z, x + o = H k * (2*z+1)
theorem multiple (a : point o x k) : H k ∣ x+o := by
  obtain ⟨z,h⟩ := a
  exact ⟨_,h⟩
theorem odd (a : point o x k) : ¬ H (k+1) ∣ x+o := by
  obtain ⟨z,h⟩ := a
  rintro ⟨a,ha⟩
  rw [succ,mul_assoc,h] at ha
  have := Nat.eq_of_mul_eq_mul_left (pos k) ha
  omega

-- Every genuine split has a boundary, or the outside of the domain,
-- within one half-length on each side.
def grid (m o L R : ℕ) (C : Marks) := ∀ x ∈ C,
  L < x ∧ x < R ∧ ∃ k ≤ m, point o x k ∧
    (x ≤ L + H k ∨ x - H k ∈ C) ∧ (R ≤ x + H k ∨ x + H k ∈ C)

def coarse (o k : ℕ) (C : Marks) := ∀ x ∈ C, ∀ j, point o x j → k ≤ j

theorem coarse_dvd (b : grid m o L R C) (c : coarse o k C) (a : x ∈ C) :
    H k ∣ x+o := by
  obtain ⟨j,_,e,_⟩ := (b _ a).2.2
  exact dvd_trans (divides (c _ a j e)) (multiple e)

theorem erase (a : grid m o L R C) (b : coarse o k C) (e : point o x k) :
    grid m o L R (C.erase x) := by
  intro y hy
  have h := (mem_erase.mp hy).2
  obtain ⟨l,r,j,jm,t,u,v⟩ := a y h
  obtain ⟨z,hz⟩ := t
  have div := divides (Nat.succ_le_succ (b y h j ⟨z,hz⟩))
  refine ⟨l,r,j,jm,⟨z,hz⟩,?_,?_⟩
  · by_cases hl : y ≤ L + H j
    · exact .inl hl
    refine .inr (mem_erase.mpr ⟨?_,u.resolve_left hl⟩)
    intro h
    apply odd e
    refine dvd_trans div ⟨z,?_⟩
    rw [succ,mul_assoc]
    rw [mul_add,mul_one] at hz
    omega
  · by_cases hr : R ≤ y + H j
    · exact .inl hr
    refine .inr (mem_erase.mpr ⟨?_,v.resolve_left hr⟩)
    intro h
    apply odd e
    refine dvd_trans div ⟨z+1,?_⟩
    rw [succ]
    rw [← h,add_right_comm,hz]
    ring

theorem available (a : grid m o 0 d C) (b : x ∈ C) (e : point o x k) :
    x - lo (C.erase x) x ≤ H k ∧ hi d (C.erase x) x - x ≤ H k := by
  obtain ⟨l,r,j,_,t,u,v⟩ := a x b
  have eq : j = k := by
    rcases lt_trichotomy j k with g|g|g
    · exact (odd t (dvd_trans (divides g) (multiple e))).elim
    · exact g
    · exact (odd e (dvd_trans (divides g) (multiple t))).elim
  subst j
  have hp := pos k
  constructor
  · rcases u with u|u
    · omega
    have := lower (mem_erase.mpr ⟨(by omega : x - H k ≠ x),u⟩) (Nat.sub_le x (H k))
    omega
  · rcases v with v|v
    · have := (right (C.erase x) r).2.2; omega
    have := upper (d := d) (mem_erase.mpr ⟨(by omega : x + H k ≠ x),v⟩)
      (by omega : x < x + H k)
    omega

theorem separate (a : grid m 0 0 d C) (b : grid m (2^m) 0 d D)
    (h : x ∈ C) (e : x ∈ D) : False := by
  obtain ⟨j,_,t,_⟩ := (a x h).2.2
  obtain ⟨i,_,u,_⟩ := (b x e).2.2
  have m1 := dvd_trans (show 3 ∣ H j from dvd_mul_right _ _) (multiple t)
  have m2 := dvd_trans (show 3 ∣ H i from dvd_mul_right _ _) (multiple u)
  rw [add_zero] at m1
  have p := (Nat.dvd_add_iff_right m1).mpr m2
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow p)

theorem distance {M : ℕ} (a : M ∣ x + o) (b : M ∣ y + w)
    (u : M ∣ 3*o) (v : M ∣ 3*w) : M ∣ 3*(x-y) := by
  have core {z q : ℕ} (f : M ∣ z+q) (g : M ∣ 3*q) : M ∣ 3*z := by
    have r := dvd_mul_of_dvd_right f 3
    rw [mul_add] at r
    exact (Nat.dvd_add_iff_left g).mpr r
  rw [Nat.mul_sub]
  rcases le_total (3*y) (3*x) with h|h
  · exact Nat.dvd_sub h (core a u) (core b v)
  · rw [Nat.sub_eq_zero_of_le h]; exact dvd_zero _

theorem cost {a b r s K : ℕ} (ha : a ≤ K) (hb : b ≤ K)
    (hr : 0 < r) (hs : 0 < s) (ar : r ≤ a) (bs : s ≤ b)
    (r3 : r < a → K ∣ 3*r) (s3 : s < b → K ∣ 3*s)
    (step : ℕ) (st : step = 1 ∨ step = 2)
    (sep : r < a → s < b → K * step ≤ r+s) :
    gain a b ≤ (if step = 2 then 2 else 9/4) * gain r s := by
  have nearR : a ≤ r ∨ K ≤ 3*r := or_iff_not_imp_left.mpr fun h =>
    Nat.le_of_dvd (by omega) (r3 (by omega))
  have nearS : b ≤ s ∨ K ≤ 3*s := or_iff_not_imp_left.mpr fun h =>
    Nat.le_of_dvd (by omega) (s3 (by omega))
  by_cases u : step = 2
  · rw [if_pos u]
    rcases eq_or_lt_of_le bs with h|h
    · subst s; exact first_cost ha hb nearR
    have e : r = a := by
      by_contra e; have := sep (by omega) h; rw [u] at this; omega
    subst r
    rw [gain_swap a b,gain_swap a s]
    exact first_cost hb ha nearS
  rw [if_neg u]
  by_cases v : b ≤ s ∨ 2*K ≤ 3*s
  · exact joint_cost ha hb nearR v
  rw [gain_swap a b,gain_swap r s]
  refine joint_cost hb ha nearS ?_
  by_contra p
  have e := sep (by omega) (by omega)
  rw [st.resolve_right u,mul_one] at e
  have low {x} (h : K ∣ x) (q : x < 2*K) : x ≤ K := by
    obtain ⟨j,rfl⟩ := h
    by_cases b : j ≤ 1
    · simpa using Nat.mul_le_mul_left K b
    have := Nat.mul_le_mul_left K (show 2 ≤ j by omega)
    omega
  have r' := low (r3 (by omega)) (by omega)
  omega

theorem charge (b : x ∈ C) (e : point o x k) (a : grid m o 0 d C) (f : x ∉ D)
    (step : ℕ) (st : step = 1 ∨ step = 2)
    (lat : ∀ y ∈ D, H k * step ∣ y+w)
    (u : H k ∣ 3*o) (v : H k ∣ 3*w) :
    mass d C * mass d D / mass d (C ∪ D) ≤
      (if step = 2 then 2 else 9/4) *
        (mass d (C.erase x) * mass d D / mass d (C.erase x ∪ D)) := by
  have h := (a _ b).1
  have q := (a _ b).2.1
  obtain ⟨ha,hb⟩ := available a b e
  let A := C.erase x
  let B := A ∪ D
  have ll : lo A x ≤ lo B x := by rw [lo_union]; exact le_max_left _ _
  have uu : hi d B x ≤ hi d A x := by rw [hi_union A D q]; exact min_le_left _ _
  have ml (t : x - lo B x < x - lo A x) : lo B x ∈ D := by
    rcases (left B x).1 with z|z
    · omega
    exact (mem_union.mp z).resolve_left fun m =>
      absurd (lower m (left B x).2) (by omega)
  have mr (t : hi d B x - x < hi d A x - x) : hi d B x ∈ D := by
    rcases (right B q).1 with z|z
    · have := (right A q).2.2; omega
    exact (mem_union.mp z).resolve_left fun m =>
      absurd (upper (d:=d) m (right B q).2.1) (by omega)
  have n : x ∉ B := by simp [B,A,f]
  have lx : lo B x < x := lt_of_le_of_ne (left B x).2 (by
    intro eq; have := (left B x).1; rw [eq] at this; exact n (this.resolve_left h.ne'))
  have ux := (right B q).2.1
  have sub : H k ∣ H k * step := dvd_mul_right _ _
  have localCost := cost ha hb (Nat.sub_pos_of_lt lx) (Nat.sub_pos_of_lt ux)
    (Nat.sub_le_sub_left ll x) (Nat.sub_le_sub_right uu x)
    (fun t => distance (multiple e) (dvd_trans sub (lat _ (ml t))) u v)
    (fun t => distance (dvd_trans sub (lat _ (mr t))) (multiple e) v u) step st
    (by
      intro t s
      have p := Nat.dvd_sub (Nat.add_le_add_right (lx.trans ux).le w)
        (lat _ (mr s)) (lat _ (ml t))
      rw [show hi d B x+w-(lo B x+w) = (x-lo B x)+(hi d B x-x) by omega] at p
      exact Nat.le_of_dvd (by omega) p)
  have z := shift d A D x h q (not_mem_erase _ _) f _ localCost
  rw [show insert x A = C from insert_erase b] at z
  exact z

theorem empty (d : ℕ) : mass d ∅ = (d:ℝ)+1 := by simp [mass,factor,length,hi]

/-- Remove a finest retained midpoint, preferring the right on a tie.
The same condition on the surviving midpoints is preserved by deletion. -/
theorem product {C D : Marks} (a : grid m 0 0 d C) (b : grid m (2^m) 0 d D) :
    mass d C * mass d D / mass d (C ∪ D) ≤ ((d:ℝ)+1)*2^C.card*(9/4)^D.card := by
  let Q (j : ℕ) := (∃ x ∈ C, point 0 x j) ∨ (∃ y ∈ D, point (2^m) y j)
  by_cases ex : ∃ j, Q j
  · let k := Nat.find ex
    have ca : coarse 0 k C := fun x h j e => Nat.find_min' ex (.inl ⟨x,h,e⟩)
    have cb : coarse (2^m) k D := fun y h j e => Nat.find_min' ex (.inr ⟨y,h,e⟩)
    have q : Q k := Nat.find_spec ex
    have small {o B} (g : grid m o 0 d B) (e : ∃ x ∈ B, point o x k) : k ≤ m := by
      obtain ⟨x,h,t⟩ := e
      obtain ⟨j,hj,p,_⟩ := (g _ h).2.2
      by_contra! u
      exact odd p (dvd_trans (divides (show j+1 ≤ k by omega)) (multiple t))
    have off : H k ∣ 3*2^m := divides (q.elim (small a) (small b))
    have zero : H k ∣ 3*0 := by simp
    by_cases rr : ∃ y ∈ D, point (2^m) y k
    · obtain ⟨y,hy,t⟩ := rr
      have u := charge hy t b (fun h => separate a b h hy) 1 (.inl rfl)
        (fun x h => by rw [mul_one]; exact coarse_dvd a ca h) off zero
      rw [if_neg (by decide : (1:ℕ) ≠ 2),mul_comm (mass d D),union_comm D,
        mul_comm (mass d (D.erase y)),union_comm (D.erase y)] at u
      have v := product a (erase b cb t)
      refine u.trans ((mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 9/4)).trans (le_of_eq ?_))
      rw [show D.card = (D.erase y).card + 1 by
        rw [card_erase_of_mem hy]; have := card_pos.mpr ⟨y,hy⟩; omega,pow_succ]
      ring
    · obtain ⟨x,hx,t⟩ := q.resolve_right rr
      have cb' : coarse (2^m) (k+1) D := by
        intro y h j p
        have := cb y h j p
        have ne : j ≠ k := by rintro rfl; exact rr ⟨y,h,p⟩
        omega
      have u := charge hx t a (separate a b hx) 2 (.inr rfl)
        (fun y h => by rw [← succ]; exact coarse_dvd b cb' h) zero off
      rw [if_pos rfl] at u
      have v := product (erase a ca t) b
      refine u.trans ((mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq ?_))
      rw [show C.card = (C.erase x).card + 1 by
        rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x,hx⟩; omega,pow_succ]
      ring
  · have e : C = ∅ := eq_empty_of_forall_not_mem fun x h => by
      obtain ⟨k,_,p,_⟩ := (a _ h).2.2
      exact ex ⟨k,.inl ⟨x,h,p⟩⟩
    have f : D = ∅ := eq_empty_of_forall_not_mem fun x h => by
      obtain ⟨k,_,p,_⟩ := (b _ h).2.2
      exact ex ⟨k,.inr ⟨x,h,p⟩⟩
    rw [e,f,union_empty,empty,card_empty,pow_zero,pow_zero,mul_one,mul_one,
      mul_div_cancel_right₀ _ (by positivity)]
termination_by C.card + D.card
decreasing_by
  · rw [card_erase_of_mem hy]; have := card_pos.mpr ⟨y,hy⟩; omega
  · rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x,hx⟩; omega

end ChainScale
end
