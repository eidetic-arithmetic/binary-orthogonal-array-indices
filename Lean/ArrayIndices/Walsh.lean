import Mathlib

/-!
Finite Walsh calculus over the integers. Rows and characters are both
subsets of the coordinate set. No normalizing division is used.
-/

namespace ArrayIndices
open Finset
open scoped symmDiff

variable {ι : Type} [DecidableEq ι]

abbrev Table (ι : Type) := Finset ι → ℤ

def sign (A x : Finset ι) : ℤ := (-1) ^ (A ∩ x).card

theorem sign_comm (A x : Finset ι) : sign A x = sign x A := by
  unfold sign
  rw [inter_comm]

@[simp] theorem sign_empty (x : Finset ι) : sign ∅ x = 1 := by simp [sign]
@[simp] theorem sign_singleton (i : ι) (x : Finset ι) :
    sign {i} x = if i ∈ x then -1 else 1 := by
  by_cases hi : i ∈ x <;> simp [sign, hi]

theorem sign_is_unit (A x : Finset ι) : sign A x = 1 ∨ sign A x = -1 := by
  unfold sign
  generalize (A ∩ x).card = k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; rcases ih with h|h <;> simp [h]

theorem weight_delta (B C : Finset ι) :
    (B ∆ C).card + 2 * (B ∩ C).card = B.card + C.card := by
  have hd : Disjoint (B \ C) (C \ B) := by
    simp only [disjoint_left, mem_sdiff]
    tauto
  rw [Finset.symmDiff_def, card_union_of_disjoint hd]
  have h₁ := card_sdiff_add_card_inter B C
  have h₂ := card_sdiff_add_card_inter C B
  rw [inter_comm C B] at h₂
  omega

theorem sign_delta (B C x : Finset ι) :
    sign (B ∆ C) x = sign B x * sign C x := by
  have he : (B ∆ C) ∩ x = (B ∩ x) ∆ (C ∩ x) := by
    ext
    simp only [mem_inter, mem_symmDiff]
    tauto
  unfold sign
  rw [he, ← pow_add, ← weight_delta, pow_add, pow_mul]
  norm_num

theorem sign_delta_right (A x y : Finset ι) :
    sign A (x ∆ y) = sign A x * sign A y := by
  rw [sign_comm, sign_delta, sign_comm x, sign_comm y]

theorem delta_twice (x y : Finset ι) : x ∆ y ∆ y = x := by
  ext
  simp only [mem_symmDiff]
  tauto

theorem delta_empty_iff (x y : Finset ι) : x ∆ y = ∅ ↔ x = y := by
  constructor
  · intro h
    ext i
    have t : i ∉ x ∆ y := by rw [h]; simp
    rw [mem_symmDiff] at t
    tauto
  · rintro rfl
    ext
    simp

theorem sum_subsets (S x : Finset ι) :
    ∑ B ∈ S.powerset, sign B x = if Disjoint S x then (2:ℤ)^S.card else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have key (B : Finset ι) (hb : B ∈ S.powerset) :
        sign (insert a B) x = sign {a} x * sign B x := by
      have h : a ∉ B := fun h => ha (mem_powerset.mp hb h)
      have he : insert a B = ({a} : Finset ι) ∆ B := by
        ext i
        by_cases e : i = a
        · subst i; simp [mem_symmDiff, h]
        · simp [mem_symmDiff, e]
      rw [he, sign_delta]
    rw [sum_powerset_insert ha, sum_congr rfl key, ← mul_sum, ih, sign_singleton,
      card_insert_of_notMem ha, pow_succ]
    by_cases hx : a ∈ x <;> by_cases hd : Disjoint S x <;>
      simp [disjoint_insert_left, hx, hd]
    ring

variable [Fintype ι]

def size (ι : Type) [Fintype ι] : ℤ := 2 ^ Fintype.card ι
def walsh (f : Table ι) (A : Finset ι) : ℤ := ∑ x, f x * sign A x

@[simp] theorem walsh_zero (f : Table ι) : walsh f ∅ = ∑ x, f x := by
  simp [walsh]

theorem char_sum (A : Finset ι) :
    ∑ x, sign A x = if A = ∅ then size ι else 0 := by
  simp_rw [sign_comm A]
  have h := sum_subsets (univ : Finset ι) A
  have e : Disjoint (univ : Finset ι) A ↔ A = ∅ := by
    rw [disjoint_iff_inter_eq_empty, univ_inter]
  simpa [size, e] using h

theorem orthogonal (A B : Finset ι) :
    ∑ x, sign A x * sign B x = if A = B then size ι else 0 := by
  simp_rw [← sign_delta]
  simp only [char_sum, delta_empty_iff]

theorem inversion (f : Table ι) (x : Finset ι) :
    walsh (walsh f) x = size ι * f x := by
  unfold walsh
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [sign_comm x, ← mul_sum]
  have h (y : Finset ι) : ∑ i, sign i y * sign i x = if y = x then size ι else 0 := by
    simp_rw [← sign_comm y, ← sign_comm x, orthogonal]
  simp_rw [h]
  simp [mul_ite, mul_comm]

theorem parseval (f g : Table ι) :
    ∑ A, walsh f A * walsh g A = size ι * ∑ x, f x * g x := by
  calc
    _ = ∑ x, f x * walsh (walsh g) x := by
      change (∑ A, (∑ x, f x * sign A x) * walsh g A) =
        ∑ x, f x * ∑ A, walsh g A * sign x A
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun A _ => ?_
      rw [sign_comm A x]
      ring
    _ = _ := by
      simp_rw [inversion, ← mul_assoc, mul_comm _ (size ι), mul_assoc, ← mul_sum]

theorem walsh_shift (f : Table ι) (A y : Finset ι) :
    walsh (fun x => f (x ∆ y)) A = sign A y * walsh f A := by
  unfold walsh
  rw [mul_sum]
  symm
  refine Fintype.sum_bijective (fun x => x ∆ y)
    (Function.Involutive.bijective (fun x => delta_twice x y)) _ _ fun x => ?_
  dsimp only
  rw [delta_twice, sign_delta_right]
  ring

theorem product_identity (f : Table ι) (A : Finset ι) :
    ∑ B, walsh f B * walsh f (B ∆ A) = size ι * walsh (fun x => f x ^ 2) A := by
  have h (B : Finset ι) : walsh (fun x => f x * sign A x) B = walsh f (B ∆ A) := by
    unfold walsh
    refine sum_congr rfl fun x _ => ?_
    rw [sign_delta]
    ring
  simp_rw [← h, parseval]
  unfold walsh
  congr 1
  refine sum_congr rfl fun x _ => ?_
  ring

end ArrayIndices
