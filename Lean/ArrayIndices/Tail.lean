import ArrayIndices.Faces

/-! The multiplicity identity supplies an additional obstruction at
weights outside the symmetric differences of two high supports. -/

namespace ArrayIndices
open Finset
open scoped symmDiff

variable {ι : Type} [DecidableEq ι] [Fintype ι] {l : ℤ} {f : Table ι}

theorem no_pair (B C : Finset ι) (hB : High B.card) (hC : High C.card) :
    (B ∆ C).card + 20 ≤ 2 * Fintype.card ι := by
  have h1 := weight_delta B C
  have h2 := card_union_add_card_inter B C
  have h3 := card_le_univ (B ∪ C)
  unfold High at *
  omega

private theorem defect_bound (f : Table ι) (A : Finset ι) :
    |walsh (fun x => f x ^ 2) A - walsh f A| ≤ defect f := by
  unfold walsh defect
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul, show f x ^ 2 - f x = f x * (f x - 1) by ring, abs_mul,
    abs_of_nonneg (defect_term _)]
  rcases sign_is_unit A x with h|h <;> simp [h]

theorem Candidate.tail_identity (h : Candidate l f) (A : Finset ι) (ha : A ≠ ∅)
    (hs : 2 * Fintype.card ι < A.card + 20) :
    (size ι - 2 * (512*l)) * walsh f A =
      size ι * (walsh f A - walsh (fun x => f x ^ 2) A) := by
  have hprod (B : Finset ι) :
      walsh f B * walsh f (B ∆ A) =
        (if B = ∅ then walsh f ∅ * walsh f A else 0) +
        (if B = A then walsh f A * walsh f ∅ else 0) := by
    by_cases hb : B = ∅
    · subst B
      have e : (∅ : Finset ι) ∆ A = A := by ext; simp [mem_symmDiff]
      simp [Ne.symm ha, e]
    by_cases he : B = A
    · subst B; simp [ha]
    have hc : B ∆ A ≠ ∅ := mt (delta_empty_iff B A).mp he
    simp only [ite_eq_right hb, ite_eq_right he, add_zero]
    by_cases z : walsh f B = 0
    · rw [z, zero_mul]
    by_cases w : walsh f (B ∆ A) = 0
    · rw [w, mul_zero]
    have t := no_pair _ _ (h.support B hb z) (h.support _ hc w)
    rw [symmDiff_comm B (B ∆ A), symmDiff_comm B A, delta_twice] at t
    omega
  have t := product_identity f A
  simp_rw [hprod, sum_add_distrib] at t
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, h.mass] at t
  linear_combination -t

theorem Candidate.tail_zero (h : Candidate l f) (he : l % 2 = 0)
    (w : ℕ) (hw : High w) (hs : 2 * Fintype.card ι < w+20)
    (hsmall : size ι * defect f < (size ι - 2 * (512*l)) * 1024) :
    energy f w = 0 := by
  refine sum_eq_zero fun A hA => ?_
  have ha := (mem_powersetCard.mp hA).2
  have hne : A ≠ ∅ := by
    rintro rfl
    rw [card_empty] at ha
    unfold High at hw
    omega
  have heq := h.tail_identity A hne (by omega)
  have hN : 0 ≤ size ι := by unfold size; positivity
  have hp : 0 ≤ size ι - 2 * (512*l) := by
    have h0 := mul_nonneg hN (defect_nonneg f)
    omega
  have hb : (size ι - 2 * (512*l)) * |walsh f A| ≤ size ι * defect f := by
    rw [← abs_of_nonneg hp, ← abs_mul, heq, abs_mul, abs_of_nonneg hN, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (defect_bound f A) hN
  obtain ⟨k,hk⟩ := h.array.even_dvd he A (by rw [ha]; exact hw)
  by_cases hz : walsh f A = 0
  · simp [hz]
  have hz' : 1024 ≤ |walsh f A| := by
    rcases le_total (walsh f A) 0 with h|h
    · rw [abs_of_nonpos h]; omega
    · rw [abs_of_nonneg h]; omega
  exact False.elim ((not_le_of_gt hsmall) ((mul_le_mul_of_nonneg_left hz' hp).trans hb))

end ArrayIndices
