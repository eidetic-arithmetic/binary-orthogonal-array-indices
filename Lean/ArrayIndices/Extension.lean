import ArrayIndices.Parity

/-!
Append one coordinate and complement the second copy. Restricting the
new coordinate gives the converse for arbitrary strength-nine arrays.
-/

namespace ArrayIndices
open Finset
open scoped symmDiff

variable {ι : Type} [DecidableEq ι] [Fintype ι] {l : ℤ}

def liftSet (s : Finset ι) : Finset (Option ι) := s.map Function.Embedding.some

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem none_lift (s : Finset ι) : none ∉ liftSet s := by
  simp [liftSet, mem_map]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem some_lift (i : ι) (s : Finset ι) :
    some i ∈ liftSet s ↔ i ∈ s := mem_map' Function.Embedding.some

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem card_lift (s : Finset ι) : (liftSet s).card = s.card := card_map _

def dropSet (s : Finset (Option ι)) : Finset ι := univ.filter (fun i => some i ∈ s)

@[simp] theorem drop_lift (s : Finset ι) : dropSet (liftSet s) = s := by
  ext; simp [dropSet]

@[simp] theorem drop_insert_lift (s : Finset ι) :
    dropSet (insert none (liftSet s)) = s := by
  ext; simp [dropSet]

private def splitCube : Finset ι × Bool ≃ Finset (Option ι) where
  toFun p := if p.2 then insert none (liftSet p.1) else liftSet p.1
  invFun y := (dropSet y, decide (none ∈ y))
  left_inv := by
    rintro ⟨x,b⟩
    cases b <;> simp
  right_inv := by
    intro y
    ext i
    cases i <;> by_cases h : none ∈ y <;> simp [h, dropSet]

private theorem split_sum (g : Table (Option ι)) :
    ∑ y, g y = (∑ x, g (liftSet x)) + ∑ x, g (insert none (liftSet x)) := by
  rw [← Equiv.sum_comp (splitCube (ι := ι)) g, Fintype.sum_prod_type]
  simp [splitCube, sum_add_distrib, add_comm]

private theorem split_set (S : Finset (Option ι)) :
    ∃ A, S = liftSet A ∨ S = insert none (liftSet A) := by
  obtain ⟨⟨A,b⟩, rfl⟩ := (splitCube (ι := ι)).surjective S
  use A
  cases b <;> simp [splitCube]

omit [Fintype ι] in
@[simp] theorem sign_lift (A x : Finset ι) : sign (liftSet A) (liftSet x) = sign A x := by
  simp [sign, liftSet, ← map_inter]

omit [Fintype ι] in
@[simp] theorem sign_insert_lift (A x : Finset ι) :
    sign (insert none (liftSet A)) (liftSet x) = sign A x := by
  unfold sign
  rw [insert_inter_of_notMem (none_lift x)]
  exact sign_lift A x

omit [Fintype ι] in
@[simp] theorem sign_lift_insert (A x : Finset ι) :
    sign (liftSet A) (insert none (liftSet x)) = sign A x := by
  rw [sign_comm, sign_insert_lift, sign_comm]

omit [Fintype ι] in
@[simp] theorem sign_insert_insert (A x : Finset ι) :
    sign (insert none (liftSet A)) (insert none (liftSet x)) = -sign A x := by
  have hi : insert none (liftSet A) ∩ insert none (liftSet x) =
      insert none (liftSet (A ∩ x)) := by
    ext i
    cases i <;> simp
  rw [sign, hi, card_insert_of_notMem (none_lift _), card_lift, pow_succ, sign]
  ring

def extend (a : Table ι) : Table (Option ι) := fun y =>
  if none ∈ y then a (dropSet y ∆ univ) else a (dropSet y)

def slice (f : Table (Option ι)) : Table ι := fun x => f (liftSet x)

private theorem spectrum0 (a : Table ι) (A : Finset ι) :
    walsh (extend a) (liftSet A) = (1+(-1:ℤ)^A.card) * walsh a A := by
  rw [walsh, split_sum]
  simp only [extend, none_lift, ↓reduceIte, drop_lift, drop_insert_lift,
    mem_insert, true_or, sign_lift, sign_lift_insert]
  change walsh a A + walsh (fun x => a (x ∆ univ)) A = _
  rw [walsh_shift, sign, inter_univ]
  ring

private theorem spectrum1 (a : Table ι) (A : Finset ι) :
    walsh (extend a) (insert none (liftSet A)) = (1-(-1:ℤ)^A.card) * walsh a A := by
  rw [walsh, split_sum]
  simp only [extend, none_lift, ↓reduceIte, drop_lift, drop_insert_lift,
    mem_insert, true_or, sign_insert_lift, sign_insert_insert, mul_neg, sum_neg_distrib]
  change walsh a A + -walsh (fun x => a (x ∆ univ)) A = _
  rw [walsh_shift, sign, inter_univ]
  ring

theorem extension {a : Table ι} (ha : IsOA 8 l a) : IsOA 9 l (extend a) := by
  apply of_low
  · intro x
    unfold extend
    split <;> exact ha.nonneg _
  · rw [show (∅ : Finset (Option ι)) = liftSet ∅ by rfl, spectrum0, ha.mass]
    simp
    ring
  · intro S hn hs
    obtain ⟨A,rfl|rfl⟩ := split_set S
    · rw [spectrum0]
      rw [card_lift] at hs
      by_cases h : A.card = 9
      · norm_num [h]
      · rw [ha.low A (by rintro rfl; exact hn rfl) (by omega), mul_zero]
    · rw [spectrum1]
      rw [card_insert_of_notMem (none_lift _), card_lift] at hs
      by_cases h : A = ∅
      · simp [h]
      · rw [ha.low A h (by omega), mul_zero]

private theorem slice_formula (f : Table (Option ι)) (A : Finset ι) :
    2 * walsh (slice f) A =
      walsh f (liftSet A) + walsh f (insert none (liftSet A)) := by
  unfold walsh slice
  rw [split_sum (fun y => f y * sign (liftSet A) y),
      split_sum (fun y => f y * sign (insert none (liftSet A)) y)]
  simp only [sign_lift, sign_lift_insert, sign_insert_lift, sign_insert_insert,
    mul_neg, sum_neg_distrib]
  ring

theorem restriction {f : Table (Option ι)} (hf : IsOA 9 l f) : IsOA 8 l (slice f) := by
  apply of_low
  · exact fun x => hf.nonneg _
  · have h := slice_formula f ∅
    rw [show liftSet (∅ : Finset ι) = ∅ by rfl, hf.mass, hf.low _ (by simp) (by simp)] at h
    omega
  · intro A hn hs
    have h := slice_formula f A
    have hn' : liftSet A ≠ ∅ := by
      intro e
      exact hn (card_eq_zero.mp (by rw [← card_lift A, e, card_empty]))
    rw [hf.low _ hn' (by rw [card_lift]; omega),
      hf.low _ (by simp) (by rw [card_insert_of_notMem (none_lift _), card_lift]; omega)] at h
    omega

/-- An antipodal table has no odd Fourier weights. -/
theorem extended_even (a : Table ι) (S : Finset (Option ι)) (hne : walsh (extend a) S ≠ 0) :
    S.card % 2 = 0 := by
  obtain ⟨A,rfl|rfl⟩ := split_set S
  · rw [spectrum0] at hne
    rw [card_lift]
    by_contra h
    obtain ⟨k,hk⟩ : ∃ k, A.card = 2*k+1 := ⟨A.card/2, by omega⟩
    norm_num [hk, pow_succ, pow_mul] at hne
  · rw [spectrum1] at hne
    rw [card_insert_of_notMem (none_lift _), card_lift]
    by_contra h
    obtain ⟨k,hk⟩ : ∃ k, A.card = 2*k := ⟨A.card/2, by omega⟩
    norm_num [hk, pow_mul] at hne

end ArrayIndices
