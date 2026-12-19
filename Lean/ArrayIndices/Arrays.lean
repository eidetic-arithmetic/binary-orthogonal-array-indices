import ArrayIndices.Walsh

/-!
Strength is defined by the actual counts of projected rows. The two
implications below relate those counts to the low Walsh coefficients.
-/

namespace ArrayIndices
open Finset
open scoped symmDiff

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def countAt (f : Table ι) (S u : Finset ι) : ℤ :=
  ∑ x, if S ∩ x = S ∩ u then f x else 0

/-- Strength at least t and index l. The identity is multiplied by 2^|S|
so no division convention is involved. Entries may exceed one. -/
structure IsOA (t : ℕ) (l : ℤ) (f : Table ι) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  uniform : ∀ S : Finset ι, S.card ≤ t → ∀ u,
    2^S.card * countAt f S u = 2^t * l

variable {f : Table ι} {l : ℤ} {t : ℕ}

theorem projected (f : Table ι) (S u : Finset ι) :
    ∑ B ∈ S.powerset, walsh f B * sign B u = 2^S.card * countAt f S u := by
  unfold walsh countAt
  simp_rw [sum_mul, mul_assoc, ← sign_delta_right]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hd : Disjoint S (x ∆ u) ↔ S ∩ x = S ∩ u := by
    rw [disjoint_left]
    constructor
    · intro h
      ext i
      simp only [mem_inter]
      by_cases hi : i ∈ S
      · have h' := h hi
        rw [mem_symmDiff] at h'
        tauto
      · tauto
    · intro h i hi
      have hn : i ∈ S ∩ x ↔ i ∈ S ∩ u := by rw [h]
      simp only [mem_inter, hi, true_and] at hn
      rw [mem_symmDiff]
      tauto
  rw [← mul_sum, sum_subsets]
  simp only [hd]
  split <;> ring

theorem IsOA.mass (h : IsOA t l f) : walsh f ∅ = 2^t * l := by
  simpa [countAt] using h.uniform ∅ (by simp) ∅

theorem IsOA.low (h : IsOA t l f) (A : Finset ι) (hne : A ≠ ∅) (ha : A.card ≤ t) :
    walsh f A = 0 := by
  have hsum : ∀ u, ∑ B ∈ A.powerset, walsh f B * sign B u = 2^t * l :=
    fun u => (projected f A u).trans (h.uniform A ha u)
  have k : (∑ u, (∑ B ∈ A.powerset, walsh f B * sign B u) * sign A u) = 0 := by
    simp_rw [hsum, ← mul_sum, char_sum, ite_eq_right hne, mul_zero]
  simp_rw [sum_mul, mul_assoc] at k
  rw [sum_comm] at k
  simp_rw [← mul_sum, orthogonal] at k
  have hp : size ι ≠ 0 := by unfold size; positivity
  simpa [mul_ite, mem_powerset, hp] using k

theorem of_low (hn : ∀ x, 0 ≤ f x) (hm : walsh f ∅ = 2^t * l)
    (hl : ∀ A, A ≠ ∅ → A.card ≤ t → walsh f A = 0) : IsOA t l f := by
  refine ⟨hn, fun S hs u => ?_⟩
  rw [← projected, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [hm]
  · intro B hb hne
    rw [hl B hne ((card_le_card (mem_powerset.mp hb)).trans hs), zero_mul]

omit [Fintype ι] in
/-- Inclusion-exclusion with zero coordinates as the prescribed bits. -/
private theorem signed_subsets (A x : Finset ι) :
    ∑ B ∈ A.powerset, (if Disjoint B x then (-2:ℤ)^B.card else 0) =
      (-1:ℤ)^A.card * sign A x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have key (B : Finset ι) (hb : B ∈ A.powerset) :
        (if Disjoint (insert i B) x then (-2:ℤ)^(insert i B).card else 0) =
        (if i ∈ x then (0:ℤ) else -2) * (if Disjoint B x then (-2:ℤ)^B.card else 0) := by
      have hin : i ∉ B := fun h => hi (mem_powerset.mp hb h)
      by_cases hx : i ∈ x <;> by_cases h : Disjoint B x <;>
        simp [disjoint_insert_left, hx, h, card_insert_of_notMem hin, pow_succ, mul_comm]
    have he : insert i A = ({i} : Finset ι) ∆ A := by
      ext j
      by_cases e : j = i
      · subst j; simp [mem_symmDiff, hi]
      · simp [mem_symmDiff, e]
    rw [sum_powerset_insert hi, sum_congr rfl key, ← mul_sum, ih, card_insert_of_notMem hi,
      he, sign_delta, sign_singleton, pow_succ]
    split <;> ring

theorem moments (f : Table ι) (A : Finset ι) :
    ∑ B ∈ A.powerset, (-2:ℤ)^B.card * countAt f B ∅ =
      (-1:ℤ)^A.card * walsh f A := by
  unfold countAt walsh
  simp only [inter_empty, ← disjoint_iff_inter_eq_empty, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [show (-1:ℤ)^A.card * (f x * sign A x) = (-1:ℤ)^A.card * sign A x * f x by ring,
    ← signed_subsets, sum_mul]
  refine sum_congr rfl fun B _ => ?_
  split <;> simp

end ArrayIndices
