import ArrayIndices.Operators

/-! Shell sums use the square of the unnormalized transform, i.e., the
paper's Y values multiplied by 512^2. The defect is four times D. -/

namespace ArrayIndices
open Finset
open scoped symmDiff

variable {ι : Type} [DecidableEq ι] [Fintype ι] {f : Table ι} {l : ℤ}

structure Candidate (l : ℤ) (f : Table ι) : Prop where
  array : IsOA 9 l f
  support : ∀ A, A ≠ ∅ → walsh f A ≠ 0 → High A.card

theorem of_array {a : Table ι} (ha : IsOA 8 l a) (hn : Fintype.card ι ≤ 16) :
    Candidate l (extend a) := by
  refine ⟨extension ha, fun A hne hA => ?_⟩
  have he := extended_even a A hA
  have hu := card_le_univ A
  rw [Fintype.card_option] at hu
  have hl : ¬ A.card ≤ 9 := fun h => hA ((extension ha).low A hne h)
  unfold High
  omega

def energy (f : Table ι) (w : ℕ) : ℤ :=
  ∑ A ∈ powersetCard w (univ : Finset ι), walsh f A ^ 2

def defect (f : Table ι) : ℤ := ∑ x, f x * (f x - 1)

theorem energy_nonneg (f : Table ι) (w : ℕ) : 0 ≤ energy f w :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem defect_term (n : ℤ) : 0 ≤ n * (n - 1) := by
  rcases (show n ≤ 0 ∨ 1 ≤ n by omega) with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

omit [DecidableEq ι] in
theorem defect_nonneg (f : Table ι) : 0 ≤ defect f := sum_nonneg fun _ _ => defect_term _

theorem Candidate.odd_energy (h : Candidate l f) (hl : l % 2 ≠ 0)
    (w : ℕ) (hw : High w) : (Fintype.card ι).choose w * (512:ℤ)^2 ≤ energy f w := by
  have e := sum_le_sum (s := powersetCard w (univ : Finset ι))
    (fun A hA => h.array.odd_lower hl A (by rw [(mem_powersetCard.mp hA).2]; exact hw))
  simpa [energy, card_powersetCard] using e

def total (f : Table ι) (p : ℕ → ℤ) : ℤ :=
  p 10 * energy f 10 + p 12 * energy f 12 + p 14 * energy f 14 + p 16 * energy f 16

theorem Candidate.decompose (h : Candidate l f) (p : ℕ → ℤ) :
    ∑ A, p A.card * walsh f A ^ 2 = p 0 * (512*l)^2 + total f p := by
  let term (k : ℕ) (A : Finset ι) := if A.card = k then p k * walsh f A ^ 2 else 0
  have e (k : ℕ) : ∑ A, term k A = p k * energy f k := by
    simp only [term, energy, powersetCard_eq_filter, powerset_univ, mul_sum, sum_filter,
      mul_ite, mul_zero]
  have ez : energy f 0 = (512*l)^2 := by
    simp only [energy, powersetCard_zero, sum_singleton, h.array.mass]
    norm_num
  have split (A : Finset ι) :
      p A.card * walsh f A ^ 2 =
        term 0 A + (term 10 A + term 12 A + term 14 A + term 16 A) := by
    by_cases hz : walsh f A = 0
    · simp [term, hz]
    by_cases ha : A = ∅
    · simp [term, ha]
    rcases h.support A ha hz with ha|ha|ha|ha <;> simp [term, ha]
  simp_rw [split, sum_add_distrib, e, ez, total]

theorem Candidate.mass (h : Candidate l f) : walsh f ∅ = 512*l := by
  rw [h.array.mass]
  norm_num

theorem Candidate.norm_sq (h : Candidate l f) :
    (512*l)^2 + energy f 10 + energy f 12 + energy f 14 + energy f 16 =
      size ι * (512*l + defect f) := by
  have ht := h.decompose (fun _ => 1)
  simp only [total, one_mul, pow_two] at ht
  rw [parseval] at ht
  have hmass := h.mass
  rw [walsh_zero] at hmass
  have sumf : ∑ x, f x * f x = 512*l + defect f := by
    simp only [defect, mul_sub, mul_one, sum_sub_distrib]
    omega
  rw [sumf] at ht
  rw [pow_two]
  omega

theorem Candidate.neighbor (h : Candidate l f) :
    (20 - (Fintype.card ι:ℤ)) * energy f 10 +
    (24 - (Fintype.card ι:ℤ)) * energy f 12 +
    (28 - (Fintype.card ι:ℤ)) * energy f 14 +
    (32 - (Fintype.card ι:ℤ)) * energy f 16 ≤
      (Fintype.card ι:ℤ) * (512*l)^2 := by
  have ht := h.decompose (fun w => (Fintype.card ι:ℤ) - 2*w)
  have hp : 0 ≤ ∑ A, walsh (adj f) A * walsh f A := by
    rw [parseval]
    exact mul_nonneg (by unfold size; positivity)
      (sum_nonneg fun x _ => mul_nonneg (sum_nonneg fun i _ => h.array.nonneg _)
        (h.array.nonneg x))
  simp_rw [walsh_adj, mul_assoc, ← pow_two] at hp
  rw [ht] at hp
  norm_num [total] at hp
  linarith only [hp]

end ArrayIndices
