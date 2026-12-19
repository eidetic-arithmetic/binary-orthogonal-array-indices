import ArrayIndices.Seventeen

/-! Two independent parity equations give the required upper bounds. -/

namespace ArrayIndices
open Finset
open scoped symmDiff

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def code (B C : Finset ι) : Table ι := fun x =>
  if sign B x = 1 ∧ sign C x = 1 then 1 else 0

omit [Fintype ι] in
theorem code_four (B C x : Finset ι) :
    4 * code B C x = 1 + sign B x + sign C x + sign (B ∆ C) x := by
  rw [sign_delta]
  rcases sign_is_unit B x with hb|hb <;> rcases sign_is_unit C x with hc|hc <;>
    norm_num [code,hb,hc]

theorem code_walsh (B C A : Finset ι) :
    4 * walsh (code B C) A =
      (if A = ∅ then size ι else 0) + (if B = A then size ι else 0) +
      (if C = A then size ι else 0) + (if B ∆ C = A then size ι else 0) := by
  unfold walsh
  rw [mul_sum]
  simp_rw [← mul_assoc, code_four, add_mul, one_mul, sum_add_distrib, char_sum, orthogonal]

theorem code_oa (B C : Finset ι) (hb : 8 < B.card) (hc : 8 < C.card)
    (hd : 8 < (B ∆ C).card) (l : ℤ) (hn : size ι = 1024*l) :
    IsOA 8 l (code B C) := by
  apply of_low
  · intro x; unfold code; split <;> decide
  · have h := code_walsh B C ∅
    have b : B ≠ ∅ := (card_pos.mp (by omega : 0 < B.card)).ne_empty
    have c : C ≠ ∅ := (card_pos.mp (by omega : 0 < C.card)).ne_empty
    have d : B ∆ C ≠ ∅ := (card_pos.mp (by omega : 0 < (B ∆ C).card)).ne_empty
    simp only [↓reduceIte, ite_eq_right b, ite_eq_right c, ite_eq_right d, hn] at h
    omega
  · intro A ha hs
    have b : B ≠ A := by intro he; rw [he] at hb; omega
    have c : C ≠ A := by intro he; rw [he] at hc; omega
    have d : B ∆ C ≠ A := by intro he; rw [he] at hd; omega
    have h := code_walsh B C A
    simp only [ite_eq_right b, ite_eq_right c, ite_eq_right d, ite_eq_right ha] at h
    omega

/-- The supports are the first two blocks and the last two blocks. -/
theorem upper15 : ∃ a : Table (Fin 15), IsOA 8 32 a := by
  let B : Finset (Fin 15) := {0,1,2,3,4,5,6,7,8,9}
  let C : Finset (Fin 15) := {5,6,7,8,9,10,11,12,13,14}
  exact ⟨code B C, code_oa B C (by decide +kernel) (by decide +kernel) (by decide +kernel)
    32 (by norm_num [size])⟩

theorem upper16 : ∃ a : Table (Fin 16), IsOA 8 64 a := by
  let B : Finset (Fin 16) := {0,1,2,3,4,5,6,7,8,9}
  let C : Finset (Fin 16) := {5,6,7,8,9,10,11,12,13,14,15}
  exact ⟨code B C, code_oa B C (by decide +kernel) (by decide +kernel) (by decide +kernel)
    64 (by norm_num [size])⟩

end ArrayIndices
