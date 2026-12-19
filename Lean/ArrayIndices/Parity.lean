import ArrayIndices.Arrays

/-! The high Walsh coefficients are congruent to 512 times the index
modulo 1024. This includes non-simple arrays. -/

namespace ArrayIndices
open Finset

def High (w : ℕ) := w = 10 ∨ w = 12 ∨ w = 14 ∨ w = 16

private def truncSign (j : ℕ) : ℤ := if j ≤ 9 then (-1:ℤ)^j else 0
private def partialSum (w : ℕ) : ℤ :=
  ∑ j ∈ range (w+1), w.choose j • truncSign j

private theorem small_sum (w : ℕ) (hw : High w) :
    (-1:ℤ)^w = 1 ∧ (2:ℤ) ∣ partialSum w - 1 := by
  rcases hw with rfl|rfl|rfl|rfl <;> decide +kernel

variable {ι : Type} [DecidableEq ι] [Fintype ι] {l : ℤ} {f : Table ι}

private theorem term_congruence (h : IsOA 9 l f) (B : Finset ι) :
    (1024:ℤ) ∣ (-2:ℤ)^B.card * countAt f B ∅ - truncSign B.card * (512*l) := by
  unfold truncSign
  by_cases hb : B.card ≤ 9
  · have h' := h.uniform B hb ∅
    rw [ite_eq_left hb, show (-2:ℤ) = -1 * 2 by norm_num, mul_pow, mul_assoc, h']
    norm_num
  · rw [ite_eq_right hb, zero_mul, sub_zero]
    have h' : 10 ≤ B.card := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h'
    rw [hk, pow_add, mul_assoc]
    exact ⟨(-2)^k * countAt f B ∅, by norm_num⟩

theorem IsOA.congruence (h : IsOA 9 l f) (A : Finset ι) (hw : High A.card) :
    (1024:ℤ) ∣ walsh f A - 512*l := by
  have d := dvd_sum (s := A.powerset)
    (fun B (_ : B ∈ A.powerset) => term_congruence h B)
  obtain ⟨hs, k,hk⟩ := small_sum A.card hw
  rw [sum_sub_distrib, moments, hs, one_mul, ← sum_mul, sum_powerset_apply_card] at d
  change (1024:ℤ) ∣ walsh f A - partialSum A.card * (512*l) at d
  obtain ⟨m,hm⟩ := d
  refine ⟨m+k*l, ?_⟩
  linear_combination hm + 512*l*hk

theorem IsOA.odd_lower (h : IsOA 9 l f) (hl : l % 2 ≠ 0)
    (A : Finset ι) (hw : High A.card) : 512^2 ≤ walsh f A ^ 2 := by
  obtain ⟨m,hm⟩ := h.congruence A hw
  have hd : walsh f A ≤ -512 ∨ 512 ≤ walsh f A := by omega
  rcases hd with hd|hd <;> nlinarith

theorem IsOA.even_dvd (h : IsOA 9 l f) (hl : l % 2 = 0)
    (A : Finset ι) (hw : High A.card) : (1024:ℤ) ∣ walsh f A := by
  obtain ⟨m,hm⟩ := h.congruence A hw
  exact ⟨m+l/2, by omega⟩

end ArrayIndices
