import ArrayIndices.Extension

/-! Adjacency, the divided quadratic operator, and coordinate face sums. -/

namespace ArrayIndices
open Finset
open scoped symmDiff

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def adj (f : Table ι) : Table ι := fun x => ∑ i : ι, f (x ∆ {i})
def linearOp (m : ℤ) (f : Table ι) : Table ι :=
  fun x => adj f x + (m - Fintype.card ι) * f x

def divided (f : Table ι) : Table ι :=
  fun x => linearOp 20 (linearOp 24 f) x / 2

def face (S : Finset ι) (g : Table ι) : Table ι :=
  fun x => ∑ y ∈ S.powerset, g (x ∆ y)

theorem walsh_adj (f : Table ι) (A : Finset ι) :
    walsh (adj f) A = (Fintype.card ι - 2 * (A.card:ℤ)) * walsh f A := by
  have hs : ∑ i : ι, sign A {i} = Fintype.card ι - 2 * (A.card:ℤ) := by
    have ht (i : ι) : sign A {i} = 1 - 2 * (if i ∈ A then (1:ℤ) else 0) := by
      rw [sign_comm, sign_singleton]
      split <;> norm_num
    simp_rw [ht, sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  rw [← hs, sum_mul]
  unfold adj
  rw [walsh]
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => walsh_shift f A {i}

theorem walsh_linearOp (m : ℤ) (f : Table ι) (A : Finset ι) :
    walsh (linearOp m f) A = (m - 2 * (A.card:ℤ)) * walsh f A := by
  unfold linearOp
  rw [walsh]
  simp_rw [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  change walsh (adj f) A + _ * walsh f A = _
  rw [walsh_adj]
  ring

omit [Fintype ι] in
private theorem even_pairs (s : Finset ι) (g : ι → ι → ℤ) (d : ℤ)
    (hs : ∀ i j, g i j = g j i) (hd : ∀ i, g i i = d) :
    (2:ℤ) ∣ (∑ i ∈ s, ∑ j ∈ s, g i j) - s.card * d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨k,hk⟩ := ih
    have e : ∑ j ∈ s, g j i = ∑ j ∈ s, g i j := sum_congr rfl fun _ _ => hs _ _
    simp only [sum_insert hi, sum_add_distrib, e, hd, card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one]
    exact ⟨k + ∑ j ∈ s, g i j, by linear_combination hk⟩

theorem twice_divided (f : Table ι) (x : Finset ι) :
    2 * divided f x = linearOp 20 (linearOp 24 f) x := by
  have hs (i j : ι) : f (x ∆ {i} ∆ {j}) = f (x ∆ {j} ∆ {i}) := by
    rw [symmDiff_assoc, symmDiff_assoc, symmDiff_comm ({i} : Finset ι)]
  have he := even_pairs univ (fun i j : ι => f (x ∆ {i} ∆ {j})) (f x) hs
    (fun i => by rw [delta_twice])
  rw [card_univ] at he
  change (2:ℤ) ∣ adj (adj f) x - Fintype.card ι * f x at he
  obtain ⟨k,hk⟩ := he
  let n := (Fintype.card ι : ℤ)
  have h1 : adj (linearOp 24 f) x = adj (adj f) x + (24-n)*adj f x := by
    simp only [adj, linearOp, n, sum_add_distrib, mul_sum]
  have h2 : (2:ℤ) ∣ n*(n-1) := by
    rcases Int.even_or_odd n with ⟨t,ht⟩|⟨t,ht⟩
    · refine ⟨t*(n-1), ?_⟩
      rw [ht]; ring
    · refine ⟨t*n, ?_⟩
      rw [ht]; ring
  obtain ⟨m,hm⟩ := h2
  have h3 : linearOp 20 (linearOp 24 f) x =
      2 * (k + (22-n)*adj f x + (m-21*n+240)*f x) := by
    rw [linearOp, h1, linearOp]
    change adj (adj f) x - n * f x = _ at hk
    change adj (adj f) x + (24-n)*adj f x + (20-n)*(adj f x + (24-n)*f x) = _
    linear_combination hk + f x*hm
  unfold divided
  rw [h3]
  omega

def eigenG (w : ℕ) : ℤ := 2 * (10-(w:ℤ)) * (12-(w:ℤ))

theorem walsh_divided (f : Table ι) (A : Finset ι) :
    walsh (divided f) A = eigenG A.card * walsh f A := by
  have h : 2 * walsh (divided f) A = walsh (linearOp 20 (linearOp 24 f)) A := by
    unfold walsh
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [← mul_assoc, twice_divided]
  rw [walsh_linearOp, walsh_linearOp] at h
  unfold eigenG
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination h

theorem walsh_face (g : Table ι) (S A : Finset ι) :
    walsh (face S g) A = if Disjoint S A then 2^S.card * walsh g A else 0 := by
  unfold face
  rw [walsh]
  simp_rw [sum_mul]
  rw [sum_comm]
  have h (y : Finset ι) :
      ∑ x, g (x ∆ y) * sign A x = sign y A * walsh g A := by
    rw [sign_comm y A]
    exact walsh_shift g A y
  simp_rw [h, ← sum_mul, sum_subsets]
  split <;> simp

end ArrayIndices
