import ArrayIndices.Spectrum

/-! Integer rounding on faces, with the zero character removed explicitly. -/

namespace ArrayIndices
open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] {f : Table ι} {l : ℤ}

def rounding (N m k : ℤ) : ℤ := (m-N*k) * (N*(k+1)-m)

theorem variance (g : Table ι) (k : ℤ) :
    rounding (size ι) (walsh g ∅) k + walsh g ∅ ^ 2 ≤ ∑ A, walsh g A ^ 2 := by
  have h : 0 ≤ ∑ x, (g x * g x - (2*k+1)*g x + k*(k+1)) := by
    refine sum_nonneg fun x _ => ?_
    convert defect_term (g x - k) using 1
    ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hpos : (0:ℤ) ≤ size ι := by unfold size; positivity
  change 0 ≤ ∑ x, g x * g x - (2*k+1)*(∑ x, g x) + size ι * (k*(k+1)) at h
  simp only [rounding, pow_two, parseval, walsh_zero]
  linarith only [mul_nonneg hpos h]

private theorem square_sum (g : Table ι) (r : ℕ) (A : Finset ι) :
    ∑ S ∈ powersetCard r (univ : Finset ι), walsh (face S g) A ^ 2 =
    ((Fintype.card ι - A.card).choose r:ℤ) * (2^r * walsh g A)^2 := by
  have h (S : Finset ι) (hs : S ∈ powersetCard r univ) :
      walsh (face S g) A ^ 2 = if Disjoint S A then (2^r * walsh g A)^2 else 0 := by
    rw [walsh_face, (mem_powersetCard.mp hs).2]
    split <;> simp
  have he : (powersetCard r univ).filter (fun S => Disjoint S A) = powersetCard r Aᶜ := by
    ext
    simp [mem_powersetCard, subset_compl_iff_disjoint_right, and_comm]
  rw [sum_congr rfl h, ← sum_filter, he, sum_const, card_powersetCard, card_compl,
    nsmul_eq_mul]

def faceWeight (n r : ℕ) (p : ℕ → ℤ) (w : ℕ) : ℤ :=
  ((n-w).choose r:ℤ) * (2^r * p w)^2

theorem Candidate.face_bound (h : Candidate l f) (g : Table ι) (p : ℕ → ℤ)
    (hp : ∀ A, walsh g A = p A.card * walsh f A) (r : ℕ) (k : ℤ) :
    ((Fintype.card ι).choose r:ℤ) * rounding (size ι) (2^r * (p 0 * (512*l))) k ≤
    total f (faceWeight (Fintype.card ι) r p) := by
  let m := 2^r * (p 0 * (512*l))
  let sets := powersetCard r (univ : Finset ι)
  have h1 : ∑ _S ∈ sets, (rounding (size ι) m k + m^2) ≤
      ∑ S ∈ sets, ∑ A, walsh (face S g) A ^ 2 := by
    refine sum_le_sum fun S hs => ?_
    have e : walsh (face S g) ∅ = m := by
      rw [walsh_face, (mem_powersetCard.mp hs).2, hp, h.mass]
      simp [m]
    rw [← e]
    exact variance _ _
  have h2 (A : Finset ι) : ∑ S ∈ sets, walsh (face S g) A ^ 2 =
      faceWeight (Fintype.card ι) r p A.card * walsh f A ^ 2 := by
    unfold sets faceWeight
    rw [square_sum, hp]
    ring
  rw [sum_comm (s := sets) (t := univ)] at h1
  simp_rw [h2, h.decompose] at h1
  have hcnt : sets.card = (Fintype.card ι).choose r := by
    simp [sets, card_powersetCard]
  rw [sum_const, hcnt, nsmul_eq_mul, mul_add] at h1
  have e : faceWeight (Fintype.card ι) r p 0 * (512*l)^2 =
      ((Fintype.card ι).choose r:ℤ)*m^2 := by
    simp only [faceWeight, Nat.sub_zero, m]
    ring
  rw [e, add_comm _ (total _ _)] at h1
  exact le_of_add_le_add_right h1

theorem Candidate.first_faces (h : Candidate l f) (r : ℕ) (k : ℤ) :
    ((Fintype.card ι).choose r:ℤ) * rounding (size ι) (2^r * (20 * (512*l))) k ≤
    total f (faceWeight (Fintype.card ι) r (fun w => 20 - 2*(w:ℤ))) := by
  have e := h.face_bound (linearOp 20 f) (fun w => 20 - 2*(w:ℤ)) (walsh_linearOp 20 f) r k
  norm_num at e ⊢
  exact e

theorem Candidate.second_faces (h : Candidate l f) (r : ℕ) (k : ℤ) :
    ((Fintype.card ι).choose r:ℤ) * rounding (size ι) (2^r * (240 * (512*l))) k ≤
    total f (faceWeight (Fintype.card ι) r eigenG) := by
  have h0 : eigenG 0 = 240 := by norm_num [eigenG]
  simpa only [h0] using h.face_bound _ _ (walsh_divided f) r k

end ArrayIndices
