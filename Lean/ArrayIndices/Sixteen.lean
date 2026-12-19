import ArrayIndices.Tail

namespace ArrayIndices
open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] {l : ℤ} {f : Table ι}

def cost (f : Table ι) : ℤ := energy f 12 + 2*energy f 14 + 3*energy f 16

theorem cost_nonneg (f : Table ι) : 0 ≤ cost f := by
  unfold cost
  linarith only [energy_nonneg f 12, energy_nonneg f 14, energy_nonneg f 16]

theorem Candidate.budget16 (h : Candidate l f) (hn : Fintype.card ι = 16) :
    cost f + 65536 * defect f ≤ 262144 * (l * (5*l-128)) := by
  have p := h.neighbor
  have q := h.norm_sq
  norm_num [hn, size] at p q
  unfold cost
  linarith only [p,q]

private theorem force_even16 (h : Candidate l f) (hn : Fintype.card ι = 16)
    (hl : 0 < l) (hu : l < 32) : l % 2 = 0 := by
  by_contra ho
  have lo := h.odd_energy ho 10 (by unfold High; decide)
  have hi := h.neighbor
  rw [hn, show Nat.choose 16 10 = 8008 by decide +kernel] at lo
  norm_num [hn] at lo hi
  have bound : l*l ≤ 31*31 := by nlinarith
  linarith only [lo,hi,bound, energy_nonneg f 12, energy_nonneg f 14, energy_nonneg f 16]

private theorem index26 (h : Candidate 26 f) (hn : Fintype.card ι = 16) : False := by
  have h1 := h.first_faces 2 16
  have h2 := h.budget16 hn
  norm_num [total, faceWeight, rounding, size, hn, Nat.choose, cost] at h1 h2
  linarith only [h1,h2,energy_nonneg f 14,energy_nonneg f 16,defect_nonneg f]

private theorem index28 (h : Candidate 28 f) (hn : Fintype.card ι = 16) : False := by
  have h1 := h.first_faces 2 17
  have h2 := h.budget16 hn
  norm_num [total, faceWeight, rounding, size, hn, Nat.choose, cost] at h1 h2
  have d : defect f ≤ 64 := by
    linarith only [h1,h2,energy_nonneg f 14,energy_nonneg f 16]
  have small : size ι * defect f < (size ι - 2*(512*28))*1024 := by
    norm_num [hn,size]
    omega
  have a := h.tail_zero (by decide) 14 (by unfold High; decide) (by omega) small
  have b := h.tail_zero (by decide) 16 (by unfold High; decide) (by omega) small
  have c := h.second_faces 0 52
  norm_num [total,faceWeight,eigenG,rounding,size,hn,a,b] at c

private theorem index30 (h : Candidate 30 f) (hn : Fintype.card ι = 16) : False := by
  have h1 := h.first_faces 3 37
  have h2 := h.budget16 hn
  norm_num [total, faceWeight, rounding, size, hn, Nat.choose, cost] at h1 h2
  have d : defect f ≤ 400 := by
    linarith only [h1,h2,energy_nonneg f 14,energy_nonneg f 16]
  have small : size ι * defect f < (size ι - 2*(512*30))*1024 := by
    norm_num [hn,size]
    omega
  have a := h.tail_zero (by decide) 14 (by unfold High; decide) (by omega) small
  have b := h.tail_zero (by decide) 16 (by unfold High; decide) (by omega) small
  have c := h.second_faces 0 56
  norm_num [total,faceWeight,eigenG,rounding,size,hn,a,b] at c

theorem Candidate.lower16 (h : Candidate l f) (hn : Fintype.card ι = 16)
    (hl : 0 < l) : 32 ≤ l := by
  by_contra! hu
  have lo : 26 ≤ l := by
    by_contra! hc
    have t : l*(5*l-128) < 0 := mul_neg_of_pos_of_neg hl (by omega)
    linarith only [h.budget16 hn,cost_nonneg f,defect_nonneg f,t]
  have he := force_even16 h hn hl hu
  have cases' : l = 26 ∨ l = 28 ∨ l = 30 := by omega
  rcases cases' with rfl|rfl|rfl
  · exact index26 h hn
  · exact index28 h hn
  · exact index30 h hn

end ArrayIndices
