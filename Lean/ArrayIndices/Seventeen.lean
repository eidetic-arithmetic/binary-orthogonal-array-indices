import ArrayIndices.Sixteen

namespace ArrayIndices
open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] {l : ℤ} {f : Table ι}

theorem Candidate.budget17 (h : Candidate l f) (hn : Fintype.card ι = 17) :
    cost f + 98304 * defect f ≤ 262144 * (l * (5*l-192)) := by
  have p := h.neighbor
  have q := h.norm_sq
  norm_num [hn, size] at p q
  unfold cost
  linarith only [p,q]

theorem Candidate.odd17 (h : Candidate l f) (hn : Fintype.card ι = 17)
    (hl : 0 < l) (ho : l % 2 ≠ 0) : 81 ≤ l := by
  have a := h.odd_energy ho 10 (by unfold High; decide)
  have b := h.odd_energy ho 12 (by unfold High; decide)
  have c := h.odd_energy ho 14 (by unfold High; decide)
  have d := h.odd_energy ho 16 (by unfold High; decide)
  rw [hn, show Nat.choose 17 10 = 19448 by decide +kernel] at a
  rw [hn, show Nat.choose 17 12 = 6188 by decide +kernel] at b
  rw [hn, show Nat.choose 17 14 = 680 by decide +kernel] at c
  rw [hn, show Nat.choose 17 16 = 17 by decide +kernel] at d
  have hi := h.neighbor
  norm_num [hn] at a b c d hi
  by_contra! hu
  have bound : l*l ≤ 80*80 := by nlinarith
  linarith only [a,b,c,d,hi,bound]

private theorem index40 (h : Candidate 40 f) (hn : Fintype.card ι = 17) : False := by
  have h1 := h.first_faces 2 12
  have h2 := h.budget17 hn
  norm_num [total,faceWeight,rounding,size,hn,Nat.choose,cost] at h1 h2
  linarith only [h1,h2,energy_nonneg f 14,energy_nonneg f 16,defect_nonneg f]

private theorem index42 (h : Candidate 42 f) (hn : Fintype.card ι = 17) : False := by
  have h1 := h.first_faces 4 52
  have h2 := h.budget17 hn
  norm_num [total,faceWeight,rounding,size,hn,Nat.choose,cost] at h1 h2
  linarith only [h1,h2,energy_nonneg f 14,energy_nonneg f 16,defect_nonneg f]

private theorem index44 (h : Candidate 44 f) (hn : Fintype.card ι = 17) : False := by
  have h1 := h.first_faces 3 27
  have h2 := h.budget17 hn
  norm_num [total,faceWeight,rounding,size,hn,Nat.choose,cost] at h1 h2
  have d : defect f ≤ 384 := by
    linarith only [h1,h2,energy_nonneg f 14,energy_nonneg f 16]
  have small : size ι * defect f < (size ι - 2*(512*44))*1024 := by
    norm_num [hn,size]
    omega
  have ht := h.tail_zero (by decide) 16 (by unfold High; decide) (by omega) small
  have hx := h.second_faces 1 82
  norm_num [total,faceWeight,eigenG,rounding,size,hn,Nat.choose,ht] at hx
  linarith only [h1,h2,hx,ht,defect_nonneg f]

private theorem index46 (h : Candidate 46 f) (hn : Fintype.card ι = 17) : False := by
  have h1 := h.first_faces 4 57
  have h2 := h.budget17 hn
  norm_num [total,faceWeight,rounding,size,hn,Nat.choose,cost] at h1 h2
  linarith only [h1,h2,energy_nonneg f 14,energy_nonneg f 16,defect_nonneg f]

theorem Candidate.lower17 (h : Candidate l f) (hn : Fintype.card ι = 17)
    (hl : 0 < l) : 48 ≤ l := by
  by_contra! hu
  have lo : 39 ≤ l := by
    by_contra! hc
    have t : l*(5*l-192) < 0 := mul_neg_of_pos_of_neg hl (by omega)
    linarith only [h.budget17 hn,cost_nonneg f,defect_nonneg f,t]
  have he : l % 2 = 0 := by
    by_contra ho
    exact (not_le_of_gt hu) ((by decide : (48:ℤ) ≤ 81).trans (h.odd17 hn hl ho))
  have cases' : l = 40 ∨ l = 42 ∨ l = 44 ∨ l = 46 := by omega
  rcases cases' with rfl|rfl|rfl|rfl
  · exact index40 h hn
  · exact index42 h hn
  · exact index44 h hn
  · exact index46 h hn

end ArrayIndices
