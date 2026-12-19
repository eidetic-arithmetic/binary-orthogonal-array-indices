import ArrayIndices.Construction

/-!
The statements concern actual arrays with positive index. Each is a
nonnegative integer multiplicity table, with every projection of at most
t columns uniform. The minimum is taken over the positive indices.
-/

namespace ArrayIndices
open Finset

def indices (n t : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ a : Table (Fin n), IsOA t (k:ℤ) a}

noncomputable def L (n t : ℕ) := sInf (indices n t)

theorem reindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {l : ℤ} {t : ℕ} {f : Table ι} (h : IsOA t l f) (e : κ ≃ ι) :
    IsOA t l (fun x => f (e.finsetCongr x)) := by
  refine ⟨fun x => h.nonneg _, fun S hS u => ?_⟩
  have hc (s : Finset κ) : (e.finsetCongr s).card = s.card := by
    simp [Equiv.finsetCongr_apply]
  have eqc : countAt (fun x => f (e.finsetCongr x)) S u =
      countAt f (e.finsetCongr S) (e.finsetCongr u) := by
    refine Fintype.sum_equiv e.finsetCongr _ _ fun x => ?_
    have he (v : Finset κ) : e.finsetCongr S ∩ e.finsetCongr v =
        e.finsetCongr (S ∩ v) := by simp [Equiv.finsetCongr_apply, map_inter]
    simp only [he, Equiv.apply_eq_iff_eq]
  rw [eqc, ← hc S]
  exact h.uniform _ (by rwa [hc]) _

theorem extension_indices (n : ℕ) : indices n 8 = indices (n+1) 9 := by
  ext k
  constructor
  · rintro ⟨hk,a,ha⟩
    exact ⟨hk,_,reindex (extension ha) (finSuccEquiv n)⟩
  · rintro ⟨hk,f,hf⟩
    exact ⟨hk,_,restriction (reindex hf (finSuccEquiv n).symm)⟩

theorem lower15 {k : ℕ} (hk : k ∈ indices 15 8) : 32 ≤ k := by
  obtain ⟨hp,a,ha⟩ := hk
  have h := of_array ha (by simp)
  exact_mod_cast h.lower16 (by simp) (by exact_mod_cast hp)

theorem lower16 {k : ℕ} (hk : k ∈ indices 16 8) : 48 ≤ k := by
  obtain ⟨hp,a,ha⟩ := hk
  have h := of_array ha (by simp)
  exact_mod_cast h.lower17 (by simp) (by exact_mod_cast hp)

theorem odd16 {k : ℕ} (hk : k ∈ indices 16 8) (ho : k % 2 ≠ 0) : 81 ≤ k := by
  obtain ⟨hp,a,ha⟩ := hk
  have h := of_array ha (by simp)
  exact_mod_cast h.odd17 (by simp) (by exact_mod_cast hp) (by omega)

theorem attainable32 : 32 ∈ indices 15 8 := ⟨by decide,upper15⟩
theorem attainable64 : 64 ∈ indices 16 8 := ⟨by decide,upper16⟩

theorem theorem_A : L 15 8 = 32 ∧ L 16 9 = 32 := by
  have he : L 15 8 = 32 := Nat.le_antisymm (Nat.sInf_le attainable32)
    (lower15 (Nat.sInf_mem ⟨32, attainable32⟩))
  have hh : L 15 8 = L 16 9 := congrArg sInf (extension_indices 15)
  exact ⟨he,hh.symm.trans he⟩

theorem theorem_B :
    48 ≤ L 16 8 ∧ L 16 8 = L 17 9 ∧ L 17 9 ≤ 64 ∧ L 16 8 % 2 = 0 := by
  have hm : L 16 8 ∈ indices 16 8 := Nat.sInf_mem ⟨64,attainable64⟩
  have hh : L 16 8 = L 17 9 := congrArg sInf (extension_indices 16)
  have hu : L 16 8 ≤ 64 := Nat.sInf_le attainable64
  refine ⟨lower16 hm,hh,hh ▸ hu,?_⟩
  by_contra ho
  have := odd16 hm ho
  omega

end ArrayIndices
