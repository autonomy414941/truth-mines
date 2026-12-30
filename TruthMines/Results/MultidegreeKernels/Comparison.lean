module

public import TruthMines.Results.MultidegreeKernels.Statement
public import TruthMines.Results.MultidegreeKernels.Grid
public import TruthMines.Results.MultidegreeKernels.Residues

/-! Coordinatewise comparison on the full grid. -/

public section

namespace TruthMines.Results.MultidegreeKernels

open Function Finset

variable {β : Type*} [PartialOrder β]


variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Enlarging the modulus by a multiple or the threshold by any amount
only makes the step criterion more restrictive. -/
theorem Step.shrink {d B m t a b : ℕ} (h : Step m t a b)
    (hd : d ∣ m) (ht : B ≤ t) : Step d B a b := by
  rcases h with he | ⟨ha, hb, hg⟩
  · exact Or.inl he
  · exact Or.inr ⟨ha, ht.trans hb, (Nat.gcd_dvd_gcd_of_dvd_right a hd).trans hg⟩

theorem assemble {f : (ι → ℕ) → β} {M B : ℕ}
    (h : ∀ (x : ι → ℕ) i a b, Step M B a b → f (update x i b) ≤ f (update x i a))
    (x y : ι → ℕ) (hxy : ∀ i, Step M B (x i) (y i)) : f y ≤ f x := by
  have aux (s : Finset ι) :
      f (fun i => if i ∈ s then y i else x i) ≤ f x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      let z := fun j => if j ∈ s then y j else x j
      have hx : update z i (x i) = z := update_eq_iff.mpr ⟨by simp [z, hi], fun _ _ => rfl⟩
      have hy : update z i (y i) = fun j => if j ∈ insert i s then y j else x j := by
        apply update_eq_iff.mpr
        refine ⟨by simp, ?_⟩
        intro j hj
        simp [z, hj]
      have hv := h z i _ _ (hxy i)
      rw [hx, hy] at hv
      exact hv.trans ih
  simpa using aux univ

theorem grid_comparison [WellFoundedLT β] {f : (ι → ℕ) → β} (hf : Grid f) :
    ∃ M B : ℕ, 0 < M ∧ 0 < B ∧
      ∀ x y : ι → ℕ, (∀ i, Step M B (x i) (y i)) → f y ≤ f x := by
  let _ : WellFoundedLT (Families ι β) := families_wf
  choose d b hd _hbpos hb using fun i => one_comparison (slot_add hf i)
  let M := ∏ i, d i
  let B := univ.sup b + 1
  have hm (s : Finset ι) : 0 < ∏ i ∈ s, d i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi]
      exact Nat.mul_pos (hd i) ih
  refine ⟨M, B, hm univ, Nat.succ_pos _, ?_⟩
  intro x y hxy
  apply assemble _ x y hxy
  intro z i a c hs
  have hd' : d i ∣ M := dvd_prod_of_mem d (mem_univ i)
  have hb' : b i ≤ B :=
    (le_sup (f := b) (mem_univ i)).trans (Nat.le_succ _)
  exact hb i a c (hs.shrink hd' hb') z

omit [Fintype ι] [DecidableEq ι] in
theorem uniform_of_comparison {f : (ι → ℕ) → β} {M B : ℕ} (hm : 0 < M) (hb : 0 < B)
    (h : ∀ x y : ι → ℕ, (∀ i, Step M B (x i) (y i)) → f y ≤ f x) : Uniform f := by
  refine ⟨M, B, hm, hb, ?_, ?_, ?_⟩
  · intro x y hxy
    apply le_antisymm
    · apply h
      intro i
      rcases hxy i with he | ⟨hx, hy, hg⟩
      · exact Or.inl he.symm
      · exact Or.inr ⟨hb.trans_le hy, hx, hg ▸ Nat.gcd_dvd_left (x i) M⟩
    · apply h
      intro i
      rcases hxy i with he | ⟨hx, hy, hg⟩
      · exact Or.inl he
      · exact Or.inr ⟨hb.trans_le hx, hy, hg.symm ▸ Nat.gcd_dvd_left (y i) M⟩
  · intro x y hx hy
    exact h x y fun i =>
      Or.inr ⟨hx i, (hy i).1, (Nat.gcd_dvd_right (x i) M).trans (hy i).2⟩
  · intro x y hx hy
    apply h
    intro i
    refine Or.inr ⟨(hx i).1, hy i, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one.mp (hx i).2]
    exact one_dvd _


end TruthMines.Results.MultidegreeKernels
