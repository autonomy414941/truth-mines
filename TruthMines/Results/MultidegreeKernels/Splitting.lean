module

public import TruthMines.Results.MultidegreeKernels.Statement

/-! Cancellation of the two correction vectors and constancy modulo their common space. -/

public section

namespace TruthMines.Results.MultidegreeKernels

open Function Finset


variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℚ V]
variable {G : Submodule ℚ V} {f : (ι → ℕ) → Submodule ℚ V}

theorem Split.addition (hf : Split G f) (x : ι → ℕ) (i : ι) (a b : ℕ) :
    f (update x i (a+b)) ≤ f (update x i a) ⊔ f (update x i b) := by
  by_cases h : a+b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb]
  intro u hu
  obtain ⟨v, _, h₁, h₂⟩ := hf x i a b u hu
  let S := f (update x i a) ⊔ f (update x i b)
  have hl : u - (b : ℚ) • v ∈ S := Submodule.mem_sup_left h₁
  have hr : u + (a : ℚ) • v ∈ S := Submodule.mem_sup_right h₂
  have he : ((a : ℚ)+b) • u =
      (a : ℚ) • (u - (b : ℚ) • v) + (b : ℚ) • (u + (a : ℚ) • v) := by
    rw [add_smul, smul_sub, smul_add, smul_smul, smul_smul, mul_comm (b : ℚ)]
    abel
  have hv : ((a : ℚ)+b) • u ∈ S := by
    rw [he]
    exact S.add_mem (S.smul_mem _ hl) (S.smul_mem _ hr)
  have hne : (a : ℚ)+b ≠ 0 := by exact_mod_cast h
  have hm := S.smul_mem ((a : ℚ)+b)⁻¹ hv
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hm

theorem Split.one_decrease (hf : Split G f) (x : ι → ℕ) (i : ι) (a b : ℕ) (h : a ≤ b) :
    f (update x i b) ⊔ G ≤ f (update x i a) ⊔ G := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  refine sup_le ?_ le_sup_right
  intro u hu
  obtain ⟨v, hv, h₁, _⟩ := hf x i a c u hu
  exact Submodule.mem_sup.mpr ⟨_, h₁, _, G.smul_mem (c : ℚ) hv, sub_add_cancel _ _⟩

variable [Fintype ι]

theorem Split.antitone (hf : Split G f) : Antitone (fun x => f x ⊔ G) := by
  intro x y hxy
  have aux (s : Finset ι) :
      f (fun j => if j ∈ s then y j else x j) ⊔ G ≤ f x ⊔ G := by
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
      have hv := hf.one_decrease z i _ _ (hxy i)
      rw [hx, hy] at hv
      exact hv.trans ih
  simpa using aux univ

theorem Split.constant_tail [FiniteDimensional ℚ V] (hf : Split G f) :
    ∃ m : ℕ, ∀ x y : ι → ℕ, (∀ i, m ≤ x i) → f x ⊔ G ≤ f y ⊔ G := by
  have hd : Antitone (fun m : ℕ => f (fun _ => m) ⊔ G) :=
    fun _ _ h => hf.antitone (fun _ => h)
  obtain ⟨m, hm⟩ := WellFoundedLT.antitone_chain_condition hd
  refine ⟨m, ?_⟩
  intro x y hx
  let k := m + univ.sup y
  have he : f (fun _ => m) ⊔ G = f (fun _ => k) ⊔ G := hm k (Nat.le_add_right _ _)
  calc
    f x ⊔ G ≤ f (fun _ => m) ⊔ G := hf.antitone hx
    _ = f (fun _ => k) ⊔ G := he
    _ ≤ f y ⊔ G := hf.antitone fun i =>
      (le_sup (f := y) (mem_univ i)).trans (Nat.le_add_left _ _)


end TruthMines.Results.MultidegreeKernels
