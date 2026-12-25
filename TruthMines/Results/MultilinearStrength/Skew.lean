module

public import TruthMines.Results.MultilinearStrength.Exterior
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Skew four-by-four matrices have rank at least two when nonzero,
and rank four when the Pfaffian is nonzero. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap
noncomputable section

variable {K : Type} [Field K]

def row (u : W K) (z : Four K) : Four K :=
  ![-u.2 0*z 1 - u.2 1*z 2 - u.2 2*z 3,
    u.2 0*z 0 + u.1 1*z 3 - u.1 2*z 2,
    u.2 1*z 0 + u.1 2*z 1 - u.1 0*z 3,
    u.2 2*z 0 + u.1 0*z 2 - u.1 1*z 1]

def skew (u : W K) : Four K →ₗ[K] Four K where
  toFun := row u
  map_add' := by intros; ext i; fin_cases i <;> simp [row] <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp [row] <;> ring

theorem skew_spec (u : W K) (z w : Four K) :
    dot (skew u z) w = pol u (blade z w) := by
  change dot (row u z) w = _
  simp [dot,row,pol,blade,Fin.sum_univ_succ]
  ring

theorem skew_swap (u : W K) (z : Four K) :
    skew u.swap (skew u z) = (-pf u) • z := by
  change row _ (row _ _) = _
  ext i
  fin_cases i <;> simp [row,pf,Fin.sum_univ_succ] <;> ring

theorem skew_full (u : W K) (h : pf u ≠ 0) : finrank K (range (skew u)) = 4 := by
  have he : ker (skew u) = ⊥ := by
    refine ker_eq_bot'.mpr fun z hz => ?_
    have ht := skew_swap u z
    rw [hz,map_zero,eq_comm,smul_eq_zero] at ht
    exact ht.resolve_left (neg_ne_zero.mpr h)
  have := finrank_range_add_finrank_ker (skew u)
  rw [he] at this
  simpa [finrank_pi] using this

theorem skew_nonzero (u : W K) (h : u ≠ 0) : ∃ z, skew u z ≠ 0 := by
  by_contra! hh
  apply h
  have h₀ : row u ![1,0,0,0] = 0 := hh _
  have h₁ : row u ![0,1,0,0] = 0 := hh _
  have h₂ : row u ![0,0,1,0] = 0 := hh _
  have h₃ : row u ![0,0,0,1] = 0 := hh _
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · simpa [row] using congrFun h₂ 3
    · simpa [row] using congrFun h₃ 1
    · simpa [row] using congrFun h₁ 2
  · fin_cases i
    · simpa [row] using congrFun h₀ 1
    · simpa [row] using congrFun h₀ 2
    · simpa [row] using congrFun h₀ 3

theorem skew_alt (u : W K) (x y : Four K) :
    dot (skew u x) y = -dot (skew u y) x := by
  rw [skew_spec,skew_spec,blade_alt x y]
  simp [pol,Fin.sum_univ_succ]
  ring

theorem skew_self (u : W K) (x : Four K) : dot (skew u x) x = 0 := by
  rw [skew_spec]
  simp [blade,pol,Fin.sum_univ_succ,mul_comm]

theorem skew_two (u : W K) (h : u ≠ 0) : 2 ≤ finrank K (range (skew u)) := by
  obtain ⟨z,hz⟩ := skew_nonzero u h
  by_contra! hsmall
  have he : Submodule.span K {skew u z} = range (skew u) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨z,rfl⟩)) ?_
    rw [finrank_span_singleton hz]
    omega
  apply hz
  funext i
  have hu : skew u (Pi.single i 1) ∈ Submodule.span K {skew u z} := he.symm ▸ mem_range_self _ _
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hu
  have hh := skew_alt u z (Pi.single i 1)
  rw [dot_unit,← hc] at hh
  have hm : dot (c • skew u z) z = c * dot (skew u z) z := by simp [dot,Finset.mul_sum,mul_assoc]
  simpa [hm,skew_self] using hh

end
end TruthMines.Results.MultilinearStrength
