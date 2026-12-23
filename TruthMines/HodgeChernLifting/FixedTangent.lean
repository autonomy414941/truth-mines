module

public import TruthMines.HodgeChernLifting.Quartic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# All fixed first-order classes

We first compute the two restrictions using the two reflections.
The complex weight then recovers the covector from the coordinates
on the first factor. Thus the obstructed classes in the calculation
account for the entire fixed tangent space.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open TruthMines.Core.Geometry.Hodge
open TorusHodge TorusHodge.Spectral TorusHodgeRiemann

variable {ι : Type*} [Fintype ι]
  {L : Submodule ℤ (Space ι × Space ι)} [DiscreteTopology L] [IsZLattice ℝ L]
  {k : ℕ}

theorem ev_add (a b : Mat (H L k)) (v : Fin k → Space ι × Space ι) :
    ev (a + b) v = ev a v + ev b v := by ext i j; simp [ev]

theorem ev_smul (c : ℂ) (a : Mat (H L k)) (v : Fin k → Space ι × Space ι) :
    ev (c • a) v = c • ev a v := by ext i j; simp [ev]

variable (L)

/-- The invariant endomorphism cohomology in degree k. -/
def fixedSpace (k : ℕ) : Submodule ℂ (Mat (H L k)) where
  carrier := {a | Fixed a}
  zero_mem' := by
    intro v
    have h (v : Fin k → Space ι × Space ι) : ev (0 : Mat (H L k)) v = 0 := by
      ext i j
      simp [ev]
    simp [h]
  add_mem' {a b} ha hb := by
    change Fixed a at ha
    change Fixed b at hb
    intro v
    simp only [ev_add, add_mul, mul_add, smul_add, (ha v).1, (hb v).1,
      (ha v).2.1, (hb v).2.1, (ha v).2.2, (hb v).2.2, and_self]
  smul_mem' c a ha := by
    change Fixed a at ha
    intro v
    simp only [ev_smul, smul_comm ((-1:ℂ)^k) c, smul_mul_assoc, mul_smul_comm,
      (ha v).1, (ha v).2.1, (ha v).2.2, and_self]

variable {L}

private theorem ev_ext {a b : Mat (H L 1)}
    (h : ∀ x, ev a ![x] = ev b ![x]) : a = b := by
  ext i j
  exact rep_ext_one fun x => congrArg (fun m : Mat ℂ => m i j) (h x)

variable (L)

def marking : (ι → ℂ) →ₗ[ℂ] fixedSpace L 1 where
  toFun u := ⟨marked L u,marked_fixed L u⟩
  map_add' u v := by
    apply Subtype.ext
    change marked L (u+v) = marked L u + marked L v
    apply ev_ext
    intro x
    rw [ev_add, ev_marked, ev_marked, ev_marked]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cov_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    apply Subtype.ext
    change marked L (c • u) = c • marked L u
    apply ev_ext
    intro x
    rw [ev_smul, ev_marked, ev_marked]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cov_apply,mul_assoc, ← Finset.mul_sum]

variable {L}

private theorem left_form {a : Mat (H L 1)} (ha : Fixed a) (x : Space ι) :
    let r := rep (a 0 0) ![left x]
    ev a ![left x] = !![r,0;0,-r] := by
  have h₁ := (ha ![left x]).1
  have h₂ := (ha ![left x]).2.2
  rw [show reflect ∘ ![left x] = ![left x] by
    funext i; fin_cases i; simp [left, reflect]] at h₁
  have h₃ := congrArg (fun m : Mat ℂ => m 0 1) h₁
  have h₄ := congrArg (fun m : Mat ℂ => m 1 0) h₁
  have h₅ := congrArg (fun m : Mat ℂ => m 0 1) h₂
  simp [Matrix.mul_apply,Fin.sum_univ_two,Z,J,ev] at h₃ h₄ h₅
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ev]
  · linear_combination -(1/2 : ℂ) * h₃
  · linear_combination (1/2 : ℂ) * h₄
  · exact h₅.symm

private theorem right_form {a : Mat (H L 1)} (ha : Fixed a) (x : Space ι) :
    let r := rep (a 0 0) ![left x]
    ev a ![right x] = !![0,r;r,0] := by
  have e := (ha ![left x]).2.1
  rw [left_form ha, show Prod.swap ∘ ![left x] = ![right x] by
    funext i; fin_cases i; rfl] at e
  have e' := congrArg (fun M : Mat ℂ => M * S) e
  have hs : S * S = (2:ℂ) • (1 : Mat ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, S]
  dsimp only at e' ⊢
  rw [mul_assoc,hs,mul_smul_comm,mul_one] at e'
  apply (smul_right_injective (Mat ℂ) (show (2:ℂ) ≠ 0 by norm_num))
  refine e'.trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem reconstruction {a : Mat (H L 1)} (ha : Fixed a) (x y : Space ι) :
    let f := fun x => rep (a 0 0) ![left x]
    ev a ![(x,y)] = !![f x,f y;f y,-f x] := by
  have h : ev a ![(x,y)] = ev a ![left x] + ev a ![right y] := by
    ext i j
    change rep (a i j) ![(x,y)] = rep (a i j) ![left x] + rep (a i j) ![right y]
    rw [← eval_one_add]
    simp [left,right]
  rw [h,left_form ha,right_form ha]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable (L) [DecidableEq ι]

theorem marking_bijective : Function.Bijective (marking L) := by
  constructor
  · intro u v he
    have h : marked L u = marked L v := congrArg Subtype.val he
    funext i
    have e := congrArg (fun m => ev m ![left (axis i)] 0 0) h
    simpa [ev_marked,left] using e
  · rintro ⟨a,ha⟩
    let g := (functional (rep (a 0 0))).comp
      ((ContinuousLinearMap.id ℝ (Space ι)).prod (0 : Space ι →L[ℝ] Space ι))
    have hg (x : Space ι) : g x = rep (a 0 0) ![left x] := by
      change functional (rep (a 0 0)) (left x) = _
      rw [functional_apply]
    have he (x : Space ι) : g (Complex.I • x) = -Complex.I * g x := by
      rw [hg, hg, show left (Complex.I • x) = Complex.I • left x by simp [left]]
      exact (one_anti _).mp (rep_mem _) _
    let u := fun i => g (axis i)
    have hc (x : Space ι) : cov u x = rep (a 0 0) ![left x] := by
      rw [← hg, anti_axis g he x, cov_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    refine ⟨u, Subtype.ext ?_⟩
    change marked L u = a
    apply ev_ext
    rintro ⟨x,y⟩
    rw [ev_marked, reconstruction (show Fixed a from ha), hc, hc]

/-- The marked frame is a basis of all fixed degree-one classes. -/
def tangentEquiv : (ι → ℂ) ≃ₗ[ℂ] fixedSpace L 1 :=
  LinearEquiv.ofBijective (marking L) (marking_bijective L)

theorem tangent_dimension : Module.finrank ℂ (fixedSpace L 1) = Fintype.card ι := by
  rw [← (tangentEquiv L).finrank_eq, Module.finrank_pi]

end TruthMines.HodgeChernLifting.Torus
