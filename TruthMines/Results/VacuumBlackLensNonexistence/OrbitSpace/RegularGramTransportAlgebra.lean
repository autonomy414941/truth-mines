module

public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.Circularity
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Circularity on a regular covector frame, including singular orbit Gram

The coframe is evaluated on genuine dual test vectors, not on the
Killing vectors themselves. Hence the five-form calculation needs no
nonsingularity of the orbit Gram. The determinant derivative is the
polynomial Jacobi identity and also needs no nonsingularity.
-/

@[expose] public section
set_option autoImplicit false
open scoped Classical Matrix BigOperators

namespace TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace

/-- Evaluate the circularity five-form on dual test vectors and
two vectors in the common annihilator. This is valid even where the
Killing Gram is singular. -/
theorem dual_frame_wedge5_eq {V : Type*}
    (κ : Fin 3 → V → ℝ) (F : V → V → ℝ) (e : Fin 3 → V) (u v : V)
    (he : ∀ i j, κ i (e j) = if i=j then 1 else 0)
    (hu : ∀ i, κ i u=0) (hv : ∀ i, κ i v=0)
    (hskew : F v u = -F u v) :
    wedge5 (κ 0) (κ 1) (κ 2) F ![e 0,e 1,e 2,u,v]=2*F u v := by
  let w : Fin 5→V:=![e 0,e 1,e 2,u,v]
  have h0(j:Fin 5):κ 0 (w j)=if j=0 then 1 else 0:=by
    fin_cases j <;> simp [w,he,hu,hv]
  have h1(j:Fin 5):κ 1 (w j)=if j=1 then 1 else 0:=by
    fin_cases j <;> simp [w,he,hu,hv]
  have h2(j:Fin 5):κ 2 (w j)=if j=2 then 1 else 0:=by
    fin_cases j <;> simp [w,he,hu,hv]
  let τ : Equiv.Perm (Fin 5):=Equiv.swap 3 4
  have hcases : ∀ σ:Equiv.Perm (Fin 5),σ 0=0→σ 1=1→σ 2=2→σ=1∨σ=Equiv.swap 3 4 := by decide
  let term:=fun σ:Equiv.Perm (Fin 5)=>(Equiv.Perm.sign σ:ℝ)*
    κ 0 (w (σ 0))*κ 1 (w (σ 1))*κ 2 (w (σ 2))*F (w (σ 3)) (w (σ 4))
  have hz (σ:Equiv.Perm (Fin 5))(hσ:σ∉({1,τ}:Finset (Equiv.Perm (Fin 5)))):term σ=0:=by
    dsimp [term]
    rw [h0,h1,h2]
    by_cases hσ0 : σ 0=0
    · by_cases hσ1 : σ 1=1
      · by_cases hσ2 : σ 2=2
        · exact False.elim (hσ (by simpa [τ] using hcases σ hσ0 hσ1 hσ2))
        · simp [hσ0,hσ1,hσ2]
      · simp [hσ1]
    · simp [hσ0]
  have hne : (1:Equiv.Perm (Fin 5))≠τ:=by
    intro h
    have hh:=DFunLike.congr_fun h 3
    norm_num [τ] at hh
  have ht1 : term 1=F u v:=by simp [term,w,he]
  have htτ : term τ=F u v:=by
    have hs:Equiv.Perm.sign τ = -1:=by decide
    have hτ0:τ 0=0:=by decide
    have hτ1:τ 1=1:=by decide
    have hτ2:τ 2=2:=by decide
    have hτ3:τ 3=4:=by decide
    have hτ4:τ 4=3:=by decide
    dsimp [term]
    rw [hs,hτ0,hτ1,hτ2,hτ3,hτ4]
    simp [w,he,hskew]
  change (∑ σ,term σ)=2*F u v
  rw [←Finset.sum_subset (Finset.subset_univ ({1,τ}:Finset (Equiv.Perm (Fin 5))))
    (fun σ _ hσ=>hz σ hσ),Finset.sum_pair hne,ht1,htτ]
  ring

/-- The polynomial derivative formula when the matrix derivative
equals right multiplication by a matrix A; it remains valid at
zero determinant. -/
theorem hasDerivAt_det_right_multiplication (G:ℝ→Matrix (Fin 3) (Fin 3) ℝ)
    (A:Matrix (Fin 3) (Fin 3) ℝ) (t:ℝ)
    (h:∀ i j,HasDerivAt (fun s=>G s i j) ((G t*A) i j) t) :
    HasDerivAt (fun s=>(G s).det) ((G t).det*A.trace) t:=by
  simp only [Matrix.det_fin_three]
  convert
    ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub
      (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
      (((h 0 1).mul (h 1 0)).mul (h 2 2))).add
      (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
      (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub
      (((h 0 2).mul (h 1 1)).mul (h 2 0)) using 1
  simp only [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three]
  ring

end TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
