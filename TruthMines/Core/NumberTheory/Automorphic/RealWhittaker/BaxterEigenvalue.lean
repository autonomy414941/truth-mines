module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.BaxterFubini
/-! # The real Baxter eigenvalue in arbitrary rank

Induction on the Givental propagation, the exact kernel intertwiner and
two justified changes in order of integration give the scalar eigenvalue:
one Deligne real gamma factor for each spectral component. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

/-- Real Baxter spectral identity for all complex tuples in its genuine
domain of absolute convergence. Nothing is assumed of an eigenfunction:
the radial function is the recursively integrated Gaussian chain. -/
theorem baxter_givental_eigen (n:ℕ):BaxterEigen n:=by
  induction n with
  | zero=>
    intro a lam _ z
    have H (x:Fin 0→ℝ):squareTodaKernel lam z x*radialGivental 0 a x=1:=by
      simp [squareTodaKernel,squareEnergy,radialGivental]
    simp_rw [H]
    rw [Measure.volume_pi_eq_dirac (0:Fin 0→ℝ)]
    simp [radialGivental]
  | succ n ih=>
    intro a lam ha z
    let mu:=a 0
    let b:=fun i:Fin n=>a i.succ
    let gam:=Complex.Gammaℝ (lam+mu)
    let rest:=∏i:Fin n,Complex.Gammaℝ (lam+b i)
    have hmu:0<(lam+mu).re:=ha 0
    have hb (i:Fin n):0<(lam+b i).re:=ha i.succ
    let F:=forwardChain lam mu b z
    let S:=reverseChain lam mu b z
    obtain ⟨hF,hS⟩:=baxter_chains_integrable ih b lam mu hmu hb z
    have fx (x:Fin (n+1)→ℝ):
        (∫y:Fin n→ℝ,F (x,y))=squareTodaKernel lam z x*radialGivental (n+1) a x:=by
      change (∫y:Fin n→ℝ,(squareTodaKernel lam z x*rankTodaKernel mu x y)*radialGivental n b y)=
        squareTodaKernel lam z x*(∫y:Fin n→ℝ,rankTodaKernel mu x y*radialGivental n b y)
      simp only [mul_assoc,integral_const_mul]
    have fy (y:Fin n→ℝ):
        (∫x:Fin (n+1)→ℝ,F (x,y))=gam*(∫v:Fin n→ℝ,S (v,y)):=by
      dsimp only [F,S,forwardChain,reverseChain]
      simp only [integral_mul_const]
      rw [(baxter_kernel_intertwining hmu z y).2.2];dsimp only [gam];ring
    have sv (v:Fin n→ℝ):
        (∫y:Fin n→ℝ,S (v,y))=rest*(rankTodaKernel mu z v*radialGivental n b v):=by
      dsimp only [S,reverseChain]
      simp only [mul_assoc,integral_const_mul]
      rw [(ih b lam hb v).2];dsimp only [rest];ring
    refine ⟨hF.integral_prod_left.congr (Filter.Eventually.of_forall fx),?_⟩
    calc
      _=∫x:Fin (n+1)→ℝ,∫y:Fin n→ℝ,F (x,y):=by simp_rw [fx]
      _=∫y:Fin n→ℝ,∫x:Fin (n+1)→ℝ,F (x,y):=by rw [←integral_prod F hF,integral_prod_symm F hF]
      _=gam*(∫y:Fin n→ℝ,∫v:Fin n→ℝ,S (v,y)):=by simp_rw [fy];rw [integral_const_mul]
      _=gam*(∫v:Fin n→ℝ,∫y:Fin n→ℝ,S (v,y)):=by rw [←integral_prod_symm S hS,integral_prod S hS]
      _=gam*(rest*radialGivental (n+1) a z):=by simp_rw [sv];rw [integral_const_mul];rfl
      _=_:=by rw [Fin.prod_univ_succ];dsimp only [gam,rest,mu,b];ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.baxter_givental_eigen
