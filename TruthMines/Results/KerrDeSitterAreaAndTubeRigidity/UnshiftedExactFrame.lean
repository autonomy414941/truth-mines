module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FrameReduction
import Mathlib.Tactic

/-! # Reassembling all unshifted frame equations

On the principal metric frame the two differential defects vanish as germs,
not just at one point. The two opposite connection equations then follow from
the Ricci, curl, area and Gauss equations. This is a convenience for verifying
the exact background; no zero-defect hypothesis is imposed on perturbations. -/
@[expose] public section
noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent.OrbitFrame

theorem exact_equations {b : OrbitFrame} {Λ : ℝ} {z:ℂ} (reg : b.Regular z)
    (np : b.Np=fun p=> -b.E p) (nm : b.Nm=fun p=> -b.E p)
    (aZero : b.A=ᶠ[𝓝 z] fun p=> b.H I p+conj (b.B p)-conj (b.L p))
    (cZero : b.C=ᶠ[𝓝 z] fun p=> b.H (-I) p-b.B p-b.L p)
    (kinA : d I b.A z= -conj (b.B z)*b.A z-(conj (b.L z)*b.A z+b.L z*conj (b.A z))/2)
    (kinC : d (-I) b.C z=b.B z*b.C z-(b.L z*b.C z+conj (b.L z)*conj (b.C z))/2)
    (ep : d I b.E z= -(3/2:ℂ)*(b.A z+conj (b.L z))*b.E z)
    (em : d (-I) b.E z= -(3/2:ℂ)*(b.C z+b.L z)*b.E z)
    (ri : d (-I) (b.H I) z=b.g z*((b.E z).re-(Λ:ℂ)/3)/2)
    (rm : d I (b.H (-I)) z=b.g z*((b.E z).re-(Λ:ℂ)/3)/2)
    (ci : d (-I) (fun x=>conj (b.B x)) z=I*b.g z*(b.E z).im/2)
    (cm : d I b.B z= -I*b.g z*(b.E z).im/2)
    (ai : d (-I) (fun x=>conj (b.L x)) z= -(Λ:ℂ)*b.g z/2-Complex.normSq (b.L z))
    (am : d I b.L z= -(Λ:ℂ)*b.g z/2-Complex.normSq (b.L z))
    (ga : b.A z*b.C z=(b.energy Λ z:ℂ)-b.g z*b.E z) : b.Equations Λ z := by
  have av:=aZero.eq_of_nhds;have cv:=cZero.eq_of_nhds
  have negd (s:ℂ) : d s (fun p=>-b.E p) z= -d s b.E z:=by
    simp [d,fderiv_fun_neg];ring
  have Bc:=Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z reg.connection
  have Lc:=Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z reg.density
  have da : d (-I) b.A z=d (-I) (b.H I) z+
      d (-I) (fun p=>conj (b.B p)) z-d (-I) (fun p=>conj (b.L p)) z := by
    rw [chiral_congr _ aZero,
      d_sub _ (f:=fun x=>b.H I x+conj (b.B x)) (g:=fun x=>conj (b.L x)) (reg.hPlus.add Bc) Lc,
      d_add _ (g:=fun x=>conj (b.B x)) reg.hPlus Bc]
  have dc : d I b.C z=d I (b.H (-I)) z-d I b.B z-d I b.L z := by
    rw [chiral_congr _ cZero,d_sub _ (f:=fun x=>b.H (-I) x-b.B x)
      (reg.hMinus.sub reg.connection) reg.density,d_sub _ reg.hMinus reg.connection]
  have eg : (b.energy Λ z:ℂ)=(Complex.normSq (b.L z):ℂ)+(Λ:ℂ)*b.g z/3:=by
    simp only [energy,g,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  have er : ((b.E z).re:ℂ)+I*((b.E z).im:ℂ)=b.E z:=by apply Complex.ext <;> simp
  refine ⟨?_,?_,?_,?_,?_,kinA,?_,kinC,ri,rm,ci,cm,ai,am,ga⟩
  · rw [ep,nm];ring
  · rw [em,np];ring
  · rw [np,negd,ep, av];ring
  · rw [nm,negd,em, cv];ring
  · rw [da,ri,ci,ai,←cv,np]
    rw [eg] at ga
    linear_combination -ga+(b.g z/2)*er
  · rw [dc,rm,cm,am,←av,nm]
    rw [eg] at ga
    linear_combination -ga+(b.g z/2)*er

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent.OrbitFrame
