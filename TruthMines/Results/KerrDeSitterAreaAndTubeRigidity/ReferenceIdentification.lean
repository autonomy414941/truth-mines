module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.SignedReference
import Mathlib.Tactic

/-! # Identifying the signed solution with the metric's two chiral coefficients -/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open Gauge FourCurrent TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist

theorem polRoot_eq {l a u : ℝ} (hu : u^2<1) :
    polRoot l a u=v u*w l a u := by
  unfold polRoot Background.angular v w
  exact Real.sqrt_mul (sub_nonneg.mpr hu.le) _

theorem signed_identification {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<Radial.delta l M a r) :
    (signedFrame l M a 1 r u,signedFrame l M a (-1) r u)=chiralPair l M a r u ∧
    signedLog l M a 1 r u=conj (physicalL l M a r u) ∧ signedLog l M a (-1) r u=physicalL l M a r u ∧
    signedB l M a 1 r u=conj (coulombConnection l M a r u) ∧ signedB l M a (-1) r u= -coulombConnection l M a r u := by
  let k:=dr l M a r;let q:=v u*w l a u
  let x:=xLog l M a r;let y:=yLog l a u
  let S:=r^2+a^2*u^2
  have y' : y= -(u*(1+l*a^2*(2*u^2-1))/(2*q)) := by
    dsimp [y,yLog,q];rw [polRoot_eq hu];unfold angularSlope;ring
  have x' : physicalL l M a r u=⟨x,y⟩ := by rw [y'];rfl
  have S' : sig a r u=S := rfl
  have P (t : ℝ) :
    ((k:ℂ)+(a:ℂ)*((t*q:ℝ):ℂ))/((r:ℂ)+I*((a:ℂ)*u))=
      ⟨r*(k+a*(t*q))/S,-(a*u*(k+a*(t*q)))/S⟩ := by
    have h:=overZ a r u (k+a*(t*q)) 0 hr
    simpa only [S,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_zero,mul_zero,add_zero,
      zero_mul,zero_sub] using h
  rw [chiralPair_eq hl hM hr hu hd,coulombConnection_eq hl hM hr hu hd]
  dsimp only [signedFrame,signedLog,signedB,physicalH]
  rw [polRoot_eq hu,S',x']
  change ((_,_)=(conj ((⟨r*k/S,a^2*u*q/S⟩-⟨x,y⟩:ℂ)+⟨a*r*q/S,a*u*k/S⟩),
    (⟨r*k/S,a^2*u*q/S⟩-⟨x,y⟩:ℂ)-⟨a*r*q/S,a*u*k/S⟩)) ∧ _
  rw [P 1,P (-1)]
  refine ⟨Prod.ext ?_ ?_,?_,?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,x,y,k,q,S]
      <;> ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
