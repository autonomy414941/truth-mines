module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.ReferenceDerivatives
import Mathlib.Tactic

/-! # Both reduced connection equations in the exact isothermal frame -/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open FourCurrent Gauge

/-- Keep the conjugate radial denominator visible; complex division is
only by the nonzero metric coordinate r+iau, never a curvature scalar. -/
theorem overZ (a r u n m : ℝ) (hr : 0<r) :
    ((n:ℂ)+I*(m:ℂ))/((r:ℂ)+I*((a*u:ℝ):ℂ)) =
      ⟨(r*n+a*u*m)/(r^2+a^2*u^2),(r*m-a*u*n)/(r^2+a^2*u^2)⟩ := by
  let Z : ℂ := (r:ℂ)+I*((a*u:ℝ):ℂ)
  have nz : Z≠0 := fun eq=>hr.ne' (by simpa [Z] using congrArg Complex.re eq)
  have pos : 0<r^2+a^2*u^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply (div_eq_iff nz).2
  apply Complex.ext <;> simp [Z,Complex.mul_re,Complex.mul_im] <;> field_simp [pos.ne'] <;>ring

private theorem signed_closed {a r u k q x y j : ℝ} (hr : 0<r)
    (bal : (r^2+a^2*u^2)*(j+x^2-y^2)=2*(r*k*x-a^2*u*q*y)-(k^2-a^2*q^2)/2) :
    let Z:=(r:ℂ)+I*((a*u:ℝ):ℂ)
    let V:=((k:ℂ)+(a:ℂ)*q)/Z
    let L:=(x:ℂ)-I*y
    let b : ℂ:=⟨a*r*q/(r^2+a^2*u^2),-a*u*k/(r^2+a^2*u^2)⟩
    (((k*x:ℝ):ℂ)-I*((a*q*y:ℝ):ℂ))/Z-V^2/2-(j:ℂ) =
      -b*(V-L)-(L*(V-L)+conj L*conj (V-L))/2 := by
  dsimp only
  have hr' : 0<r^2+a^2*u^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have V := overZ a r u (k+a*q) 0 hr
  simp only [Complex.ofReal_zero,mul_zero,add_zero,zero_mul,sub_zero,zero_sub,
    Complex.ofReal_add,Complex.ofReal_mul] at V
  have D := overZ a r u (k*x) (-(a*q*y)) hr
  simp only [Complex.ofReal_neg,mul_neg,←sub_eq_add_neg] at D
  push_cast at D ⊢
  rw [V,D]
  have LL : (x:ℂ)-I*y=⟨x,-y⟩ := by apply Complex.ext <;>simp
  rw [LL]
  convert signed_riccati hr'.ne' bal using 1 <;>
    congr 3 <;> (first | rfl | (apply Complex.ext <;> dsimp <;> ring) | ring)

/-- The complex derivative of the explicit frame v=(k+aq)/(r+iau)−(x−iy)
in either chirality. Here r,u,k,q,x,y are complex-valued extensions of the
six real coordinate functions; their six first derivatives are the separated
radial and angular equations, verified independently from the real potentials. -/
theorem principal_derivative {R U K Q X Y : ℂ→ℂ} {s z : ℂ} {a r u k q x y E e : ℝ}
    (hr : 0<r) (hR : DifferentiableAt ℝ R z) (hU : DifferentiableAt ℝ U z)
    (hK : DifferentiableAt ℝ K z) (hQ : DifferentiableAt ℝ Q z)
    (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z)
    (r0 : R z=r) (u0 : U z=u) (k0 : K z=k) (q0 : Q z=q) (x0 : X z=x) (y0 : Y z=y)
    (dr : d s R z=k/2) (du : d s U z= -I*q/2) (dk : d s K z=k*x)
    (dq : d s Q z= -I*(q*y)) (dx : d s X z=E/8-(x:ℂ)^2)
    (dy : d s Y z=I*(-(e:ℂ)/8+(y:ℂ)^2))
    (balance : (r^2+a^2*u^2)*(E-e)/8=2*(r*k*x-a^2*u*q*y)-(k^2-a^2*q^2)/2) :
    let Z:=fun t=>R t+I*((a:ℂ)*U t)
    let N:=fun t=>K t+(a:ℂ)*Q t
    let L:=fun t=>X t-I*Y t
    let V:=fun t=>N t/Z t-L t
    let b : ℂ:=⟨a*r*q/(r^2+a^2*u^2),-a*u*k/(r^2+a^2*u^2)⟩
    DifferentiableAt ℝ V z ∧ d s V z= -b*V z-(L z*V z+conj (L z)*conj (V z))/2 := by
  intro Z N L V b
  have hZ : DifferentiableAt ℝ Z z := hR.add ((differentiableAt_const _).mul ((differentiableAt_const _).mul hU))
  have hN : DifferentiableAt ℝ N z := hK.add ((differentiableAt_const _).mul hQ)
  have hL : DifferentiableAt ℝ L z := hX.sub ((differentiableAt_const _).mul hY)
  have nZ : Z z≠0 := fun h=>hr.ne' (by simpa [Z,r0,u0] using congrArg Complex.re h)
  have hV0 : DifferentiableAt ℝ (fun t=>N t/Z t) z := by
    simp only [div_eq_mul_inv]
    exact hN.mul (((hasDerivAt_inv nZ).differentiableAt.restrictScalars ℝ).comp z hZ)
  refine ⟨hV0.sub hL,?_⟩
  let j:=(E-e)/8-x^2+y^2
  have D0 : d s (fun _ : ℂ=>I) z=0 := by simp [d]
  have Da : d s (fun _ : ℂ=>(a:ℂ)) z=0 := by simp [d]
  have dZ : d s Z z=((k:ℂ)+a*q)/2 := by
    dsimp only [Z]
    simp (disch := first | assumption | fun_prop) only [d_add,d_mul,D0,Da,dr,du]
    ring_nf; simp [I_sq] <;> ring
  have dN : d s N z=(k:ℂ)*x-I*(a*q*y) := by
    dsimp only [N]
    simp (disch := first | assumption | fun_prop) only [d_add,d_mul,Da,dk,dq]
    ring
  have dL : d s L z=(j:ℂ) := by
    dsimp only [L,j]
    simp (disch := first | assumption | fun_prop) only [d_sub,d_mul,D0,dx,dy]
    push_cast
    ring_nf; simp [I_sq] <;> ring
  change d s (fun t=>N t/Z t-L t) z=_
  rw [d_sub s hV0 hL,div_d s hN hZ nZ,dN,dZ,dL]
  dsimp only [V,N,Z,L,b]
  rw [k0,q0,r0,u0,x0,y0]
  have B : (r^2+a^2*u^2)*(j+x^2-y^2)=2*(r*k*x-a^2*u*q*y)-(k^2-a^2*q^2)/2 := by
    dsimp [j];linear_combination balance
  have sc:=signed_closed hr B
  dsimp only at sc
  push_cast at sc
  convert sc using 1 <;> ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
