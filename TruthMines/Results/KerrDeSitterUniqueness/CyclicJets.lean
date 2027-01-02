module

public import TruthMines.Results.KerrDeSitterUniqueness.CyclicEinstein
import Mathlib.Tactic

/-! # Exact cyclic curvature equations

The following is the three-equation circular Ricci reduction in a
constant-modulus isothermal coordinate system. All of the polynomial
jets substituted into it are actual first and second derivatives. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

abbrev orbDD (a b : OrbitSlot) (f : OrbitPlane → ℝ) (p : OrbitPlane) :=
  orbD a (orbD b f) p

private theorem orbDD_mul {F H : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (p : OrbitPlane) (a b : OrbitSlot) :
    orbDD a b (fun z=>F z*H z) p =
      orbDD a b F p*H p + orbD b F p*orbD a H p +
        orbD a F p*orbD b H p + F p*orbDD a b H p := by
  have E : orbD b (fun z=>F z*H z) = fun z=>orbD b F z*H z+F z*orbD b H z :=
    funext (fun z=>orbD_mul hF hH z b)
  unfold orbDD
  rw [E,orbD_add ((orbD_smooth hF b).mul hH) (hF.mul (orbD_smooth hH b)),
    orbD_mul (orbD_smooth hF b) hH,orbD_mul hF (orbD_smooth hH b)]
  ring

private theorem orbDD_neg {F : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F)
    (p : OrbitPlane) (a b : OrbitSlot) :
    orbDD a b (fun z=>-F z) p = -orbDD a b F p := by
  have E : orbD b (fun z=>-F z) = fun z=>-orbD b F z :=
    funext (fun z=>orbD_neg hF z b)
  unfold orbDD
  rw [E,orbD_neg (orbD_smooth hF b)]

private theorem orbDD_sub {F H : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (p : OrbitPlane) (a b : OrbitSlot) :
    orbDD a b (fun z=>F z-H z) p = orbDD a b F p-orbDD a b H p := by
  have E : orbD b (fun z=>F z-H z) = fun z=>orbD b F z-orbD b H z :=
    funext (fun z=>orbD_sub hF hH z b)
  unfold orbDD
  rw [E,orbD_sub (orbD_smooth hF b) (orbD_smooth hH b)]

private theorem orbDD_sq {F : OrbitPlane → ℝ} (hF : ContDiff ℝ ∞ F)
    (p : OrbitPlane) (a b : OrbitSlot) :
    orbDD a b (fun z=>F z^2) p = 2*orbD a F p*orbD b F p+2*F p*orbDD a b F p := by
  rw [show (fun z=>F z^2)=(fun z=>F z*F z) from funext (fun z=>pow_two _),
    orbDD_mul hF hF]
  ring

private def ddGram (u v w : ℝ) (du dv dw : OrbitSlot → ℝ) (ddu ddv ddw : OrbitSlot → OrbitSlot → ℝ)
    (a b : OrbitSlot) : OrbitMatrix :=
  let x := 2 * dv a * dv b + 2*v*ddv a b
  let t := 2 * dw a * dw b + 2*w*ddw a b
  let z := 2 * du a * du b + 2*u*ddu a b
  Ernst.CircularNative.sym2 x
    (-(x*w+2*v*dv b*dw a+2*v*dv a*dw b+v^2*ddw a b))
    (x*w^2+2*v*dv b*(2*w*dw a)+2*v*dv a*(2*w*dw b)+v^2*t-z)

private theorem secondG (S : Space) (p : OrbitPlane) (a b : OrbitSlot) :
    secondBlock (G S) p a b =
      ddGram (S.U p) (S.V p) (S.drag p)
        (fun a=>orbD a S.U p) (fun a=>orbD a S.V p) (fun a=>orbD a S.drag p)
        (fun a b=>orbDD a b S.U p) (fun a b=>orbDD a b S.V p) (fun a b=>orbDD a b S.drag p) a b := by
  ext i j
  change orbDD a b (fun z=>G S z i j) p = _
  fin_cases i <;> fin_cases j
  · change orbDD a b (fun z=>S.V z^2) p = 2*orbD a S.V p*orbD b S.V p+2*S.V p*orbDD a b S.V p
    exact orbDD_sq (V_smooth S) p a b
  · change orbDD a b (fun z=>-(S.V z^2*S.drag z)) p = _
    rw [orbDD_neg (((V_smooth S).pow 2).mul S.drag_smooth),
      orbDD_mul ((V_smooth S).pow 2) S.drag_smooth,orbDD_sq (V_smooth S),
      orbD_pow (V_smooth S) 2,orbD_pow (V_smooth S) 2]
    change -_ = -_
    congr 1
    norm_num
  · change orbDD a b (fun z=>-(S.V z^2*S.drag z)) p = _
    rw [orbDD_neg (((V_smooth S).pow 2).mul S.drag_smooth),
      orbDD_mul ((V_smooth S).pow 2) S.drag_smooth,orbDD_sq (V_smooth S),
      orbD_pow (V_smooth S) 2,orbD_pow (V_smooth S) 2]
    change -_ = -_
    congr 1
    norm_num
  · change orbDD a b (fun z=>S.V z^2*S.drag z^2-S.U z^2) p = _
    rw [orbDD_sub (((V_smooth S).pow 2).mul (S.drag_smooth.pow 2)) ((U_smooth S).pow 2),
      orbDD_mul ((V_smooth S).pow 2) (S.drag_smooth.pow 2),orbDD_sq (V_smooth S),
      orbDD_sq S.drag_smooth,orbDD_sq (U_smooth S),
      orbD_pow (V_smooth S) 2,orbD_pow (V_smooth S) 2,
      orbD_pow S.drag_smooth 2,orbD_pow S.drag_smooth 2]
    dsimp only [ddGram,Ernst.CircularNative.sym2]
    change _ = (2*orbD a S.V p*orbD b S.V p+2*S.V p*orbDD a b S.V p)*S.drag p^2+
      2*S.V p*orbD b S.V p*(2*S.drag p*orbD a S.drag p)+
      2*S.V p*orbD a S.V p*(2*S.drag p*orbD b S.drag p)+
      S.V p^2*(2*orbD a S.drag p*orbD b S.drag p+2*S.drag p*orbDD a b S.drag p)-
      (2*orbD a S.U p*orbD b S.U p+2*S.U p*orbDD a b S.U p)
    norm_num

abbrev lap (μ : ℝ) (f : OrbitPlane → ℝ) (p : OrbitPlane) :=
  μ⁻¹^2*orbDD 0 0 f p+orbDD 1 1 f p

abbrev dot (μ : ℝ) (f g : OrbitPlane → ℝ) (p : OrbitPlane) :=
  μ⁻¹^2*orbD 0 f p*orbD 0 g p+orbD 1 f p*orbD 1 g p

private def cyclicJet (m E u v w : ℝ) (da du dv dw : OrbitSlot → ℝ)
    (ddu ddv ddw : OrbitSlot → OrbitSlot → ℝ) (i j : OrbitSlot) :=
  let iq := Ernst.CircularNative.sym2 (E⁻¹*m⁻¹^2) 0 E⁻¹
  let ig := Ernst.CircularNative.sym2 (v⁻¹^2-w^2*u⁻¹^2) (-(w*u⁻¹^2)) (-(u⁻¹^2))
  let dq := fun a=>Ernst.CircularNative.sym2 (2*E*m^2*da a) 0 (2*E*da a)
  let dG := fun a=>Ernst.CircularNative.sym2 (2*v*dv a)
    (-(2*v*dv a*w+v^2*dw a))
    (2*v*dv a*w^2+v^2*(2*w*dw a)-2*u*du a)
  let ddG := ddGram u v w du dv dw ddu ddv ddw
  ricCyclic iq ig dq dG ddG i j

set_option maxHeartbeats 800000 in
private theorem cyclicJet_eqs (m E u v w : ℝ) (da du dv dw : OrbitSlot → ℝ)
    (ddu ddv ddw : OrbitSlot → OrbitSlot → ℝ)
    (hm : m≠0) (hE : E≠0) (hu : u≠0) (hv : v≠0) :
    let R := cyclicJet m E u v w da du dv dw ddu ddv ddw
    let Δ := fun (D:OrbitSlot→OrbitSlot→ℝ)=>m⁻¹^2*D 0 0+D 1 1
    let dot := fun (D H:OrbitSlot→ℝ)=>m⁻¹^2*D 0*H 0+D 1*H 1
    R 0 0 = -(E⁻¹*v)*(Δ ddv+dot du dv/u+v^3/(2*u^2)*dot dw dw) ∧
    R 0 1+w*R 0 0 = E⁻¹*v^2/2*(Δ ddw+3*dot dv dw/v-dot du dw/u) ∧
    R 1 1+2*w*R 0 1+w^2*R 0 0 = E⁻¹*u*(Δ ddu+dot du dv/v-v^2/(2*u)*dot dw dw) := by
  dsimp only
  constructor
  · simp [cyclicJet,ddGram,ricCyclic,cyclicCoefficientRate,blockSymbol,Fintype.sum_sum_type,
      Fin.sum_univ_two,Matrix.mul_apply,Ernst.CircularNative.sym2]
    field_simp [hm,hE,hu,hv]
    ring
  constructor
  · simp [cyclicJet,ddGram,ricCyclic,cyclicCoefficientRate,blockSymbol,Fintype.sum_sum_type,
      Fin.sum_univ_two,Matrix.mul_apply,Ernst.CircularNative.sym2]
    field_simp [hm,hE,hu,hv]
    ring
  · simp [cyclicJet,ddGram,ricCyclic,cyclicCoefficientRate,blockSymbol,Fintype.sum_sum_type,
      Fin.sum_univ_two,Matrix.mul_apply,Ernst.CircularNative.sym2]
    field_simp [hm,hE,hu,hv]
    ring

theorem cyclic_reduced (S : Space) {p : OrbitPlane} (hp : p∈Exterior) :
    lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+
      (S.V p)^3/(2*(S.U p)^2)*dot S.μ S.drag S.drag p+
      S.Λ*Real.exp (2*S.a p)*S.V p=0 ∧
    lap S.μ S.drag p+3*dot S.μ S.V S.drag p/S.V p-dot S.μ S.U S.drag p/S.U p=0 ∧
    lap S.μ S.U p+dot S.μ S.U S.V p/S.V p-
      (S.V p)^2/(2*S.U p)*dot S.μ S.drag S.drag p+
      S.Λ*Real.exp (2*S.a p)*S.U p=0 := by
  let R := cyclicJet S.μ (Real.exp (2*S.a p)) (S.U p) (S.V p) (S.drag p)
    (fun a=>orbD a S.a p) (fun a=>orbD a S.U p) (fun a=>orbD a S.V p)
    (fun a=>orbD a S.drag p) (fun a b=>orbDD a b S.U p)
    (fun a b=>orbDD a b S.V p) (fun a b=>orbDD a b S.drag p)
  have E(i j : OrbitSlot) : R i j=S.Λ*G S p i j := by
    unfold R cyclicJet
    rw [←Q_inv S p,←G_inv S hp,←funext (firstQ S p),←funext (firstG S p),
      ←funext (fun a=>funext (secondG S p a))]
    exact cyclic_einstein S hp i j
  have R00 : R 0 0=S.Λ*S.V p^2 := E 0 0
  have R01 : R 0 1=S.Λ*(-(S.V p^2*S.drag p)) := E 0 1
  have R11 : R 1 1=S.Λ*(S.V p^2*S.drag p^2-S.U p^2) := E 1 1
  obtain ⟨eqV,eqw,eqU⟩ := cyclicJet_eqs S.μ (Real.exp (2*S.a p))
    (S.U p) (S.V p) (S.drag p)
    (fun a=>orbD a S.a p) (fun a=>orbD a S.U p) (fun a=>orbD a S.V p)
    (fun a=>orbD a S.drag p) (fun a b=>orbDD a b S.U p)
    (fun a b=>orbDD a b S.V p) (fun a b=>orbDD a b S.drag p)
    S.μ_pos.ne' (Real.exp_pos _).ne' (U_pos S hp).ne' (V_pos S hp).ne'
  change R 0 0 = -((Real.exp (2*S.a p))⁻¹*S.V p)*(
    lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+
    S.V p^3/(2*S.U p^2)*dot S.μ S.drag S.drag p) at eqV
  rw [neg_mul] at eqV
  have eqV' : R 0 0 = -(Real.exp (2*S.a p))⁻¹*S.V p*(
    lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+
    S.V p^3/(2*S.U p^2)*dot S.μ S.drag S.drag p) := by
    rw [eqV]
    ring
  change R 0 1+S.drag p*R 0 0 = (Real.exp (2*S.a p))⁻¹*S.V p^2/2*(
    lap S.μ S.drag p+3*dot S.μ S.V S.drag p/S.V p-dot S.μ S.U S.drag p/S.U p) at eqw
  change R 1 1+2*S.drag p*R 0 1+S.drag p^2*R 0 0 =
    (Real.exp (2*S.a p))⁻¹*S.U p*(
      lap S.μ S.U p+dot S.μ S.U S.V p/S.V p-
      S.V p^2/(2*S.U p)*dot S.μ S.drag S.drag p) at eqU
  rw [R00] at eqV
  rw [R00] at eqV'
  rw [R00,R01] at eqw
  rw [R00,R01,R11] at eqU
  have zv : -(Real.exp (2*S.a p))⁻¹*S.V p≠0 := mul_ne_zero
    (neg_ne_zero.mpr (inv_ne_zero (Real.exp_pos _).ne')) (V_pos S hp).ne'
  have zw : (Real.exp (2*S.a p))⁻¹*S.V p^2/2≠0 := div_ne_zero
    (mul_ne_zero (inv_ne_zero (Real.exp_pos _).ne') (pow_ne_zero _ (V_pos S hp).ne')) (by norm_num)
  have zu : (Real.exp (2*S.a p))⁻¹*S.U p≠0 :=
    mul_ne_zero (inv_ne_zero (Real.exp_pos _).ne') (U_pos S hp).ne'
  refine ⟨?_,?_,?_⟩
  · apply (mul_eq_zero.mp (show -(Real.exp (2*S.a p))⁻¹*S.V p*(
        lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+
        S.V p^3/(2*S.U p^2)*dot S.μ S.drag S.drag p+
        S.Λ*Real.exp (2*S.a p)*S.V p)=0 from ?_)).resolve_left zv
    rw [mul_add]
    have C : -(Real.exp (2*S.a p))⁻¹*S.V p*(S.Λ*Real.exp (2*S.a p)*S.V p)=
        -(S.Λ*S.V p^2) := by field_simp
    rw [C,←eqV']
    ring
  · apply (mul_eq_zero.mp (show (Real.exp (2*S.a p))⁻¹*S.V p^2/2*(
        lap S.μ S.drag p+3*dot S.μ S.V S.drag p/S.V p-
        dot S.μ S.U S.drag p/S.U p)=0 from ?_)).resolve_left zw
    rw [←eqw];ring
  · apply (mul_eq_zero.mp (show (Real.exp (2*S.a p))⁻¹*S.U p*(
        lap S.μ S.U p+dot S.μ S.U S.V p/S.V p-
        S.V p^2/(2*S.U p)*dot S.μ S.drag S.drag p+
        S.Λ*Real.exp (2*S.a p)*S.U p)=0 from ?_)).resolve_left zu
    rw [mul_add]
    have C : (Real.exp (2*S.a p))⁻¹*S.U p*(S.Λ*Real.exp (2*S.a p)*S.U p)=
        S.Λ*S.U p^2 := by field_simp
    rw [C,←eqU]
    ring

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
