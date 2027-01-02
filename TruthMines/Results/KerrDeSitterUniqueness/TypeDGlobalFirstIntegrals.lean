module

public import TruthMines.Results.KerrDeSitterUniqueness.TypeDFirstIntegrals
public import TruthMines.Results.KerrDeSitterUniqueness.ChiralQuotientCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic

/-! # A genuine global principal potential and constant coefficients

Cubed transport ratios are single-valued. A nonzero coefficient
constructs the root globally, avoiding any implicit logarithm
branch. The zero-coefficient case is included separately. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)

private theorem exteriorOpen:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
private theorem exteriorConvex:Convex ℝ Exterior:=(convex_Ioo _ _).prod (convex_Ioo _ _)
private def midpoint:OrbitPlane:=(Real.pi/2,Real.pi/2)
private theorem midpoint_in:midpoint∈Exterior:=
  ⟨⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩,⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩

private theorem E_diff (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    ComplexDiffAt (E S P) p:=
  ⟨(T.E2.1.contDiffAt (exteriorOpen.mem_nhds hp)).differentiableAt (by decide),
    (T.E2.2.contDiffAt (exteriorOpen.mem_nhds hp)).differentiableAt (by decide)⟩

private theorem cube_const (T:Transport S P)(ne:∀p∈Exterior,E S P p≠0)
    (b:OrbitPlane→ℂ)(bd:∀p∈Exterior,ComplexDiffAt b p)
    (bz:∀p∈Exterior,dzConformal S.μ b p= -G S P p/2*b p)
    (bb:∀p∈Exterior,dbarConformal S.μ b p= -F S P p/2*b p):
    ∃k:ℂ,∀p∈Exterior,b p^3=k*E S P p:=by
  let b3:=fun p=>b p^3
  have hmul:b3=fun p=>b p*b p*b p:=by funext p;unfold b3;ring
  have d3(p:OrbitPlane)(hp:p∈Exterior):ComplexDiffAt b3 p:=by
    rw [hmul]
    exact ((bd p hp).mul (bd p hp)).mul (bd p hp)
  have HZ(p:OrbitPlane)(hp:p∈Exterior):dzConformal S.μ b3 p=-(3/2:ℂ)*G S P p*b3 p:=by
    rw [hmul,dzConformal_mul S.μ ((bd p hp).mul (bd p hp)) (bd p hp),
      dzConformal_mul S.μ (bd p hp) (bd p hp),bz p hp]
    ring
  have HB(p:OrbitPlane)(hp:p∈Exterior):dbarConformal S.μ b3 p=-(3/2:ℂ)*F S P p*b3 p:=by
    rw [hmul,dbarConformal_mul S.μ ((bd p hp).mul (bd p hp)) (bd p hp),
      dbarConformal_mul S.μ (bd p hp) (bd p hp),bb p hp]
    ring
  have ez(p:OrbitPlane)(hp:p∈Exterior):dzConformal S.μ (E S P) p=-(3/2:ℂ)*G S P p*E S P p:=by
    rw [T.Ez p hp];ring
  have eb(p:OrbitPlane)(hp:p∈Exterior):dbarConformal S.μ (E S P) p=-(3/2:ℂ)*F S P p*E S P p:=by
    rw [T.Eb p hp];ring
  have eq:=chiral_ratio_const exteriorConvex exteriorOpen S.μ_pos.ne' d3 (E_diff S P T) ne HZ ez HB eb
  refine ⟨b3 midpoint/E S P midpoint,?_⟩
  intro p hp
  exact (div_eq_iff (ne p hp)).mp (eq p hp midpoint midpoint_in)

theorem constant_cubes (T:Transport S P)(hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam):
    ∃kT kP:ℂ,∀p∈Exterior,BT S P p^3=kT*E S P p ∧ BP S P p^3=kP*E S P p:=by
  have ne(p:OrbitPlane)(hp:p∈Exterior):E S P p≠0:=(hD p hp).2.2.2.2.1
  obtain ⟨kT,hkT⟩:=cube_const S P T ne (BT S P)
    (fun p hp=>(transport_factors S P T p hp).2.2.1)
    (fun p hp=>(transport_factors S P T p hp).1.1)
    (fun p hp=>(transport_factors S P T p hp).1.2)
  obtain ⟨kP,hkP⟩:=cube_const S P T ne (BP S P)
    (fun p hp=>(transport_factors S P T p hp).2.2.2.2)
    (fun p hp=>(angular_factor_transport S P T p hp).1)
    (fun p hp=>(angular_factor_transport S P T p hp).2)
  exact ⟨kT,kP,fun p hp=>⟨hkT p hp,hkP p hp⟩⟩

private theorem factor_zero_implies_chiral_zero
    (p:OrbitPlane)(hp:p∈Exterior)(b0:BT S P p=0)(c0:BP S P p=0):
    F S P p=0∧G S P p=0:=by
  have Bv:BV S P p=0:=by
    unfold BP at c0
    rwa [b0,mul_zero,sub_zero] at c0
  have time0:timePref S p≠0:=Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos _) (mul_pos (by norm_num) (U_pos S hp))).ne'
  have axial0:axialPref S p≠0:=Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos _) (mul_pos (by norm_num) (V_pos S hp))).ne'
  unfold BT at b0
  unfold BV at Bv
  have x:xp S P p*F S P p+xm S P p*G S P p=0:=(mul_eq_zero.mp b0).resolve_left time0
  have y:xp S P p*F S P p-xm S P p*G S P p=0:=(mul_eq_zero.mp Bv).resolve_left axial0
  have X:xp S P p*F S P p=0:=by linear_combination (x+y)/2
  have Y:xm S P p*G S P p=0:=by linear_combination (x-y)/2
  exact ⟨(mul_eq_zero.mp X).resolve_left (xp_nonzero S P p),
    (mul_eq_zero.mp Y).resolve_left (by rw [xm_eq_inv];exact inv_ne_zero (xp_nonzero S P p))⟩

/-- The actual principal-root field is global on the open orbit
rectangle and has constant scaled type-D factors. No choice of a
pointwise multivalued root or a nonempty hypothesis is made. -/
structure PrincipalPotential where
  phi : OrbitPlane→ℂ
  cT : ℂ
  cP : ℂ
  diff : ∀p∈Exterior,ComplexDiffAt phi p
  cube : ∀p∈Exterior,phi p^3*E S P p=1
  time : ∀p∈Exterior,phi p*BT S P p=cT
  axial : ∀p∈Exterior,phi p*BP S P p=cP
  dz : ∀p∈Exterior,dzConformal S.μ phi p=G S P p/2*phi p
  dbar : ∀p∈Exterior,dbarConformal S.μ phi p=F S P p/2*phi p

private theorem root_from_nonzero_factor (T:Transport S P){b d:OrbitPlane→ℂ}{k:ℂ}(k0:k≠0)
    (bk:∀p∈Exterior,b p^3=k*E S P p)(E0:∀p∈Exterior,E S P p≠0)
    (bd:∀p∈Exterior,ComplexDiffAt b p)(dd:∀p∈Exterior,ComplexDiffAt d p)
    (bz:∀p∈Exterior,dzConformal S.μ b p= -G S P p/2*b p)
    (dz:∀p∈Exterior,dzConformal S.μ d p= -G S P p/2*d p)
    (bb:∀p∈Exterior,dbarConformal S.μ b p= -F S P p/2*b p)
    (db:∀p∈Exterior,dbarConformal S.μ d p= -F S P p/2*d p):
    ∃(phi:OrbitPlane→ℂ)(c c':ℂ),
      (∀p∈Exterior,ComplexDiffAt phi p)∧
      (∀p∈Exterior,phi p^3*E S P p=1)∧
      (∀p∈Exterior,phi p*b p=c)∧(∀p∈Exterior,phi p*d p=c')∧
      (∀p∈Exterior,dzConformal S.μ phi p=G S P p/2*phi p)∧
      (∀p∈Exterior,dbarConformal S.μ phi p=F S P p/2*phi p):=by
  have b0(p:OrbitPlane)(hp:p∈Exterior):b p≠0:=by
    intro e
    have h:=bk p hp
    rw [e,zero_pow (by decide: (3:ℕ)≠0)] at h
    exact (mul_ne_zero k0 (E0 p hp)) h.symm
  let c:ℂ:=k^((3:ℂ)⁻¹)
  have hc:c^3=k:=Complex.cpow_nat_inv_pow k (n:=3) (by decide)
  let phi:=fun p=>c*(b p)⁻¹
  have ratio:=chiral_ratio_const exteriorConvex exteriorOpen S.μ_pos.ne' dd bd b0 dz bz db bb
  refine ⟨phi,c,c*(d midpoint/b midpoint),?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    exact (ComplexDiffAt.const c p).mul ((bd p hp).inv_complex (b0 p hp))
  · intro p hp
    unfold phi
    rw [mul_pow,hc,inv_pow,bk p hp,mul_inv]
    field_simp [k0,E0 p hp]
  · intro p hp
    unfold phi
    rw [mul_assoc,inv_mul_cancel₀ (b0 p hp),mul_one]
  · intro p hp
    unfold phi
    have e:=ratio p hp midpoint midpoint_in
    rw [div_eq_mul_inv] at e
    rw [mul_assoc,mul_comm (b p)⁻¹ (d p),e]
  · intro p hp
    have hn:∀ᶠ q in 𝓝 p,b q≠0:=by
      filter_upwards [exteriorOpen.mem_nhds hp] with q hq using b0 q hq
    unfold phi
    rw [dzConformal_const_mul S.μ c ((bd p hp).inv_complex (b0 p hp)),
      dz_inv_complex (bd p hp) hn,bz p hp]
    field_simp [b0 p hp] <;> ring
  · intro p hp
    have hn:∀ᶠ q in 𝓝 p,b q≠0:=by
      filter_upwards [exteriorOpen.mem_nhds hp] with q hq using b0 q hq
    unfold phi
    rw [dbarConformal_const_mul S.μ c ((bd p hp).inv_complex (b0 p hp)),
      dbar_inv_complex (bd p hp) hn,bb p hp]
    field_simp [b0 p hp] <;> ring

theorem principalPotential_exists (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam):
    Nonempty (PrincipalPotential S P):=by
  let T:=transport S P hD
  have E0(p:OrbitPlane)(hp:p∈Exterior):E S P p≠0:=(hD p hp).2.2.2.2.1
  obtain ⟨kT,kP,eq⟩:=constant_cubes S P T hD
  have bd(p:OrbitPlane)(hp:p∈Exterior):ComplexDiffAt (BT S P) p:=
    (transport_factors S P T p hp).2.2.1
  have dd(p:OrbitPlane)(hp:p∈Exterior):ComplexDiffAt (BP S P) p:=
    (transport_factors S P T p hp).2.2.2.2
  have bz(p:OrbitPlane)(hp:p∈Exterior):dzConformal S.μ (BT S P) p= -G S P p/2*BT S P p:=
    (transport_factors S P T p hp).1.1
  have dz(p:OrbitPlane)(hp:p∈Exterior):dzConformal S.μ (BP S P) p= -G S P p/2*BP S P p:=
    (angular_factor_transport S P T p hp).1
  have bb(p:OrbitPlane)(hp:p∈Exterior):dbarConformal S.μ (BT S P) p= -F S P p/2*BT S P p:=
    (transport_factors S P T p hp).1.2
  have db(p:OrbitPlane)(hp:p∈Exterior):dbarConformal S.μ (BP S P) p= -F S P p/2*BP S P p:=
    (angular_factor_transport S P T p hp).2
  by_cases hT:kT=0
  · by_cases hP:kP=0
    · have b0(p:OrbitPlane)(hp:p∈Exterior):BT S P p=0:=by
        have z:BT S P p^3=0:=by simpa [hT] using (eq p hp).1
        by_contra h
        exact (pow_ne_zero 3 h) z
      have d0(p:OrbitPlane)(hp:p∈Exterior):BP S P p=0:=by
        have z:BP S P p^3=0:=by simpa [hP] using (eq p hp).2
        by_contra h
        exact (pow_ne_zero 3 h) z
      have fg(p:OrbitPlane)(hp:p∈Exterior):F S P p=0∧G S P p=0:=
        factor_zero_implies_chiral_zero S P p hp (b0 p hp) (d0 p hp)
      have Ez(p:OrbitPlane)(hp:p∈Exterior):dzConformal S.μ (E S P) p=0:=by
        rw [T.Ez p hp,(fg p hp).2,mul_zero]
      have Eb(p:OrbitPlane)(hp:p∈Exterior):dbarConformal S.μ (E S P) p=0:=by
        rw [T.Eb p hp,(fg p hp).1,mul_zero]
      have Eeq:=chiral_const_on exteriorConvex exteriorOpen S.μ_pos.ne' (E_diff S P T) Ez Eb
      let phi:ℂ:=(E S P midpoint)⁻¹^((3:ℂ)⁻¹)
      have phi3:phi^3=(E S P midpoint)⁻¹:=Complex.cpow_nat_inv_pow _ (n:=3) (by decide)
      refine ⟨⟨fun _=>phi,0,0,fun p _=>ComplexDiffAt.const phi p,?_,?_,?_,?_,?_⟩⟩
      · intro p hp
        rw [phi3,Eeq p hp midpoint midpoint_in,inv_mul_cancel₀ (E0 midpoint midpoint_in)]
      · intro p hp
        rw [b0 p hp,mul_zero]
      · intro p hp
        rw [d0 p hp,mul_zero]
      · intro p hp
        rw [dzConformal_const,(fg p hp).2,zero_div,zero_mul]
      · intro p hp
        rw [dbarConformal_const,(fg p hp).1,zero_div,zero_mul]
    · obtain ⟨phi,cP,cT,diff,cube,axial,time,z,b⟩:=
        root_from_nonzero_factor S P T hP (fun p hp=>(eq p hp).2) E0 dd bd dz bz db bb
      exact ⟨⟨phi,cT,cP,diff,cube,time,axial,z,b⟩⟩
  · obtain ⟨phi,cT,cP,diff,cube,time,axial,z,b⟩:=
      root_from_nonzero_factor S P T hT (fun p hp=>(eq p hp).1) E0 bd dd bz dz bb db
    exact ⟨⟨phi,cT,cP,diff,cube,time,axial,z,b⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
