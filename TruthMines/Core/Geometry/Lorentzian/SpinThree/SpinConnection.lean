/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.SpinThree.DirectionalCalculus
public import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The untwisted quaternion spin connection on the actual spatial
orthonormal frame, its curvature, and the metric connection law. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators
namespace TruthMines.Core.Geometry.Lorentzian.SpinThree

/-- Quaternion multiplication is smooth in the real vector-space model.
The instance is scoped to the spatial spin representation. -/
scoped instance : ContMDiffMul 𝓘(ℝ,Spinor) ∞ Spinor where
  toIsManifold := inferInstance
  contMDiff_mul := by
    rw [contMDiff_iff]
    refine ⟨continuous_mul,fun x y => ?_⟩
    simp only [mfld_simps]
    rw [contDiffOn_univ]
    exact contDiff_mul

/-- The three Clifford generators in the oriented spin representation. -/
def cliff (i : Fin 3) : Spinor :=
  cliffordRepresentation (CliffordAlgebra.ι spatialQuadratic (Pi.single i 1))

theorem cliff_symbol (i : Fin 3) : cliff i = symbol (Pi.single i 1) :=
  cliffordRepresentation_ι _

theorem cliff_eq (i : Fin 3) : cliff i =
    ![(⟨0,1,0,0⟩ : Spinor), (⟨0,0,1,0⟩ : Spinor), (⟨0,0,0,1⟩ : Spinor)] i := by
  fin_cases i <;> ext <;> simp [cliff_symbol,symbol,Pi.single_apply]

/-- Linear Clifford symbol in the three orthonormal generators. -/
theorem symbol_component_sum (v : Triple) : symbol v = ∑ i, v i • cliff i := by
  ext <;> simp [Fin.sum_univ_three,cliff_eq,symbol]

theorem spinLift_expand (v : Triple) :
    spinLift v = (v 0 / 2) • cliff 0 + (v 1 / 2) • cliff 1 + (v 2 / 2) • cliff 2 := by
  ext <;> simp [spinLift, symbol, cliff_eq] <;> ring

theorem cliff_skew (i : Fin 3) (u v : Spinor) :
    ⟪cliff i * u,v⟫ = -⟪u,cliff i * v⟫ :=
  by simpa only [cliff_symbol] using symbol_skew (Pi.single i 1) u v

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "SmoothSpin" f => ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ f
local notation "SmoothReal" f => ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f
theorem spinor_smooth_add (f g : M → Spinor) (hf : SmoothSpin f) (hg : SmoothSpin g) :
    SmoothSpin (fun q => f q + g q) := by
  change SmoothSpin (f+g)
  exact hf.add hg

theorem spinor_smooth_mul (f g : M → Spinor) (hf : SmoothSpin f) (hg : SmoothSpin g) :
    SmoothSpin (fun q => f q * g q) := by
  change SmoothSpin (f*g)
  exact hf.mul hg

namespace FramedGeometry
variable (A : FramedGeometry E M)

theorem along_smooth (X : Field) (hX : CMDiff ∞ (T% X)) (j : Fin 3) :
    CMDiff ∞ (T% (CurvatureOperator.along A.cov X (A.frame j))) := by
  have h := (A.smooth Set.univ isOpen_univ).contMDiff (σ := A.frame j)
    (A.frame_smooth j).contMDiffOn
  exact (contMDiffOn_univ.mp h).clm_bundle_apply hX

theorem pairField_smooth (X Y : Field) (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) : SmoothReal (A.g.pairField X Y) := by
  intro p
  have h : ContMDiffAt I₀ (ModelWithCorners.prod I₀ 𝓘(ℝ,ℝ)) ∞
      (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (A.g.form q (X q) (Y q))) p :=
    (A.g.smooth_form p).clm_bundle_apply₂ (hX p) (hY p)
  exact (Bundle.contMDiffAt_section p).mp h

theorem component_smooth (Y : Field) (hY : CMDiff ∞ (T% Y)) (i : Fin 3) :
    SmoothReal (fun p => A.component p (Y p) i) :=
  A.pairField_smooth Y (A.frame i) hY (A.frame_smooth i)

theorem gamma_smooth (X : Field) (hX : CMDiff ∞ (T% X)) (i j : Fin 3) :
    SmoothReal (fun p => A.gamma p (X p) i j) :=
  A.component_smooth (CurvatureOperator.along A.cov X (A.frame j)) (A.along_smooth X hX j) i

def spinRate (X : Field) (p : M) : Spinor := spinLift (A.omega p (X p))

theorem spinRate_smooth (X : Field) (hX : CMDiff ∞ (T% X)) : SmoothSpin (A.spinRate X) := by
  have sm (i j : Fin 3) (c : Spinor) :
      SmoothSpin (fun p => (A.gamma p (X p) i j / 2) • c) :=
    ((A.gamma_smooth X hX i j).div_const 2).smul contMDiff_const
  have he : A.spinRate X = fun q => (A.gamma q (X q) 2 1 / 2) • cliff 0 +
       (A.gamma q (X q) 0 2 / 2) • cliff 1 + (A.gamma q (X q) 1 0 / 2) • cliff 2 := by
    funext q
    simp [spinRate,spinLift_expand,omega]
  rw [he]
  exact spinor_smooth_add _ _ (spinor_smooth_add _ _ (sm 2 1 (cliff 0)) (sm 0 2 (cliff 1))) (sm 1 0 (cliff 2))

/-- The connection is the lift of the actual axial Levi-Civita rotation
form, plus ordinary differentiation in this spin trivialization. -/
def spinAlong (X : Field) (ψ : M → Spinor) (p : M) : Spinor :=
  dir X ψ p + A.spinRate X p * ψ p

theorem spinAlong_smooth (X : Field) (hX : CMDiff ∞ (T% X))
    (ψ : M → Spinor) (hψ : SmoothSpin ψ) : SmoothSpin (A.spinAlong X ψ) :=
  (dir_smooth X hX ψ hψ).add ((A.spinRate_smooth X hX).mul hψ)

def spinAt (p : M) (v : TangentSpace I₀ p) (ψ : M → Spinor) : Spinor :=
  mvfderiv I₀ ψ p v + spinLift (A.omega p v) * ψ p

theorem spinAlong_eq (X : Field) (ψ : M → Spinor) (p : M) :
    A.spinAlong X ψ p = A.spinAt p (X p) ψ := rfl

theorem spinAt_add (p : M) (v w : TangentSpace I₀ p) (ψ : M → Spinor) :
    A.spinAt p (v+w) ψ = A.spinAt p v ψ + A.spinAt p w ψ := by
  have g (i j : Fin 3) : A.gamma p (v+w) i j = A.gamma p v i j + A.gamma p w i j := by
    simp [gamma,component,map_add,add_apply]
  simp only [spinAt,map_add]
  have h : spinLift (A.omega p (v+w)) = spinLift (A.omega p v) + spinLift (A.omega p w) := by
    simp [spinLift_expand,omega,g,add_div,add_smul]
    abel
  rw [h,add_mul]
  abel

theorem spinAt_smul (p : M) (r : ℝ) (v : TangentSpace I₀ p) (ψ : M → Spinor) :
    A.spinAt p (r • v) ψ = r • A.spinAt p v ψ := by
  have g (i j : Fin 3) : A.gamma p (r • v) i j = r * A.gamma p v i j := by
    simp [gamma,component,map_smul,smul_apply]
  have h : spinLift (A.omega p (r • v)) = r • spinLift (A.omega p v) := by
    simp [spinLift_expand,omega,g,mul_div_assoc,smul_smul,smul_add]
  simp [spinAt,map_smul,h,smul_mul_assoc,smul_add]

theorem spinAt_sub (p : M) (v w : TangentSpace I₀ p) (ψ : M → Spinor) :
    A.spinAt p (v-w) ψ = A.spinAt p v ψ - A.spinAt p w ψ := by
  rw [sub_eq_add_neg,A.spinAt_add,← neg_one_smul ℝ w,A.spinAt_smul]
  simp [sub_eq_add_neg]

theorem spinAt_frame_components (p : M) (v : TangentSpace I₀ p) (ψ : M → Spinor) :
    A.spinAt p v ψ =
      ∑ i, A.component p v i • A.spinAlong (A.frame i) ψ p := by
  calc
    _ = A.spinAt p (∑ i, A.component p v i • A.frame i p) ψ := by rw [A.sum_component]
    _ = _ := by
      rw [Fin.sum_univ_three,A.spinAt_add,A.spinAt_add]
      simp [A.spinAt_smul,Fin.sum_univ_three,spinAlong_eq]

theorem spinAlong_add (X : Field) (ψ φ : M → Spinor)
    (hψ : SmoothSpin ψ) (hφ : SmoothSpin φ) (p : M) :
    A.spinAlong X (fun q => ψ q + φ q) p = A.spinAlong X ψ p + A.spinAlong X φ p := by
  rw [spinAlong,dir_add X ψ φ hψ hφ,spinAlong,spinAlong,mul_add]
  abel

theorem spinAlong_inner (X : Field) (ψ φ : M → Spinor)
    (hψ : SmoothSpin ψ) (hφ : SmoothSpin φ) (p : M) :
    dir X (fun q => ⟪ψ q,φ q⟫) p =
      ⟪A.spinAlong X ψ p,φ p⟫ + ⟪ψ p,A.spinAlong X φ p⟫ := by
  rw [dir_inner X ψ φ hψ hφ]
  simp only [spinAlong,inner_add_left,inner_add_right,spinRate,spinLift_skew]
  ring

/-- Clifford compatibility in the moving frame, as the commutator
of the actual spin generator with each constant Clifford generator. -/
theorem spinRate_cliff (X : Field) (p : M) (j : Fin 3) :
    A.spinRate X p * cliff j - cliff j * A.spinRate X p =
      ∑ i, A.gamma p (X p) i j • cliff i := by
  rw [spinRate,cliff_symbol,spinLift_symbol_comm]
  have hv (i : Fin 3) : crossProduct (A.omega p (X p)) (Pi.single j 1) i = A.gamma p (X p) i j := by
    rw [← A.gamma_mulVec]
    simp [Pi.single_apply]
  ext <;> simp [symbol,hv,Fin.sum_univ_three,cliff_eq] <;> ring

theorem spinAlong_cliff (X : Field) (j : Fin 3) (ψ : M → Spinor)
    (hψ : SmoothSpin ψ) (p : M) :
    A.spinAlong X (fun q => cliff j * ψ q) p =
      cliff j * A.spinAlong X ψ p +
      (∑ i, A.gamma p (X p) i j • cliff i) * ψ p := by
  rw [spinAlong,dir_mul X (fun _ => cliff j) ψ contMDiff_const hψ,dir_const]
  simp only [zero_mul,add_zero,spinAlong,← A.spinRate_cliff]
  noncomm_ring

/-- Clifford multiplication by a genuine vector field, using the spatial
metric frame to identify its components. -/
def cliffordField (Y : Field) (p : M) : Spinor := symbol (A.component p (Y p))

theorem cliffordField_smooth (Y : Field) (hY : CMDiff ∞ (T% Y)) :
    SmoothSpin (A.cliffordField Y) := by
  have h (i : Fin 3) : SmoothSpin (fun p => A.component p (Y p) i • cliff i) :=
    (A.component_smooth Y hY i).smul contMDiff_const
  have he : A.cliffordField Y = fun p => ∑ i, A.component p (Y p) i • cliff i :=
    funext fun p => symbol_component_sum _
  rw [he]
  simp only [Fin.sum_univ_three]
  exact spinor_smooth_add _ _ (spinor_smooth_add _ _ (h 0) (h 1)) (h 2)

/-- Differentiate real frame coordinates by the actual metric product rule. -/
theorem dir_component (X Y : Field) (hY : CMDiff ∞ (T% Y)) (p : M) (i : Fin 3) :
    dir X (fun q => A.component q (Y q) i) p =
      A.component p (A.cov Y p (X p)) i +
        ∑ j, A.gamma p (X p) j i * A.component p (Y p) j := by
  have hi : MDiffAt (T% (A.frame i)) p := (A.frame_smooth i p).mdifferentiableAt (by simp)
  have h := A.compatible p Y (A.frame i) ((hY p).mdifferentiableAt (by simp)) hi (X p)
  change dir X (A.g.pairField Y (A.frame i)) p = _
  refine h.trans ?_
  change _ + A.g.form p (A.cov (A.frame i) p (X p)) (Y p) = _
  rw [A.metric_components p (A.cov (A.frame i) p (X p)) (Y p)]
  rfl

private theorem dir_cliffordField (X Y : Field) (hY : CMDiff ∞ (T% Y)) (p : M) :
    dir X (A.cliffordField Y) p =
      ∑ i, dir X (fun q => A.component q (Y q) i) p • cliff i := by
  have sm (i : Fin 3) : SmoothSpin (fun q => A.component q (Y q) i • cliff i) :=
    (A.component_smooth Y hY i).smul contMDiff_const
  have he : A.cliffordField Y =
      fun q => A.component q (Y q) 0 • cliff 0 + A.component q (Y q) 1 • cliff 1 +
        A.component q (Y q) 2 • cliff 2 := by
    funext q
    rw [cliffordField,symbol_component_sum,Fin.sum_univ_three]
  rw [he,dir_add X _ _ (spinor_smooth_add _ _ (sm 0) (sm 1)) (sm 2),dir_add X _ _ (sm 0) (sm 1)]
  simp only [dir_smul _ _ _ (A.component_smooth Y hY _) contMDiff_const,dir_const,
    smul_zero,zero_add,Fin.sum_univ_three]

/-- Differential of the genuine Clifford symbol, with the connection
commutator. This is the Clifford-module compatibility identity. -/
theorem cliffordField_rate (X Y : Field) (hY : CMDiff ∞ (T% Y)) (p : M) :
    dir X (A.cliffordField Y) p +
      (A.spinRate X p * A.cliffordField Y p - A.cliffordField Y p * A.spinRate X p) =
      symbol (A.component p (A.cov Y p (X p))) := by
  have sk (i j : Fin 3) := A.gamma_skew p (X p) i j
  have g00 : A.gamma p (X p) 0 0 = 0 := by linarith [sk 0 0]
  have g11 : A.gamma p (X p) 1 1 = 0 := by linarith [sk 1 1]
  have g22 : A.gamma p (X p) 2 2 = 0 := by linarith [sk 2 2]
  have g01 := sk 0 1
  have g12 := sk 1 2
  have g20 := sk 2 0
  rw [A.dir_cliffordField X Y hY]
  simp only [A.dir_component X Y hY]
  ext <;> simp [cliffordField,spinRate,spinLift,omega,symbol,cliff_eq,Fin.sum_univ_three,
    g00,g11,g22,g01,g12,g20] <;> ring

/-- The actual Levi-Civita spin connection satisfies the Clifford Leibniz
rule for every smooth tangent field, not only for constant frame
generators. -/
theorem spinAlong_cliffordField (X Y : Field) (hY : CMDiff ∞ (T% Y))
    (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    A.spinAlong X (fun q => A.cliffordField Y q * ψ q) p =
      symbol (A.component p (A.cov Y p (X p))) * ψ p +
        A.cliffordField Y p * A.spinAlong X ψ p := by
  rw [spinAlong,dir_mul _ _ _ (A.cliffordField_smooth Y hY) hψ,spinAlong,
    ← A.cliffordField_rate X Y hY p]
  noncomm_ring

/-- The derivative of the lifted connection is the lift of the component
derivative. This is the linearity of the actual spin representation, with
the one-half coefficient fixed by Clifford compatibility. -/
private theorem dir_spinRate (X Y : Field) (hY : CMDiff ∞ (T% Y)) (p : M) :
    dir X (A.spinRate Y) p =
      spinLift (fun i => dir X (fun q => A.omega q (Y q) i) p) := by
  have sm (i j : Fin 3) (c : Spinor) :
      SmoothSpin (fun q => (A.gamma q (Y q) i j / 2) • c) :=
    ((A.gamma_smooth Y hY i j).div_const 2).smul contMDiff_const
  have hd (i j : Fin 3) (c : Spinor) :
      dir X (fun q => (A.gamma q (Y q) i j / 2) • c) p =
        (dir X (fun q => A.gamma q (Y q) i j) p / 2) • c := by
    rw [dir_smul X _ _ ((A.gamma_smooth Y hY i j).div_const 2) contMDiff_const,dir_const]
    have he : (fun q => A.gamma q (Y q) i j / 2) =
        fun q => (1/2 : ℝ) • A.gamma q (Y q) i j := by funext q; simp [div_eq_mul_inv,mul_comm]
    rw [he,dir_smul X _ _ contMDiff_const (A.gamma_smooth Y hY i j),dir_const]
    simp [div_eq_mul_inv,mul_comm]
  have he : A.spinRate Y =
      fun q => (A.gamma q (Y q) 2 1 / 2) • cliff 0 +
        (A.gamma q (Y q) 0 2 / 2) • cliff 1 + (A.gamma q (Y q) 1 0 / 2) • cliff 2 := by
    funext q
    simp [spinRate,spinLift_expand,omega]
  rw [he, dir_add X _ _ (spinor_smooth_add _ _ (sm 2 1 (cliff 0)) (sm 0 2 (cliff 1))) (sm 1 0 (cliff 2)),
    dir_add X _ _ (sm 2 1 _) (sm 0 2 _),hd,hd,hd]
  simp [spinLift_expand,omega]

/-- The actual spin curvature is precisely the spin lift of the real
Levi-Civita curvature. It is derived from the differential commutator
and Cartan's structure equation, not postulated. -/
theorem spin_curvature (X Y : Field) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    A.spinAlong X (A.spinAlong Y ψ) p - A.spinAlong Y (A.spinAlong X ψ) p -
      A.spinAlong (VectorField.mlieBracket I₀ X Y) ψ p =
      spinLift (A.axialCurvature p (X p) (Y p)) * ψ p := by
  have exp (V W : Field) (hW : CMDiff ∞ (T% W)) :
      A.spinAlong V (A.spinAlong W ψ) p =
        dir V (dir W ψ) p + A.spinRate W p * dir V ψ p + dir V (A.spinRate W) p * ψ p +
          A.spinRate V p * (dir W ψ p + A.spinRate W p * ψ p) := by
    have he : A.spinAlong W ψ = fun q => dir W ψ q + A.spinRate W q * ψ q := rfl
    rw [spinAlong,he,dir_add V _ _ (dir_smooth W hW ψ hψ)
      (spinor_smooth_mul _ _ (A.spinRate_smooth W hW) hψ),
      dir_mul V _ _ (A.spinRate_smooth W hW) hψ]
    abel
  rw [exp X Y hY,exp Y X hX]
  have comm := dir_commutator X Y hX hY ψ hψ p
  have rot : dir X (A.spinRate Y) p - dir Y (A.spinRate X) p -
      A.spinRate (VectorField.mlieBracket I₀ X Y) p +
      (A.spinRate X p * A.spinRate Y p - A.spinRate Y p * A.spinRate X p) =
        spinLift (A.axialCurvature p (X p) (Y p)) := by
    rw [A.dir_spinRate X Y hY,A.dir_spinRate Y X hX,spinRate,spinRate,spinRate,spinLift_comm]
    ext <;> simp [spinLift,symbol,A.axialCurvature_eq X Y hX hY,dir] <;> ring
  rw [← rot,spinAlong]
  -- Cancel the scalar directional commutator and collect the spin connection.
  rw [sub_eq_iff_eq_add] at comm
  rw [comm]
  noncomm_ring

end FramedGeometry
end TruthMines.Core.Geometry.Lorentzian.SpinThree
end
