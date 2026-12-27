module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotatingPoleTensor
public import TruthMines.Results.SubextremalKerrHorizonGluing.RaychaudhuriControl

/-!
# Exact connection of a rotating conformal metric

The optical connection of the physical angular block separates into
the scalar area connection and the logarithmic velocity of its actual
determinant-one rotating shape. No linearization of the angle or the
amplitude is used.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

def scaledShape (Ω D ρ χ : Vec4→ℝ) : Base :=
  ⟨Ω,fun z=>D z*shape (ρ z) (χ z) 0,fun z=>D z*shape (ρ z) (χ z) 1,
    fun z=>D z*shape (ρ z) (χ z) 2⟩

def blockMatrix (A : Base) (i : Fin 4) (z : Vec4) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A.xx i z,A.xy i z;A.yx i z,A.yy i z]

lemma scaledShape_det (Ω D ρ χ : Vec4→ℝ) (z : Vec4) :
    (scaledShape Ω D ρ χ).det z=(D z)^2 := by
  have h := shape_det (ρ z) (χ z)
  unfold Base.det scaledShape
  dsimp only
  linear_combination (D z)^2*h

lemma shape_regular {ρ χ : Vec4→ℝ} {z : Vec4} {n : WithTop ℕ∞}
    (hρ : ContDiffAt ℝ n ρ z) (hχ : ContDiffAt ℝ n χ z) (i : Fin 3) :
    ContDiffAt ℝ n (fun w=>shape (ρ w) (χ w) i) z := by
  fin_cases i <;> simp [shape]
  · exact hρ.cosh.add (hρ.sinh.mul hχ.cos)
  · exact hρ.sinh.mul hχ.sin
  · exact hρ.cosh.sub (hρ.sinh.mul hχ.cos)

lemma shape_partial {ρ χ : Vec4→ℝ} {z : Vec4}
    (hρ : ContDiffAt ℝ 1 ρ z) (hχ : ContDiffAt ℝ 1 χ z) (i : Fin 4) (j : Fin 3) :
    pderiv4 i (fun w=>shape (ρ w) (χ w) j) z=
      shapeVelocity (ρ z) (χ z) (pderiv4 i ρ z) (pderiv4 i χ z) j := by
  apply pderiv4_eq_of_hasDerivAt ((shape_regular hρ hχ j).differentiableAt one_ne_zero)
  have h₁ := pderiv4_hasDerivAt (hρ.differentiableAt one_ne_zero) i
  have h₂ := pderiv4_hasDerivAt (hχ.differentiableAt one_ne_zero) i
  simpa using shape_deriv h₁ h₂ j

lemma scaledShape_partial {Ω D ρ χ : Vec4→ℝ} {z : Vec4}
    (hD : ContDiffAt ℝ 1 D z) (hρ : ContDiffAt ℝ 1 ρ z) (hχ : ContDiffAt ℝ 1 χ z)
    (i : Fin 4) (j : Fin 3) :
    pderiv4 i (fun w=>D w*shape (ρ w) (χ w) j) z=
      pderiv4 i D z*shape (ρ z) (χ z) j+
      D z*shapeVelocity (ρ z) (χ z) (pderiv4 i ρ z) (pderiv4 i χ z) j := by
  rw [pderiv4_mul (hD.differentiableAt one_ne_zero)
    ((shape_regular hρ hχ j).differentiableAt one_ne_zero),shape_partial hρ hχ]

theorem scaledShape_blocks {Ω D ρ χ : Vec4→ℝ} {z : Vec4}
    (hD : ContDiffAt ℝ 1 D z) (hρ : ContDiffAt ℝ 1 ρ z) (hχ : ContDiffAt ℝ 1 χ z)
    (hd : D z≠0) (i : Fin 4) :
    blockMatrix (scaledShape Ω D ρ χ) i z=
      (pderiv4 i D z/(2*D z))•(1:Matrix (Fin 2) (Fin 2) ℝ)+
      (1/2:ℝ)•logarithmicVelocity (ρ z) (χ z) (pderiv4 i ρ z) (pderiv4 i χ z) := by
  have hdet := shape_det (ρ z) (χ z)
  have he := scaledShape_det Ω D ρ χ z
  have h₀ := scaledShape_partial (Ω:=Ω) hD hρ hχ i 0
  have h₁ := scaledShape_partial (Ω:=Ω) hD hρ hχ i 1
  have h₂ := scaledShape_partial (Ω:=Ω) hD hρ hχ i 2
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp only [blockMatrix,Base.xx,Base.xy,Base.yx,Base.yy,Base.x,Base.y,Base.w,he] <;>
    simp [scaledShape,logarithmicVelocity,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,h₀,h₁,h₂]
  all_goals field_simp [hd]
  all_goals try ring
  all_goals first | linear_combination (D z*pderiv4 i D z)*hdet |
    linear_combination (pderiv4 i D z)*hdet | linear_combination (2*D z*pderiv4 i D z)*hdet

lemma logarithmic_trace_zero (ρ χ a d : ℝ) :
    logarithmicVelocity ρ χ a d 0 0+logarithmicVelocity ρ χ a d 1 1=0 := by
  rw [logarithmic_decompose]
  simp [symmetricPart,smul_eq_mul]

lemma scaledShape_trace {Ω D ρ χ : Vec4→ℝ} {z : Vec4}
    (hD : ContDiffAt ℝ 1 D z) (hρ : ContDiffAt ℝ 1 ρ z) (hχ : ContDiffAt ℝ 1 χ z)
    (hd : D z≠0) (i : Fin 4) :
    (scaledShape Ω D ρ χ).tr i z=pderiv4 i D z/D z := by
  have h := scaledShape_blocks (Ω:=Ω) hD hρ hχ hd i
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  simp [blockMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h0 h1
  unfold Base.tr
  rw [h0,h1]
  linear_combination (1/2:ℝ)*logarithmic_trace_zero (ρ z) (χ z) (pderiv4 i ρ z) (pderiv4 i χ z)

lemma blockMatrix_contract (A : Base) (i : Fin 4) (z : Vec4) :
    A.contract i z=mixedTrace (blockMatrix A i z) (blockMatrix A 1 z) := by
  simp [Base.contract,mixedTrace,blockMatrix]

theorem scaledShape_contract {Ω D ρ χ : Vec4→ℝ} {z : Vec4}
    (hD : ContDiffAt ℝ 1 D z) (hρ : ContDiffAt ℝ 1 ρ z) (hχ : ContDiffAt ℝ 1 χ z)
    (hd : D z≠0) (i : Fin 4) :
    (scaledShape Ω D ρ χ).contract i z=
      (1/2)*(pderiv4 i D z/D z)*(pderiv4 1 D z/D z)+
      (1/2)*(pderiv4 i ρ z*pderiv4 1 ρ z+
        (Real.sinh (ρ z))^2*pderiv4 i χ z*pderiv4 1 χ z) := by
  rw [blockMatrix_contract,scaledShape_blocks hD hρ hχ hd i,scaledShape_blocks hD hρ hχ hd 1]
  simp only [mixedTrace,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Fin.reduceEq,
    ↓reduceIte,mul_one,mul_zero,zero_add]
  have he := logarithmic_trace (ρ z) (χ z) (pderiv4 i ρ z) (pderiv4 i χ z)
    (pderiv4 1 ρ z) (pderiv4 1 χ z)
  have h₁ := logarithmic_trace_zero (ρ z) (χ z) (pderiv4 i ρ z) (pderiv4 i χ z)
  have h₂ := logarithmic_trace_zero (ρ z) (χ z) (pderiv4 1 ρ z) (pderiv4 1 χ z)
  unfold mixedTrace at he
  linear_combination (1/4:ℝ)*he+
    (pderiv4 1 D z/(4*D z))*h₁+(pderiv4 i D z/(4*D z))*h₂

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
