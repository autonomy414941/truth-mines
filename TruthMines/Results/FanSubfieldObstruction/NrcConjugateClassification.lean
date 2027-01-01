module

public import TruthMines.Results.FanSubfieldObstruction.NrcConjugateReciprocal
public import TruthMines.Results.FanSubfieldObstruction.NrcSecantClassification
public import TruthMines.Results.FanSubfieldObstruction.NrcHeightClass

/-! # Deficiency on every conjugate secant is equivalent to cancellation of a pole -/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

/-- For any monic irreducible quadratic over the 9-element field and any
nonrational parameter in any extension, the lift is an arc. Its parent has
a nonzero kernel precisely when the numerator cancels a root of the
denominator, which is also precisely when the arc lies on a normal rational curve. -/
theorem quadratic_classification (φ : F9 →+* K) (l c : F9)
    (hq : ∀ x : F9, x^2 + l*x + c ≠ 0) (t : K) (ht : ∀ x, t ≠ φ x) :
    IsArc (quadraticLift φ l c t) ∧
    (ReciprocalClass φ (quadraticHeight φ l c t) ↔ t^2 - φ l*t + φ c = 0) ∧
    (LiesOnNRC (quadraticLift φ l c t) ↔ t^2 - φ l*t + φ c = 0) ∧
    ((∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧ InChowdhuryLeftKernel (quadraticLift φ l c t) 2 y) ↔
      t^2 - φ l*t + φ c = 0) := by
  have hr := quadratic_reciprocal_iff φ l c hq t ht
  obtain ⟨v,u,hu,rfl,rfl⟩ := quadratic_normal_form l c hq
  let z := (t+φ v)/φ u
  have hu' := (map_ne_zero φ).mpr hu
  have hz (a : F9) (e : z = φ a) : False := by
    apply ht (u*a-v)
    rw [map_sub,map_mul]
    have e' := (div_eq_iff hu').mp e
    linear_combination e'
  have pole : z^2 = φ delta ↔ t^2 - φ (-2*v)*t + φ (v^2-u^2*delta) = 0 := by
    simp only [z,map_sub,map_pow,map_mul,map_neg,map_ofNat,div_pow,div_eq_iff (pow_ne_zero 2 hu')]
    constructor <;> intro h <;> linear_combination h
  let : Algebra F9 K := φ.toAlgebra
  let : CharP K 3 := charP_of_injective_algebraMap (show Function.Injective (algebraMap F9 K)
    from φ.injective) 3
  obtain ⟨ha,hn,hd⟩ := quadratic_transport φ v u hu t
  obtain ⟨arc0,_,parent,nrc,_⟩ := secant_classification φ z hz
  have arc := ha.mpr arc0
  refine ⟨arc,hr,hn.trans (nrc.trans pole),?_,?_⟩
  · intro h
    exact pole.mp (parent.mp (hd.mp ⟨arc,h⟩).2)
  · intro h
    exact (hd.mpr ⟨arc0,parent.mpr (pole.mpr h)⟩).2

/-- Restricted rigidity on every projective height class on every base-field
conjugate secant, with the exact reciprocal and Chowdhury loci. -/
def ConjugateSecants.Statement (K : Type*) [Field K] : Prop :=
  ∀ (φ : F9 →+* K) (l c : F9), (∀ x : F9, x^2+l*x+c ≠ 0) →
    ∀ (t : K), (∀ x, t ≠ φ x) → ∀ (h : Fin 10 → K),
    SameHeightClass φ h (quadraticHeight φ l c t) →
    IsArc (normalLift φ h) ∧
    (ReciprocalClass φ h ↔ t^2 - φ l*t + φ c = 0) ∧
    (LiesOnNRC (normalLift φ h) ↔ t^2 - φ l*t + φ c = 0) ∧
    ((∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧ InChowdhuryLeftKernel (normalLift φ h) 2 y) ↔
      t^2 - φ l*t + φ c = 0)

theorem conjugate_secants_classification : ConjugateSecants.Statement K := by
  intro φ l c hq t ht h hc
  obtain ⟨a,r,n,d⟩ := height_class_invariants φ hc
  obtain ⟨arc,recip,nrc,defect⟩ := quadratic_classification φ l c hq t ht
  exact ⟨a.mpr arc,r.trans recip,n.trans nrc,d.trans defect⟩

end TruthMines.FanSubfieldObstruction.NrcSecant
