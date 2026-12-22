module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphSpinNetworks
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Orthonormal product Haar coefficients on finite graphs

This is the edgewise Schur-orthogonality step for the finite graph
spin-network basis of Baez, *Spin Networks in Gauge Theory*, Section 2.
Representations use Mathlib's intertwining maps. The Hilbert space uses
the shared product Haar measure; no gauge invariance of an individual
edge coefficient is asserted here.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {I J G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Group G]

/-- Use Mathlib's algebraic representation type on the original unitary matrices. -/
def asRepresentation (ρ : G →* Matrix.unitaryGroup I ℂ) : Representation ℂ G (I → ℂ) where
  toFun g := Matrix.UnitaryGroup.toLin' (ρ g)
  map_one' := by rw [map_one, Matrix.UnitaryGroup.toLin'_one]; rfl
  map_mul' g h := by rw [map_mul, Matrix.UnitaryGroup.toLin'_mul]; rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
variable (ρ : G →* Matrix.unitaryGroup I ℂ) (σ : G →* Matrix.unitaryGroup J ℂ)

/-- Two-sided unitary intertwining orbit `g ↦ ρ(g) F σ(g⁻¹)` on `I × J` complex matrices. -/
def orbit (F : Matrix I J ℂ) (g : G) : Matrix I J ℂ :=
  (ρ g : Matrix I I ℂ) * F * (σ g⁻¹ : Matrix J J ℂ)

/-- Entrywise evaluation `(g, i, j) ↦ (ρ(g) F σ(g⁻¹))_{i j}` of `orbit`. -/
def orbitEntries (F : Matrix I J ℂ) (g : G) (i : I) (j : J) : ℂ :=
  orbit ρ σ F g i j

private def multiplyCLM (L : Matrix I I ℂ) (R : Matrix J J ℂ) :
    (I → J → ℂ) →L[ℂ] (I → J → ℂ) := by
  let L₁ : (I → J → ℂ) →ₗ[ℂ] (I → J → ℂ) :=
    (mulRightLinearMap I ℂ R).comp (mulLeftLinearMap J ℂ L)
  exact L₁.toContinuousLinearMap

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_orbit (hρ : Continuous ρ) (hσ : Continuous σ) (F : Matrix I J ℂ) :
    Continuous (orbitEntries ρ σ F) := by
  have hρ' : Continuous (fun g : G => (ρ g : Matrix I I ℂ)) := continuous_subtype_val.comp hρ
  have hσ' : Continuous (fun g : G => (σ g⁻¹ : Matrix J J ℂ)) :=
    continuous_subtype_val.comp (hσ.comp continuous_inv)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hρa (a b : I) : Continuous (fun g : G => (ρ g : Matrix I I ℂ) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp hρ')
  have hσa (a b : J) : Continuous (fun g : G => (σ g⁻¹ : Matrix J J ℂ) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp hσ')
  simp only [orbitEntries, orbit, Matrix.mul_apply]
  apply continuous_finsetSum _ fun t _ => ?_
  apply Continuous.mul _ (hσa t j)
  exact continuous_finsetSum _ fun s _ => (hρa i s).mul continuous_const

omit [Measure.IsMulLeftInvariant μ] in
private theorem integrable_orbit (hρ : Continuous ρ) (hσ : Continuous σ) (F : Matrix I J ℂ) :
    Integrable (orbitEntries ρ σ F) μ :=
  (continuous_orbit ρ σ hρ hσ F).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Haar average `∫ ρ(g) F σ(g⁻¹) dμ(g)` of a matrix `F` along `orbit`. -/
def averagedMatrix (F : Matrix I J ℂ) : Matrix I J ℂ :=
  fun i j => (∫ g : G, orbitEntries ρ σ F g ∂μ) i j

omit [Measure.IsMulLeftInvariant μ] in
theorem averagedMatrix_apply (hρ : Continuous ρ) (hσ : Continuous σ) (F : Matrix I J ℂ)
    (i : I) (j : J) :
    averagedMatrix μ ρ σ F i j = ∫ g : G, orbit ρ σ F g i j ∂μ := by
  let Ej : (J → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let Ei : (I → J → ℂ) →L[ℂ] (J → ℂ) := ContinuousLinearMap.proj i
  exact ((Ej.comp Ei).integral_comp_comm (integrable_orbit μ ρ σ hρ hσ F)).symm

private theorem averagedMatrix_fixed (hρ : Continuous ρ) (hσ : Continuous σ) (F : Matrix I J ℂ) (h : G) :
    orbit ρ σ (averagedMatrix μ ρ σ F) h = averagedMatrix μ ρ σ F := by
  let L := multiplyCLM (ρ h : Matrix I I ℂ) (σ h⁻¹ : Matrix J J ℂ)
  calc
    _ = L (∫ g : G, orbitEntries ρ σ F g ∂μ) := rfl
    _ = ∫ g : G, orbitEntries ρ σ (orbit ρ σ F g) h ∂μ :=
      (L.integral_comp_comm (integrable_orbit μ ρ σ hρ hσ F)).symm
    _ = ∫ g : G, orbitEntries ρ σ F (h*g) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with g
      funext i j
      change orbit ρ σ (orbit ρ σ F g) h i j = orbit ρ σ F (h*g) i j
      simp only [orbit, map_mul, mul_inv_rev, Submonoid.coe_mul, Matrix.mul_assoc]
    _ = _ := by
      let e := MeasurableEquiv.mulLeft h
      have he : MeasurePreserving e μ μ := measurePreserving_mul_left μ h
      exact he.integral_comp' (orbitEntries ρ σ F)

private def averagedIntertwiner (hρ : Continuous ρ) (hσ : Continuous σ) (F : Matrix I J ℂ) :
    Representation.IntertwiningMap (asRepresentation σ) (asRepresentation ρ) where
  toLinearMap := (averagedMatrix μ ρ σ F).toLin'
  isIntertwining' h := by
    have hv := averagedMatrix_fixed μ ρ σ hρ hσ F h
    have hσu : (σ h⁻¹ : Matrix J J ℂ) * (σ h : Matrix J J ℂ) = 1 := by
      rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        Submonoid.coe_one]
    have hc := congrArg (fun K : Matrix I J ℂ => K * (σ h : Matrix J J ℂ)) hv
    have hc' : (ρ h : Matrix I I ℂ) * averagedMatrix μ ρ σ F =
        averagedMatrix μ ρ σ F * (σ h : Matrix J J ℂ) := by
      simpa only [orbit, Matrix.mul_assoc, hσu, Matrix.mul_one] using hc
    change (averagedMatrix μ ρ σ F).toLin' ∘ₗ (σ h : Matrix J J ℂ).toLin' =
      (ρ h : Matrix I I ℂ).toLin' ∘ₗ (averagedMatrix μ ρ σ F).toLin'
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hc']

omit [Measure.IsMulLeftInvariant μ] in
private theorem trace_averagedMatrix (hρ : Continuous ρ) (F : Matrix I I ℂ) :
    (averagedMatrix μ ρ ρ F).trace = F.trace := by
  let L : (I → I → ℂ) →ₗ[ℂ] ℂ := Matrix.traceLinearMap I ℂ ℂ
  let C := L.toContinuousLinearMap
  calc
    _ = C (∫ g : G, orbitEntries ρ ρ F g ∂μ) := rfl
    _ = ∫ g : G, (orbit ρ ρ F g).trace ∂μ :=
      (C.integral_comp_comm (integrable_orbit μ ρ ρ hρ hρ F)).symm
    _ = ∫ _g : G, F.trace ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with g
      have hu : (ρ g⁻¹ : Matrix I I ℂ) * (ρ g : Matrix I I ℂ) = 1 := by
        rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, Submonoid.coe_one]
      simp only [orbit, Matrix.trace_mul_comm ((ρ g : Matrix I I ℂ) * F),
        ← Matrix.mul_assoc, hu, Matrix.one_mul]
    _ = _ := by simp

private theorem averagedMatrix_zero_of_inequivalent
    [Representation.IsIrreducible (asRepresentation ρ)]
    [Representation.IsIrreducible (asRepresentation σ)]
    [IsEmpty (Representation.Equiv (asRepresentation σ) (asRepresentation ρ))]
    (hρ : Continuous ρ) (hσ : Continuous σ) (F : Matrix I J ℂ) :
    averagedMatrix μ ρ σ F = 0 := by
  have hz : averagedIntertwiner μ ρ σ hρ hσ F = 0 := Subsingleton.elim _ _
  have h := congrArg (fun T : Representation.IntertwiningMap
    (asRepresentation σ) (asRepresentation ρ) => T.toLinearMap) hz
  exact Matrix.toLin'.injective (by simpa [averagedIntertwiner] using h)

private theorem averagedMatrix_scalar_of_irreducible
    [Representation.IsIrreducible (asRepresentation ρ)]
    (hρ : Continuous ρ) (F : Matrix I I ℂ) :
    ∃ z : ℂ, averagedMatrix μ ρ ρ F = z • (1 : Matrix I I ℂ) := by
  let T := averagedIntertwiner μ ρ ρ hρ hρ F
  obtain ⟨z, hz⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := asRepresentation ρ)).2 T
  refine ⟨z, Matrix.toLin'.injective ?_⟩
  symm
  have h := congrArg (fun T₁ : Representation.IntertwiningMap
    (asRepresentation ρ) (asRepresentation ρ) => T₁.toLinearMap) hz
  have h1 : (1 : Representation.IntertwiningMap
      (asRepresentation ρ) (asRepresentation ρ)).toLinearMap = LinearMap.id := rfl
  simpa [Algebra.algebraMap_eq_smul_one, T, averagedIntertwiner, Matrix.toLin'_one, h1] using h

theorem averagedMatrix_eq_trace_smul [Nonempty I]
    [Representation.IsIrreducible (asRepresentation ρ)]
    (hρ : Continuous ρ) (F : Matrix I I ℂ) :
    averagedMatrix μ ρ ρ F =
      (F.trace / (Fintype.card I : ℂ)) • (1 : Matrix I I ℂ) := by
  obtain ⟨z,hz⟩ := averagedMatrix_scalar_of_irreducible μ ρ hρ F
  have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : z * (Fintype.card I : ℂ) = F.trace := by
    calc
      _ = (z • (1 : Matrix I I ℂ)).trace := by simp [Matrix.trace_smul, Matrix.trace_one]
      _ = (averagedMatrix μ ρ ρ F).trace := congrArg Matrix.trace hz.symm
      _ = _ := trace_averagedMatrix μ ρ hρ F
  rw [hz, (eq_div_iff hc).2 ht]

omit [Measure.IsMulLeftInvariant μ] in
private theorem averagedMatrix_single_eq_integral
    (hρ : Continuous ρ) (hσ : Continuous σ) (i j : I) (k l : J) :
    averagedMatrix μ σ ρ (Matrix.single l j (1 : ℂ)) k i =
      ∫ g : G, (σ g : Matrix J J ℂ) k l * star ((ρ g : Matrix I I ℂ) i j) ∂μ := by
  rw [averagedMatrix_apply μ σ ρ hσ hρ (Matrix.single l j (1 : ℂ)) k i]
  apply integral_congr_ae
  filter_upwards [] with g
  have hgc : (ρ g⁻¹ : Matrix I I ℂ) = Matrix.conjTranspose (ρ g : Matrix I I ℂ) := by
    rw [map_inv]
    rfl
  simp only [orbit, Matrix.mul_assoc]
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · rw [Matrix.single_mul_apply_same, one_mul, hgc]
    rfl
  · intro b _ hbl
    rw [Matrix.single_mul_apply_of_ne (1 : ℂ) l j b i hbl, mul_zero]
  · simp

theorem schurCoefficients_of_inequivalent
    [Representation.IsIrreducible (asRepresentation ρ)]
    [Representation.IsIrreducible (asRepresentation σ)]
    [IsEmpty (Representation.Equiv (asRepresentation ρ) (asRepresentation σ))]
    (hρ : Continuous ρ) (hσ : Continuous σ) (i j : I) (k l : J) :
    (∫ g : G, (σ g : Matrix J J ℂ) k l * star ((ρ g : Matrix I I ℂ) i j) ∂μ) = 0 := by
  rw [← averagedMatrix_single_eq_integral μ ρ σ hρ hσ i j k l,
    averagedMatrix_zero_of_inequivalent μ σ ρ hσ hρ]
  rfl

theorem schurCoefficients_self [Nonempty I]
    [Representation.IsIrreducible (asRepresentation ρ)]
    (hρ : Continuous ρ) (i j k l : I) :
    (∫ g : G, (ρ g : Matrix I I ℂ) k l * star ((ρ g : Matrix I I ℂ) i j) ∂μ) =
      (if k = i ∧ l = j then 1 else 0) / (Fintype.card I : ℂ) := by
  rw [← averagedMatrix_single_eq_integral μ ρ ρ hρ hρ i j k l,
    averagedMatrix_eq_trace_smul μ ρ hρ]
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hl : l = j
  · subst l
    rw [Matrix.trace_single_eq_same]
    by_cases hk : k = i <;> simp [Matrix.one_apply, hk]
  · rw [Matrix.trace_single_eq_of_ne l j (1 : ℂ) hl]
    simp [hl]

/-- Finite-dimensional unitary matrix models of Mathlib's irreducible representations. -/
structure IrrepModel (G : Type*) [Group G] [TopologicalSpace G] where
  dimensionMinusOne : ℕ
  matrices : G →* Matrix.unitaryGroup (Fin (dimensionMinusOne + 1)) ℂ
  continuous_matrices : Continuous matrices
  irreducible_matrices : Representation.IsIrreducible (asRepresentation matrices)

instance : Setoid (IrrepModel G) where
  r A B := Nonempty (Representation.Equiv (asRepresentation A.matrices) (asRepresentation B.matrices))
  iseqv := by
    refine ⟨fun A => ⟨Representation.Equiv.refl _⟩, ?_, ?_⟩
    · rintro A B ⟨e⟩
      exact ⟨e.symm⟩
    · rintro A B C ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩

abbrev IrrepClass (G : Type*) [Group G] [TopologicalSpace G] := Quotient (inferInstance : Setoid (IrrepModel G))

def IrrepClass.representative (a : IrrepClass G) : IrrepModel G := a.out

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem inequivalent_representatives {a b : IrrepClass G} (h : a ≠ b) :
    IsEmpty (Representation.Equiv
      (asRepresentation a.representative.matrices) (asRepresentation b.representative.matrices)) :=
  ⟨fun e => h (by
    have he : a.representative ≈ b.representative := by
      change Nonempty (Representation.Equiv
        (asRepresentation a.representative.matrices) (asRepresentation b.representative.matrices))
      exact ⟨e⟩
    exact (Quotient.out_eq a).symm.trans ((Quotient.sound he).trans (Quotient.out_eq b)))⟩

abbrev IrrepClass.dimension (a : IrrepClass G) : ℕ :=
  a.representative.dimensionMinusOne + 1

def irrepCoefficientScale (a : IrrepClass G) : ℂ := (Real.sqrt (a.dimension : ℝ) : ℂ)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem star_scale (a : IrrepClass G) : star (irrepCoefficientScale a) = irrepCoefficientScale a := by
  simp [irrepCoefficientScale]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem scale_mul_self (a : IrrepClass G) : irrepCoefficientScale a * irrepCoefficientScale a = (a.dimension : ℂ) := by
  unfold irrepCoefficientScale
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp

def normalizedCoefficient (a : IrrepClass G) (i j : Fin a.dimension) : C(G, ℂ) := by
  have hM : Continuous (fun g : G => (a.representative.matrices g).1) :=
    continuous_subtype_val.comp a.representative.continuous_matrices
  have hRow : Continuous (fun g : G => (a.representative.matrices g).1 i) :=
    (continuous_apply i).comp hM
  exact ⟨fun g => irrepCoefficientScale a * (a.representative.matrices g).1 i j,
    continuous_const.mul ((continuous_apply j).comp hRow)⟩

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem normalizedCoefficient_apply (a : IrrepClass G) (i j : Fin a.dimension) (g : G) :
    normalizedCoefficient a i j g =
      irrepCoefficientScale a * (a.representative.matrices g).1 i j :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem irrepCoefficientScale_ne_zero (a : IrrepClass G) : irrepCoefficientScale a ≠ 0 := by
  unfold irrepCoefficientScale
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity : 0 < (a.dimension : ℝ))).ne'

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] in
private theorem normalizedPairIntegral (a b : IrrepClass G)
    (i j : Fin a.dimension) (k l : Fin b.dimension) :
    (∫ g : G, normalizedCoefficient b k l g * star (normalizedCoefficient a i j g) ∂μ) =
      (irrepCoefficientScale b * irrepCoefficientScale a) *
        ∫ g : G, (b.representative.matrices g).1 k l *
          star ((a.representative.matrices g).1 i j) ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with g
  simp only [normalizedCoefficient, ContinuousMap.coe_mk, star_mul, star_scale]
  ring

theorem normalizedPairIntegral_self (a : IrrepClass G) (i j k l : Fin a.dimension) :
    (∫ g : G, normalizedCoefficient a k l g * star (normalizedCoefficient a i j g) ∂μ) =
      if k = i ∧ l = j then 1 else 0 := by
  have : Representation.IsIrreducible (asRepresentation a.representative.matrices) :=
    a.representative.irreducible_matrices
  rw [normalizedPairIntegral, schurCoefficients_self μ a.representative.matrices
    a.representative.continuous_matrices, scale_mul_self]
  rw [Fintype.card_fin]
  have hpos : 0 < a.dimension := Nat.zero_lt_succ _
  have hd : (a.dimension : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  by_cases h : k = i ∧ l = j
  · simp only [h]
    field_simp
  · simp [h]

theorem normalizedPairIntegral_ne {a b : IrrepClass G} (h : a ≠ b)
    (i j : Fin a.dimension) (k l : Fin b.dimension) :
    (∫ g : G, normalizedCoefficient b k l g * star (normalizedCoefficient a i j g) ∂μ) = 0 := by
  have : Representation.IsIrreducible (asRepresentation a.representative.matrices) :=
    a.representative.irreducible_matrices
  have : Representation.IsIrreducible (asRepresentation b.representative.matrices) :=
    b.representative.irreducible_matrices
  have := inequivalent_representatives h
  rw [normalizedPairIntegral, schurCoefficients_of_inequivalent μ a.representative.matrices
    b.representative.matrices a.representative.continuous_matrices b.representative.continuous_matrices,
    mul_zero]

section Graph
variable {E : Type*} [Fintype E]

abbrev GraphIndex (a : E → IrrepClass G) := ∀ e : E, Fin (a e).dimension × Fin (a e).dimension

def graphCoefficient (a : E → IrrepClass G) (ij : GraphIndex a) : C(E → G, ℂ) :=
  ⟨fun u => ∏ e, normalizedCoefficient (a e) (ij e).1 (ij e).2 (u e),
    continuous_finsetProd _ fun e _ =>
      (normalizedCoefficient (a e) (ij e).1 (ij e).2).continuous.comp (continuous_apply e)⟩

omit [IsTopologicalGroup G] [BorelSpace G] [Measure.IsMulLeftInvariant μ] in
theorem graphPairIntegral_product (a b : E → IrrepClass G) (ij : GraphIndex a) (kl : GraphIndex b) :
    (∫ u : E → G, graphCoefficient b kl u * star (graphCoefficient a ij u)
      ∂Measure.pi (fun _ : E => μ)) =
      ∏ e, ∫ g : G, normalizedCoefficient (b e) (kl e).1 (kl e).2 g *
        star (normalizedCoefficient (a e) (ij e).1 (ij e).2 g) ∂μ := by
  simp only [graphCoefficient, ContinuousMap.coe_mk, star_prod]
  simp_rw [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (E := fun _ : E => G) (μ := fun _ : E => μ)
    (fun e g => normalizedCoefficient (b e) (kl e).1 (kl e).2 g *
      star (normalizedCoefficient (a e) (ij e).1 (ij e).2 g))

theorem graphPairIntegral_self (a : E → IrrepClass G) (ij kl : GraphIndex a) :
    (∫ u : E → G, graphCoefficient a kl u * star (graphCoefficient a ij u)
      ∂Measure.pi (fun _ : E => μ)) = if kl = ij then 1 else 0 := by
  classical
  rw [graphPairIntegral_product]
  simp_rw [normalizedPairIntegral_self]
  by_cases h : kl = ij
  · subst kl
    simp
  · rw [ite_eq_right h]
    obtain ⟨e, he⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    have hg : ¬((kl e).1 = (ij e).1 ∧ (kl e).2 = (ij e).2) :=
      fun hc => he (Prod.ext hc.1 hc.2)
    exact ite_eq_right hg

theorem graphPairIntegral_ne {a b : E → IrrepClass G} (h : a ≠ b)
    (ij : GraphIndex a) (kl : GraphIndex b) :
    (∫ u : E → G, graphCoefficient b kl u * star (graphCoefficient a ij u)
      ∂Measure.pi (fun _ : E => μ)) = 0 := by
  classical
  rw [graphPairIntegral_product]
  obtain ⟨e, he⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ e) (normalizedPairIntegral_ne μ he _ _ _ _)

variable [SecondCountableTopology G]

def graphCoefficientL2 (p : Σ a : E → IrrepClass G, GraphIndex a) :
    GraphLinkL2 (E := E) μ :=
  graphToL2 μ (graphCoefficient p.1 p.2)

theorem orthonormal_graphCoefficientL2 :
    Orthonormal ℂ (graphCoefficientL2 (E := E) μ) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨a, ij⟩ ⟨b, kl⟩
  change ⟪ContinuousMap.toLp 2 (Measure.pi (fun _ : E => μ)) ℂ (graphCoefficient a ij),
    ContinuousMap.toLp 2 (Measure.pi (fun _ : E => μ)) ℂ (graphCoefficient b kl)⟫_ℂ = _
  rw [ContinuousMap.inner_toLp]
  change (∫ u : E → G, graphCoefficient b kl u * star (graphCoefficient a ij u)
    ∂Measure.pi (fun _ : E => μ)) = _
  by_cases h : a = b
  · subst b
    rw [graphPairIntegral_self]
    simp [eq_comm]
  · rw [graphPairIntegral_ne μ h]
    simp [h]

end Graph
end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
