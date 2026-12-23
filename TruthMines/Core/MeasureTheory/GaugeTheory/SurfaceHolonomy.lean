module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactCentralFourierAlgebra
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Matrix.Normed

/-!
# The compact-group orientable surface word measure

We use the actual product of independent normalized Haar handles. The scalar
Fourier multiplier for each handle is the reciprocal square of the
irreducible dimension (Frobenius; see Magee–Puder, *Surface words are
determined by word measures on groups*, introduction).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SurfaceHolonomy

/-- The conjugacy-equivariant word of a single oriented handle. -/
def handle {G : Type*} [Group G] (p : G × G) : G := p.1 * p.2 * p.1⁻¹ * p.2⁻¹

/-- Each genus step adds one independent Haar handle on the left. -/
def law {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G) : ℕ → Measure G
  | 0 => Measure.dirac 1
  | n+1 => Measure.map (fun q : (G × G) × G => handle q.1 * q.2) ((μ.prod μ).prod (law μ n))

open CompactGraph

variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
variable (ρ : G →* Matrix.unitaryGroup I ℂ)

/-- The actual matrix of a compact-group representation (no normalization). -/
abbrev mat (ρ : G →* Matrix.unitaryGroup I ℂ) (x : G) : Matrix I I ℂ := (ρ x).1

private theorem mat_mul (x y : G) : mat ρ (x*y) = mat ρ x * mat ρ y := by
  simp only [mat, map_mul, Submonoid.coe_mul]

private theorem mat_inv (x : G) : mat ρ x⁻¹ = (mat ρ x)ᴴ := by
  rw [mat, map_inv]
  rfl

variable [TopologicalSpace G]

private theorem continuous_mat (hc : Continuous ρ) : Continuous (mat ρ) :=
  continuous_subtype_val.comp hc

private theorem entry_cont (hc : Continuous ρ) (i j : I) :
    Continuous (fun x : G => mat ρ x i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuous_mat ρ hc))

local instance {J : Type*} [Fintype J] : ContinuousENorm (Matrix J J ℂ) :=
  inferInstanceAs (ContinuousENorm (J → J → ℂ))

local instance {J : Type*} [Fintype J] : TopologicalSpace.PseudoMetrizableSpace (Matrix J J ℂ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (J → J → ℂ))

omit [DecidableEq I] in
private theorem entry_integral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (F : X → Matrix I I ℂ) (hi : Integrable F ν) (i j : I) :
    (∫ x, F x ∂ν) i j = ∫ x, F x i j ∂ν := by
  let L := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => I → ℂ) i)
  exact (L.integral_comp_comm hi).symm

omit [DecidableEq I] in
private theorem integral_left {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (A : Matrix I I ℂ) (F : X → Matrix I I ℂ) (hi : Integrable F ν) :
    (∫ x, A * (F x : Matrix I I ℂ) ∂ν) = A * ∫ x, F x ∂ν := by
  let L : Matrix I I ℂ →L[ℂ] Matrix I I ℂ :=
    (mulLeftLinearMap I ℂ A).toContinuousLinearMap
  exact L.integral_comp_comm hi

omit [DecidableEq I] in
private theorem integral_right {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (F : X → Matrix I I ℂ) (hi : Integrable F ν) (A : Matrix I I ℂ) :
    (∫ x, (F x : Matrix I I ℂ) * A ∂ν) = (∫ x, F x ∂ν) * A := by
  let L : Matrix I I ℂ →L[ℂ] Matrix I I ℂ :=
    (mulRightLinearMap I ℂ A).toContinuousLinearMap
  exact L.integral_comp_comm hi

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
variable [Nonempty I] [Representation.IsIrreducible (asRepresentation ρ)]

private theorem inner_handle (hc : Continuous ρ) (x : G) :
    (∫ y, mat ρ (handle (x,y)) ∂μ) =
      ((mat ρ x⁻¹).trace / (Fintype.card I : ℂ)) • mat ρ x := by
  have h : (fun y : G => mat ρ (handle (x,y))) =
      fun y => mat ρ x * orbit ρ ρ (mat ρ x⁻¹) y := by
    funext y
    simp only [handle, mat_mul, orbit, Matrix.mul_assoc, mat]
  rw [h, integral_left]
  · change mat ρ x * averagedMatrix μ ρ ρ (mat ρ x⁻¹) = _
    rw [averagedMatrix_eq_trace_smul μ ρ hc, Matrix.mul_smul, Matrix.mul_one]
  · exact (continuous_orbit ρ ρ hc hc (mat ρ x⁻¹)).integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)

private theorem trace_inverse_entry (hc : Continuous ρ) (i j : I) :
    (∫ x, (mat ρ x⁻¹).trace * mat ρ x i j ∂μ) =
      (1 : Matrix I I ℂ) i j / (Fintype.card I : ℂ) := by
  simp_rw [mat_inv, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp_rw [mul_comm (star _) _, schurCoefficients_self μ ρ hc]
    by_cases h : i = j
    · subst j
      simp [← Finset.sum_div]
    · have hn (k : I) : ¬ (i = k ∧ j = k) := fun ⟨hi,hj⟩ => h (hi.trans hj.symm)
      simp [hn, h]
  · intro k _
    exact ((entry_cont ρ hc k k).star.mul (entry_cont ρ hc i j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- One independent Haar commutator has scalar Fourier transform d⁻² on each irrep. -/
theorem integral_handle (hc : Continuous ρ) :
    (∫ x, ∫ y, mat ρ (handle (x,y)) ∂μ ∂μ) =
      ((Fintype.card I : ℂ)⁻¹ ^ 2) • (1 : Matrix I I ℂ) := by
  simp_rw [inner_handle ρ μ hc]
  have hcont : Continuous (fun x : G =>
      ((mat ρ x⁻¹).trace / (Fintype.card I : ℂ)) • mat ρ x) := by
    have hs : Continuous (fun x : G => (mat ρ x⁻¹).trace / (Fintype.card I : ℂ)) :=
      (continuous_finsetSum _ fun k _ => (entry_cont ρ hc k k).comp continuous_inv).div_const _
    exact hs.smul (continuous_mat ρ hc)
  ext i j
  rw [entry_integral _ (hcont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))]
  simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  have hfun : (fun x : G => (mat ρ x⁻¹).trace * (Fintype.card I : ℂ)⁻¹ * mat ρ x i j) =
      fun x : G => (Fintype.card I : ℂ)⁻¹ * ((mat ρ x⁻¹).trace * mat ρ x i j) := by
    funext x
    ring
  rw [hfun, integral_const_mul, trace_inverse_entry ρ μ hc]
  ring

variable [SecondCountableTopology G]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem continuous_handle : Continuous (handle : G × G → G) :=
  ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv

instance probabilityLaw (n : ℕ) : IsProbabilityMeasure (law μ n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac (1 : G)); infer_instance
  | succ n ih => let := ih; unfold law; infer_instance

/-- The positively oriented product of commutators in the order of the handles. -/
def word {G : Type*} [Group G] : (n : ℕ) → (Fin n → G × G) → G
  | 0, _ => 1
  | n+1, h => handle (h 0) * word n (fun i => h i.succ)

omit [CompactSpace G] [Measure.IsMulLeftInvariant μ] in
/-- Equate the recursive law with the pushforward of the ordinary full product
Haar probability under the explicit surface word. -/
theorem word_measurePreserving (n : ℕ) :
    MeasurePreserving (word (G := G) n) (Measure.pi fun _ : Fin n => μ.prod μ) (law μ n) := by
  induction n with
  | zero =>
    refine ⟨measurable_const, ?_⟩
    change Measure.map (fun _ : Fin 0 → G × G => (1 : G)) _ = Measure.dirac 1
    simp [Measure.map_const]
  | succ n ih =>
    let S : (G × G) × G → G := fun p => handle p.1 * p.2
    have hS : Measurable S :=
      (((continuous_handle (G := G)).comp continuous_fst).mul continuous_snd).measurable
    have hM : MeasurePreserving S ((μ.prod μ).prod (law μ n)) (law μ (n+1)) := ⟨hS,rfl⟩
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => G × G) 0
    have hsplit := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ.prod μ) 0
    have hprod := (MeasurePreserving.id (μ.prod μ)).prod ih
    have hall := hM.comp (hprod.comp hsplit)
    convert hall using 1
    funext h
    change handle (h 0) * word n (fun i => h i.succ) =
      handle (h 0) * word n (fun i => h ((0 : Fin (n+1)).succAbove i))
    simp

omit [Measure.IsMulLeftInvariant μ] [Nonempty I] [Representation.IsIrreducible (asRepresentation ρ)] in
private theorem handleStep (hc : Continuous ρ) (n : ℕ) :
    (∫ x, mat ρ x ∂law μ (n+1)) =
      (∫ x, ∫ y, mat ρ (handle (x,y)) ∂μ ∂μ) * ∫ x, mat ρ x ∂law μ n := by
  let J : (G × G) × G → G := fun p => handle p.1 * p.2
  have hJ : Continuous J := ((continuous_handle (G := G)).comp continuous_fst).mul continuous_snd
  have hcM := continuous_mat ρ hc
  have hq : Integrable (fun p => mat ρ (J p)) ((μ.prod μ).prod (law μ n)) :=
    (hcM.comp hJ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, mat ρ x ∂Measure.map J ((μ.prod μ).prod (law μ n))) = _
  rw [integral_map hJ.measurable.aemeasurable hcM.aestronglyMeasurable,
    integral_prod (fun p => mat ρ (J p)) hq]
  have hiM : Integrable (mat ρ) (law μ n) :=
    hcM.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiH : Integrable (fun p : G × G => mat ρ (handle p)) (μ.prod μ) :=
    (hcM.comp continuous_handle).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [J, mat_mul]
  simp_rw [integral_left _ _ hiM]
  rw [integral_right _ hiH, integral_prod _ hiH]

/-- The entire Fourier block of the genus-n oriented surface word, optionally evaluated
at a boundary holonomy b, not merely its trace. -/
theorem frobenius_surface_block (hc : Continuous ρ) (n : ℕ) (b : G) :
    (∫ w, mat ρ (w*b) ∂law μ n) =
      (((Fintype.card I : ℂ)⁻¹ ^ 2) ^ n) • mat ρ b := by
  have h (k : ℕ) : (∫ w, mat ρ w ∂law μ k) =
      (((Fintype.card I : ℂ)⁻¹ ^ 2) ^ k) • (1 : Matrix I I ℂ) := by
    induction k with
    | zero =>
      change (∫ w, mat ρ w ∂Measure.dirac (1 : G)) = _
      rw [integral_dirac' _ _ (continuous_mat ρ hc).stronglyMeasurable]
      simp [mat]
    | succ k ih =>
      rw [handleStep ρ μ hc k, integral_handle ρ μ hc, ih, Matrix.smul_mul,
        Matrix.one_mul, smul_smul, pow_succ' _ k]
  simp_rw [mat_mul]
  rw [integral_right _ ((continuous_mat ρ hc).integrable_of_hasCompactSupport
    (μ := law μ n) (HasCompactSupport.of_compactSpace _)), h, Matrix.smul_mul,
    Matrix.one_mul]

open CompactHarmonic

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] in
private theorem normalizedCharacter_trace (a : IrrepClass G) (x : G) :
    normalizedCharacter a x = (a.dimension : ℂ)⁻¹ * star (mat a.representative.matrices x).trace := by
  rw [normalizedCharacter_apply]
  change _ * LinearMap.trace ℂ _ (mat a.representative.matrices x⁻¹).toLin' = _
  rw [Matrix.trace_toLin'_eq]
  have hinv : mat a.representative.matrices x⁻¹ = (mat a.representative.matrices x)ᴴ := by
    rw [mat, map_inv]; rfl
  rw [hinv, Matrix.trace_conjTranspose]

/-- Frobenius' surface character law, including its fixed-boundary version in the
conjugate-character convention of the native central Fourier algebra. -/
theorem frobenius_surface_character (a : IrrepClass G) (n : ℕ) (b : G) :
    (∫ w, normalizedCharacter a (w*b) ∂law μ n) =
      (((a.dimension : ℂ)⁻¹ ^ 2)^n) * normalizedCharacter a b := by
  let ρ := a.representative.matrices
  have hc := a.representative.continuous_matrices
  let := a.representative.irreducible_matrices
  let L := (Matrix.traceLinearMap (Fin a.dimension) ℂ ℂ).toContinuousLinearMap
  have hi : Integrable (fun w : G => mat ρ (w*b)) (law μ n) :=
    ((continuous_mat ρ hc).comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htrace : (∫ w, (mat ρ (w*b)).trace ∂law μ n) =
      (((a.dimension : ℂ)⁻¹ ^ 2)^n) * (mat ρ b).trace := by
    change (∫ w, L (mat ρ (w*b)) ∂law μ n) = _
    calc
      _ = L (∫ w, mat ρ (w*b) ∂law μ n) := L.integral_comp_comm hi
      _ = _ := by rw [frobenius_surface_block ρ μ hc n b]; simp [L]
  simp_rw [normalizedCharacter_trace]
  rw [integral_const_mul]
  change (a.dimension : ℂ)⁻¹ * (∫ w, (starRingEnd ℂ) ((mat ρ (w*b)).trace) ∂law μ n) = _
  rw [integral_conj, htrace, map_mul]
  simp only [map_pow, map_inv₀, map_natCast]
  change _ = _ * ((a.dimension : ℂ)⁻¹ * (starRingEnd ℂ) (mat ρ b).trace)
  ring

private def boundaryIntegral (n : ℕ) (b : G) : C(G, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ w, f (w*b) ∂law μ n
      map_add' := by
        intro f h
        apply integral_add
        · exact (f.continuous.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact (h.continuous.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      map_smul' := by intro c f; exact integral_smul c _ }
    1 (by
      intro f
      change ‖∫ w, f (w*b) ∂law μ n‖ ≤ 1 * ‖f‖
      simpa using norm_integral_le_of_norm_le_const (μ := law μ n) (C := ‖f‖)
        (Filter.Eventually.of_forall (fun w : G => f.norm_coe_le_norm (w*b))))

/-- The full tested boundary amplitude for any absolutely summable normalized
character expansion, not a finite truncation or a class-function formal symbol. -/
theorem frobenius_surface_boundary (c : CompactDualL1 G) (n : ℕ) (b : G) :
    HasSum (fun a : IrrepClass G => c a * (((a.dimension : ℂ)⁻¹ ^ 2)^n) *
      normalizedCharacter a b)
      (∫ w, normalizedCharacterSynthesis c (w*b) ∂law μ n) := by
  have h := (boundaryIntegral μ n b).hasSum (normalizedCharacterSynthesis_hasSum c)
  simp only [map_smul, smul_eq_mul] at h
  convert h using 1
  funext a
  change _ = c a * (∫ w, normalizedCharacter a (w*b) ∂law μ n)
  rw [frobenius_surface_character μ, mul_assoc]
  rfl

/-- The one-shot Frobenius formula on the unreduced Haar edge product, with
a free boundary holonomy and any element of the central Fourier algebra. -/
theorem frobenius_surface_integral (c : CompactDualL1 G) (n : ℕ) (b : G) :
    HasSum (fun a : IrrepClass G => c a * (((a.dimension : ℂ)⁻¹ ^ 2)^n) *
      normalizedCharacter a b)
      (∫ h : Fin n → G × G, normalizedCharacterSynthesis c (word n h * b)
        ∂Measure.pi (fun _ : Fin n => μ.prod μ)) := by
  have hw := word_measurePreserving μ n
  have hx : Continuous (fun x : G => normalizedCharacterSynthesis c (x*b)) :=
    (normalizedCharacterSynthesis c).continuous.comp (continuous_id.mul continuous_const)
  have q := frobenius_surface_boundary μ c n b
  rw [← hw.map_eq, integral_map hw.measurable.aemeasurable hx.aestronglyMeasurable] at q
  exact q

end TruthMines.Core.MeasureTheory.GaugeTheory.SurfaceHolonomy
