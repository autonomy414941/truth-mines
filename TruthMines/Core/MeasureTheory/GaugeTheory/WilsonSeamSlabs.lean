module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SlabPath
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabMarkov

/-!
# Two-slab identity for the original periodic Wilson measure

The endpoints are ordinary spatial link fields. All temporal links
have been integrated at fixed endpoints. The short and long partition
functions are identified with the unmodified Wilson integrals with no
additional comparison constant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamSlabs

open _root_.MeasureTheory WilsonTransfer FixedSpatialVacuum
open WilsonShapeTwo WilsonSlabExit SlabPowers SlabContrast

variable (N : ℕ) (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (β : ℝ)

local notation "X" => SliceSpace S N
local notation "μs" => sunProductHaar N (SliceLink S)

/-- A real-valued form of the actual projected one-step kernel. -/
def layer : C(X × X, ℝ) :=
  ⟨fun z => (vacuumKernel β z).re, Complex.continuous_re.comp (vacuumKernel β).continuous⟩

theorem positive_layer (z : X × X) : 0 < layer N S β z :=
  vacuumKernel_pos β z.1 z.2

theorem symm_layer (x y : X) : layer N S β (x,y) = layer N S β (y,x) :=
  congrArg Complex.re (vacuumKernel_swap β x y)

theorem layer_integral (x y : X) :
    (∫ g, (slabWilsonWeight β x y g : ℂ) ∂vertexHaar S N) = (layer N S β (x,y) : ℂ) := by
  change _ = ((vacuumKernel β (x,y)).re : ℂ)
  rw [integral_complex_ofReal, vacuumKernel_real, vacuumKernel_eq_ofReal_slab]

variable {β}

/-- The cyclic integral at all positive periods. -/
theorem masses (hβ : 0 ≤ β) (n : ℕ) :
    loop μs (layer N S β) n = partitionFunction N (Fin.cons (n+1) S) β := by
  obtain ⟨ι, e, -⟩ :=
    exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N S hβ
  have h := (spatialPhysicalWilsonTransfer_hasSum_periodicKernel hβ n e).unique
    (partitionFunction_hasSum_physicalWilsonTransfer (L := Fin.cons (n+1) S) hβ e)
  simp only [layer_integral] at h
  rw [FiniteKernelTrace.integral_zmod_closedPath μs
    (fun z => (layer N S β z : ℂ)) n] at h
  apply Complex.ofReal_inj.mp
  rw [← loop_path]
  simpa only [path, ← Complex.ofReal_prod, ← Complex.ofReal_mul, integral_complex_ofReal] using h

variable (β)

/-- Genuine width t, instantiated below only for positive t. -/
def band (t : ℕ) := slab μs (layer N S β) (t-1)

theorem positive_band (t : ℕ) (z : X × X) : 0 < band N S β t z :=
  positive μs (positive_layer N S β) _ _

/-- Aspect-two torus, with t the width of *each* half of the short time circle. -/
abbrev side (t : ℕ) := axes (2*(2*t)) (2*(2*t)) (2*(2*t))

variable {β} (t : ℕ) [NeZero t]

theorem ends (hβ : 0 ≤ β) :
    EndLaw (sunProductHaar N (SliceLink (side t))) (sunProductHaar N (SliceLink (side t)))
      (original N β (2*t)) (band N (side t) β t) (band N (side t) β t) := by
  have ht := NeZero.pos t
  apply endLaw _ (positive_layer N (side t) β) (symm_layer N (side t) β) (t-1)
  · rw [masses N (side t) hβ]
    exact partitionFunction_congr (N := N) (L₂ := Fin.cons (2*t) (side t)) (by
      rw [show 2*(t-1)+1+1 = 2*t by omega]) β
  · rw [masses N (side t) hβ]
    exact partitionFunction_congr (N := N) (L₂ := Fin.cons (2*(2*t)) (side t)) (by
      rw [show 2*(2*(t-1)+1)+1+1 = 2*(2*t) by omega]) β

/-- Exact normalized loss measured on independent short tori. -/
def lossMean (β : ℝ) : ℝ :=
  let μ := sunProductHaar N (SliceLink (side t))
  let K := band N (side t) β t
  (∫ z, bill K K z ∂(μ.prod μ).prod (μ.prod μ)) / (original N β (2*t)).small^2

theorem lossMean_eq (hβ : 0 ≤ β) :
    lossMean N t β = 1 - (original N β (2*t)).big / (original N β (2*t)).small^2 := by
  have he := ends N t hβ
  have e := (two_slabs he.mf he.mg he.pf he.pg he.brief.1 he.full.1).2.2 rfl
  rw [he.brief.2, he.full.2] at e
  unfold lossMean
  dsimp only
  rw [← e, sub_div, div_self (pow_pos (original N β (2*t)).s 2).ne']
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamSlabs
