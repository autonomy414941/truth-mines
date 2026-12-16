import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Matrix
import TruthMines.SelfSimilarVacuumTwist.SpacetimeRicci

/-!
# Exact Homothetic Self-Similarity and Linearized 4D Ricci Vanishing of `g^(1)_FG`

This module proves directly from the 4D Cartesian coordinate definitions in `SpacetimeRicci.lean`
that the axial quadrupole Fefferman–Graham seed wave `fgAxialQuadrupoleWave` (`g^(1)_FG`) satisfies:

1. Infinitesimal homothetic self-similarity `L_K g^(1)_FG = 2 g^(1)_FG` both on `{r > 0}` and
   intrinsically (`lieDerivMetricWithin`) on the closed double-cone wedge `SelfSimilarDoubleCone`;
2. Exact directional `ε`-derivative identification `(d / dε)|_{ε=0} Γ(η + ε h) = DΓ_η(h)` around
   Minkowski spacetime `η`;
3. Exact `4 × 4` Cartesian linearized Einstein vacuum vanishing `D Ric_η(g^(1)_FG) = 0` both on
   `{r > 0}` and intrinsically (`linearizedRicciWithin`) on `SelfSimilarDoubleCone` (including both
   boundary null cones `IncomingNullCone` and `OutgoingNullCone`).
-/

set_option autoImplicit false

namespace TruthMines.SelfSimilarVacuumTwist

/-! ## Cartesian Partial Derivative Rules and Quotient-by-`r^k` Differentiation -/

/-- `Fin 4` selector with `O(1)` `simp` reduction rules on `0, 1, 2, 3`. -/
def fin4Select {T : Type*} (a b c d : T) (i : Fin 4) : T :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

@[simp] theorem fin4Select_zero {T : Type*} (a b c d : T) : fin4Select a b c d 0 = a := rfl
@[simp] theorem fin4Select_one {T : Type*} (a b c d : T) : fin4Select a b c d 1 = b := rfl
@[simp] theorem fin4Select_two {T : Type*} (a b c d : T) : fin4Select a b c d 2 = c := rfl
@[simp] theorem fin4Select_three {T : Type*} (a b c d : T) : fin4Select a b c d 3 = d := rfl
@[simp] theorem fin4Select_mk_zero {T : Type*} (a b c d : T) (h : 0 < 4) :
    fin4Select a b c d ⟨0, h⟩ = a := rfl
@[simp] theorem fin4Select_mk_one {T : Type*} (a b c d : T) (h : 1 < 4) :
    fin4Select a b c d ⟨1, h⟩ = b := rfl
@[simp] theorem fin4Select_mk_two {T : Type*} (a b c d : T) (h : 2 < 4) :
    fin4Select a b c d ⟨2, h⟩ = c := rfl
@[simp] theorem fin4Select_mk_three {T : Type*} (a b c d : T) (h : 3 < 4) :
    fin4Select a b c d ⟨3, h⟩ = d := rfl

/-- Spatial projection `(0, x₁, x₂, x₃)_α`. -/
def spatialCoord (α : Fin 4) : Spacetime4 → ℝ :=
  fin4Select (fun _ => 0) (fun x => x 1) (fun x => x 2) (fun x => x 3) α

/-- First partial derivative `∂_β (spatialCoord α)(x)`. -/
def spatialCoordDeriv1 (α β : Fin 4) : ℝ :=
  fin4Select
    (fin4Select 0 0 0 0)
    (fin4Select 0 1 0 0)
    (fin4Select 0 0 1 0)
    (fin4Select 0 0 0 1) α β

theorem partialDeriv_of_hasFDerivAt {f : Spacetime4 → ℝ} {f' : Spacetime4 →L[ℝ] ℝ}
    {x : Spacetime4} (hf : HasFDerivAt f f' x) (α : Fin 4) :
    partialDeriv f α x = f' (Pi.single α 1) := by
  rw [partialDeriv, hf.fderiv]

theorem partialDeriv_add {f g : Spacetime4 → ℝ} {x : Spacetime4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin 4) :
    partialDeriv (fun y => f y + g y) α x = partialDeriv f α x + partialDeriv g α x := by
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [partialDeriv_of_hasFDerivAt h]
  rfl

theorem partialDeriv_sub {f g : Spacetime4 → ℝ} {x : Spacetime4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin 4) :
    partialDeriv (fun y => f y - g y) α x = partialDeriv f α x - partialDeriv g α x := by
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [partialDeriv_of_hasFDerivAt h]
  rfl

theorem partialDeriv_neg (f : Spacetime4 → ℝ) (α : Fin 4) (x : Spacetime4) :
    partialDeriv (fun y => -f y) α x = -partialDeriv f α x := by
  unfold partialDeriv
  have hneg : (fun y => -f y) = -f := rfl
  rw [hneg, fderiv_neg]
  rfl

theorem partialDeriv_const_mul (c : ℝ) {f : Spacetime4 → ℝ} {x : Spacetime4}
    (hf : DifferentiableAt ℝ f x) (α : Fin 4) :
    partialDeriv (fun y => c * f y) α x = c * partialDeriv f α x := by
  have h : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [partialDeriv_of_hasFDerivAt h]
  simp [partialDeriv]

theorem partialDeriv_mul {f g : Spacetime4 → ℝ} {x : Spacetime4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin 4) :
    partialDeriv (fun y => f y * g y) α x =
      partialDeriv f α x * g x + f x * partialDeriv g α x := by
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [partialDeriv_of_hasFDerivAt h]
  simp [partialDeriv]
  ring

theorem partialDeriv_pow {f : Spacetime4 → ℝ} {x : Spacetime4}
    (hf : DifferentiableAt ℝ f x) (n : ℕ) (α : Fin 4) :
    partialDeriv (fun y => f y ^ n) α x = (n : ℝ) * f x ^ (n - 1) * partialDeriv f α x := by
  have h := hf.hasFDerivAt.pow n
  change HasFDerivAt (fun y => f y ^ n) _ x at h
  rw [partialDeriv_of_hasFDerivAt h]
  simp [partialDeriv, smul_eq_mul, mul_assoc]

theorem differentiableAt_coord (μ : Fin 4) (x : Spacetime4) :
    DifferentiableAt ℝ (fun y : Spacetime4 => y μ) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).differentiableAt

theorem differentiableAt_spatialCoord (α : Fin 4) (x : Spacetime4) :
    DifferentiableAt ℝ (spatialCoord α) x := by
  fin_cases α
  · exact differentiableAt_const (0 : ℝ)
  · exact differentiableAt_coord 1 x
  · exact differentiableAt_coord 2 x
  · exact differentiableAt_coord 3 x

theorem partialDeriv_spatialCoord (α β : Fin 4) (x : Spacetime4) :
    partialDeriv (spatialCoord α) β x = spatialCoordDeriv1 α β := by
  fin_cases α <;> fin_cases β <;>
    simp [spatialCoord, spatialCoordDeriv1, partialDeriv_const, partialDeriv_coord]

theorem differentiableAt_spatialRadiusSq (x : Spacetime4) :
    DifferentiableAt ℝ spatialRadiusSq x := by
  unfold spatialRadiusSq
  exact (((differentiableAt_coord 1 x).fun_pow 2).fun_add
    ((differentiableAt_coord 2 x).fun_pow 2)).fun_add
    ((differentiableAt_coord 3 x).fun_pow 2)

theorem partialDeriv_spatialRadiusSq (α : Fin 4) (x : Spacetime4) :
    partialDeriv spatialRadiusSq α x = 2 * spatialCoord α x := by
  have d1 := differentiableAt_coord 1 x
  have d2 := differentiableAt_coord 2 x
  have d3 := differentiableAt_coord 3 x
  change partialDeriv (fun y => (y 1 ^ 2 + y 2 ^ 2) + y 3 ^ 2) α x = _
  rw [partialDeriv_add ((d1.fun_pow 2).fun_add (d2.fun_pow 2)) (d3.fun_pow 2),
    partialDeriv_add (d1.fun_pow 2) (d2.fun_pow 2),
    partialDeriv_pow d1 2, partialDeriv_pow d2 2, partialDeriv_pow d3 2,
    partialDeriv_coord, partialDeriv_coord, partialDeriv_coord]
  fin_cases α <;> simp [spatialCoord]

theorem differentiableAt_spatialRadius {x : Spacetime4} (hr : 0 < spatialRadiusSq x) :
    DifferentiableAt ℝ spatialRadius x :=
  (differentiableAt_spatialRadiusSq x).sqrt (ne_of_gt hr)

theorem partialDeriv_spatialRadius {x : Spacetime4} (hr : 0 < spatialRadiusSq x) (α : Fin 4) :
    partialDeriv spatialRadius α x = spatialCoord α x / spatialRadius x := by
  have hf : HasFDerivAt spatialRadius
      ((1 / (2 * Real.sqrt (spatialRadiusSq x))) • fderiv ℝ spatialRadiusSq x) x :=
    ((differentiableAt_spatialRadiusSq x).hasFDerivAt).sqrt (ne_of_gt hr)
  rw [partialDeriv_of_hasFDerivAt hf]
  change (1 / (2 * Real.sqrt (spatialRadiusSq x))) * partialDeriv spatialRadiusSq α x = _
  rw [partialDeriv_spatialRadiusSq, ← spatialRadius]
  have hrpos : 0 < spatialRadius x := Real.sqrt_pos.mpr hr
  field_simp [ne_of_gt hrpos]

theorem hasFDerivAt_inv_comp {D : Spacetime4 → ℝ} {x : Spacetime4}
    (hD : DifferentiableAt ℝ D x) (hne : D x ≠ 0) :
    HasFDerivAt (fun y => (D y)⁻¹) ((-(D x ^ 2)⁻¹) • fderiv ℝ D x) x :=
  (hasDerivAt_inv hne).comp_hasFDerivAt x hD.hasFDerivAt

theorem differentiableAt_div_two_spatialRadius_pow {P : Spacetime4 → ℝ} {x : Spacetime4}
    (hP : DifferentiableAt ℝ P x) (hr : 0 < spatialRadiusSq x) (k : ℕ) :
    DifferentiableAt ℝ (fun y => P y / (2 * spatialRadius y ^ k)) x := by
  have hrpos : 0 < spatialRadius x := Real.sqrt_pos.mpr hr
  have hd_den : DifferentiableAt ℝ (fun y => 2 * spatialRadius y ^ k) x :=
    (differentiableAt_const (2 : ℝ)).fun_mul ((differentiableAt_spatialRadius hr).fun_pow k)
  have hden_ne : 2 * spatialRadius x ^ k ≠ 0 := by positivity
  have hrew : (fun y => P y / (2 * spatialRadius y ^ k)) =
      fun y => P y * (2 * spatialRadius y ^ k)⁻¹ := by
    funext y; exact div_eq_mul_inv _ _
  rw [hrew]
  exact hP.fun_mul (hasFDerivAt_inv_comp hd_den hden_ne).differentiableAt

theorem partialDeriv_div_two_spatialRadius_pow {P : Spacetime4 → ℝ} {x : Spacetime4}
    (hP : DifferentiableAt ℝ P x) (hr : 0 < spatialRadiusSq x) (k : ℕ) (α : Fin 4) :
    partialDeriv (fun y => P y / (2 * spatialRadius y ^ k)) α x =
      (spatialRadiusSq x * partialDeriv P α x - (k : ℝ) * spatialCoord α x * P x) /
        (2 * spatialRadius x ^ (k + 2)) := by
  have hrpos : 0 < spatialRadius x := Real.sqrt_pos.mpr hr
  have hr_ne : spatialRadius x ≠ 0 := ne_of_gt hrpos
  have hr_sq : spatialRadius x ^ 2 = spatialRadiusSq x := Real.sq_sqrt (le_of_lt hr)
  have hd_den : DifferentiableAt ℝ (fun y => 2 * spatialRadius y ^ k) x :=
    (differentiableAt_const (2 : ℝ)).fun_mul ((differentiableAt_spatialRadius hr).fun_pow k)
  have hden_ne : 2 * spatialRadius x ^ k ≠ 0 := by positivity
  have hinv := hasFDerivAt_inv_comp hd_den hden_ne
  have hrew : (fun y => P y / (2 * spatialRadius y ^ k)) =
      fun y => P y * (2 * spatialRadius y ^ k)⁻¹ := by
    funext y; exact div_eq_mul_inv _ _
  have hinv_pd : partialDeriv (fun y => (2 * spatialRadius y ^ k)⁻¹) α x =
      -((2 * spatialRadius x ^ k) ^ 2)⁻¹ *
        partialDeriv (fun y => 2 * spatialRadius y ^ k) α x := by
    rw [partialDeriv_of_hasFDerivAt hinv]
    rfl
  rw [hrew, partialDeriv_mul hP hinv.differentiableAt, hinv_pd,
    partialDeriv_const_mul 2 ((differentiableAt_spatialRadius hr).fun_pow k),
    partialDeriv_pow (differentiableAt_spatialRadius hr) k,
    partialDeriv_spatialRadius hr]
  cases k with
  | zero =>
      simp only [Nat.cast_zero, pow_zero, zero_add, zero_mul, sub_zero, mul_one]
      rw [← hr_sq]
      field_simp [hr_ne]
      ring
  | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [← hr_sq]
      have hpow1 : spatialRadius x ^ (m + 1) = spatialRadius x ^ m * spatialRadius x :=
        pow_succ _ m
      have hpow3 : spatialRadius x ^ (m + 1 + 2) =
          spatialRadius x ^ m * spatialRadius x ^ 3 := by ring
      rw [hpow1, hpow3]
      field_simp [hr_ne]
      ring

/-! ## Polynomial Numerators and Derivatives of `fgAxialQuadrupoleWave` -/

def fgPolyA (x : Spacetime4) : ℝ :=
  3 * x 3 * x 0 * (x 0 ^ 2 + spatialRadiusSq x)

def fgPolyB (x : Spacetime4) : ℝ :=
  3 * x 3 * (3 * x 0 ^ 2 - spatialRadiusSq x)

def fgWaveFactor1Num (μ : Fin 4) (x : Spacetime4) : ℝ :=
  fin4Select (fgPolyA x) (-(fgPolyB x * x 1)) (-(fgPolyB x * x 2)) (-(fgPolyB x * x 3)) μ

/-- `O(1)`-reducible coordinate formula for `azimuthalKillingVec x μ = (0, -x₂, x₁, 0)_μ`. -/
def azimCoord (μ : Fin 4) : Spacetime4 → ℝ :=
  fin4Select (fun _ => 0) (fun x => -x 2) (fun x => x 1) (fun _ => 0) μ

theorem azimuthalKillingVec_eq_azimCoord (μ : Fin 4) (x : Spacetime4) :
    azimuthalKillingVec x μ = azimCoord μ x := by
  fin_cases μ <;> rfl

def fgQuadrupoleNum (μ ν : Fin 4) (x : Spacetime4) : ℝ :=
  fgWaveFactor1Num μ x * azimCoord ν x +
    azimCoord μ x * fgWaveFactor1Num ν x

theorem fgAxialQuadrupoleWave_eq_num_div (x : Spacetime4) (μ ν : Fin 4) :
    fgAxialQuadrupoleWave x μ ν =
      fgQuadrupoleNum μ ν x / (2 * spatialRadius x ^ 5) := by
  fin_cases μ <;> fin_cases ν <;>
    (simp [fgAxialQuadrupoleWave, fgWaveFactor1, fgQuadrupoleNum, fgWaveFactor1Num,
       fgPolyA, fgPolyB, azimuthalKillingVec, azimCoord, div_eq_mul_inv]
     try ring)

def fgPolyADeriv1 (α : Fin 4) (x : Spacetime4) : ℝ :=
  fin4Select
    (3 * x 3 * (3 * x 0 ^ 2 + spatialRadiusSq x))
    (6 * x 3 * x 0 * x 1)
    (6 * x 3 * x 0 * x 2)
    (3 * x 0 * (x 0 ^ 2 + spatialRadiusSq x) + 6 * x 3 ^ 2 * x 0) α

def fgPolyBDeriv1 (α : Fin 4) (x : Spacetime4) : ℝ :=
  fin4Select
    (18 * x 3 * x 0)
    (-6 * x 3 * x 1)
    (-6 * x 3 * x 2)
    (3 * (3 * x 0 ^ 2 - spatialRadiusSq x) - 6 * x 3 ^ 2) α

theorem differentiableAt_fgPolyA (x : Spacetime4) : DifferentiableAt ℝ fgPolyA x := by
  unfold fgPolyA
  exact (((differentiableAt_const (3 : ℝ)).fun_mul (differentiableAt_coord 3 x)).fun_mul
    (differentiableAt_coord 0 x)).fun_mul
    (((differentiableAt_coord 0 x).fun_pow 2).fun_add (differentiableAt_spatialRadiusSq x))

theorem differentiableAt_fgPolyB (x : Spacetime4) : DifferentiableAt ℝ fgPolyB x := by
  unfold fgPolyB
  exact ((differentiableAt_const (3 : ℝ)).fun_mul (differentiableAt_coord 3 x)).fun_mul
    (((differentiableAt_const (3 : ℝ)).fun_mul ((differentiableAt_coord 0 x).fun_pow 2)).fun_sub
      (differentiableAt_spatialRadiusSq x))

theorem partialDeriv_fgPolyA (α : Fin 4) (x : Spacetime4) :
    partialDeriv fgPolyA α x = fgPolyADeriv1 α x := by
  have d0 := differentiableAt_coord 0 x
  have d3 := differentiableAt_coord 3 x
  have dr2 := differentiableAt_spatialRadiusSq x
  change partialDeriv (fun y => ((3 * y 3) * y 0) * (y 0 ^ 2 + spatialRadiusSq y)) α x = _
  rw [partialDeriv_mul (((differentiableAt_const (3 : ℝ)).fun_mul d3).fun_mul d0)
      ((d0.fun_pow 2).fun_add dr2),
    partialDeriv_mul ((differentiableAt_const (3 : ℝ)).fun_mul d3) d0,
    partialDeriv_const_mul 3 d3,
    partialDeriv_add (d0.fun_pow 2) dr2, partialDeriv_pow d0 2,
    partialDeriv_spatialRadiusSq, partialDeriv_coord, partialDeriv_coord]
  fin_cases α <;> (simp [fgPolyADeriv1, spatialCoord]; try ring)

theorem partialDeriv_fgPolyB (α : Fin 4) (x : Spacetime4) :
    partialDeriv fgPolyB α x = fgPolyBDeriv1 α x := by
  have d0 := differentiableAt_coord 0 x
  have d3 := differentiableAt_coord 3 x
  have dr2 := differentiableAt_spatialRadiusSq x
  change partialDeriv (fun y => (3 * y 3) * (3 * y 0 ^ 2 - spatialRadiusSq y)) α x = _
  rw [partialDeriv_mul ((differentiableAt_const (3 : ℝ)).fun_mul d3)
      (((differentiableAt_const (3 : ℝ)).fun_mul (d0.fun_pow 2)).fun_sub dr2),
    partialDeriv_const_mul 3 d3,
    partialDeriv_sub ((differentiableAt_const (3 : ℝ)).fun_mul (d0.fun_pow 2)) dr2,
    partialDeriv_const_mul 3 (d0.fun_pow 2), partialDeriv_pow d0 2,
    partialDeriv_spatialRadiusSq, partialDeriv_coord, partialDeriv_coord]
  fin_cases α <;> (simp [fgPolyBDeriv1, spatialCoord]; try ring)

theorem differentiableAt_azimCoord (μ : Fin 4) (x : Spacetime4) :
    DifferentiableAt ℝ (azimCoord μ) x := by
  fin_cases μ
  · exact differentiableAt_const (0 : ℝ)
  · exact (differentiableAt_coord 2 x).fun_neg
  · exact differentiableAt_coord 1 x
  · exact differentiableAt_const (0 : ℝ)

def azimuthalKillingDeriv1 (μ α : Fin 4) : ℝ :=
  fin4Select
    (fin4Select 0 0 0 0)
    (fin4Select 0 0 (-1) 0)
    (fin4Select 0 1 0 0)
    (fin4Select 0 0 0 0) μ α

theorem partialDeriv_azimCoord (μ α : Fin 4) (x : Spacetime4) :
    partialDeriv (azimCoord μ) α x = azimuthalKillingDeriv1 μ α := by
  fin_cases μ <;> fin_cases α <;>
    simp [azimCoord, azimuthalKillingDeriv1, partialDeriv_const, partialDeriv_neg,
      partialDeriv_coord]

def fgWaveFactor1NumDeriv1 (μ α : Fin 4) (x : Spacetime4) : ℝ :=
  fin4Select
    (fgPolyADeriv1 α x)
    (-(fgPolyBDeriv1 α x * x 1 + fgPolyB x * spatialCoordDeriv1 1 α))
    (-(fgPolyBDeriv1 α x * x 2 + fgPolyB x * spatialCoordDeriv1 2 α))
    (-(fgPolyBDeriv1 α x * x 3 + fgPolyB x * spatialCoordDeriv1 3 α)) μ

theorem differentiableAt_fgWaveFactor1Num (μ : Fin 4) (x : Spacetime4) :
    DifferentiableAt ℝ (fgWaveFactor1Num μ) x := by
  fin_cases μ
  · exact differentiableAt_fgPolyA x
  · exact ((differentiableAt_fgPolyB x).fun_mul (differentiableAt_coord 1 x)).fun_neg
  · exact ((differentiableAt_fgPolyB x).fun_mul (differentiableAt_coord 2 x)).fun_neg
  · exact ((differentiableAt_fgPolyB x).fun_mul (differentiableAt_coord 3 x)).fun_neg

theorem partialDeriv_fgWaveFactor1Num (μ α : Fin 4) (x : Spacetime4) :
    partialDeriv (fgWaveFactor1Num μ) α x = fgWaveFactor1NumDeriv1 μ α x := by
  fin_cases μ
  · exact partialDeriv_fgPolyA α x
  · change partialDeriv (fun y => -(fgPolyB y * y 1)) α x = _
    rw [partialDeriv_neg, partialDeriv_mul (differentiableAt_fgPolyB x) (differentiableAt_coord 1 x),
      partialDeriv_fgPolyB, partialDeriv_coord]
    fin_cases α <;> simp [fgWaveFactor1NumDeriv1, spatialCoordDeriv1]
  · change partialDeriv (fun y => -(fgPolyB y * y 2)) α x = _
    rw [partialDeriv_neg, partialDeriv_mul (differentiableAt_fgPolyB x) (differentiableAt_coord 2 x),
      partialDeriv_fgPolyB, partialDeriv_coord]
    fin_cases α <;> simp [fgWaveFactor1NumDeriv1, spatialCoordDeriv1]
  · change partialDeriv (fun y => -(fgPolyB y * y 3)) α x = _
    rw [partialDeriv_neg, partialDeriv_mul (differentiableAt_fgPolyB x) (differentiableAt_coord 3 x),
      partialDeriv_fgPolyB, partialDeriv_coord]
    fin_cases α <;> simp [fgWaveFactor1NumDeriv1, spatialCoordDeriv1]

def fgQuadrupoleNumDeriv1 (μ ν α : Fin 4) (x : Spacetime4) : ℝ :=
  fgWaveFactor1NumDeriv1 μ α x * azimCoord ν x +
    fgWaveFactor1Num μ x * azimuthalKillingDeriv1 ν α +
    azimuthalKillingDeriv1 μ α * fgWaveFactor1Num ν x +
    azimCoord μ x * fgWaveFactor1NumDeriv1 ν α x

theorem differentiableAt_fgQuadrupoleNum (μ ν : Fin 4) (x : Spacetime4) :
    DifferentiableAt ℝ (fgQuadrupoleNum μ ν) x := by
  unfold fgQuadrupoleNum
  exact ((differentiableAt_fgWaveFactor1Num μ x).fun_mul
      (differentiableAt_azimCoord ν x)).fun_add
    ((differentiableAt_azimCoord μ x).fun_mul
      (differentiableAt_fgWaveFactor1Num ν x))

theorem partialDeriv_fgQuadrupoleNum (μ ν α : Fin 4) (x : Spacetime4) :
    partialDeriv (fgQuadrupoleNum μ ν) α x = fgQuadrupoleNumDeriv1 μ ν α x := by
  change partialDeriv (fun y =>
    fgWaveFactor1Num μ y * azimCoord ν y +
      azimCoord μ y * fgWaveFactor1Num ν y) α x = _
  rw [partialDeriv_add
      ((differentiableAt_fgWaveFactor1Num μ x).fun_mul (differentiableAt_azimCoord ν x))
      ((differentiableAt_azimCoord μ x).fun_mul (differentiableAt_fgWaveFactor1Num ν x)),
    partialDeriv_mul (differentiableAt_fgWaveFactor1Num μ x)
      (differentiableAt_azimCoord ν x),
    partialDeriv_mul (differentiableAt_azimCoord μ x)
      (differentiableAt_fgWaveFactor1Num ν x),
    partialDeriv_fgWaveFactor1Num, partialDeriv_fgWaveFactor1Num,
    partialDeriv_azimCoord, partialDeriv_azimCoord]
  unfold fgQuadrupoleNumDeriv1
  ring

def fgQuadrupoleFirstDerivNum (μ ν α : Fin 4) (x : Spacetime4) : ℝ :=
  spatialRadiusSq x * fgQuadrupoleNumDeriv1 μ ν α x -
    5 * spatialCoord α x * fgQuadrupoleNum μ ν x

theorem differentiableAt_fgAxialQuadrupoleWave {x : Spacetime4}
    (hr : 0 < spatialRadiusSq x) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y => fgAxialQuadrupoleWave y μ ν) x := by
  have hfun : (fun y => fgAxialQuadrupoleWave y μ ν) =
      fun y => fgQuadrupoleNum μ ν y / (2 * spatialRadius y ^ 5) := by
    funext y; exact fgAxialQuadrupoleWave_eq_num_div y μ ν
  rw [hfun]
  exact differentiableAt_div_two_spatialRadius_pow (differentiableAt_fgQuadrupoleNum μ ν x) hr 5

theorem partialDeriv_fgAxialQuadrupoleWave {x : Spacetime4}
    (hr : 0 < spatialRadiusSq x) (μ ν α : Fin 4) :
    partialDeriv (fun y => fgAxialQuadrupoleWave y μ ν) α x =
      fgQuadrupoleFirstDerivNum μ ν α x / (2 * spatialRadius x ^ 7) := by
  have hfun : (fun y => fgAxialQuadrupoleWave y μ ν) =
      fun y => fgQuadrupoleNum μ ν y / (2 * spatialRadius y ^ 5) := by
    funext y; exact fgAxialQuadrupoleWave_eq_num_div y μ ν
  rw [hfun, partialDeriv_div_two_spatialRadius_pow (differentiableAt_fgQuadrupoleNum μ ν x) hr 5,
    partialDeriv_fgQuadrupoleNum]
  rfl

/-- Exact infinitesimal homothetic self-similarity `L_K g^(1)_FG(x) = 2 g^(1)_FG(x)` on `{r > 0}`. -/
theorem lieDerivMetric_fgAxialQuadrupoleWave {x : Spacetime4} (hr : 0 < spatialRadiusSq x) :
    lieDerivMetric homotheticVec fgAxialQuadrupoleWave x =
      (2 : ℝ) • fgAxialQuadrupoleWave x := by
  ext μ ν
  rw [lieDerivMetric_homotheticVec_apply]
  have heuler :
      (∑ α : Fin 4, x α * partialDeriv (fun y => fgAxialQuadrupoleWave y μ ν) α x) = 0 := by
    simp only [partialDeriv_fgAxialQuadrupoleWave hr]
    rw [Fin.sum_univ_four]
    have hnum :
        x 0 * fgQuadrupoleFirstDerivNum μ ν 0 x +
        x 1 * fgQuadrupoleFirstDerivNum μ ν 1 x +
        x 2 * fgQuadrupoleFirstDerivNum μ ν 2 x +
        x 3 * fgQuadrupoleFirstDerivNum μ ν 3 x = 0 := by
      fin_cases μ <;> fin_cases ν <;>
        (simp only [fgQuadrupoleFirstDerivNum, fgQuadrupoleNumDeriv1, fgQuadrupoleNum]
         simp only [fgWaveFactor1NumDeriv1, fgWaveFactor1Num, azimCoord, azimuthalKillingDeriv1,
           spatialCoord, spatialCoordDeriv1,
           fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
           fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three,
           mul_zero, zero_mul, add_zero, zero_add, sub_zero]
         try (simp only [fgPolyADeriv1, fgPolyBDeriv1, fgPolyA, fgPolyB, spatialRadiusSq,
           fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
              ring))
    have hdiv :
        x 0 * (fgQuadrupoleFirstDerivNum μ ν 0 x / (2 * spatialRadius x ^ 7)) +
        x 1 * (fgQuadrupoleFirstDerivNum μ ν 1 x / (2 * spatialRadius x ^ 7)) +
        x 2 * (fgQuadrupoleFirstDerivNum μ ν 2 x / (2 * spatialRadius x ^ 7)) +
        x 3 * (fgQuadrupoleFirstDerivNum μ ν 3 x / (2 * spatialRadius x ^ 7)) =
        (x 0 * fgQuadrupoleFirstDerivNum μ ν 0 x +
         x 1 * fgQuadrupoleFirstDerivNum μ ν 1 x +
         x 2 * fgQuadrupoleFirstDerivNum μ ν 2 x +
         x 3 * fgQuadrupoleFirstDerivNum μ ν 3 x) / (2 * spatialRadius x ^ 7) := by ring
    rw [hdiv, hnum, zero_div]
  rw [heuler, zero_add, Matrix.smul_apply, smul_eq_mul]

/-- Domain-intrinsic homothetic self-similarity `L^W_K g^(1)_FG(x) = 2 g^(1)_FG(x)` everywhere on
`SelfSimilarDoubleCone`. -/
theorem lieDerivMetricWithin_fgAxialQuadrupoleWave {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec fgAxialQuadrupoleWave x =
      (2 : ℝ) • fgAxialQuadrupoleWave x := by
  have hud := uniqueDiffOn_selfSimilarDoubleCone x hx
  ext μ ν
  rw [lieDerivMetricWithin_homotheticVec_apply _ hud]
  have hconv :
      (∑ α : Fin 4, x α * partialDerivWithin SelfSimilarDoubleCone
        (fun y => fgAxialQuadrupoleWave y μ ν) α x) =
      (∑ α : Fin 4, x α * partialDeriv (fun y => fgAxialQuadrupoleWave y μ ν) α x) := by
    apply Finset.sum_congr rfl
    intro α _
    rw [partialDerivWithin_eq_partialDeriv hud
      (differentiableAt_fgAxialQuadrupoleWave hx.1 μ ν)]
  rw [hconv]
  have h1 := congr_fun (congr_fun (lieDerivMetric_fgAxialQuadrupoleWave hx.1) μ) ν
  rw [lieDerivMetric_homotheticVec_apply] at h1
  exact h1

/-! ## Second Partial Derivatives and Linearized 4D Ricci Vanishing `D Ric_η(g^(1)_FG) = 0` -/

def fgPolyADeriv2 (α β : Fin 4) (x : Spacetime4) : ℝ :=
  fin4Select
    (fin4Select (18 * x 3 * x 0) (6 * x 3 * x 1) (6 * x 3 * x 2)
      (3 * (3 * x 0 ^ 2 + spatialRadiusSq x) + 6 * x 3 ^ 2))
    (fin4Select (6 * x 3 * x 1) (6 * x 3 * x 0) 0 (6 * x 0 * x 1))
    (fin4Select (6 * x 3 * x 2) 0 (6 * x 3 * x 0) (6 * x 0 * x 2))
    (fin4Select (3 * (3 * x 0 ^ 2 + spatialRadiusSq x) + 6 * x 3 ^ 2)
      (6 * x 0 * x 1) (6 * x 0 * x 2) (18 * x 0 * x 3)) α β

def fgPolyBDeriv2 (α β : Fin 4) (x : Spacetime4) : ℝ :=
  fin4Select
    (fin4Select (18 * x 3) 0 0 (18 * x 0))
    (fin4Select 0 (-6 * x 3) 0 (-6 * x 1))
    (fin4Select 0 0 (-6 * x 3) (-6 * x 2))
    (fin4Select (18 * x 0) (-6 * x 1) (-6 * x 2) (-18 * x 3)) α β

theorem differentiableAt_fgPolyADeriv1 (α : Fin 4) (x : Spacetime4) :
    DifferentiableAt ℝ (fgPolyADeriv1 α) x := by
  have d0 := differentiableAt_coord 0 x
  have d1 := differentiableAt_coord 1 x
  have d2 := differentiableAt_coord 2 x
  have d3 := differentiableAt_coord 3 x
  have dr2 := differentiableAt_spatialRadiusSq x
  fin_cases α
  · exact ((differentiableAt_const (3 : ℝ)).fun_mul d3).fun_mul
      (((differentiableAt_const (3 : ℝ)).fun_mul (d0.fun_pow 2)).fun_add dr2)
  · exact (((differentiableAt_const (6 : ℝ)).fun_mul d3).fun_mul d0).fun_mul d1
  · exact (((differentiableAt_const (6 : ℝ)).fun_mul d3).fun_mul d0).fun_mul d2
  · exact (((differentiableAt_const (3 : ℝ)).fun_mul d0).fun_mul
      ((d0.fun_pow 2).fun_add dr2)).fun_add
      (((differentiableAt_const (6 : ℝ)).fun_mul (d3.fun_pow 2)).fun_mul d0)

theorem differentiableAt_fgPolyBDeriv1 (α : Fin 4) (x : Spacetime4) :
    DifferentiableAt ℝ (fgPolyBDeriv1 α) x := by
  have d0 := differentiableAt_coord 0 x
  have d1 := differentiableAt_coord 1 x
  have d2 := differentiableAt_coord 2 x
  have d3 := differentiableAt_coord 3 x
  have dr2 := differentiableAt_spatialRadiusSq x
  fin_cases α
  · exact ((differentiableAt_const (18 : ℝ)).fun_mul d3).fun_mul d0
  · exact ((differentiableAt_const (-6 : ℝ)).fun_mul d3).fun_mul d1
  · exact ((differentiableAt_const (-6 : ℝ)).fun_mul d3).fun_mul d2
  · exact ((differentiableAt_const (3 : ℝ)).fun_mul
      (((differentiableAt_const (3 : ℝ)).fun_mul (d0.fun_pow 2)).fun_sub dr2)).fun_sub
      ((differentiableAt_const (6 : ℝ)).fun_mul (d3.fun_pow 2))

theorem partialDeriv_fgPolyADeriv1 (α β : Fin 4) (x : Spacetime4) :
    partialDeriv (fgPolyADeriv1 α) β x = fgPolyADeriv2 α β x := by
  have d0 := differentiableAt_coord 0 x
  have d1 := differentiableAt_coord 1 x
  have d2 := differentiableAt_coord 2 x
  have d3 := differentiableAt_coord 3 x
  have dr2 := differentiableAt_spatialRadiusSq x
  fin_cases α
  · change partialDeriv (fun y => (3 * y 3) * (3 * y 0 ^ 2 + spatialRadiusSq y)) β x = _
    rw [partialDeriv_mul ((differentiableAt_const (3 : ℝ)).fun_mul d3)
        (((differentiableAt_const (3 : ℝ)).fun_mul (d0.fun_pow 2)).fun_add dr2),
      partialDeriv_const_mul 3 d3,
      partialDeriv_add ((differentiableAt_const (3 : ℝ)).fun_mul (d0.fun_pow 2)) dr2,
      partialDeriv_const_mul 3 (d0.fun_pow 2), partialDeriv_pow d0 2,
      partialDeriv_spatialRadiusSq, partialDeriv_coord, partialDeriv_coord]
    fin_cases β <;> (simp [fgPolyADeriv2, spatialCoord]; try ring)
  · change partialDeriv (fun y => ((6 * y 3) * y 0) * y 1) β x = _
    rw [partialDeriv_mul (((differentiableAt_const (6 : ℝ)).fun_mul d3).fun_mul d0) d1,
      partialDeriv_mul ((differentiableAt_const (6 : ℝ)).fun_mul d3) d0,
      partialDeriv_const_mul 6 d3,
      partialDeriv_coord, partialDeriv_coord, partialDeriv_coord]
    fin_cases β <;> simp [fgPolyADeriv2]
  · change partialDeriv (fun y => ((6 * y 3) * y 0) * y 2) β x = _
    rw [partialDeriv_mul (((differentiableAt_const (6 : ℝ)).fun_mul d3).fun_mul d0) d2,
      partialDeriv_mul ((differentiableAt_const (6 : ℝ)).fun_mul d3) d0,
      partialDeriv_const_mul 6 d3,
      partialDeriv_coord, partialDeriv_coord, partialDeriv_coord]
    fin_cases β <;> simp [fgPolyADeriv2]
  · change partialDeriv (fun y =>
        ((3 * y 0) * (y 0 ^ 2 + spatialRadiusSq y)) + ((6 * y 3 ^ 2) * y 0)) β x = _
    rw [partialDeriv_add (((differentiableAt_const (3 : ℝ)).fun_mul d0).fun_mul
        ((d0.fun_pow 2).fun_add dr2))
        (((differentiableAt_const (6 : ℝ)).fun_mul (d3.fun_pow 2)).fun_mul d0),
      partialDeriv_mul ((differentiableAt_const (3 : ℝ)).fun_mul d0)
        ((d0.fun_pow 2).fun_add dr2),
      partialDeriv_const_mul 3 d0,
      partialDeriv_add (d0.fun_pow 2) dr2, partialDeriv_pow d0 2,
      partialDeriv_mul ((differentiableAt_const (6 : ℝ)).fun_mul (d3.fun_pow 2)) d0,
      partialDeriv_const_mul 6 (d3.fun_pow 2), partialDeriv_pow d3 2,
      partialDeriv_spatialRadiusSq, partialDeriv_coord, partialDeriv_coord]
    fin_cases β <;> (simp [fgPolyADeriv2, spatialCoord]; try ring)

theorem partialDeriv_fgPolyBDeriv1 (α β : Fin 4) (x : Spacetime4) :
    partialDeriv (fgPolyBDeriv1 α) β x = fgPolyBDeriv2 α β x := by
  have d0 := differentiableAt_coord 0 x
  have d1 := differentiableAt_coord 1 x
  have d2 := differentiableAt_coord 2 x
  have d3 := differentiableAt_coord 3 x
  have dr2 := differentiableAt_spatialRadiusSq x
  fin_cases α
  · change partialDeriv (fun y => (18 * y 3) * y 0) β x = _
    rw [partialDeriv_mul ((differentiableAt_const (18 : ℝ)).fun_mul d3) d0,
      partialDeriv_const_mul 18 d3, partialDeriv_coord, partialDeriv_coord]
    fin_cases β <;> simp [fgPolyBDeriv2]
  · change partialDeriv (fun y => (-6 * y 3) * y 1) β x = _
    rw [partialDeriv_mul ((differentiableAt_const (-6 : ℝ)).fun_mul d3) d1,
      partialDeriv_const_mul (-6) d3, partialDeriv_coord, partialDeriv_coord]
    fin_cases β <;> simp [fgPolyBDeriv2]
  · change partialDeriv (fun y => (-6 * y 3) * y 2) β x = _
    rw [partialDeriv_mul ((differentiableAt_const (-6 : ℝ)).fun_mul d3) d2,
      partialDeriv_const_mul (-6) d3, partialDeriv_coord, partialDeriv_coord]
    fin_cases β <;> simp [fgPolyBDeriv2]
  · change partialDeriv (fun y =>
        (3 * (3 * y 0 ^ 2 - spatialRadiusSq y)) - (6 * y 3 ^ 2)) β x = _
    rw [partialDeriv_sub ((differentiableAt_const (3 : ℝ)).fun_mul
        (((differentiableAt_const (3 : ℝ)).fun_mul (d0.fun_pow 2)).fun_sub dr2))
        ((differentiableAt_const (6 : ℝ)).fun_mul (d3.fun_pow 2)),
      partialDeriv_const_mul 3
        (((differentiableAt_const (3 : ℝ)).fun_mul (d0.fun_pow 2)).fun_sub dr2),
      partialDeriv_sub ((differentiableAt_const (3 : ℝ)).fun_mul (d0.fun_pow 2)) dr2,
      partialDeriv_const_mul 3 (d0.fun_pow 2), partialDeriv_pow d0 2,
      partialDeriv_const_mul 6 (d3.fun_pow 2), partialDeriv_pow d3 2,
      partialDeriv_spatialRadiusSq, partialDeriv_coord, partialDeriv_coord]
    fin_cases β <;> (simp [fgPolyBDeriv2, spatialCoord]; try ring)

def fgWaveFactor1NumDeriv2 (μ α β : Fin 4) (x : Spacetime4) : ℝ :=
  fin4Select
    (fgPolyADeriv2 α β x)
    (-(fgPolyBDeriv2 α β x * x 1 +
       fgPolyBDeriv1 α x * spatialCoordDeriv1 1 β +
       fgPolyBDeriv1 β x * spatialCoordDeriv1 1 α))
    (-(fgPolyBDeriv2 α β x * x 2 +
       fgPolyBDeriv1 α x * spatialCoordDeriv1 2 β +
       fgPolyBDeriv1 β x * spatialCoordDeriv1 2 α))
    (-(fgPolyBDeriv2 α β x * x 3 +
       fgPolyBDeriv1 α x * spatialCoordDeriv1 3 β +
       fgPolyBDeriv1 β x * spatialCoordDeriv1 3 α)) μ

theorem differentiableAt_fgWaveFactor1NumDeriv1 (μ α : Fin 4) (x : Spacetime4) :
    DifferentiableAt ℝ (fgWaveFactor1NumDeriv1 μ α) x := by
  fin_cases μ
  · exact differentiableAt_fgPolyADeriv1 α x
  · exact (((differentiableAt_fgPolyBDeriv1 α x).fun_mul (differentiableAt_coord 1 x)).fun_add
      ((differentiableAt_fgPolyB x).fun_mul (differentiableAt_const _))).fun_neg
  · exact (((differentiableAt_fgPolyBDeriv1 α x).fun_mul (differentiableAt_coord 2 x)).fun_add
      ((differentiableAt_fgPolyB x).fun_mul (differentiableAt_const _))).fun_neg
  · exact (((differentiableAt_fgPolyBDeriv1 α x).fun_mul (differentiableAt_coord 3 x)).fun_add
      ((differentiableAt_fgPolyB x).fun_mul (differentiableAt_const _))).fun_neg

theorem partialDeriv_fgWaveFactor1NumDeriv1 (μ α β : Fin 4) (x : Spacetime4) :
    partialDeriv (fgWaveFactor1NumDeriv1 μ α) β x = fgWaveFactor1NumDeriv2 μ α β x := by
  fin_cases μ
  · exact partialDeriv_fgPolyADeriv1 α β x
  · change partialDeriv (fun y =>
        -(fgPolyBDeriv1 α y * y 1 + fgPolyB y * spatialCoordDeriv1 1 α)) β x = _
    have hfun : (fun y => -(fgPolyBDeriv1 α y * y 1 + fgPolyB y * spatialCoordDeriv1 1 α)) =
        fun y => -(fgPolyBDeriv1 α y * y 1 + spatialCoordDeriv1 1 α * fgPolyB y) := by
      funext y; ring
    rw [hfun, partialDeriv_neg,
      partialDeriv_add ((differentiableAt_fgPolyBDeriv1 α x).fun_mul (differentiableAt_coord 1 x))
        ((differentiableAt_const _).fun_mul (differentiableAt_fgPolyB x)),
      partialDeriv_mul (differentiableAt_fgPolyBDeriv1 α x) (differentiableAt_coord 1 x),
      partialDeriv_const_mul _ (differentiableAt_fgPolyB x),
      partialDeriv_fgPolyBDeriv1, partialDeriv_coord, partialDeriv_fgPolyB]
    fin_cases β <;> (simp [fgWaveFactor1NumDeriv2, spatialCoordDeriv1]; try ring)
  · change partialDeriv (fun y =>
        -(fgPolyBDeriv1 α y * y 2 + fgPolyB y * spatialCoordDeriv1 2 α)) β x = _
    have hfun : (fun y => -(fgPolyBDeriv1 α y * y 2 + fgPolyB y * spatialCoordDeriv1 2 α)) =
        fun y => -(fgPolyBDeriv1 α y * y 2 + spatialCoordDeriv1 2 α * fgPolyB y) := by
      funext y; ring
    rw [hfun, partialDeriv_neg,
      partialDeriv_add ((differentiableAt_fgPolyBDeriv1 α x).fun_mul (differentiableAt_coord 2 x))
        ((differentiableAt_const _).fun_mul (differentiableAt_fgPolyB x)),
      partialDeriv_mul (differentiableAt_fgPolyBDeriv1 α x) (differentiableAt_coord 2 x),
      partialDeriv_const_mul _ (differentiableAt_fgPolyB x),
      partialDeriv_fgPolyBDeriv1, partialDeriv_coord, partialDeriv_fgPolyB]
    fin_cases β <;> (simp [fgWaveFactor1NumDeriv2, spatialCoordDeriv1]; try ring)
  · change partialDeriv (fun y =>
        -(fgPolyBDeriv1 α y * y 3 + fgPolyB y * spatialCoordDeriv1 3 α)) β x = _
    have hfun : (fun y => -(fgPolyBDeriv1 α y * y 3 + fgPolyB y * spatialCoordDeriv1 3 α)) =
        fun y => -(fgPolyBDeriv1 α y * y 3 + spatialCoordDeriv1 3 α * fgPolyB y) := by
      funext y; ring
    rw [hfun, partialDeriv_neg,
      partialDeriv_add ((differentiableAt_fgPolyBDeriv1 α x).fun_mul (differentiableAt_coord 3 x))
        ((differentiableAt_const _).fun_mul (differentiableAt_fgPolyB x)),
      partialDeriv_mul (differentiableAt_fgPolyBDeriv1 α x) (differentiableAt_coord 3 x),
      partialDeriv_const_mul _ (differentiableAt_fgPolyB x),
      partialDeriv_fgPolyBDeriv1, partialDeriv_coord, partialDeriv_fgPolyB]
    fin_cases β <;> (simp [fgWaveFactor1NumDeriv2, spatialCoordDeriv1]; try ring)

def fgQuadrupoleNumDeriv2 (μ ν α β : Fin 4) (x : Spacetime4) : ℝ :=
  fgWaveFactor1NumDeriv2 μ α β x * azimCoord ν x +
    fgWaveFactor1NumDeriv1 μ α x * azimuthalKillingDeriv1 ν β +
    fgWaveFactor1NumDeriv1 μ β x * azimuthalKillingDeriv1 ν α +
    azimuthalKillingDeriv1 μ α * fgWaveFactor1NumDeriv1 ν β x +
    azimuthalKillingDeriv1 μ β * fgWaveFactor1NumDeriv1 ν α x +
    azimCoord μ x * fgWaveFactor1NumDeriv2 ν α β x

theorem differentiableAt_fgQuadrupoleNumDeriv1 (μ ν α : Fin 4) (x : Spacetime4) :
    DifferentiableAt ℝ (fgQuadrupoleNumDeriv1 μ ν α) x := by
  unfold fgQuadrupoleNumDeriv1
  exact ((((differentiableAt_fgWaveFactor1NumDeriv1 μ α x).fun_mul
      (differentiableAt_azimCoord ν x)).fun_add
    ((differentiableAt_fgWaveFactor1Num μ x).fun_mul (differentiableAt_const _))).fun_add
    ((differentiableAt_const _).fun_mul (differentiableAt_fgWaveFactor1Num ν x))).fun_add
    ((differentiableAt_azimCoord μ x).fun_mul
      (differentiableAt_fgWaveFactor1NumDeriv1 ν α x))

theorem partialDeriv_fgQuadrupoleNumDeriv1 (μ ν α β : Fin 4) (x : Spacetime4) :
    partialDeriv (fgQuadrupoleNumDeriv1 μ ν α) β x = fgQuadrupoleNumDeriv2 μ ν α β x := by
  have hfun : fgQuadrupoleNumDeriv1 μ ν α =
      fun y =>
        ((fgWaveFactor1NumDeriv1 μ α y * azimCoord ν y) +
          (azimuthalKillingDeriv1 ν α * fgWaveFactor1Num μ y)) +
        ((azimuthalKillingDeriv1 μ α * fgWaveFactor1Num ν y) +
          (azimCoord μ y * fgWaveFactor1NumDeriv1 ν α y)) := by
    funext y; unfold fgQuadrupoleNumDeriv1; ring
  rw [hfun,
    partialDeriv_add
      (((differentiableAt_fgWaveFactor1NumDeriv1 μ α x).fun_mul
        (differentiableAt_azimCoord ν x)).fun_add
        ((differentiableAt_const _).fun_mul (differentiableAt_fgWaveFactor1Num μ x)))
      (((differentiableAt_const _).fun_mul (differentiableAt_fgWaveFactor1Num ν x)).fun_add
        ((differentiableAt_azimCoord μ x).fun_mul
          (differentiableAt_fgWaveFactor1NumDeriv1 ν α x))),
    partialDeriv_add
      ((differentiableAt_fgWaveFactor1NumDeriv1 μ α x).fun_mul
        (differentiableAt_azimCoord ν x))
      ((differentiableAt_const _).fun_mul (differentiableAt_fgWaveFactor1Num μ x)),
    partialDeriv_add
      ((differentiableAt_const _).fun_mul (differentiableAt_fgWaveFactor1Num ν x))
      ((differentiableAt_azimCoord μ x).fun_mul
        (differentiableAt_fgWaveFactor1NumDeriv1 ν α x)),
    partialDeriv_mul (differentiableAt_fgWaveFactor1NumDeriv1 μ α x)
      (differentiableAt_azimCoord ν x),
    partialDeriv_const_mul _ (differentiableAt_fgWaveFactor1Num μ x),
    partialDeriv_const_mul _ (differentiableAt_fgWaveFactor1Num ν x),
    partialDeriv_mul (differentiableAt_azimCoord μ x)
      (differentiableAt_fgWaveFactor1NumDeriv1 ν α x),
    partialDeriv_fgWaveFactor1NumDeriv1, partialDeriv_fgWaveFactor1NumDeriv1,
    partialDeriv_fgWaveFactor1Num, partialDeriv_fgWaveFactor1Num,
    partialDeriv_azimCoord, partialDeriv_azimCoord]
  unfold fgQuadrupoleNumDeriv2
  ring

def fgQuadrupoleFirstDerivNumDeriv1 (μ ν α β : Fin 4) (x : Spacetime4) : ℝ :=
  2 * spatialCoord β x * fgQuadrupoleNumDeriv1 μ ν α x +
    spatialRadiusSq x * fgQuadrupoleNumDeriv2 μ ν α β x -
    5 * (spatialCoordDeriv1 α β * fgQuadrupoleNum μ ν x +
      spatialCoord α x * fgQuadrupoleNumDeriv1 μ ν β x)

theorem differentiableAt_fgQuadrupoleFirstDerivNum (μ ν α : Fin 4) (x : Spacetime4) :
    DifferentiableAt ℝ (fgQuadrupoleFirstDerivNum μ ν α) x := by
  unfold fgQuadrupoleFirstDerivNum
  exact ((differentiableAt_spatialRadiusSq x).fun_mul
    (differentiableAt_fgQuadrupoleNumDeriv1 μ ν α x)).fun_sub
    (((differentiableAt_const (5 : ℝ)).fun_mul (differentiableAt_spatialCoord α x)).fun_mul
      (differentiableAt_fgQuadrupoleNum μ ν x))

theorem partialDeriv_fgQuadrupoleFirstDerivNum (μ ν α β : Fin 4) (x : Spacetime4) :
    partialDeriv (fgQuadrupoleFirstDerivNum μ ν α) β x =
      fgQuadrupoleFirstDerivNumDeriv1 μ ν α β x := by
  have hfun : fgQuadrupoleFirstDerivNum μ ν α =
      fun y =>
        (spatialRadiusSq y * fgQuadrupoleNumDeriv1 μ ν α y) -
        (5 * (spatialCoord α y * fgQuadrupoleNum μ ν y)) := by
    funext y; unfold fgQuadrupoleFirstDerivNum; ring
  rw [hfun,
    partialDeriv_sub
      ((differentiableAt_spatialRadiusSq x).fun_mul
        (differentiableAt_fgQuadrupoleNumDeriv1 μ ν α x))
      ((differentiableAt_const (5 : ℝ)).fun_mul
        ((differentiableAt_spatialCoord α x).fun_mul (differentiableAt_fgQuadrupoleNum μ ν x))),
    partialDeriv_mul (differentiableAt_spatialRadiusSq x)
      (differentiableAt_fgQuadrupoleNumDeriv1 μ ν α x),
    partialDeriv_const_mul 5
      ((differentiableAt_spatialCoord α x).fun_mul (differentiableAt_fgQuadrupoleNum μ ν x)),
    partialDeriv_mul (differentiableAt_spatialCoord α x)
      (differentiableAt_fgQuadrupoleNum μ ν x),
    partialDeriv_spatialRadiusSq, partialDeriv_fgQuadrupoleNumDeriv1,
    partialDeriv_spatialCoord, partialDeriv_fgQuadrupoleNum]
  unfold fgQuadrupoleFirstDerivNumDeriv1
  ring

def fgQuadrupoleSecondDerivNum (μ ν α β : Fin 4) (x : Spacetime4) : ℝ :=
  spatialRadiusSq x * fgQuadrupoleFirstDerivNumDeriv1 μ ν α β x -
    7 * spatialCoord β x * fgQuadrupoleFirstDerivNum μ ν α x

/-- Linearized Christoffel symbols `DΓ_η(h)^γ_{αβ} = ½ η^{γδ} (∂_α h_{δβ} + ∂_β h_{δα} - ∂_δ h_{αβ})`
around Minkowski spacetime `η`. -/
noncomputable def linearizedChristoffel (h : Spacetime4 → MetricTensor4) (x : Spacetime4)
    (γ α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ δ : Fin 4,
    minkowskiMetric γ δ *
      (partialDeriv (fun y => h y δ β) α x +
        partialDeriv (fun y => h y δ α) β x -
        partialDeriv (fun y => h y α β) δ x)

/-- Exact Palatini linearized 4D Ricci operator
`D Ric_η(h)_{αβ} = ∑_γ (∂_γ DΓ_η(h)^γ_{αβ} - ∂_β DΓ_η(h)^γ_{αγ})` around Minkowski spacetime `η`. -/
noncomputable def linearizedRicci (h : Spacetime4 → MetricTensor4) (x : Spacetime4) :
    MetricTensor4 :=
  Matrix.of fun α β =>
    ∑ γ : Fin 4,
      (partialDeriv (fun y => linearizedChristoffel h y γ α β) γ x -
        partialDeriv (fun y => linearizedChristoffel h y γ α γ) β x)

/-- Domain-intrinsic linearized Christoffel symbols `DΓ^U_η(h)` on `U ⊆ ℝ⁴`. -/
noncomputable def linearizedChristoffelWithin (U : Set Spacetime4)
    (h : Spacetime4 → MetricTensor4) (x : Spacetime4) (γ α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ δ : Fin 4,
    minkowskiMetric γ δ *
      (partialDerivWithin U (fun y => h y δ β) α x +
        partialDerivWithin U (fun y => h y δ α) β x -
        partialDerivWithin U (fun y => h y α β) δ x)

/-- Domain-intrinsic Palatini linearized 4D Ricci operator `D Ric^U_η(h)` on `U ⊆ ℝ⁴`. -/
noncomputable def linearizedRicciWithin (U : Set Spacetime4)
    (h : Spacetime4 → MetricTensor4) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun α β =>
    ∑ γ : Fin 4,
      (partialDerivWithin U (fun y => linearizedChristoffelWithin U h y γ α β) γ x -
        partialDerivWithin U (fun y => linearizedChristoffelWithin U h y γ α γ) β x)

/-- Exact `ε`-derivative of the nonlinear Christoffel symbols `christoffel (η + ε h)` at `ε = 0`
equals `linearizedChristoffel h`. -/
theorem hasDerivAt_christoffel_minkowski (h : Spacetime4 → MetricTensor4)
    (x : Spacetime4) (hd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => h y μ ν) x)
    (γ α β : Fin 4) :
    HasDerivAt (fun ε : ℝ => christoffel (fun y => minkowskiMetric + ε • h y) x γ α β)
      (linearizedChristoffel h x γ α β) 0 := by
  have hp : ∀ μ ν σ : Fin 4, ∀ ε : ℝ,
      partialDeriv (fun y => (minkowskiMetric + ε • h y) μ ν) σ x =
        ε * partialDeriv (fun y => h y μ ν) σ x := by
    intro μ ν σ ε
    let c₀ : ℝ := minkowskiMetric μ ν
    have hfun : (fun y => (minkowskiMetric + ε • h y) μ ν) =
        fun y => c₀ + ε * h y μ ν := by
      funext y; simp [c₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfun, partialDeriv_add (differentiableAt_const c₀)
        ((differentiableAt_const ε).fun_mul (hd μ ν)),
      partialDeriv_const, zero_add, partialDeriv_const_mul ε (hd μ ν)]
  let F : ℝ → ℝ := fun ε =>
    (1 / 2 : ℝ) * ∑ δ : Fin 4,
      (minkowskiMetric + ε • h x)⁻¹ γ δ *
        (partialDeriv (fun y => h y δ β) α x +
          partialDeriv (fun y => h y δ α) β x -
          partialDeriv (fun y => h y α β) δ x)
  have hrew : (fun ε : ℝ => christoffel (fun y => minkowskiMetric + ε • h y) x γ α β) =
      fun ε => ε * F ε := by
    funext ε
    unfold christoffel
    simp_rw [hp]
    have hsum :
        (∑ δ : Fin 4,
          (minkowskiMetric + ε • h x)⁻¹ γ δ *
            (ε * partialDeriv (fun y => h y δ β) α x +
              ε * partialDeriv (fun y => h y δ α) β x -
              ε * partialDeriv (fun y => h y α β) δ x)) =
        ε * (∑ δ : Fin 4,
          (minkowskiMetric + ε • h x)⁻¹ γ δ *
            (partialDeriv (fun y => h y δ β) α x +
              partialDeriv (fun y => h y δ α) β x -
              partialDeriv (fun y => h y α β) δ x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro δ _
      ring
    rw [hsum]
    dsimp [F]
    ring
  have hF0 : F 0 = linearizedChristoffel h x γ α β := by
    simp [F, linearizedChristoffel, minkowskiMetric_inv]
  have hcont_inv : ContinuousAt (fun ε : ℝ => (minkowskiMetric + ε • h x)⁻¹) 0 := by
    have hcontM : Continuous (fun ε : ℝ => minkowskiMetric + ε • h x) := by
      apply continuous_matrix
      intro i j
      let a₀ : ℝ := minkowskiMetric i j
      let b₀ : ℝ := h x i j
      have hf : (fun ε : ℝ => (minkowskiMetric + ε • h x) i j) = fun ε => a₀ + ε * b₀ := by
        funext ε; simp [a₀, b₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hf]
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hrinv : ContinuousAt Ring.inverse (minkowskiMetric + (0 : ℝ) • h x).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (by simp [minkowskiMetric_det])
    exact show ContinuousAt (Inv.inv ∘ fun ε : ℝ => minkowskiMetric + ε • h x) 0 from
      ContinuousAt.comp (continuousAt_matrix_inv _ hrinv) hcontM.continuousAt
  have hcontF : ContinuousAt F 0 := by
    have hc : ∀ δ : Fin 4, ContinuousAt (fun ε : ℝ =>
        (minkowskiMetric + ε • h x)⁻¹ γ δ *
          (partialDeriv (fun y => h y δ β) α x +
            partialDeriv (fun y => h y δ α) β x -
            partialDeriv (fun y => h y α β) δ x)) 0 := by
      intro δ
      have hproj : Continuous (fun M : MetricTensor4 => M γ δ) := by fun_prop
      exact (hproj.continuousAt.comp hcont_inv).mul continuousAt_const
    have hF_eq : F = fun ε => (1 / 2 : ℝ) * (
        (minkowskiMetric + ε • h x)⁻¹ γ 0 *
          (partialDeriv (fun y => h y 0 β) α x + partialDeriv (fun y => h y 0 α) β x -
            partialDeriv (fun y => h y α β) 0 x) +
        (minkowskiMetric + ε • h x)⁻¹ γ 1 *
          (partialDeriv (fun y => h y 1 β) α x + partialDeriv (fun y => h y 1 α) β x -
            partialDeriv (fun y => h y α β) 1 x) +
        (minkowskiMetric + ε • h x)⁻¹ γ 2 *
          (partialDeriv (fun y => h y 2 β) α x + partialDeriv (fun y => h y 2 α) β x -
            partialDeriv (fun y => h y α β) 2 x) +
        (minkowskiMetric + ε • h x)⁻¹ γ 3 *
          (partialDeriv (fun y => h y 3 β) α x + partialDeriv (fun y => h y 3 α) β x -
            partialDeriv (fun y => h y α β) 3 x)) := by
      funext ε
      unfold F
      rw [Fin.sum_univ_four]
    rw [hF_eq]
    exact continuousAt_const.mul ((((hc 0).add (hc 1)).add (hc 2)).add (hc 3))
  rw [hrew, ← hF0, hasDerivAt_iff_tendsto_slope_zero]
  have hslope : (fun t : ℝ => t⁻¹ • ((0 + t) * F (0 + t) - 0 * F 0)) =ᶠ[nhdsWithin 0 {0}ᶜ]
      fun t => F t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp [smul_eq_mul, ht0]
  exact (hcontF.mono_left nhdsWithin_le_nhds).congr' hslope.symm

/-- Polynomial numerator of `(D Ric_η(g^(1)_FG))_{αβ}(x)` over `4 r⁹`. -/
def fgLinearizedRicciPolyNum (α β : Fin 4) (x : Spacetime4) : ℝ :=
  (-1 : ℝ) * (fgQuadrupoleSecondDerivNum 0 β α 0 x + fgQuadrupoleSecondDerivNum 0 α β 0 x -
    fgQuadrupoleSecondDerivNum α β 0 0 x -
    (fgQuadrupoleSecondDerivNum 0 0 α β x + fgQuadrupoleSecondDerivNum 0 α 0 β x -
      fgQuadrupoleSecondDerivNum α 0 0 β x)) +
  (1 : ℝ) * (fgQuadrupoleSecondDerivNum 1 β α 1 x + fgQuadrupoleSecondDerivNum 1 α β 1 x -
    fgQuadrupoleSecondDerivNum α β 1 1 x -
    (fgQuadrupoleSecondDerivNum 1 1 α β x + fgQuadrupoleSecondDerivNum 1 α 1 β x -
      fgQuadrupoleSecondDerivNum α 1 1 β x)) +
  (1 : ℝ) * (fgQuadrupoleSecondDerivNum 2 β α 2 x + fgQuadrupoleSecondDerivNum 2 α β 2 x -
    fgQuadrupoleSecondDerivNum α β 2 2 x -
    (fgQuadrupoleSecondDerivNum 2 2 α β x + fgQuadrupoleSecondDerivNum 2 α 2 β x -
      fgQuadrupoleSecondDerivNum α 2 2 β x)) +
  (1 : ℝ) * (fgQuadrupoleSecondDerivNum 3 β α 3 x + fgQuadrupoleSecondDerivNum 3 α β 3 x -
    fgQuadrupoleSecondDerivNum α β 3 3 x -
    (fgQuadrupoleSecondDerivNum 3 3 α β x + fgQuadrupoleSecondDerivNum 3 α 3 β x -
      fgQuadrupoleSecondDerivNum α 3 3 β x))

private lemma fgLinearizedRicciPolyNum_row0 (β : Fin 4) (x : Spacetime4) :
    fgLinearizedRicciPolyNum 0 β x = 0 := by
  fin_cases β <;>
    (simp only [fgLinearizedRicciPolyNum, fgQuadrupoleSecondDerivNum,
       fgQuadrupoleFirstDerivNumDeriv1, fgQuadrupoleFirstDerivNum,
       fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1, fgQuadrupoleNum]
     simp only [fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three,
       mul_zero, zero_mul, add_zero, zero_add, sub_zero]
     simp only [fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1,
       fgPolyA, spatialRadiusSq,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgLinearizedRicciPolyNum_row1 (β : Fin 4) (x : Spacetime4) :
    fgLinearizedRicciPolyNum 1 β x = 0 := by
  fin_cases β <;>
    (simp only [fgLinearizedRicciPolyNum, fgQuadrupoleSecondDerivNum,
       fgQuadrupoleFirstDerivNumDeriv1, fgQuadrupoleFirstDerivNum,
       fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1, fgQuadrupoleNum]
     simp only [fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three,
       mul_zero, zero_mul, add_zero, zero_add, sub_zero]
     simp only [fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1,
       fgPolyA, fgPolyB, spatialRadiusSq,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgLinearizedRicciPolyNum_row2 (β : Fin 4) (x : Spacetime4) :
    fgLinearizedRicciPolyNum 2 β x = 0 := by
  fin_cases β <;>
    (simp only [fgLinearizedRicciPolyNum, fgQuadrupoleSecondDerivNum,
       fgQuadrupoleFirstDerivNumDeriv1, fgQuadrupoleFirstDerivNum,
       fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1, fgQuadrupoleNum]
     simp only [fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three,
       mul_zero, zero_mul, add_zero, zero_add, sub_zero]
     simp only [fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1,
       fgPolyA, fgPolyB, spatialRadiusSq,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

private lemma fgLinearizedRicciPolyNum_row3 (β : Fin 4) (x : Spacetime4) :
    fgLinearizedRicciPolyNum 3 β x = 0 := by
  fin_cases β <;>
    (simp only [fgLinearizedRicciPolyNum, fgQuadrupoleSecondDerivNum,
       fgQuadrupoleFirstDerivNumDeriv1, fgQuadrupoleFirstDerivNum,
       fgQuadrupoleNumDeriv2, fgQuadrupoleNumDeriv1, fgQuadrupoleNum]
     simp only [fgWaveFactor1NumDeriv2, fgWaveFactor1NumDeriv1, fgWaveFactor1Num,
       azimCoord, azimuthalKillingDeriv1, spatialCoord, spatialCoordDeriv1,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three,
       mul_zero, zero_mul, add_zero, zero_add, sub_zero]
     simp only [fgPolyADeriv2, fgPolyBDeriv2, fgPolyADeriv1, fgPolyBDeriv1,
       fgPolyA, fgPolyB, spatialRadiusSq,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
       fin4Select_mk_zero, fin4Select_mk_one, fin4Select_mk_two, fin4Select_mk_three]
     ring)

theorem fgLinearizedRicciPolyNum_eq_zero (α β : Fin 4) (x : Spacetime4) :
    fgLinearizedRicciPolyNum α β x = 0 := by
  fin_cases α
  · exact fgLinearizedRicciPolyNum_row0 β x
  · exact fgLinearizedRicciPolyNum_row1 β x
  · exact fgLinearizedRicciPolyNum_row2 β x
  · exact fgLinearizedRicciPolyNum_row3 β x

/-- **Exact Linearized 4D Einstein Vacuum Theorem for `g^(1)_FG`**:
the Cartesian axial quadrupole Fefferman–Graham wave `fgAxialQuadrupoleWave` satisfies
`D Ric_η(g^(1)_FG)(x) = 0` identically at every spacetime point `x ∈ ℝ⁴` with `r > 0`. -/
theorem linearizedRicci_fgAxialQuadrupoleWave_eq_zero {x : Spacetime4}
    (hr : 0 < spatialRadiusSq x) :
    linearizedRicci fgAxialQuadrupoleWave x = 0 := by
  have hopen : IsOpen {y : Spacetime4 | 0 < spatialRadiusSq y} :=
    isOpen_lt continuous_const (by unfold spatialRadiusSq; fun_prop)
  have hchr : ∀ γ α β : Fin 4, ∀ y : Spacetime4, 0 < spatialRadiusSq y →
      linearizedChristoffel fgAxialQuadrupoleWave y γ α β =
        (1 / 2 : ℝ) * minkowskiMetric γ γ *
          ((fgQuadrupoleFirstDerivNum γ β α y +
            fgQuadrupoleFirstDerivNum γ α β y -
            fgQuadrupoleFirstDerivNum α β γ y) / (2 * spatialRadius y ^ 7)) := by
    intro γ α β y hy
    unfold linearizedChristoffel
    rw [Finset.sum_eq_single γ]
    · simp only [partialDeriv_fgAxialQuadrupoleWave hy]
      ring
    · intro δ _ hδ
      simp [minkowskiMetric, Matrix.diagonal_apply_ne _ hδ.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ γ))
  have hdchr : ∀ γ α β σ : Fin 4,
      partialDeriv (fun y => linearizedChristoffel fgAxialQuadrupoleWave y γ α β) σ x =
        (1 / 2 : ℝ) * minkowskiMetric γ γ *
          ((fgQuadrupoleSecondDerivNum γ β α σ x +
            fgQuadrupoleSecondDerivNum γ α β σ x -
            fgQuadrupoleSecondDerivNum α β γ σ x) / (2 * spatialRadius x ^ 9)) := by
    intro γ α β σ
    let Num : Spacetime4 → ℝ := fun y =>
      (fgQuadrupoleFirstDerivNum γ β α y +
        fgQuadrupoleFirstDerivNum γ α β y) -
        fgQuadrupoleFirstDerivNum α β γ y
    have hNumDiff : DifferentiableAt ℝ Num x :=
      ((differentiableAt_fgQuadrupoleFirstDerivNum γ β α x).fun_add
        (differentiableAt_fgQuadrupoleFirstDerivNum γ α β x)).fun_sub
        (differentiableAt_fgQuadrupoleFirstDerivNum α β γ x)
    have heq : (fun y => linearizedChristoffel fgAxialQuadrupoleWave y γ α β) =ᶠ[nhds x]
        fun y => ((1 / 2 : ℝ) * minkowskiMetric γ γ) * (Num y / (2 * spatialRadius y ^ 7)) := by
      filter_upwards [hopen.mem_nhds hr] with y hy
      rw [hchr γ α β y hy]
    rw [partialDeriv, heq.fderiv_eq, ← partialDeriv,
      partialDeriv_const_mul _ (differentiableAt_div_two_spatialRadius_pow hNumDiff hr 7),
      partialDeriv_div_two_spatialRadius_pow hNumDiff hr 7]
    have hdNum : partialDeriv Num σ x =
        fgQuadrupoleFirstDerivNumDeriv1 γ β α σ x +
          fgQuadrupoleFirstDerivNumDeriv1 γ α β σ x -
          fgQuadrupoleFirstDerivNumDeriv1 α β γ σ x := by
      change partialDeriv (fun y =>
          (fgQuadrupoleFirstDerivNum γ β α y + fgQuadrupoleFirstDerivNum γ α β y) -
          fgQuadrupoleFirstDerivNum α β γ y) σ x = _
      rw [partialDeriv_sub
          ((differentiableAt_fgQuadrupoleFirstDerivNum γ β α x).fun_add
            (differentiableAt_fgQuadrupoleFirstDerivNum γ α β x))
          (differentiableAt_fgQuadrupoleFirstDerivNum α β γ x),
        partialDeriv_add
          (differentiableAt_fgQuadrupoleFirstDerivNum γ β α x)
          (differentiableAt_fgQuadrupoleFirstDerivNum γ α β x),
        partialDeriv_fgQuadrupoleFirstDerivNum,
        partialDeriv_fgQuadrupoleFirstDerivNum,
        partialDeriv_fgQuadrupoleFirstDerivNum]
    rw [hdNum]
    dsimp [Num, fgQuadrupoleSecondDerivNum]
    ring
  ext α β
  simp only [linearizedRicci, Matrix.of_apply, Matrix.zero_apply, hdchr]
  rw [Fin.sum_univ_four]
  have hm0 : minkowskiMetric 0 0 = -1 := by simp [minkowskiMetric]
  have hm1 : minkowskiMetric 1 1 = 1 := by simp [minkowskiMetric]
  have hm2 : minkowskiMetric 2 2 = 1 := by simp [minkowskiMetric]
  have hm3 : minkowskiMetric 3 3 = 1 := by simp [minkowskiMetric]
  rw [hm0, hm1, hm2, hm3]
  have hfactor :
      ((1 / 2 : ℝ) * (-1) *
          ((fgQuadrupoleSecondDerivNum 0 β α 0 x + fgQuadrupoleSecondDerivNum 0 α β 0 x -
              fgQuadrupoleSecondDerivNum α β 0 0 x) / (2 * spatialRadius x ^ 9)) -
        (1 / 2 : ℝ) * (-1) *
          ((fgQuadrupoleSecondDerivNum 0 0 α β x + fgQuadrupoleSecondDerivNum 0 α 0 β x -
              fgQuadrupoleSecondDerivNum α 0 0 β x) / (2 * spatialRadius x ^ 9))) +
      ((1 / 2 : ℝ) * 1 *
          ((fgQuadrupoleSecondDerivNum 1 β α 1 x + fgQuadrupoleSecondDerivNum 1 α β 1 x -
              fgQuadrupoleSecondDerivNum α β 1 1 x) / (2 * spatialRadius x ^ 9)) -
        (1 / 2 : ℝ) * 1 *
          ((fgQuadrupoleSecondDerivNum 1 1 α β x + fgQuadrupoleSecondDerivNum 1 α 1 β x -
              fgQuadrupoleSecondDerivNum α 1 1 β x) / (2 * spatialRadius x ^ 9))) +
      ((1 / 2 : ℝ) * 1 *
          ((fgQuadrupoleSecondDerivNum 2 β α 2 x + fgQuadrupoleSecondDerivNum 2 α β 2 x -
              fgQuadrupoleSecondDerivNum α β 2 2 x) / (2 * spatialRadius x ^ 9)) -
        (1 / 2 : ℝ) * 1 *
          ((fgQuadrupoleSecondDerivNum 2 2 α β x + fgQuadrupoleSecondDerivNum 2 α 2 β x -
              fgQuadrupoleSecondDerivNum α 2 2 β x) / (2 * spatialRadius x ^ 9))) +
      ((1 / 2 : ℝ) * 1 *
          ((fgQuadrupoleSecondDerivNum 3 β α 3 x + fgQuadrupoleSecondDerivNum 3 α β 3 x -
              fgQuadrupoleSecondDerivNum α β 3 3 x) / (2 * spatialRadius x ^ 9)) -
        (1 / 2 : ℝ) * 1 *
          ((fgQuadrupoleSecondDerivNum 3 3 α β x + fgQuadrupoleSecondDerivNum 3 α 3 β x -
              fgQuadrupoleSecondDerivNum α 3 3 β x) / (2 * spatialRadius x ^ 9))) =
      fgLinearizedRicciPolyNum α β x / (4 * spatialRadius x ^ 9) := by
    dsimp [fgLinearizedRicciPolyNum]
    ring
  rw [hfactor, fgLinearizedRicciPolyNum_eq_zero, zero_div]

/-- Domain-intrinsic linearized 4D Ricci vanishing `D Ric^W_η(g^(1)_FG)(x) = 0` everywhere on
`SelfSimilarDoubleCone` (including both boundary null cones `{t = -r}` and `{t = +r}`). -/
theorem linearizedRicciWithin_fgAxialQuadrupoleWave_eq_zero {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    linearizedRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave x = 0 := by
  have hchr_eq : ∀ y ∈ SelfSimilarDoubleCone, ∀ γ α β : Fin 4,
      linearizedChristoffelWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave y γ α β =
        linearizedChristoffel fgAxialQuadrupoleWave y γ α β := by
    intro y hy γ α β
    have hud := uniqueDiffOn_selfSimilarDoubleCone y hy
    unfold linearizedChristoffelWithin linearizedChristoffel
    congr 1
    apply Finset.sum_congr rfl
    intro δ _
    rw [partialDerivWithin_eq_partialDeriv hud (differentiableAt_fgAxialQuadrupoleWave hy.1 δ β),
      partialDerivWithin_eq_partialDeriv hud (differentiableAt_fgAxialQuadrupoleWave hy.1 δ α),
      partialDerivWithin_eq_partialDeriv hud (differentiableAt_fgAxialQuadrupoleWave hy.1 α β)]
  have hudx := uniqueDiffOn_selfSimilarDoubleCone x hx
  have hopen : IsOpen {y : Spacetime4 | 0 < spatialRadiusSq y} :=
    isOpen_lt continuous_const (by unfold spatialRadiusSq; fun_prop)
  have hd1 : ∀ μ ν σ : Fin 4,
      DifferentiableAt ℝ (fun y => partialDeriv (fun z => fgAxialQuadrupoleWave z μ ν) σ y) x := by
    intro μ ν σ
    have heq : (fun y => partialDeriv (fun z => fgAxialQuadrupoleWave z μ ν) σ y) =ᶠ[nhds x]
        fun y => fgQuadrupoleFirstDerivNum μ ν σ y / (2 * spatialRadius y ^ 7) := by
      filter_upwards [hopen.mem_nhds hx.1] with y hy
      exact partialDeriv_fgAxialQuadrupoleWave hy μ ν σ
    exact (differentiableAt_div_two_spatialRadius_pow
      (differentiableAt_fgQuadrupoleFirstDerivNum μ ν σ x) hx.1 7).congr_of_eventuallyEq heq
  have hd_amb : ∀ γ α β : Fin 4,
      DifferentiableAt ℝ (fun y => linearizedChristoffel fgAxialQuadrupoleWave y γ α β) x := by
    intro γ α β
    have hrew : (fun y => linearizedChristoffel fgAxialQuadrupoleWave y γ α β) =
        fun y => (1 / 2 : ℝ) * (
          minkowskiMetric γ 0 * ((partialDeriv (fun z => fgAxialQuadrupoleWave z 0 β) α y +
            partialDeriv (fun z => fgAxialQuadrupoleWave z 0 α) β y) -
            partialDeriv (fun z => fgAxialQuadrupoleWave z α β) 0 y) +
          minkowskiMetric γ 1 * ((partialDeriv (fun z => fgAxialQuadrupoleWave z 1 β) α y +
            partialDeriv (fun z => fgAxialQuadrupoleWave z 1 α) β y) -
            partialDeriv (fun z => fgAxialQuadrupoleWave z α β) 1 y) +
          minkowskiMetric γ 2 * ((partialDeriv (fun z => fgAxialQuadrupoleWave z 2 β) α y +
            partialDeriv (fun z => fgAxialQuadrupoleWave z 2 α) β y) -
            partialDeriv (fun z => fgAxialQuadrupoleWave z α β) 2 y) +
          minkowskiMetric γ 3 * ((partialDeriv (fun z => fgAxialQuadrupoleWave z 3 β) α y +
            partialDeriv (fun z => fgAxialQuadrupoleWave z 3 α) β y) -
            partialDeriv (fun z => fgAxialQuadrupoleWave z α β) 3 y)) := by
      funext y
      unfold linearizedChristoffel
      rw [Fin.sum_univ_four]
    rw [hrew]
    have ht : ∀ δ : Fin 4, DifferentiableAt ℝ (fun y =>
        minkowskiMetric γ δ * ((partialDeriv (fun z => fgAxialQuadrupoleWave z δ β) α y +
          partialDeriv (fun z => fgAxialQuadrupoleWave z δ α) β y) -
          partialDeriv (fun z => fgAxialQuadrupoleWave z α β) δ y)) x := fun δ =>
      (differentiableAt_const _).fun_mul (((hd1 δ β α).fun_add (hd1 δ α β)).fun_sub (hd1 α β δ))
    exact (differentiableAt_const _).fun_mul
      ((((ht 0).fun_add (ht 1)).fun_add (ht 2)).fun_add (ht 3))
  ext α β
  simp only [linearizedRicciWithin, Matrix.of_apply]
  have hsum :
      (∑ γ : Fin 4,
        (partialDerivWithin SelfSimilarDoubleCone
            (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone
              fgAxialQuadrupoleWave y γ α β) γ x -
          partialDerivWithin SelfSimilarDoubleCone
            (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone
              fgAxialQuadrupoleWave y γ α γ) β x)) =
      linearizedRicci fgAxialQuadrupoleWave x α β := by
    simp only [linearizedRicci, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro γ _
    have hcongr1 :
        fderivWithin ℝ (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone
            fgAxialQuadrupoleWave y γ α β) SelfSimilarDoubleCone x =
        fderivWithin ℝ (fun y => linearizedChristoffel fgAxialQuadrupoleWave y γ α β)
            SelfSimilarDoubleCone x :=
      fderivWithin_congr (fun y hy => hchr_eq y hy γ α β) (hchr_eq x hx γ α β)
    have hcongr2 :
        fderivWithin ℝ (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone
            fgAxialQuadrupoleWave y γ α γ) SelfSimilarDoubleCone x =
        fderivWithin ℝ (fun y => linearizedChristoffel fgAxialQuadrupoleWave y γ α γ)
            SelfSimilarDoubleCone x :=
      fderivWithin_congr (fun y hy => hchr_eq y hy γ α γ) (hchr_eq x hx γ α γ)
    rw [partialDerivWithin, hcongr1, ← partialDerivWithin,
      partialDerivWithin_eq_partialDeriv hudx (hd_amb γ α β),
      partialDerivWithin, hcongr2, ← partialDerivWithin,
      partialDerivWithin_eq_partialDeriv hudx (hd_amb γ α γ)]
  rw [hsum, linearizedRicci_fgAxialQuadrupoleWave_eq_zero hx.1, Matrix.zero_apply]

end TruthMines.SelfSimilarVacuumTwist
