module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import TruthMines.Core.MeasureTheory.GaugeTheory.SpacetimeTranslation
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BoundedOrbit
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeCalculus
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeMeasure
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeCharacters
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpectralGapSpecification
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Periodic
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Physical

/-!
# Shared vocabulary for the fixed-spacing lattice spectral condition

Minimal verbatim definitions and supporting lemmas extracted from `ReflectedForm`, `Forward`,
`Translation`, `Slices`, `Reconstruction`, `Energy`, `Sublattice`, `TwoPoint`, `Dimensions`,
`Field`, `Wilson.Geometry`, `Wilson.Mirror`, `Wilson.Haar`, and `Wilson.Floor`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Kernel

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder

/-- A label may be a point field or a whole positive-time test. The second
coordinate is a nonnegative time and an arbitrary signed spatial offset. -/
abbrev Slot (ι : Type*) := ι × Index

abbrev Correlation (ι : Type*) := ι → ι → ℕ → (Fin 3 → ℤ) → ℂ

variable {ι : Type*}

/-- Reflection in a time plane turns differences of times into sums of times.
The parameter ε is zero for site positivity and one for the shifted form. -/
def gram (F : Correlation ι) (ε : ℕ) : Matrix (Slot ι) (Slot ι) ℂ :=
  Matrix.of fun x y => F x.1 y.1 (x.2.1 + y.2.1 + ε) (y.2.2 - x.2.2)

/-- Reflection-positive lattice two-point data. Positivity is the usual
positive semidefiniteness on *all* finitely supported coefficient vectors.
Only the diagonal, zero-displacement entries have a boundedness hypothesis. -/
structure Positive (F : Correlation ι) : Prop where
  site : (gram F 0).PosSemidef
  shifted : (gram F 1).PosSemidef
  bounded : ∀ i, ∃ B : ℝ, ∀ n, ‖F i i n 0‖ ≤ B

abbrev Tests (ι : Type*) := Slot ι →₀ ℂ

/-- Sesquilinear extension, conjugate linear in the first variable. -/
def pairing (M : Matrix (Slot ι) (Slot ι) ℂ) (p q : Tests ι) : ℂ :=
  star (Finsupp.linearCombination ℂ
    (fun x => star (Finsupp.linearCombination ℂ (M x) q)) p)

theorem pairing_sum (M : Matrix (Slot ι) (Slot ι) ℂ) (p q : Tests ι) :
    pairing M p q = p.sum (fun x a => q.sum (fun y b => star a * M x y * b)) := by
  simp only [pairing, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, star_sum,
    star_mul, star_star, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem pairing_add_left (M : Matrix (Slot ι) (Slot ι) ℂ) (p q r : Tests ι) :
    pairing M (p+q) r = pairing M p r + pairing M q r := by simp [pairing]

theorem pairing_single (M : Matrix (Slot ι) (Slot ι) ℂ) (x y : Slot ι) (a b : ℂ) :
    pairing M (Finsupp.single x a) (Finsupp.single y b) = star a * M x y * b := by
  simp only [pairing, Finsupp.linearCombination_single, smul_eq_mul, star_mul, star_star]
  ring

theorem pairing_nonneg {M : Matrix (Slot ι) (Slot ι) ℂ}
    (h : M.PosSemidef) (p : Tests ι) : 0 ≤ (pairing M p p).re := by
  rw [pairing_sum]
  exact (Complex.nonneg_iff.mp (h.2 p)).1

theorem pairing_hermitian {M : Matrix (Slot ι) (Slot ι) ℂ}
    (h : M.IsHermitian) (p q : Tests ι) : star (pairing M q p) = pairing M p q := by
  simp only [pairing_sum, Finsupp.sum, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [h.apply]
  ring

variable {F : Correlation ι} (h : Positive F)

/-- Use the ordinary OS completion of the reflected Gram matrix. -/
@[instance_reducible] def Positive.form : PreInnerProductSpace.Core ℂ (Tests ι) where
  inner := pairing (gram F 0)
  conj_inner_symm := pairing_hermitian h.site.1
  re_inner_nonneg := pairing_nonneg h.site
  add_left := pairing_add_left _
  smul_left p q c := by
    simp only [pairing, map_smul, smul_eq_mul, star_mul]
    rw [mul_comm]
    rfl

end TruthMines.LatticeSpectralCondition.Kernel

namespace TruthMines.LatticeSpectralCondition.Kernel

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder

variable {ι : Type*} {F : Correlation ι}

/-- Move a finite linear combination of tests forward and parallel to the slice. -/
def slide (d : Index) : Tests ι →ₗ[ℂ] Tests ι :=
  Finsupp.lmapDomain ℂ ℂ (fun x => (x.1, d + x.2))

theorem slide_single (d : Index) (x : Slot ι) (c : ℂ) :
    slide d (Finsupp.single x c) = Finsupp.single (x.1, d + x.2) c := by
  rw [slide, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem slide_zero (p : Tests ι) : slide 0 p = p := by
  induction p using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add _ _ hp hq => rw [map_add, hp, hq]
  | single x c => rw [slide_single, zero_add]

theorem slide_add (a b : Index) (p : Tests ι) : slide (a+b) p = slide a (slide b p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hp hq => rw [map_add, hp, hq, map_add, map_add]
  | single x c => simp only [slide_single, add_assoc]

theorem slide_iterate (d : Index) (p : Tests ι) (n : ℕ) :
    (slide d)^[n] p = slide (n • d) p := by
  induction n with
  | zero => rw [zero_smul, slide_zero, Function.iterate_zero_apply]
  | succ n ih => rw [Function.iterate_succ_apply', ih, succ_nsmul', slide_add]

theorem pairing_slide (M : Matrix (Slot ι) (Slot ι) ℂ) (a b : Index) (p q : Tests ι) :
    pairing M (slide a p) (slide b q) =
      pairing (M.submatrix (fun x => (x.1, a + x.2)) (fun x => (x.1, b + x.2))) p q := by
  simp only [slide, pairing, Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_mapDomain, Function.comp_def]
  rfl

/-- Each forward step can be moved across the form by reversing the spatial part. -/
theorem slide_adjoint (n : ℕ) (a : Fin 3 → ℤ) (p q : Tests ι) :
    pairing (gram F 0) (slide (n,a) p) q = pairing (gram F 0) p (slide (n,-a) q) := by
  calc
    _ = pairing (gram F 0) (slide (n,a) p) (slide 0 q) := by rw [slide_zero]
    _ = pairing (gram F 0) (slide 0 p) (slide (n,-a) q) := by
      rw [pairing_slide, pairing_slide]
      congr 1
      ext x y
      simp only [Matrix.submatrix_apply, gram, Matrix.of_apply, Prod.fst_add, Prod.snd_add,
        zero_add, add_zero]
      congr 1 <;> abel
    _ = _ := by rw [slide_zero]

theorem slide_positive (h : Positive F) (p : Tests ι) :
    0 ≤ pairing (gram F 0) (slide (1,0) p) p := by
  have he : pairing (gram F 0) (slide (1,0) p) (slide 0 p) = pairing (gram F 1) p p := by
    rw [pairing_slide]
    congr 1
    ext x y
    simp [gram]
    congr 1
    omega
  rw [slide_zero] at he
  rw [he, pairing_sum]
  exact h.shifted.2 p

namespace Positive

variable (h : Positive F)

/-- Translation on the nonseparated pre-Hilbert space. -/
def move (d : Index) : FormDomain h.form →ₗ[ℂ] FormDomain h.form := slide d

def raw : FormDomain h.form →ₗ[ℂ] Tests ι := LinearMap.id

def vec : Tests ι →ₗ[ℂ] FormDomain h.form := LinearMap.id

theorem inner_vec (p q : Tests ι) : inner ℂ (h.vec p) (h.vec q) = pairing (gram F 0) p q := rfl

theorem spatial_isometry (a : Fin 3 → ℤ) (p : FormDomain h.form) :
    ‖h.move (0,a) p‖ = ‖p‖ := by
  have he : inner ℂ (h.move (0,a) p) (h.move (0,a) p) = inner ℂ p p := by
    change pairing (gram F 0) (slide (0,a) (h.raw p)) (slide (0,a) (h.raw p)) =
      pairing (gram F 0) (h.raw p) (h.raw p)
    rw [slide_adjoint, ← slide_add, show ((0,-a) : Index) + (0,a) = 0 from
      Prod.ext (zero_add _) (neg_add_cancel _), slide_zero]
  have hh : ‖h.move (0,a) p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), he]
  exact le_antisymm (le_of_sq_le_sq hh.le (norm_nonneg _))
    (le_of_sq_le_sq hh.ge (norm_nonneg _))

theorem orbit_bound (p : Tests ι) :
    ∃ B : ℝ, ∀ d : Index, ‖h.vec (slide d p)‖ ≤ B := by
  induction p using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, fun d => ?_⟩
    rw [map_zero, map_zero, norm_zero]
  | add p q hp hq =>
    obtain ⟨B, hB⟩ := hp
    obtain ⟨C, hC⟩ := hq
    refine ⟨B+C, fun d => ?_⟩
    rw [map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hB d) (hC d))
  | single x c =>
    obtain ⟨B, hB⟩ := h.bounded x.1
    refine ⟨Real.sqrt (‖c‖ * B * ‖c‖), fun d => ?_⟩
    rw [slide_single]
    apply Real.le_sqrt_of_sq_le
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [inner_vec, pairing_single]
    change (star c * gram F 0 _ _ * c).re ≤ _
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    simp only [gram, Matrix.of_apply, sub_self]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
      (norm_nonneg _)

theorem move_contracts (d : Index) (p : FormDomain h.form) : ‖h.move d p‖ ≤ ‖p‖ := by
  obtain ⟨n,a⟩ := d
  have he : h.move (n,a) p = h.move (n,0) (h.move (0,a) p) := by
    change slide (n,a) (h.raw p) = slide (n,0) (slide (0,a) (h.raw p))
    rw [← slide_add]
    simp
  rw [he, ← h.spatial_isometry a p]
  apply norm_apply_le_of_symmetric_bounded_orbit
  · intro x y
    have hx := slide_adjoint (F := F) n 0 (h.raw x) (h.raw y)
    rw [neg_zero] at hx
    exact hx
  · obtain ⟨B, hB⟩ := h.orbit_bound (h.raw (h.move (0,a) p))
    refine ⟨B, fun m => ?_⟩
    change ‖h.vec ((slide (n,0))^[m] (h.raw (h.move (0,a) p)))‖ ≤ B
    rw [slide_iterate]
    exact hB _

end Positive

end TruthMines.LatticeSpectralCondition.Kernel

namespace TruthMines.LatticeSpectralCondition.Kernel.Positive

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder
open UniformSpace

variable {ι : Type*} {F : Correlation ι} (h : Positive F)

/-- The physically completed space of the lattice kernel. -/
abbrev Hilbert := FormDomain.PhysicalHilbert h.form

abbrev q := FormDomain.quantize h.form

/-- All joint shifts, including the one-step physical transfer. -/
def op (d : Index) : h.Hilbert →L[ℂ] h.Hilbert :=
  ((h.move d).mkContinuous 1 (by
    intro p
    simpa only [one_mul] using h.move_contracts d p)).completion

theorem op_q (d : Index) (p : Tests ι) : h.op d (h.q p) = h.q (slide d p) :=
  ContinuousLinearMap.completion_apply_coe _ (h.vec p)

theorem op_le (d : Index) : ‖h.op d‖ ≤ 1 := by
  apply (h.op d).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  refine (FormDomain.denseRange_quantize h.form).induction_on
    (p := fun y => ‖h.op d y‖ ≤ ‖y‖) x (isClosed_le (h.op d).continuous.norm continuous_norm) ?_
  intro p
  change ‖h.op d (h.q p)‖ ≤ ‖h.q p‖
  rw [op_q]
  change ‖(h.vec (slide d p) : Completion (FormDomain h.form))‖ ≤
    ‖(h.vec p : Completion (FormDomain h.form))‖
  rw [Completion.norm_coe, Completion.norm_coe]
  exact h.move_contracts d (h.vec p)

theorem op_zero : h.op 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  refine (FormDomain.denseRange_quantize h.form).induction_on
    (p := fun y => h.op 0 y = y) x (isClosed_eq (h.op 0).continuous continuous_id) ?_
  intro p
  exact (h.op_q 0 p).trans (congrArg h.q (slide_zero p))

theorem op_add (a b : Index) : h.op (a+b) = h.op a * h.op b := by
  apply ContinuousLinearMap.ext
  intro x
  refine (FormDomain.denseRange_quantize h.form).induction_on
    (p := fun y => h.op (a+b) y = h.op a (h.op b y)) x
    (isClosed_eq (h.op (a+b)).continuous ((h.op a).continuous.comp (h.op b).continuous)) ?_
  intro p
  change h.op (a+b) (h.q p) = h.op a (h.op b (h.q p))
  rw [op_q, op_q, op_q, slide_add]

theorem op_star (n : ℕ) (a : Fin 3 → ℤ) :
    star (h.op (n,a)) = h.op (n,-a) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x y =>
    change inner ℂ (h.op (n,a) (h.q (h.raw x))) (h.q (h.raw y)) =
      inner ℂ (h.q (h.raw x)) (h.op (n,-a) (h.q (h.raw y)))
    rw [op_q, op_q]
    exact (FormDomain.inner_quantize h.form _ _).trans ((slide_adjoint _ _ _ _).trans
      (FormDomain.inner_quantize h.form _ _).symm)

theorem op_positive : (h.op (1,0)).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff' _).mpr
  refine ⟨by show star _ = _; rw [op_star, neg_zero], fun x => ?_⟩
  refine (FormDomain.denseRange_quantize h.form).induction_on
    (p := fun y => 0 ≤ inner ℂ (h.op (1,0) y) y) x
    (isClosed_le continuous_const ((h.op (1,0)).continuous.inner continuous_id)) ?_
  intro p
  change 0 ≤ inner ℂ (h.op (1,0) (h.q p)) (h.q p)
  rw [op_q]
  exact (FormDomain.inner_quantize h.form _ _).symm ▸ slide_positive h p

/-- The two-sided spatial shifts inside the bounded-operator algebra. -/
def spatial : AddChar (Fin 3 → ℤ) (unitary (h.Hilbert →L[ℂ] h.Hilbert)) where
  toFun a := ⟨h.op (0,a), by
    rw [Unitary.mem_iff, op_star, ← op_add, ← op_add]
    simp
    exact h.op_zero⟩
  map_zero_eq_one' := Subtype.ext h.op_zero
  map_add_eq_mul' a b := Subtype.ext (h.op_add (0,a) (0,b))

/-- A single joint functional calculus for the entire label family. -/
theorem has_calculus :
    ∃ Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] (h.Hilbert →L[ℂ] h.Hilbert),
      ∀ n a, Φ (kernel n a) = h.op (n,a) := by
  have hc (a : Fin 3 → ℤ) :
      Commute (h.op (1,0)) ((h.spatial a).val) := by
    change h.op (1,0) * h.op (0,a) = h.op (0,a) * h.op (1,0)
    rw [← op_add, ← op_add, add_comm]
  obtain ⟨Φ, ht, hs⟩ := joint_calculus _ h.op_positive (h.op_le _) h.spatial hc
  have hp (n : ℕ) : h.op (1,0) ^ n = h.op (n,0) := by
    induction n with
    | zero => exact (pow_zero _).trans h.op_zero.symm
    | succ n ih => rw [pow_succ, ih, ← op_add]; simp
  refine ⟨Φ, fun n a => ?_⟩
  rw [kernel, map_mul, map_pow, ht, hp, hs]
  change h.op (n,0) * h.op (0,a) = _
  rw [← op_add]
  simp

end TruthMines.LatticeSpectralCondition.Kernel.Positive

namespace TruthMines.LatticeSpectralCondition.Kernel.Positive

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder
open MeasureTheory
open scoped CStarAlgebra

variable {ι : Type*} {F : Correlation ι} (h : Positive F)

/-- The time-zero vector for a single label. -/
def field (i : ι) : h.Hilbert := h.q (Finsupp.single (i,0) 1)

def calculus := h.has_calculus.choose

/-- Every label has its own positive measure in the common joint calculus. -/
def spectrumOf (i : ι) : FiniteMeasure SpectralBox :=
  ⟨vectorMeasure h.calculus (h.field i), inferInstance⟩

/-- The support of the whole family, including accumulation points from
different observables. -/
def jointSupport : Set SpectralBox :=
  closure (⋃ i, (h.spectrumOf i : Measure SpectralBox).support)


end TruthMines.LatticeSpectralCondition.Kernel.Positive

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder

/-- The squared lattice energy, 4 sinh²(E/2) for r = exp(-E).
We use it only at positive transfer parameters. -/
def latticeEnergySq (r : ℝ) : ℝ := (1-r)^2 / r


/-- Coordinates of an insertion on the diagonal sublattice. -/
def tilt {d : ℕ} (i : Fin d) (n : ℕ) (a : Fin d → ℤ) : ℤ × (Fin d → ℤ) :=
  (n + a i, Function.update a i ((n : ℤ) - a i))


/-- The site and translated Hankel matrices of a single lattice covariance. -/
def reflectionMatrix {d : ℕ} (f : ℕ → (Fin d → ℤ) → ℂ) (ε : ℕ) :
    Matrix (ℕ × (Fin d → ℤ)) (ℕ × (Fin d → ℤ)) ℂ :=
  Matrix.of fun x y => f (x.1 + y.1 + ε) (y.2 - x.2)

/-- Standard two-point reflection positivity, with the boundedness along
the time ray that holds by Cauchy–Schwarz in a stationary field. -/
structure Reflected {d : ℕ} (f : ℕ → (Fin d → ℤ) → ℂ) : Prop where
  site : (reflectionMatrix f 0).PosSemidef
  shifted : (reflectionMatrix f 1).PosSemidef
  bounded : ∃ B : ℝ, ∀ n, ‖f n 0‖ ≤ B


variable {d : ℕ}

abbrev Box (d : ℕ) := unitInterval × (Fin d → Circle)


def mode (n : ℕ) (a : Fin d → ℤ) (p : Box d) : ℂ :=
  (p.1.val : ℂ) ^ n * ((∏ i, p.2 i ^ a i : Circle) : ℂ)


end TruthMines.LatticeSpectralCondition

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder

abbrev Offset := ℤ × (Fin 3 → ℤ)

/-- A choice of time direction and tangent lattice. The diagonal choices
parametrize a sublattice of index two, not a basis of the original lattice. -/
structure Frame where
  along : ℕ → (Fin 3 → ℤ) → Offset
  add : ∀ n m a b, along (n+m) (a+b) = along n a + along m b

def ordinary : Frame where
  along n a := (n,a)
  add := by intros; simp [Prod.mk_add_mk]

def diagonal (i : Fin 3) : Frame where
  along := tilt i
  add n m a b := by
    apply Prod.ext
    · simp [tilt]; ring
    · funext j
      by_cases h : j = i
      · subst j; simp [tilt]; ring
      · simp [tilt, h]

namespace Frame

theorem combine (D : Frame) (n m ε : ℕ) (a b : Fin 3 → ℤ) :
    D.along ε 0 + D.along m b - (D.along 0 a - D.along n 0) =
      D.along (n+m+ε) (b-a) := by
  rw [sub_sub_eq_add_sub, sub_eq_iff_eq_add, ← D.add, ← D.add, ← D.add]
  simp only [add_zero, zero_add, sub_add_cancel]
  congr 1
  ac_rfl

end Frame

/-- Local observables and their Euclidean pairings. A stationary random
field gives this data by taking the pairing of two bounded observables to
be the expectation of the conjugate of the first times the second. -/
structure Field (α : Type*) where
  shift : Offset → α → α
  pair : α → α → ℂ
  shift_shift : ∀ a b x, shift a (shift b x) = shift (a+b) x
  stationary : ∀ a b x y, pair (shift a x) (shift b y) = pair x (shift (b-a) y)
  bounded : ∀ x y, ∃ B : ℝ, ∀ a, ‖pair x (shift a y)‖ ≤ B

variable {α : Type*} (G : Field α) (D : Frame)

/-- Positive-side observables, a geometric reflection and the two OS
inequalities. Locality means that a sufficiently large translation of any
one observable lies on the positive side. No common bound is required. -/
structure Reflection where
  future : Set α
  reflect : α → α
  involution : Function.Involutive reflect
  mirror : ∀ n a x, reflect (G.shift (D.along n a) x) =
    G.shift (D.along 0 a - D.along n 0) (reflect x)
  stable : ∀ n a x, x ∈ future → G.shift (D.along n a) x ∈ future
  localize : ∀ x, ∃ L : ℕ, ∀ n ≥ L, G.shift (D.along n 0) x ∈ future
  positive : ∀ ε : ℕ, ε ≤ 1 →
    (Matrix.of fun x y : future =>
      G.pair (reflect x) (G.shift (D.along ε 0) y)).PosSemidef

namespace Reflection

variable {G : Field α} {D : Frame} (R : Reflection G D)

def correlation : Kernel.Correlation R.future :=
  fun x y n a => G.pair (R.reflect x) (G.shift (D.along n a) y)

def translate (x : Kernel.Slot R.future) : R.future :=
  ⟨_, R.stable x.2.1 x.2.2 _ x.1.property⟩

theorem gram_positive (ε : ℕ) (he : ε ≤ 1) :
    (Kernel.gram R.correlation ε).PosSemidef := by
  have heq : Kernel.gram R.correlation ε = (Matrix.of fun x y : R.future =>
      G.pair (R.reflect x) (G.shift (D.along ε 0) y)).submatrix R.translate R.translate := by
    ext x y
    simp only [Kernel.gram, Matrix.of_apply, Matrix.submatrix_apply, translate,
      correlation, R.mirror, G.shift_shift, G.stationary, D.combine]
  rw [heq]
  exact (R.positive ε he).submatrix R.translate

theorem rp : Kernel.Positive R.correlation := by
  refine ⟨R.gram_positive 0 (by decide), R.gram_positive 1 le_rfl, fun x => ?_⟩
  obtain ⟨B, hB⟩ := G.bounded (R.reflect x) x
  exact ⟨B, fun n => hB (D.along n 0)⟩

end Reflection

end TruthMines.LatticeSpectralCondition

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory

/-- Permute the two axes perpendicular to the diagonal mirror. -/
def perm (i : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 0 i.succ

def reversed (i : Fin 3) (j : Fin 4) : Prop := j = 0 ∨ j = i.succ

instance (i : Fin 3) (j : Fin 4) : Decidable (reversed i j) := by
  unfold reversed
  infer_instance

variable (i : Fin 3)

def unitStep (j : Fin 4) : SiteZ4 := Pi.single j 1

def height (x : SiteZ4) : ℤ := x 0 + x i.succ

def rise (j : Fin 4) : ℤ := if reversed i j then 1 else 0

def site (x : SiteZ4) : SiteZ4 :=
  fun j => if reversed i j then -x (perm i j) else x (perm i j)

/-- A reflected forward link in a reversed direction is based one step
behind the image of its original base. -/
def back (j : Fin 4) : SiteZ4 :=
  if reversed i j then unitStep (perm i j) else 0

def edge (e : LinkZ4) : LinkZ4 := (site i e.1 - back i e.2, perm i e.2)

/-- Twice the height of the link midpoint. -/
def level (e : LinkZ4) : ℤ := 2*height i e.1 + rise i e.2

end TruthMines.LatticeSpectralCondition.Wilson

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology ComplexOrder
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

section MirrorDefs
variable (i : Fin 3) {G : Type*} [Group G]
/-- Reflection in t + xᵢ = 0. Both normal coordinate directions are reversed. -/
def mirror (u : LinkField G) : LinkField G :=
  fun e => if reversed i e.2 then (u (edge i e))⁻¹ else u (edge i e)


/-- Closed half-space of links on the positive side of the diagonal plane. -/
def positive : Set LinkZ4 := {e | 0 ≤ level i e}


end MirrorDefs

section DiagonalRPDef
variable (i : Fin 3) {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure (LinkField G))
/-- Reflection positivity of the law itself. -/
def DiagonalRP : Prop :=
  ∀ F : LinkField G → ℂ, Continuous F → DependsOn F (positive i) →
    0 ≤ ∫ u, star (F (mirror i u)) * F u ∂μ


end DiagonalRPDef

section TransferBoundDef
variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
variable (hμ : IsEvenTimePeriodicLimit N β μ)
variable {r : ℝ}
/-- A purely temporal hypothesis. It places no a priori constraint on the
spatial translation generators or their joint spectrum. -/
def TransferBound (r : ℝ) : Prop :=
  spectrum ℝ (vacuumRestriction (measureStep hμ).forward.transfer
    (localQ hμ (vacuumObservable (SUN N)))) ⊆ Set.Icc 0 r


end TransferBoundDef

end TruthMines.LatticeSpectralCondition.Wilson
