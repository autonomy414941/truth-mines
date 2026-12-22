module

public import TruthMines.Core.Geometry.Lorentzian.TimelikeFrame
public import TruthMines.BlackHoleUniqueness.OpenMetricRealization
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
import TruthMines.BlackHoleUniqueness.WeylErnstVacuum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact Lorentz signature in the native four-dimensional metric interface

The normalized-observer definition and the existing determinant/time/space
criterion use the same bilinear form. The reverse direction is invariant under
any tangent basis, not just an orthogonal one.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuum
open ManifoldKilling.OpenModel
local notation "I₄" => 𝓘(ℝ,Vec4)

/-- The actual application matrix contraction agrees on all vectors with Mathlib's basis pairing. -/
theorem matrixPair4_eq_bilinForm4 (A : Matrix (Fin 4) (Fin 4) ℝ) (v w : Vec4) :
    matrixPair4 A v w = bilinForm4 A v w := by
  change (Matrix.toBilin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis A) v w = _
  rw [Matrix.toBilin_apply]
  unfold bilinForm4
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change v i * A i j * w j = A i j * v i * w j
  ring

/-- The application's four-dimensional matrix-signature certificate supplies a
unit timelike vector with a positive orthogonal complement, on the original fibre. -/
theorem matrix4_index_one (A : Matrix (Fin 4) (Fin 4) ℝ) (h : IsLorentzianMatrix4 A) :
    ∃ t : Vec4, matrixPair4 A t t = -1 ∧
      ∀ v : Vec4, matrixPair4 A t v = 0 → v ≠ 0 → 0 < matrixPair4 A v v := by
  let B := Matrix.toBilin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis A
  obtain ⟨t,ht⟩ := h.timelike_exists
  obtain ⟨e₁,e₂,e₃,he⟩ := h.spacelike3_exists
  let S : (Fin 3 → ℝ) →ₗ[ℝ] Vec4 :=
    (LinearMap.proj 0).smulRight e₁ + (LinearMap.proj 1).smulRight e₂ + (LinearMap.proj 2).smulRight e₃
  have hd : Module.finrank ℝ Vec4 = Module.finrank ℝ (Fin 3 → ℝ) + 1 := by
    simp [Vec4]
  have hB : B.IsSymm := (Matrix.isSymm_toBilin_iff_isSymm _).2 h.isSymm
  have hS (w : Fin 3 → ℝ) (hw : w ≠ 0) : 0 < B (S w) (S w) := by
    have hh : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra! hh
      apply hw
      funext i
      fin_cases i <;> simp [hh]
    change 0 < matrixPair4 A (w 0 • e₁ + w 1 • e₂ + w 2 • e₃) (w 0 • e₁ + w 1 • e₂ + w 2 • e₃)
    rw [matrixPair4_eq_bilinForm4]
    exact he _ _ _ hh
  have hneg : B t t < 0 := by
    change matrixPair4 A t t < 0
    rw [matrixPair4_eq_bilinForm4]
    exact ht
  exact Inertia.normalized_timelike_of_spacelike_frame B hB S hd hS hneg

/-- Associate a genuine smooth intrinsic Lorentzian metric to the signed coordinate field.
No choices of a continuous or oriented timelike vector field are made. -/
def lorentzianOfComponents (U : TopologicalSpace.Opens Vec4) (h : Sym2Field4)
    (hs : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z i j) U)
    (hL : IsLorentzianMetric4 h U) : LorentzianMetric I₄ U where
  toPseudoRiemannianMetric := metricOfComponents U h hs (fun z hz => (hL z hz).isSymm)
    (fun z hz => ne_of_lt (hL z hz).det_neg)
  index_one := fun x => matrix4_index_one _ (hL x x.prop)

/-- In every tangent basis on a four-dimensional Lorentzian manifold, the full native
matrix certificate holds. Reuse the existing normalized Core observer frame, then
the application's own invariance under nonsingular changes of basis. -/
theorem matrix4_of_index_one {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : LorentzianMetric I M) (hd : Module.finrank ℝ E = 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p)) :
    IsLorentzianMatrix4 (ChartMetricGram.gram g.toPseudoRiemannianMetric p b) := by
  obtain ⟨t,ht,_⟩ := g.index_one p
  obtain ⟨e,_,he⟩ := ObserverFrame.observer_basis_signed g hd ht
  let B := (g.form p).toBilinForm
  let G : Matrix (Fin 4) (Fin 4) ℝ := !![-1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]
  have signed : B.toMatrix e = G := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change g.form p (e i) (e j) = _
    rw [he]
    fin_cases i <;> fin_cases j <;> norm_num [G]
  have hG : IsLorentzianMatrix4 G :=
    isLorentzianMatrix4_block211 (p := -1) (q₀ := 0) (s := 1) (g₁ := 1) (g₂ := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have gram : B.toMatrix b = ChartMetricGram.gram g.toPseudoRiemannianMetric p b := by
    ext i j
    exact LinearMap.BilinForm.toMatrix_apply b B i j
  rw [← gram, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e b B, signed]
  exact isLorentzianMatrix4_conj hG (e.isUnit_det b)

end TruthMines.BlackHoleUniqueness.ManifoldVacuum
