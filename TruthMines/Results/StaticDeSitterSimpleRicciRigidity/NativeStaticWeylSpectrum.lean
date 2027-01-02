/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticBoundarySpectrum
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticSimpleRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual signed trace-free Ricci endomorphism and its simple largest root -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

/-- Raise the actual signed trace-free Ricci form using the native metric. -/
def staticWeylSharp (S : CompactOrientedStaticDeSitterTriple M) (p : M) :
    TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p where
  toFun u := (S.g.musical p).symm (staticWeyl3 S p u).toLinearMap
  map_add' u v := by simp
  map_smul' r u := by simp

theorem staticWeylSharp_pair (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (u v : TangentSpace I3 p) :
    S.g.form p (staticWeylSharp S p u) v = staticWeyl3 S p u v :=
  congrArg (fun l : Module.Dual ℝ (TangentSpace I3 p) => l v)
    ((S.g.musical p).apply_symm_apply (staticWeyl3 S p u).toLinearMap)

theorem staticWeylSharp_eigen_iff (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (u : TangentSpace I3 p) (a : ℝ) :
    staticWeylSharp S p u = a • u ↔
      ∀ v, staticWeyl3 S p u v = a * S.g.form p u v := by
  constructor
  · intro h v
    rw [← staticWeylSharp_pair, h]
    simp
  · intro h
    apply S.g.eq_of_form_eq
    intro v
    rw [staticWeylSharp_pair, h]
    simp

/-- Pointwise orthonormal families of three actual tangent vectors are bases. -/
def staticBasisOfOrthonormal (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (e : Fin 3 → TangentSpace I3 p)
    (he : ∀ i j, S.g.form p (e i) (e j) = if i = j then 1 else 0) :
    Module.Basis (Fin 3) ℝ (TangentSpace I3 p) := by
  classical
  have hli : LinearIndependent ℝ e := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc i
    have h := congrArg (fun u => S.g.form p u (e i)) hc
    simpa [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, he, mul_ite] using h
  exact basisOfLinearIndependentOfCardEqFinrank hli
    (by change Fintype.card (Fin 3) = Module.finrank ℝ Euc3; simp [Euc3])

theorem staticBasisOfOrthonormal_apply (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (e : Fin 3 → TangentSpace I3 p)
    (he : ∀ i j, S.g.form p (e i) (e j) = if i = j then 1 else 0) (i : Fin 3) :
    staticBasisOfOrthonormal S p e he i = e i := by
  unfold staticBasisOfOrthonormal
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

/-- The assumed actual least Ricci gap gives a genuine orthonormal
eigenbasis of the signed Weyl form, with the positive simple root first. -/
theorem staticWeyl_exists_eigenbasis (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    ∃ (a b c : ℝ) (E : Module.Basis (Fin 3) ℝ (TangentSpace I3 p)),
      0 < a ∧ b < a ∧ c ≤ b ∧ a + b + c = 0 ∧
      (∀ i j, S.g.form p (E i) (E j) = if i = j then 1 else 0) ∧
      (∀ i, staticWeylSharp S p (E i) = (![a,b,c] i) • E i) := by
  obtain ⟨r₀, r₁, r₂, h01, _, h12, e, hg, hr⟩ := hgap p
  let E := staticBasisOfOrthonormal S p e hg
  have hE (i : Fin 3) : E i = e i := staticBasisOfOrthonormal_apply S p e hg i
  let a := 2*S.Λ/3-r₀
  let b := 2*S.Λ/3-r₁
  let c := 2*S.Λ/3-r₂
  have hab : b < a := by dsimp [a,b]; linarith
  have hbc : c ≤ b := by dsimp [b,c]; linarith
  have hog (i j : Fin 3) : S.g.form p (E i) (E j) = if i = j then 1 else 0 := by
    simpa [hE] using hg i j
  have htr := staticRicci_diagonal_sum S p E hog
  rw [Fin.sum_univ_three] at htr
  simp only [hE, hr, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at htr
  change r₀ + r₁ + r₂ = 2 * S.Λ at htr
  have hsum : a+b+c=0 := by dsimp [a,b,c]; linarith
  refine ⟨a,b,c,E,(tracefree_cubic_largest_simple hsum hab hbc).1,hab,hbc,hsum,hog,?_⟩
  intro i
  apply (staticWeylSharp_eigen_iff S p (E i) _).2
  intro u
  have hh (j : Fin 3) : staticWeyl3 S p (E i) (E j) =
      (![a,b,c] i) * S.g.form p (E i) (E j) := by
    rw [hE, hE]
    change 2*S.Λ/3 * S.g.form p (e i) (e j) - S.ricci p (e i) (e j) = _
    rw [hg, hr]
    have hm : (![a,b,c] i) = 2*S.Λ/3 - (![r₀,r₁,r₂] i) := by
      fin_cases i <;> rfl
    rw [hm]
    split_ifs <;> ring
  rw [← E.sum_repr u]
  simp only [map_sum, map_smul, smul_eq_mul, hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Cubic coefficients are the genuine invariant trace and determinant. -/
def staticWeylCubicA (S : CompactOrientedStaticDeSitterTriple M) (p : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I3 p) ((staticWeylSharp S p) ^ 2) / 2

def staticWeylCubicB (S : CompactOrientedStaticDeSitterTriple M) (p : M) : ℝ :=
  LinearMap.det (staticWeylSharp S p)

theorem staticWeylCubic_coefficients (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (E : Module.Basis (Fin 3) ℝ (TangentSpace I3 p))
    (a b c : ℝ) (hE : ∀ i, staticWeylSharp S p (E i) = (![a,b,c] i) • E i) :
    staticWeylCubicA S p = (a^2+b^2+c^2)/2 ∧ staticWeylCubicB S p = a*b*c := by
  have hmat : LinearMap.toMatrix E E (staticWeylSharp S p) = Matrix.diagonal ![a,b,c] := by
    ext i j
    rw [LinearMap.toMatrix_apply, hE, map_smul, Module.Basis.repr_self]
    simp [Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul, eq_comm]
    split_ifs with hij
    · rw [hij]
    · rfl
  constructor
  · unfold staticWeylCubicA
    rw [pow_two, LinearMap.trace_eq_matrix_trace ℝ E, LinearMap.toMatrix_mul, hmat,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp
    ring
  · unfold staticWeylCubicB
    rw [← LinearMap.det_toMatrix E, hmat, Matrix.det_diagonal, Fin.prod_univ_three]
    rfl

/-- The actual largest Weyl root, uniquely characterized by the ordered
real eigenbasis and the invariant depressed cubic. -/
def staticWeylLargest (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) : ℝ :=
  Classical.choose (staticWeyl_exists_eigenbasis S hgap p)

theorem staticWeylLargest_eigenbasis (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    ∃ (b c : ℝ) (E : Module.Basis (Fin 3) ℝ (TangentSpace I3 p)),
      let a := staticWeylLargest S hgap p
      0 < a ∧ b < a ∧ c ≤ b ∧ a + b + c = 0 ∧
      (∀ i j, S.g.form p (E i) (E j) = if i = j then 1 else 0) ∧
      (∀ i, staticWeylSharp S p (E i) = (![a,b,c] i) • E i) :=
  Classical.choose_spec (staticWeyl_exists_eigenbasis S hgap p)

theorem staticWeylLargest_root (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    let a := staticWeylLargest S hgap p
    0 < a ∧ a^3-staticWeylCubicA S p*a-staticWeylCubicB S p=0 ∧
      0 < 3*a^2-staticWeylCubicA S p ∧
      ∀ t : ℝ, t^3-staticWeylCubicA S p*t-staticWeylCubicB S p=0 → t≤a := by
  obtain ⟨b,c,E,ha,hba,hcb,hsum,hg,hE⟩ := staticWeylLargest_eigenbasis S hgap p
  let a := staticWeylLargest S hgap p
  obtain ⟨hA,hB⟩ := staticWeylCubic_coefficients S p E a b c hE
  change 0 < a ∧ a^3-staticWeylCubicA S p*a-staticWeylCubicB S p=0 ∧
    0 < 3*a^2-staticWeylCubicA S p ∧ _ 
  rw [hA,hB]
  refine ⟨ha, ?_, (tracefree_cubic_largest_simple hsum hba hcb).2, ?_⟩
  · rw [tracefree_cubic_factor hsum]
    ring
  · intro t ht
    rw [tracefree_cubic_factor hsum] at ht
    rcases mul_eq_zero.mp ht with h | h
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith
    · linarith

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
