module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.Moments
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The scalar Weingarten function and the ordinary inverse range

The Gram reciprocal is the group translation-invariant Weingarten kernel.
When all tensor labels can be distinct (k ≤ N), the kernel is the ordinary
inverse, without making this an assumption of the moment formula.
See Collins–Śniady, CMP 264 (2006), Proposition 2.2 and Corollary 2.4.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Matrix Finset MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

variable {N k : ℕ}

private theorem synthesis_left_injective (hk : k ≤ N) {J : Type*} [Fintype J]
    {A B : Matrix (Equiv.Perm (Fin k)) J ℂ}
    (h : synthesis N k * A = synthesis N k * B) : A = B := by
  let u : MultiIndex N k := Fin.castLE hk
  have hu : Function.Injective u := Fin.castLE_injective hk
  have hperm (σ τ : Equiv.Perm (Fin k)) : placePerm σ u = placePerm τ u ↔ σ = τ := by
    constructor
    · intro h
      have h' : σ⁻¹ = τ⁻¹ := by
        apply Equiv.ext
        intro i
        exact hu (congrFun h i)
      exact inv_injective h'
    · rintro rfl; rfl
  ext σ j
  have he := congrArg (fun M : Matrix (PairIndex N k) J ℂ => M (placePerm σ u,u) j) h
  simpa only [Matrix.mul_apply, synthesis, Matrix.of_apply, placeMatrix_apply, hperm,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using he

/-- The Gram is genuinely invertible in the usual stable range because
the distinct-color entries isolate each permutation column. -/
theorem gram_unit_det_of_le (hk : k ≤ N) : IsUnit (gram N k).det := by
  apply Matrix.isUnit_det_of_left_inverse (B := weingartenMatrix N k)
  apply synthesis_left_injective hk
  rw [← Matrix.mul_assoc, synthesis_weingarten_gram, Matrix.mul_one]

theorem weingartenMatrix_eq_inverse (hk : k ≤ N) :
    weingartenMatrix N k = (gram N k)⁻¹ := by
  have h : weingartenMatrix N k * gram N k = 1 := by
    apply synthesis_left_injective hk
    rw [← Matrix.mul_assoc, synthesis_weingarten_gram, Matrix.mul_one]
  have hh := congrArg (fun A : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ =>
    A * (gram N k)⁻¹) h
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (gram_unit_det_of_le hk), mul_one, one_mul] at hh

private theorem hermitian_commuting_inverse_unique {I : Type*} [Fintype I] [DecidableEq I]
    {G X Y : Matrix I I ℂ} (hG : G.IsHermitian) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hcX : Commute G X) (hcY : Commute G Y)
    (hgX : G * X * G = G) (hgY : G * Y * G = G)
    (hx : X * G * X = X) (hy : Y * G * Y = Y) : X = Y := by
  have he : X * G = X * G * (Y * G) := by rw [Matrix.mul_assoc X G, ← Matrix.mul_assoc G Y, hgY]
  have he' : Y * G = Y * G * (X * G) := by rw [Matrix.mul_assoc Y G, ← Matrix.mul_assoc G X, hgX]
  have hadj := congrArg Matrix.conjTranspose he'
  simp only [Matrix.conjTranspose_mul, hG.eq, hX.eq, hY.eq] at hadj
  rw [hcX.eq, hcY.eq] at hadj
  have hproj : X * G = Y * G := he.trans hadj.symm
  calc
    X = X * (G * X) := by rw [← Matrix.mul_assoc,hx]
    _ = X * (G * Y) := by rw [hcX.eq, hcY.eq, hproj]
    _ = Y * G * Y := by rw [← Matrix.mul_assoc, hproj]
    _ = Y := hy

private theorem weingarten_reindex
    (e : Equiv.Perm (Equiv.Perm (Fin k)))
    (he : ∀ σ τ, gram N k (e σ) (e τ) = gram N k σ τ) :
    ∀ σ τ, weingartenMatrix N k (e σ) (e τ) = weingartenMatrix N k σ τ := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  let G := gram N k
  let W := weingartenMatrix N k
  have hG : f G = G := Matrix.ext he
  have hW : (f W).IsHermitian := by
    change (Matrix.reindex e.symm e.symm W).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex, (weingartenMatrix_hermitian N k).eq]
  have hc := (gram_weingarten_commute N k).map f
  change Commute (f G) (f W) at hc
  rw [hG] at hc
  have hg := congrArg f (gram_weingarten_gram N k)
  change f (G * W * G) = f G at hg
  simp only [map_mul,hG] at hg
  have hw := congrArg f (weingarten_gram_weingarten N k)
  change f (W * G * W) = f W at hw
  simp only [map_mul,hG] at hw
  have hh := hermitian_commuting_inverse_unique (gram_hermitian N k) hW
    (weingartenMatrix_hermitian N k) hc (gram_weingarten_commute N k)
    hg (gram_weingarten_gram N k) hw (weingarten_gram_weingarten N k)
  intro σ τ
  exact congrArg (fun A : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ => A σ τ) hh

/-- The scalar unitary Weingarten function, given by the identity row
of the pseudoinverse (ordinary inverse for k ≤ N). -/
def weingarten (N k : ℕ) (σ : Equiv.Perm (Fin k)) : ℂ :=
  weingartenMatrix N k 1 σ

/-- The inverse Gram is a group convolution kernel. -/
theorem weingartenMatrix_eq_function (σ τ : Equiv.Perm (Fin k)) :
    weingartenMatrix N k σ τ = weingarten N k (σ⁻¹ * τ) := by
  have h (a b : Equiv.Perm (Fin k)) :
      gram N k (Equiv.mulLeft σ⁻¹ a) (Equiv.mulLeft σ⁻¹ b) = gram N k a b := by
    change gram N k (σ⁻¹ * a) (σ⁻¹ * b) = gram N k a b
    simp [gram_entry, _root_.mul_inv_rev, mul_assoc]
  have he := weingarten_reindex (Equiv.mulLeft σ⁻¹) h σ τ
  have he' : weingartenMatrix N k (σ⁻¹ * σ) (σ⁻¹ * τ) = weingartenMatrix N k σ τ := he
  rw [inv_mul_cancel] at he'
  exact he'.symm

/-- The relative-permutation kernel is a class function. -/
theorem weingarten_conj (γ σ : Equiv.Perm (Fin k)) :
    weingarten N k (γ⁻¹ * σ * γ) = weingarten N k σ := by
  have h (a b : Equiv.Perm (Fin k)) :
      gram N k (Equiv.mulRight γ a) (Equiv.mulRight γ b) = gram N k a b := by
    change gram N k (a * γ) (b * γ) = _
    simp only [gram_entry, ← trace_placeMatrix (N := N), _root_.mul_inv_rev, map_mul]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (placeMatrix γ⁻¹ * placeMatrix a⁻¹ * placeMatrix b)
      (placeMatrix γ), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, one_mul]
  have he := weingarten_reindex (Equiv.mulRight γ) h 1 σ
  have he' : weingartenMatrix N k (1 * γ) (σ * γ) = weingartenMatrix N k 1 σ := he
  rw [one_mul, weingartenMatrix_eq_function γ, ← mul_assoc, ← weingarten] at he'
  exact he'

/-- The classical permutation-sum moment formula with the scalar
Weingarten kernel, including the generalized-inverse range k > N. -/
theorem balanced_haar_weingarten_function (hN : 0 < N) (i i' j j' : MultiIndex N k) :
    (∫ g : SUN N, (∏ t, g.val (i t) (j t)) * star (∏ t, g.val (i' t) (j' t)) ∂sunHaar N) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (if i = placePerm σ i' then (1 : ℂ) else 0) *
          weingarten N k (σ⁻¹ * τ) *
        (if j = placePerm τ j' then (1 : ℂ) else 0) := by
  simpa only [weingartenMatrix_eq_function] using balanced_haar_weingarten hN i i' j j'

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
