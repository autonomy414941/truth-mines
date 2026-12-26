module

public import TruthMines.Results.DeligneEulerSums.Indices
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Separating a finite layer of path coordinates

Divide each row by its own nonzero complex factor before taking the
determinant. The normalized matrix has 2-adic integer entries, is upper
triangular modulo two, and has odd diagonal. There is no parity
assertion about the original complex translations.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open Matrix

variable {I : Type*}

theorem combinations [Fintype I] (w : I → List Bool) (hw : Function.Injective w)
    (F : I → Series₂) (a : I → ℂ) (ha : ∀ i, a i ≠ 0)
    (h : ∀ i, Pivot (w i) (a i) (F i))
    (len : ∀ i j, (w i).length = (w j).length)
    (dep : ∀ i j, (w i).count true = (w j).count true)
    (v : I → ℂ) :
    ∃ c : I → ℂ, ∀ j, ∑ i, c i * F i (w j) = v j := by
  let : LinearOrder I := LinearOrder.lift' w hw
  choose z hz using fun i j => (h i).layer.integral (w j) (len j i) (dep j i)
  let M : Matrix I I ℤ_[2] := .of z
  let B := PadicInt.toZMod.mapMatrix M
  have Bval (i j) : B i j = PadicInt.toZMod (z i j) := rfl
  have upper : B.IsUpperTriangular := by
    intro i j hji
    obtain ⟨k, hk⟩ := (h i).before (w j) (len j i) (dep j i) hji
    have e : z i j = 2*k := by
      apply dyadic_injective
      apply mul_left_cancel₀ (ha i)
      rw [← hz, hk]; rw [map_mul, map_ofNat]; ring
    rw [Bval, e]; simp [map_ofNat, show (2 : ZMod 2) = 0 by decide]
  have diag (i) : B i i = 1 := by
    obtain ⟨k, hk⟩ := (h i).odd
    have e : z i i = 2*k + 1 := by
      apply dyadic_injective
      apply mul_left_cancel₀ (ha i)
      rw [← hz, map_add, map_one, map_mul, map_ofNat]
      linear_combination hk
    rw [Bval, e]; simp [map_ofNat, show (2 : ZMod 2) = 0 by decide]
  have hb : B.det = 1 := by rw [det_of_isUpperTriangular upper]; simp [diag]
  have hm : M.det ≠ 0 := by
    intro he
    rw [show B = _ from rfl, ← RingHom.map_det, he, map_zero] at hb
    exact zero_ne_one hb
  let N := dyadic.mapMatrix M
  have hn : IsUnit N := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, show N = _ from rfl, ← RingHom.map_det]
    exact fun he => hm (dyadic_injective (he.trans (map_zero dyadic).symm))
  obtain ⟨d, hd⟩ := (vecMul_surjective_iff_isUnit.mpr hn) v
  refine ⟨fun i => d i / a i, fun j => ?_⟩
  rw [← congrFun hd j]
  change _ = ∑ i, d i * dyadic (z i j)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz, ← mul_assoc, div_mul_cancel₀ _ (ha i)]

open MvPolynomial

/-- Extend a polynomial identity from infinitely many parameters on a line. -/
theorem affine_line (p : MvPolynomial I ℚ) (x v : I → ℂ) (S : Set ℂ)
    (hs : S.Infinite)
    (h : ∀ t ∈ S, aeval (fun i => x i + t * v i) p = 0) (t : ℂ) :
    aeval (fun i => x i + t * v i) p = 0 := by
  let y (i : I) := Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)
  have he (z : ℂ) : (aeval y p).eval z = aeval (fun i => x i + z * v i) p := by
    let f : Polynomial ℂ →ₐ[ℚ] ℂ := (Polynomial.aeval z).restrictScalars ℚ
    change f (aeval y p) = _
    rw [comp_aeval_apply]
    have eq (i : I) : f (y i) = x i + z * v i := by simp [f,y]; ring
    simp only [eq]
  have hp : aeval y p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact hs.mono fun z hz => by
      change Polynomial.eval z _ = Polynomial.eval z _
      rw [he, h z hz, Polynomial.eval_zero]
  rw [← he, hp, Polynomial.eval_zero]

end TruthMines.Results.DeligneEulerSums
