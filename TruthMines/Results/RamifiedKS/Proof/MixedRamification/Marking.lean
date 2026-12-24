module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Operators
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Lift

/-!
# Rational markings into the integral monodromy representation

The odd trace form at scale one requires clearing a factor two.
The rational marking preserves the original form exactly. The local
isometries on its target are still integral Weyl transformations.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open Matrix
open scoped Matrix

theorem clear {ι : Type*} [Fintype ι] (x : ι → ℚ) :
    ∃ (d : ℕ) (y : ι → ℤ), d ≠ 0 ∧ ∀ i, (d : ℚ) * x i = y i := by
  let d := ∏ i, (x i).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (x i).den_nz
  have e (i : ι) : ∃ b : ℤ, (d : ℚ) * x i = b := by
    obtain ⟨k,hk⟩ : (x i).den ∣ d :=
      Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    refine ⟨(k : ℤ) * (x i).num, ?_⟩
    rw [hk, Nat.cast_mul, mul_comm ((x i).den : ℚ), mul_assoc, Rat.den_mul_eq_num,
      Int.cast_mul, Int.cast_natCast]
  choose y hy using e
  exact ⟨d, y, hd, hy⟩

def overQ {n k : ℕ} (A : Rect n k) : Matrix (Fin n) (Fin k) ℚ := A.map (Int.castRingHom ℚ)

theorem overQ_injective {n k : ℕ} {A : Rect n k} (h : Function.Injective A.mulVec) :
    Function.Injective (overQ A).mulVec := by
  intro x y e
  obtain ⟨d,v,hd,hv⟩ := clear (x-y)
  have hn : (overQ A) *ᵥ ((d : ℚ) • (x-y)) = 0 := by
    rw [mulVec_smul, mulVec_sub, e, sub_self, smul_zero]
  have h' : A *ᵥ v = 0 := by
    funext i
    have hi : ((A *ᵥ v) i : ℚ) = 0 := by
      have z := congrFun hn i
      simpa only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hv,
        Pi.zero_apply, overQ, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum,
        Int.cast_mul] using z
    exact Int.cast_eq_zero.mp hi
  have hz : v = 0 := h (h'.trans (mulVec_zero A).symm)
  funext i
  have hi := hv i
  rw [hz, Pi.zero_apply, Int.cast_zero, Pi.sub_apply] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hd))

def rationalMark (b : Rect 20 6) (d : ℤ) : Six →ₗ[ℚ] (Fin 20 → ℚ) :=
  (d : ℚ)⁻¹ • (overQ b).mulVecLin

theorem gram_mark {A : Sq 6} {b : Rect 20 6} {d : ℤ} (hd : d ≠ 0)
    (h : bᵀ * k3 * b = d^2 • A) (x : Six) :
    form ℚ k3 (rationalMark b d x) = form ℚ A x := by
  have hg : (overQ b)ᵀ * scalar ℚ k3 * overQ b = (d : ℚ)^2 • scalar ℚ A := by
    have f := congrArg (fun B : Sq 6 => overQ B) h
    simp only [overQ, Matrix.map_mul] at f
    rw [← Int.cast_pow, ← scalar_z]
    exact f
  have hh : form ℚ k3 (overQ b *ᵥ x) = (d : ℚ)^2 * form ℚ A x := by
    rw [form_apply, form_apply, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hg,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [rationalMark, LinearMap.smul_apply, mulVecLin_apply, QuadraticMap.map_smul,
    smul_eq_mul, ← sq, inv_pow, hh, ← mul_assoc, inv_mul_cancel₀
      (pow_ne_zero 2 (Int.cast_ne_zero.mpr hd)), one_mul]

theorem intertwines {b : Rect 20 6} {x : Sq 6} {a : Sq 20}
    (h : a * b = b * x) (d : ℤ) (u : Six) :
    scalar ℚ a *ᵥ rationalMark b d u = rationalMark b d (action x u) := by
  have e : scalar ℚ a * overQ b = overQ b * scalar ℚ x := by
    have g := congrArg (fun B : Rect 20 6 => overQ B) h
    simp only [overQ, Matrix.map_mul] at g
    exact g
  rw [rationalMark, LinearMap.smul_apply, LinearMap.smul_apply, mulVecLin_apply,
    mulVecLin_apply, mulVec_smul, mulVec_mulVec, e, ← mulVec_mulVec]
  rfl

end

end TruthMines.MixedRamification
