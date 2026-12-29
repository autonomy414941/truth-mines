/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.FiniteLevelLifting
import Mathlib.Tactic.Abel

/-!
# Compatible finite torsion basis towers

An injective compatible family of torsion coordinates is bijective at every
prime-power level when the initial torsion subgroup admits a basis. Division-compatible bases imply
residue-compatible matrices for additive endomorphisms, in particular the
actual finite Galois representations.
-/

public noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- An injective compatible family of finite torsion coordinates is bijective
at all prime-power levels once an actual basis is available at the first level.
The initial equivalence witnesses the cardinality; it need not equal `T 0`. -/
theorem torsionHom_bijective_ellLvl_of_baseEquiv
    {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (ℓ : ℕ) [NeZero ℓ]
    (T : ∀ n : ℕ, (Fin 2 → ZMod (ellLvl ℓ n)) →+ torsionAddSubgroup W (ellLvl ℓ n))
    (Ψ_p : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup W ℓ)
    (hinj : ∀ n, Function.Injective (T n))
    (hdiv : ∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ (n + 1))),
      (ellLvl ℓ (n + 1) / ellLvl ℓ n) • (T (n + 1) v).1 =
        (T n (fun j ↦ (v j).cast)).1)
    (hmul : ∀ (n : ℕ) (u : Fin 2 → ZMod ℓ),
      (T (n + 1) (fun j ↦ ((ellLvl ℓ (n + 1) / ℓ : ℕ) : ZMod (ellLvl ℓ (n + 1))) *
        ((u j).val : ZMod (ellLvl ℓ (n + 1))))).1 = (T 0 u).1) :
    ∀ n : ℕ, Function.Bijective (T n) := by
  classical
  have hbij_1 : Function.Bijective (T 0) := by
    have hinj_comp : Function.Injective (Ψ_p.symm.toAddMonoidHom.comp (T 0)) :=
      Ψ_p.symm.injective.comp (hinj 0)
    have hbij_comp : Function.Bijective (Ψ_p.symm.toAddMonoidHom.comp (T 0)) :=
      Finite.injective_iff_bijective.mp hinj_comp
    refine ⟨hinj 0, fun P ↦ ?_⟩
    obtain ⟨v, hv⟩ := hbij_comp.2 (Ψ_p.symm P)
    exact ⟨v, Ψ_p.symm.injective hv⟩
  intro n
  induction n with
  | zero => exact hbij_1
  | succ n ih =>
    refine ⟨hinj (n + 1), ?_⟩
    rintro ⟨P, hP⟩
    have hℓP_tors : ℓ • P ∈ torsionAddSubgroup W
        (ellLvl ℓ n) := by
      change (ellLvl ℓ n) • (ℓ • P) = 0
      rw [← mul_nsmul', ← ellLvl_succ]
      exact hP
    obtain ⟨v, hv⟩ := ih.2 ⟨ℓ • P, hℓP_tors⟩
    let w : Fin 2 → ZMod (ellLvl ℓ (n + 1)) := fun j ↦ ((v j).val : ZMod (ellLvl ℓ (n + 1)))
    have hdvd_n : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot_n : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos (Nat.pos_of_ne_zero (NeZero.ne ℓ)) n)
    have hℓw : ℓ • (T (n + 1) w).1 = ℓ • P := by
      have h1 := hdiv n w
      rw [hquot_n] at h1
      rw [h1]
      have hcast_w : (fun j : Fin 2 ↦ (w j).cast) = v := by
        ext j; dsimp [w]; rw [ZMod.cast_natCast hdvd_n, ZMod.natCast_zmod_val]
      rw [hcast_w, hv]
    have hdiff_tors : P - (T (n + 1) w).1 ∈
        torsionAddSubgroup W ℓ := by
      change ℓ • (P - (T (n + 1) w).1) = 0
      have hsub_add : P = (P - (T (n + 1) w).1) +
          (T (n + 1) w).1 := by abel
      have hadd := congrArg (fun X ↦ ℓ • X) hsub_add
      rw [nsmul_add, ← hℓw] at hadd
      exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
    obtain ⟨u, hu⟩ := hbij_1.2 ⟨P - (T (n + 1) w).1, hdiff_tors⟩
    let w' : Fin 2 → ZMod (ellLvl ℓ (n + 1)) :=
      fun j ↦ ((ellLvl ℓ (n + 1) / ℓ : ℕ) : ZMod (ellLvl ℓ (n + 1))) *
        ((u j).val : ZMod (ellLvl ℓ (n + 1)))
    refine ⟨w + w', Subtype.ext ?_⟩
    rw [map_add, AddSubgroup.coe_add, hmul n u, hu]
    dsimp; abel

/-- Division-compatible torsion bases give residue-compatible coordinate
matrices for an additive endomorphism. -/
theorem matrix_map_ellLvl_of_nsmul
    {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}
    {ℓ : ℕ} [NeZero ℓ]
    (Ψ : ∀ n : ℕ, (Fin 2 → ZMod (ellLvl ℓ n)) ≃+ torsionAddSubgroup W (ellLvl ℓ n))
    (M : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ n)))
    (f : W.Point →+ W.Point)
    (hM : ∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ n)),
      (Ψ n ((M n).mulVec v)).1 = f (Ψ n v).1)
    (n : ℕ)
    (hstep : ∀ v : Fin 2 → ZMod (ellLvl ℓ (n + 1)),
      (ellLvl ℓ (n + 1) / ellLvl ℓ n) • (Ψ (n + 1) v).1 =
        (Ψ n (fun j ↦ (v j).cast)).1) :
    (M (n + 1)).map (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) = M n := by
  have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
    Nat.mul_div_right ℓ (ellLvl_pos (Nat.pos_of_ne_zero (NeZero.ne ℓ)) n)
  rw [hquot] at hstep
  let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
  ext a b
  set col_b := (M (n + 1)).mulVec (Pi.single b 1)
  have hpt_hi : (Ψ (n + 1) col_b).1 = f (Ψ (n + 1) (Pi.single b 1)).1 :=
    hM (n + 1) (Pi.single b 1)
  have hpt_lo := congrArg (fun P ↦ ℓ • P) hpt_hi
  rw [← map_nsmul f] at hpt_lo
  have hlhs : ℓ • (Ψ (n + 1) col_b).1 = (Ψ n (fun j ↦ φ (col_b j))).1 :=
    hstep col_b
  have hrhs : ℓ • (Ψ (n + 1) (Pi.single b 1)).1 = (Ψ n (Pi.single b 1)).1 := by
    have h := hstep (Pi.single b 1)
    refine h.trans (congrArg Subtype.val (congrArg (Ψ n) ?_))
    ext j; by_cases hj : j = b <;> simp [hj]
  rw [hlhs, hrhs, ← hM n (Pi.single b 1)] at hpt_lo
  have hvec := (Ψ n).injective (Subtype.ext hpt_lo)
  have ha := congrFun hvec a
  rw [Matrix.mulVec_single_one] at ha
  have hcol_a : col_b a = M (n + 1) a b := by
    dsimp [col_b]; rw [Matrix.mulVec_single_one]; rfl
  change φ (M (n + 1) a b) = M n a b
  rw [← hcol_a]; exact ha

/-- The finite Galois representation matrices reduce when the actual elliptic
torsion bases are compatible under scalar division. -/
theorem galoisTorsionRep_map_ellLvl_of_nsmul
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ : ∀ n : ℕ, (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
      torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (n : ℕ)
    (hstep : ∀ v : Fin 2 → ZMod (ellLvl ℓ (n + 1)),
      (ellLvl ℓ (n + 1) / ellLvl ℓ n) • (Ψ (n + 1) v).1 =
        (Ψ n (fun j ↦ (v j).cast)).1)
    (σ : GQ) :
    (galoisTorsionRep (Ψ (n + 1)) σ).val.map
      (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
    (galoisTorsionRep (Ψ n) σ).val := by
  apply matrix_map_ellLvl_of_nsmul Ψ (fun m ↦ (galoisTorsionRep (Ψ m) σ).val)
    (Affine.Point.map (W' := W.toAffine) σ.toAlgHom) ?_ n hstep
  intro m v
  exact ((galoisTorsionRep_mulVec_iff (Ψ m) σ v _).mp rfl).symm

end TruthMines.Core.NumberTheory.EllipticArithmetic
