module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedBoundaryShift

/-! # Sliding a derived class past the original degree-one boundary

A signed shift law for the boundary and ordinary naturality imply the
graded interchange with *any* derived morphism. It is therefore valid
for the whole iterated Atiyah word of an unbounded coefficient. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
universe u v
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
variable (F : D ⥤ D) [F.CommShift ℤ] (a : 𝟭 D ⟶ F ⋙ shiftFunctor D (1 : ℤ))
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem gradedBoundary_slide {X Y : D} (n : ℤ) (z : ShiftedHom X Y n)
    (ha : a.app (Y⟦n⟧) ≫ ((F.commShiftIso n).hom.app Y)⟦(1 : ℤ)⟧' =
      n.negOnePow • ((a.app Y)⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app (F.obj Y))) :
    ShiftedHom.comp (a.app X : ShiftedHom X (F.obj X) (1 : ℤ)) (z.map F) (show n+1=n+1 from rfl) =
      n.negOnePow • z.comp (a.app Y) (add_comm 1 n) := by
  let v := (shiftFunctorAdd' D n 1 (n+1) rfl).inv.app (F.obj Y)
  let u := (shiftFunctorAdd' D 1 n (n+1) (add_comm 1 n)).inv.app (F.obj Y)
  have hc : (shiftFunctorComm D 1 n).hom.app (F.obj Y) ≫ v = u := by
    rw [shiftFunctorComm_eq D 1 n (n+1) (add_comm 1 n)]
    simp only [v,u,Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  have hz : a.app X ≫ (F.map z)⟦(1 : ℤ)⟧' = z ≫ a.app (Y⟦n⟧) := (a.naturality z).symm
  change a.app X ≫ (F.map z ≫ (F.commShiftIso n).hom.app Y)⟦(1 : ℤ)⟧' ≫ v =
    n.negOnePow • (z ≫ (a.app Y)⟦n⟧' ≫ u)
  rw [CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc (a.app X), hz,
    Category.assoc, ← Category.assoc (a.app (Y⟦n⟧)), ha, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.assoc, hc]

/-- The parenthesization is fixed by iteration of the exact ordinary
cotangent action, before applying the exterior quotient. -/
def tensorIter (M : D) : ℕ → D
  | 0 => M
  | n+1 => F.obj (tensorIter M n)

/-- The original coefficient's own class followed by its tensor translates. -/
def originalBoundaryPower (M : D) : (n : ℕ) → ShiftedHom M (tensorIter F M n) (n : ℤ)
  | 0 => ShiftedHom.mk₀ 0 rfl (𝟙 M)
  | n+1 => ShiftedHom.comp (a.app M : ShiftedHom M (F.obj M) (1 : ℤ))
      ((originalBoundaryPower M n).map F) (by omega)

/-- The boundary functor applied afresh at each successive coefficient. -/
def successiveBoundaryPower (M : D) : (n : ℕ) → ShiftedHom M (tensorIter F M n) (n : ℤ)
  | 0 => ShiftedHom.mk₀ 0 rfl (𝟙 M)
  | n+1 => (successiveBoundaryPower M n).comp
      (a.app (tensorIter F M n) : ShiftedHom _ _ (1 : ℤ)) (by omega)

theorem trueBoundary_decalage (M : D)
    (ha : ∀ n : ℕ, let Y := tensorIter F M n
      a.app (Y⟦(n : ℤ)⟧) ≫ ((F.commShiftIso (n : ℤ)).hom.app Y)⟦(1 : ℤ)⟧' =
      (n : ℤ).negOnePow • ((a.app Y)⟦(n : ℤ)⟧' ≫ (shiftFunctorComm D 1 (n : ℤ)).hom.app (F.obj Y)))
    (n : ℕ) :
    successiveBoundaryPower F a M n = ((-1 : ℤ) ^ n.choose 2) • originalBoundaryPower F a M n := by
  induction n with
  | zero => simp [successiveBoundaryPower, originalBoundaryPower]
  | succ n ih =>
    let t := originalBoundaryPower F a M n
    let b : ShiftedHom (tensorIter F M n) (F.obj (tensorIter F M n)) (1 : ℤ) := a.app _
    have h := gradedBoundary_slide F a (n : ℤ) t (ha n)
    have hh := congrArg (fun x => (n : ℤ).negOnePow • x) h
    simp only [smul_smul, Int.units_mul_self, one_smul] at hh
    change (successiveBoundaryPower F a M n).comp b _ = _ • originalBoundaryPower F a M (n+1)
    rw [ih, ShiftedHom.smul_comp]
    change _ • t.comp b _ = _
    rw [← hh]
    change _ • (((n : ℤ).negOnePow : ℤ) • originalBoundaryPower F a M (n+1)) = _
    simp only [smul_smul, Int.coe_negOnePow_natCast, Nat.choose_succ_succ,
      Nat.choose_one_right, pow_add]
    rw [mul_comm]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
