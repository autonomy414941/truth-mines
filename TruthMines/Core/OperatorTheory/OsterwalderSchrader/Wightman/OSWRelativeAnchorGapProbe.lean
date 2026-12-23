module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

noncomputable section
open MeasureTheory

namespace OSWRelativeAnchorGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
variable [BorelSpace E]

private def split0 (k : ℕ) : (Fin (k+1) → E) ≃L[ℝ] E × (Fin k → E) where
  toFun X := (X 0, fun i => X i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv := by intro X; ext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv := by intro p; ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
  continuous_invFun := continuous_pi (Fin.cases continuous_fst (fun i =>
    (continuous_apply i).comp continuous_snd))

private def subtractShear : (E × E) ≃L[ℝ] (E × E) where
  toFun p := (p.1, p.2-p.1)
  invFun p := (p.1, p.2+p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  map_add' a b := by
    apply Prod.ext
    · rfl
    · change (a.2+b.2)-(a.1+b.1) = (a.2-a.1)+(b.2-b.1)
      abel
  map_smul' a b := by
    apply Prod.ext
    · rfl
    · change a • b.2-a • b.1 = a • (b.2-b.1)
      rw [smul_sub]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add continuous_fst)

/-- Anchor and adjacent relative coordinates, recursively expressed by
coordinate splitting and one measure-preserving shear at each step. -/
def anchorGap : (k : ℕ) → (Fin (k+1) → E) ≃L[ℝ] E × (Fin k → E)
  | 0 => split0 0
  | k+1 =>
    let I := ContinuousLinearEquiv.refl ℝ E
    let d := ContinuousLinearEquiv.prodCongr I (anchorGap k)
    let A := ContinuousLinearEquiv.prodAssoc ℝ E E (Fin k → E)
    let s := ContinuousLinearEquiv.prodCongr subtractShear (ContinuousLinearEquiv.refl ℝ (Fin k → E))
    let c := ContinuousLinearEquiv.prodCongr I (split0 k).symm
    (split0 (k+1)).trans (d.trans (A.symm.trans (s.trans (A.trans c))))

theorem anchorGap_apply (k : ℕ) (x : Fin (k+1) → E) :
    anchorGap k x = (x 0, fun i => x i.succ-x i.castSucc) := by
  induction k with
  | zero =>
    change (x 0, fun i : Fin 0 => x i.succ) = _
    refine Prod.ext rfl (funext fun i => Fin.elim0 i)
  | succ k ih =>
    let tail : Fin (k+1) → E := fun i => x i.succ
    have ht := ih tail
    change (x 0, Fin.cons (α := fun _ : Fin (k+1) => E)
      ((anchorGap k tail).1-x 0) (anchorGap k tail).2) = _
    rw [ht]
    apply Prod.ext
    · rfl
    · funext i
      exact Fin.cases rfl (fun j => rfl) i

private theorem preserve_split0 [SigmaFinite (volume : Measure E)] (k : ℕ) :
    MeasurePreserving (split0 (E:=E) k) := by
  convert volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => E) (0 : Fin (k+1)) using 1
  funext X
  refine Prod.ext rfl ?_
  funext j
  simp [split0, MeasurableEquiv.piFinSuccAbove, Fin.tail]

/-- The original Euclidean Haar product measure needs no additional
Jacobian factor under anchoring and taking adjacent differences. -/
theorem anchorGap_preserving [SecondCountableTopology E] [SigmaFinite (volume : Measure E)] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (k : ℕ) : MeasurePreserving (anchorGap (E:=E) k) := by
  induction k with
  | zero => exact preserve_split0 (E:=E) 0
  | succ k ih =>
    let v : Measure E := volume
    let A := MeasurableEquiv.prodAssoc (α:=E) (β:=E) (γ:=Fin k→E)
    have hA : MeasurePreserving A volume volume := ⟨A.measurable,
      Measure.prodAssoc_prod⟩
    have hs : MeasurePreserving (subtractShear (E:=E)) volume volume :=
      measurePreserving_prod_sub v v
    let S := (split0 (E:=E) k).toHomeomorph.toMeasurableEquiv
    have hS : MeasurePreserving S.symm := (preserve_split0 (E:=E) k).symm S
    have h₁ := (MeasurePreserving.id v).prod ih
    have h₂ := hs.prod (MeasurePreserving.id (volume : Measure (Fin k→E)))
    have h₃ := (MeasurePreserving.id v).prod hS
    exact h₃.comp (hA.comp (h₂.comp ((hA.symm A).comp (h₁.comp (preserve_split0 (E:=E) (k+1))))))

end OSWRelativeAnchorGap
