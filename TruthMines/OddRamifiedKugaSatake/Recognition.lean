module

public import TruthMines.OddRamifiedKugaSatake.Full
public import TruthMines.OddRamifiedKugaSatake.Multiplier

/-!
# The rational multiplier of the adjoint composite

A real eigenvalue on a full period determines a rational operator on
the entire space. For the multiplier 2 - √2 this identifies the pulled
back quadratic form with the changed trace, without requiring a Hodge
condition on the pulled back form.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
  [IsScalarTower ℚ (E ℚ) V]


variable {Q : QuadraticForm (E ℚ) V} {D : Period Q}

theorem sigma_eta : sigma (eta ℚ) = 2 - s := by
  rw [eta, map_sub, map_ofNat, sigma_root]

theorem polar_multiplier (Q : QuadraticForm (E ℚ) V) (v w : V) :
    QuadraticMap.polar (changed Q) v w =
      QuadraticMap.polar (original Q) (fieldMap V (eta ℚ) v) w := by
  rw [polar_original]
  change QuadraticMap.polar (changed Q) v w =
    QuadraticAlgebra.trace (QuadraticMap.polar Q (eta ℚ • v) w)
  rw [QuadraticMap.polar_smul_left, smul_eq_mul]
  simp [QuadraticMap.polar, changed_value, mul_sub]

theorem polar_multiplier_real (Q : QuadraticForm (E ℚ) V) (x : Space V) (v : V) :
    QuadraticMap.polar (realForm (changed Q)) x (inc v) =
      QuadraticMap.polar (realForm (original Q))
        ((fieldMap V (eta ℚ)).baseChange ℝ x) (inc v) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left, hx, hy]
  | tmul a w =>
    rw [← smul_inc, map_smul, real_linear_inc, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_left, polar_inc, polar_inc, polar_multiplier]

theorem polar_multiplier_plane (Q : QuadraticForm (E ℚ) V) {x : Space V}
    (h : action V x = s • x) (v : V) :
    QuadraticMap.polar (realForm (changed Q)) x (inc v) =
      (2 - s) * QuadraticMap.polar (realForm (original Q)) x (inc v) := by
  rw [polar_multiplier_real, fieldMap_eigen _ h, sigma_eta, QuadraticMap.polar_smul_left,
    smul_eq_mul]

variable [FiniteDimensional ℚ V]

theorem Period.recognize_map (h : D.toFrame.Full) (a : E ℚ) {L : Module.End ℚ V} :
    (L.baseChange ℝ D.x = sigma a • D.x ∧ L.baseChange ℝ D.y = sigma a • D.y) ↔
    L = fieldMap V a := by
  constructor
  · rintro ⟨hx, hy⟩
    exact h.maps (hx.trans (fieldMap_eigen a D.fixedX).symm)
      (hy.trans (fieldMap_eigen a D.fixedY).symm)
  · rintro rfl
    exact ⟨fieldMap_eigen a D.fixedX, fieldMap_eigen a D.fixedY⟩

theorem Period.recognize_form (h : D.toFrame.Full) {r : QuadraticForm ℚ V} :
    ((∀ v, QuadraticMap.polar (realForm r) D.x (inc v) =
      (2 - s) * QuadraticMap.polar (realForm (original Q)) D.x (inc v)) ∧
     (∀ v, QuadraticMap.polar (realForm r) D.y (inc v) =
      (2 - s) * QuadraticMap.polar (realForm (original Q)) D.y (inc v))) ↔
    r = changed Q := by
  constructor
  · rintro ⟨hx, hy⟩
    exact h.forms (fun v => (hx v).trans (polar_multiplier_plane Q D.fixedX v).symm)
      (fun v => (hy v).trans (polar_multiplier_plane Q D.fixedY v).symm)
  · rintro rfl
    exact ⟨polar_multiplier_plane Q D.fixedX, polar_multiplier_plane Q D.fixedY⟩

/-- The full form equality follows whenever the adjoint composite is
known on the period plane. -/
theorem Period.pullback (h : D.toFrame.Full) {r : QuadraticForm ℚ V} {L : Module.End ℚ V}
    (hadj : ∀ v w, QuadraticMap.polar r v w =
      QuadraticMap.polar (original Q) (L v) w)
    (hx : L.baseChange ℝ D.x = (2 - s) • D.x)
    (hy : L.baseChange ℝ D.y = (2 - s) • D.y) :
    r = changed Q := by
  have he := (Period.recognize_map h (eta ℚ) (L := L)).mp (by rw [sigma_eta]; exact ⟨hx, hy⟩)
  apply QuadraticMap.ext
  intro v
  have hh := hadj v v
  rw [he, ← polar_multiplier, QuadraticMap.polar_self, QuadraticMap.polar_self,
    two_smul, two_smul] at hh
  linarith only [hh]

end KS

end TruthMines.OddRamifiedKugaSatake
