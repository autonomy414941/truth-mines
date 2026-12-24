module

public import TruthMines.MixedRamification.Full

/-!
# Rigidity of a Hodge endomorphism on two members of the arc

The two positive planes meet along one real line. A complex scalar
preserving that real line is real. Its value on the two planes then
coincides, forcing scalar action on the three-dimensional eigenspace.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

abbrev RV := ℝ ⊗[ℚ] Six

/-- Action by a single complex scalar on the oriented period line. -/
def OnPeriod (f : Module.End ℚ Six) (x y : RV) : Prop :=
  ∃ u v : ℝ, f.baseChange ℝ x = u • x - v • y ∧
    f.baseChange ℝ y = v • x + u • y

/-- The scaling factors need not be specified, so this test works
for every polarization of the arc at once. -/
def Preserves (f : Module.End ℚ Six) (a : ℝ) : Prop :=
  ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ OnPeriod f (b • moving a) (c • project column)

theorem action_column {f : Module.End ℚ Six} {a : ℝ} (h : Preserves f a) :
    ∃ u v : ℝ, f.baseChange ℝ (project column) = v • moving a + u • project column ∧
      (v = 0 → f.baseChange ℝ (moving a) = u • moving a) := by
  obtain ⟨b,c,hb,hc,u,v,hx,hy⟩ := h
  rw [map_smul, smul_smul, smul_comm u c] at hy
  refine ⟨u,c⁻¹ * (v*b),?_,?_⟩
  · rw [← inv_smul_smul₀ hc.ne' (f.baseChange ℝ (project column)), hy, smul_add, smul_smul,
      inv_smul_smul₀ hc.ne']
  · intro e
    have hz : v = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
      (inv_ne_zero hc.ne'))).resolve_right hb.ne'
    rw [map_smul, hz, zero_smul, sub_zero, smul_comm u b] at hx
    exact smul_right_injective _ hb.ne' hx

def test (x : Six) : RV →ₗ[ℝ] ℝ := (Q.baseChange ℝ).polarBilin (project x)

theorem test_self (x : Six) :
    test x (project x) = 2 * Q.baseChange ℝ (project x) := by
  rw [test, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, two_mul]

theorem test_symm (x y : Six) : test x (project y) = test y (project x) := by
  rw [test, test, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_comm]

theorem column_unique {a b u v w z : ℝ}
    (h : v • moving a + u • project column = z • moving b + w • project column) :
    v = z ∧ v * a = z * b ∧ u = w := by
  have hr : test row (project row) ≠ 0 := by
    rw [test_self, row_value]
    linarith [t_bounds.1]
  have hn : test axis (project axis) ≠ 0 := by
    rw [test_self, axis_value]
    linarith [t_bounds.2]
  have hc : test column (project column) ≠ 0 := by
    rw [test_self, column_value]
    linarith [t_bounds.1]
  have ha : test row (project axis) = 0 := row_axis
  have hb : test row (project column) = 0 := row_column
  have hd : test axis (project column) = 0 := axis_column
  have ha' := (test_symm _ _).trans ha
  have hb' := (test_symm _ _).trans hb
  have hd' := (test_symm _ _).trans hd
  have i := congrArg (test row) h
  have j := congrArg (test axis) h
  have k := congrArg (test column) h
  simp only [map_add, moving, map_smul, smul_eq_mul, ha, hb, hd, ha', hb', hd', mul_zero,
    zero_add, add_zero, ← mul_assoc] at i j k
  exact ⟨mul_right_cancel₀ hr i, mul_right_cancel₀ hn j, mul_right_cancel₀ hc k⟩

theorem three_eigenvectors {f : Module.End ℚ Six} {a b : ℝ} (ha : Preserves f a)
    (hb : Preserves f b) (hne : a ≠ b) :
    ∃ u : ℝ, f.baseChange ℝ (project axis) = u • project axis ∧
      f.baseChange ℝ (project row) = u • project row ∧
      f.baseChange ℝ (project column) = u • project column := by
  obtain ⟨u,v,hx,he⟩ := action_column ha
  obtain ⟨w,z,hy,hg⟩ := action_column hb
  obtain ⟨rfl, eq, rfl⟩ := column_unique (hx.symm.trans hy)
  have hv : v = 0 := by
    by_contra hv
    exact hne (mul_left_cancel₀ hv eq)
  have he' := he hv
  have hg' := hg hv
  have e : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hp : moving a - moving b = (a-b) • project axis := by
    rw [moving, moving, add_sub_add_left_eq_sub]
    exact (sub_smul a b (project axis)).symm
  have en : f.baseChange ℝ (project axis) = u • project axis := by
    have g := congrArg₂ (· - ·) he' hg'
    have hi : u • moving a - u • moving b = u • (moving a - moving b) :=
      (smul_sub u (moving a) (moving b)).symm
    rw [← map_sub, hi, hp, map_smul, smul_comm u (a-b)] at g
    exact smul_right_injective _ e g
  rw [moving, map_add, map_smul, en, smul_add, smul_comm a u] at he'
  rw [hv, zero_smul, zero_add] at hx
  exact ⟨u,en,add_right_cancel he',hx⟩

end Family

end

end TruthMines.MixedRamification
