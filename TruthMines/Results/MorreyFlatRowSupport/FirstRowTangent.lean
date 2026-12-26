module
public import TruthMines.Results.MorreyFlatRowSupport.Statement.Domain
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Blow up *only one row*. Joint homogeneity of the integrand is not used. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace TruthMines.Results.MorreyFlatRowSupport

@[simp] theorem rows_first (p q : Row) : rows p q 0 = p := by ext; simp [rows]
@[simp] theorem rows_second (p q : Row) : rows p q 1 = q := by ext; simp [rows]

theorem rows_comb (a b : ℝ) (p q u v : Row) :
    a • rows p q + b • rows u v = rows (a • p + b • u) (a • q + b • v) := by
  ext i j
  fin_cases i <;> simp [rows]

theorem rows_sub (p q u v : Row) :
    rows p q - rows u v = rows (p-u) (q-v) := by
  ext i j
  fin_cases i <;> simp [rows]

@[simp] theorem det_rows (p q : Row) :
    (rows p q).det = p 0 * q 1 - p 1 * q 0 := by
  simp [Matrix.det_fin_two, rows]

/-- The actual row formulation of the rank-one segment inequality. -/
def RowConvex (P K : Set Row) (h : Row → Row → ℝ) : Prop :=
  ∀ p ∈ P, ∀ u ∈ P, ∀ q ∈ K, ∀ v ∈ K, (rows (p-u) (q-v)).det = 0 →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      h (a • p + b • u) (a • q + b • v) ≤ a * h p q + b * h u v

theorem normalize (F : Mat₂ → ℝ) {P K : Set Row} (p₀ : Row) (c : ℝ) (L : Row →ₗ[ℝ] ℝ)
    (hF : RankOneConvexOn (rowCylinder P K) F) :
    RowConvex {p | p₀ + p ∈ P} K (fun p q => F (rows (p₀+p) q) - (c + L q)) := by
  intro p hp u hu q hq v hv hdet a b ha hb hab
  have h₁ : rows (p₀+p) q ∈ rowCylinder P K := by simpa [rowCylinder] using And.intro hp hq
  have h₂ : rows (p₀+u) v ∈ rowCylinder P K := by simpa [rowCylinder] using And.intro hu hv
  have H := hF _ h₁ _ h₂ (by simpa [rows_sub] using hdet) b ⟨hb, by linarith⟩
  rw [show 1-b = a by linarith, rows_comb] at H
  have he : a • (p₀+p) + b • (p₀+u) = p₀ + (a • p + b • u) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  rw [he] at H
  simp only [map_add, map_smul, RingHom.id_apply, smul_eq_mul]
  nlinarith [mul_eq_zero_of_left (show a+b-1=0 by linarith) c]

/-- Slopes along real rays in the first row, with the second row fixed. -/
def ray (h : Row → Row → ℝ) (p q : Row) (t : ℝ) : ℝ := h (t • p) q

def firstTangent (h : Row → Row → ℝ) (p q : Row) : ℝ :=
  derivWithin (ray h p q) (Ioi 0) 0

private theorem ray_convex {P K : Set Row} {h : Row → Row → ℝ}
    (hP : Convex ℝ P) (H : RowConvex P K h) (p : Row) {q : Row} (hq : q ∈ K) :
    ConvexOn ℝ {t : ℝ | t • p ∈ P} (ray h p q) := by
  have he (a b t s : ℝ) : (a*t+b*s) • p = a • (t • p) + b • (s • p) := by
    rw [add_smul, mul_smul, mul_smul]
  constructor
  · intro t ht s hs a b ha hb hab
    exact (he a b t s).symm ▸ hP ht hs ha hb hab
  · intro t ht s hs a b ha hb hab
    have hw := H _ ht _ hs _ hq _ hq (by simp) a b ha hb hab
    simpa [ray, smul_eq_mul, he, ← add_smul, hab] using hw

private theorem zero_interior {P : Set Row} (hP : IsOpen P) (h₀ : (0 : Row) ∈ P)
    (p : Row) : (0 : ℝ) ∈ interior {t : ℝ | t • p ∈ P} := by
  have H := hP.preimage (continuous_id.smul (continuous_const : Continuous fun _ : ℝ => p))
  rw [H.interior_eq]
  simpa using h₀

theorem firstTangent_limit {P K : Set Row} {h : Row → Row → ℝ}
    (hP : IsOpen P) (hcP : Convex ℝ P) (h₀ : (0 : Row) ∈ P)
    (H : RowConvex P K h) (flat : ∀ q ∈ K, h 0 q = 0) (p : Row) {q : Row} (hq : q ∈ K) :
    Tendsto (fun t : ℝ => h (t • p) q / t) (𝓝[>] 0) (𝓝 (firstTangent h p q)) := by
  have hw := (ray_convex hcP H p hq).hasDerivWithinAt_rightDeriv_of_mem_interior
    (zero_interior hP h₀ p)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hw
  simpa [slope_def_field, ray, firstTangent, flat q hq] using ht

theorem firstTangent_le {P K : Set Row} {h : Row → Row → ℝ}
    (hP : IsOpen P) (hcP : Convex ℝ P) (h₀ : (0 : Row) ∈ P)
    (H : RowConvex P K h) (flat : ∀ q ∈ K, h 0 q = 0) {p q : Row}
    (hp : p ∈ P) (hq : q ∈ K) : firstTangent h p q ≤ h p q := by
  have hw := (ray_convex hcP H p hq).rightDeriv_le_slope_of_mem_interior
    (zero_interior hP h₀ p) (y := 1) (by simpa using hp) (by norm_num)
  simpa [firstTangent, slope_def_field, ray, flat q hq] using hw

end TruthMines.Results.MorreyFlatRowSupport
end
