module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DirectionalPinIntegral
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Exact SU(2) Haar normalization for directional hidden links

Use the first complex row to identify the native gauge group with a unit
sphere and express the directional integral constants through the existing
Wilson Bessel coefficients.  The pin normalization also covers zero average.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DirectionalPin

open _root_.MeasureTheory SU2WilsonBessel
open scoped RealInnerProductSpace Matrix

abbrev Row := EuclideanSpace ℂ (Fin 2)

def row (g : SUN 2) : Row := WithLp.toLp 2 (g.1 0)

theorem row_inner (g h : SUN 2) :
    ⟪row g, row h⟫ = halfTrace (h*g⁻¹) := by
  change _ = (h.1 * g.1ᴴ).trace.re / 2
  rw [PiLp.inner_apply]
  obtain ⟨p,q⟩ := su2_entries_conj g
  obtain ⟨u,v⟩ := su2_entries_conj h
  simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply,
    Matrix.mul_apply, Fin.sum_univ_two, row, p,q,u,v]
  ring

theorem norm_row (g : SUN 2) : ‖row g‖ = 1 := by
  have h := row_inner g g
  rw [real_inner_self_eq_norm_sq, mul_inv_cancel] at h
  have e : halfTrace 1 = 1 := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re / 2 = 1
    simp
  rw [e] at h
  nlinarith [norm_nonneg (row g)]

theorem row_surj (v : Row) (hv : ‖v‖ = 1) : ∃ g : SUN 2, row g = v := by
  let M := !![v 0, v 1; -star (v 1), star (v 0)]
  have hh : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [PiLp.inner_apply] at hh
  simp [Fin.sum_univ_two] at hh
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hh
  have hm : M ∈ SUN 2 := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
        apply Complex.ext <;> simp <;> linarith
    · rw [Matrix.det_fin_two]
      apply Complex.ext <;> simp [M] <;> linarith
  refine ⟨⟨M,hm⟩, ?_⟩
  ext i
  fin_cases i <;> simp [row, M]

theorem weight_row (t : ℝ) (g h : SUN 2) :
    weight t row (row g) h = wilsonPlaquetteKernel (2*t) (h*g⁻¹) := by
  rw [weight, loss, row_inner, wilsonPlaquetteKernel, neg_mul]

def linkMass (t : ℝ) := wilsonCharacterCoeff 0 t

theorem linkMass_eq (t : ℝ) :
    linkMass t = ∫ g : SUN 2, wilsonPlaquetteKernel t g ∂sunHaar 2 := by
  simp [linkMass, wilsonCharacterCoeff, spinCharacter]

theorem row_integrable (v : Row) (hv : ‖v‖ = 1) (t : ℝ) :
    Integrable (weight t row v) (sunHaar 2) := by
  obtain ⟨g,rfl⟩ := row_surj v hv
  have hc : Continuous (weight t row (row g)) := by
    simp_rw [show weight t row (row g) =
      fun h => wilsonPlaquetteKernel (2*t) (h*g⁻¹) from funext (weight_row t g)]
    unfold wilsonPlaquetteKernel
    have := continuous_halfTrace
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_row (v : Row) (hv : ‖v‖ = 1) (t : ℝ) :
    (∫ g, weight t row v g ∂sunHaar 2) = linkMass (2*t) := by
  obtain ⟨g,rfl⟩ := row_surj v hv
  simp_rw [weight_row, linkMass_eq]
  exact integral_mul_right_eq_self _ _

theorem singleLink_row (t : ℝ) : SingleLink (sunHaar 2) row t (linkMass (2*t)) :=
  ⟨fun v h => row_integrable v h t, fun v h => (integral_row v h t).le⟩

theorem linkMass_zero : linkMass 0 = 1 := by
  simp [linkMass_eq, wilsonPlaquetteKernel]

theorem linkMass_pos {t : ℝ} (ht : 0 ≤ t) : 0 < linkMass t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h, linkMass_zero]
    exact zero_lt_one
  exact wilsonCharacterCoeff_pos 0 h

theorem linkMass_bessel {t : ℝ} (ht : 0 < t) :
    linkMass t = Real.exp (-t) * (2 * modifiedBesselI 1 t / t) := by
  simp [linkMass, wilsonCharacterCoeff_eq_bessel 0 ht]

theorem linkMass_antitone : Antitone linkMass := by
  intro s t h
  let v := row 1
  have hv : ‖v‖ = 1 := norm_row _
  have eq (u : ℝ) : linkMass u = ∫ g, weight (u/2) row v g ∂sunHaar 2 := by
    rw [integral_row v hv, mul_div_cancel₀ _ (by norm_num)]
  rw [eq t, eq s]
  apply integral_mono (row_integrable v hv _) (row_integrable v hv _)
  intro g
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith) (loss_nonneg hv (norm_row g))

/-- The normalized pin density with respect to probability Haar. -/
def density (t : ℝ) (M : Row) (V : SUN 2) : ℝ :=
  Real.exp (-t * (‖M‖ - ⟪row V,M⟫)) / linkMass (t*‖M‖)

theorem density_mass {t : ℝ} (ht : 0 ≤ t) (M : Row) :
    (∫ V, density t M V ∂sunHaar 2) = 1 := by
  by_cases h : M = 0
  · simp [density, h, linkMass_zero]
  have hn := norm_pos_iff.mpr h
  let v := ‖M‖⁻¹ • M
  have hv : ‖v‖ = 1 := by
    rw [show v = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hw : (fun V => Real.exp (-t * (‖M‖ - ⟪row V,M⟫))) =
      weight (t*‖M‖/2) row v := by
    funext V
    unfold weight v loss
    rw [real_inner_smul_left, real_inner_comm M (row V)]
    congr 1
    field_simp
  simp only [density]
  rw [integral_div, hw, integral_row v hv, mul_div_cancel₀ _ (by norm_num)]
  exact div_self (linkMass_pos (mul_nonneg ht hn.le)).ne'

theorem mean_norm (T : Triple Row) : ‖mean T.a T.u T.v‖ ≤ 1 := by
  rw [mean, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h := norm_add_le ((2 : ℝ) • T.a) T.u
  rw [norm_smul, T.ha, T.hu, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h
  linarith [norm_add_le ((2 : ℝ) • T.a + T.u) T.v, T.hv]

/-- Exact scalar left after absorbing the classical energy and dividing by
the flat pin density. The upper bound includes collapsed pins. -/
def tilt (t : ℝ) (T : Triple Row) : ℝ :=
  linkMass t / linkMass (t*‖mean T.a T.u T.v‖)

theorem tilt_bounds {t : ℝ} (ht : 0 ≤ t) (T : Triple Row) :
    0 < tilt t T ∧ tilt t T ≤ 1 := by
  have h := linkMass_pos (mul_nonneg ht (norm_nonneg (mean T.a T.u T.v)))
  exact ⟨div_pos (linkMass_pos ht) h, (div_le_one h).mpr (linkMass_antitone
    (mul_le_of_le_one_right ht (mean_norm T)))⟩

theorem pin_identity {b η : ℝ} (T : Triple Row) (g : SUN 2) (hg : row g = T.V) :
    linkMass (b*η) * density (b*η) (mean T.a T.u T.v) g *
      Real.exp (-b*(loss T.a T.u + loss T.a T.v)) =
    tilt (b*η) T * Real.exp (-b*T.value η) := by
  rw [density, hg, tilt, Triple.value, energy]
  rw [show -b * (loss T.a T.u + loss T.a T.v +
        η * (‖mean T.a T.u T.v‖ - ⟪T.V,mean T.a T.u T.v⟫)) =
      -(b*η) * (‖mean T.a T.u T.v‖ - ⟪T.V,mean T.a T.u T.v⟫) +
        -b*(loss T.a T.u + loss T.a T.v) by ring, Real.exp_add]
  ring

variable {ι P : Type*} [Fintype ι] [Fintype P]

/-- Remove the value of each normalized pin at the perfectly aligned
flat field, and include the remaining nonnegative action S. -/
def restricted (b η : ℝ) (D : Set (ι → SUN 2)) (S : (ι → SUN 2) → ℝ)
    (z : (ι → SUN 2) → P → Triple Row) : (ι → SUN 2) → ℝ :=
  D.indicator fun x => (∏ p, tilt (b*η) (z x p)) *
    Real.exp (-b * (S x + ∑ p, (z x p).value η))

/-- A conditional local bound on product Haar. Each selected link has two
distinct assignments into the four charges of each pin triple. Neither the
positions of the other links nor a lower bound on the pin norm enters the
constant. The energy threshold L need only hold on the event D. -/
theorem su2_patch (D : Set (ι → SUN 2)) (S : (ι → SUN 2) → ℝ)
    (z : (ι → SUN 2) → P → Triple Row) (C : ι → Bool → SUN 2)
    (e : ι × Bool ↪ P × Bool × Bool) {b δ L η : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hη : 4 ≤ η)
    (hS : ∀ x ∈ D, 0 ≤ S x)
    (hL : ∀ x ∈ D, L ≤ S x + ∑ p, (z x p).value η)
    (hmatch : ∀ x ∈ D, ∀ i d, 1 - halfTrace (x i * (C i d)⁻¹) =
      (z x (e (i,d)).1).incidence (e (i,d)).2) :
    (∫ x, restricted b η D S z x ∂Measure.pi (fun _ : ι => sunHaar 2)) ≤
    Real.exp (-(1-δ)*b*L) * wilsonCharacterCoeff 0 (2*(δ*b)) ^ Fintype.card ι := by
  have ht : 0 ≤ b * η := mul_nonneg hb (by linarith)
  have inside (x : ι → SUN 2) (hx : 0 < restricted b η D S z x) : x ∈ D := by
    by_contra ho
    simp [restricted, ho] at hx
  apply patch_integral (fun i d => row (C i d)) _
    (fun x => S x + ∑ p, (z x p).value η) hb hd hd' (fun _ _ => norm_row _)
    (singleLink_row _)
  · intro x
    exact Set.indicator_nonneg (fun y _ => mul_nonneg
      (Finset.prod_nonneg (fun p _ => (tilt_bounds ht (z y p)).1.le))
      (Real.exp_pos _).le) x
  · intro x
    by_cases hx : x ∈ D
    · rw [restricted, Set.indicator_of_mem hx]
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (Finset.prod_le_one₀ (fun p _ => (tilt_bounds ht (z x p)).1.le)
          (fun p _ => (tilt_bounds ht (z x p)).2))
    · rw [restricted, Set.indicator_of_notMem hx]
      exact (Real.exp_pos _).le
  · exact fun x hx => hL x (inside x hx)
  · intro x hx
    refine le_trans (assigned_le (z x) e (fun i d => row (C i d))
      (fun i => row (x i)) hη ?_) (le_add_of_nonneg_left (hS x (inside x hx)))
    intro i d
    rw [loss, row_inner]
    exact hmatch x (inside x hx) i d

end TruthMines.Core.MeasureTheory.GaugeTheory.DirectionalPin
