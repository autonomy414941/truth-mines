module

public import Scratch15.MWDensity
public import Scratch15.Spec15
public import Scratch15.Boundary

/-! A simultaneous limit accounting for all-place Selmer orders and the real lattice.
No finiteness of Sha is used here. When Sha is infinite, Nat.card is zero, and
the limiting real inverse is zero too. -/
@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Topology Set MeasureTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic Adelic Selmer
open TruthMines.Results.BirchSwinnertonDyer
open scoped Classical

namespace Projection.Thermal
variable (F : IntermediateField ℚ ℂ) [NumberField F]
  (W : WeierstrassCurve F) [W.IsElliptic]

def omega : ℝ := (adelicTamagawaMeasure W univ).toReal
def tor : ℕ := Nat.card (AddCommGroup.torsion W.toAffine.Point)
def torLevel (d : ℕ) := Nat.card (nsmulAddMonoidHom (α:=W.toAffine.Point) d).ker
def heightMass (k : ℝ) (d : ℕ) :=
  (torLevel F W d : ℝ) * (theta W (k*d))^2 / Nat.card (pointSelmerN F W d)
def u (k : ℝ) (d : ℕ) := (k^2*(d:ℝ))⁻¹

def density : ℝ :=
  (tor F W : ℝ)^2 / mordellWeilRegulator W * (Nat.card (pointSha F W):ℝ)⁻¹

theorem omega_pos : 0 < omega F W := by
  let : (adelicTamagawaMeasure W).IsAddHaarMeasure := adelicTamagawaMeasure_isHaar W
  exact ENNReal.toReal_pos ((isOpen_univ.measure_pos (adelicTamagawaMeasure W) univ_nonempty).ne')
    (isCompact_univ.measure_lt_top.ne)

theorem tor_pos : 0 < tor F W := by
  let : Finite (AddCommGroup.torsion W.toAffine.Point) := WeierstrassCurve.Affine.finite_torsion
  exact Nat.card_pos

theorem torLevel_pos {d : ℕ} (hd : d ≠ 0) : 0 < torLevel F W d := by
  let : Finite (nsmulAddMonoidHom (α:=W.toAffine.Point) d).ker := finite_ker_nsmul W hd
  exact Nat.card_pos

theorem mass_eq (k : ℝ) {d : ℕ} (hd : d ≠ 0) :
    heightMass F W k d =
      (theta W (k*d))^2 / (d:ℝ)^Module.finrank ℤ W.toAffine.Point *
        (Nat.card (pointShaN F W d):ℝ)⁻¹ := by
  rw [heightMass,card_pointSelmerN F W hd]
  push_cast
  have ht : (torLevel F W d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (torLevel_pos F W hd).ne'
  change _ / ((d:ℝ)^Module.finrank ℤ W.toAffine.Point * torLevel F W d *
    Nat.card (pointShaN F W d)) = _
  rw [div_mul_eq_div_div, div_mul_eq_div_div, mul_div_assoc, mul_div_cancel_left₀ _ ht,
    div_eq_mul_inv _ (Nat.card (pointShaN F W d):ℝ)]

theorem scaled_mass (k : ℝ) {d : ℕ} (hd : d ≠ 0) :
    heightMass F W k d * (u k d)^Module.finrank ℤ W.toAffine.Point =
      (theta W (k*d) / (k*d)^Module.finrank ℤ W.toAffine.Point)^2 *
        (Nat.card (pointShaN F W d):ℝ)⁻¹ := by
  rw [mass_eq F W k hd,u,div_pow]
  simp only [div_eq_mul_inv,mul_pow,inv_pow,mul_inv_rev,← pow_mul]
  rw [mul_comm 2]
  ring

theorem level_top : Tendsto (fun n : ℕ => (n.factorial:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop

theorem u_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (u k ∘ Nat.factorial) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (level_top.const_mul_atTop (pow_pos hk 2))

theorem mass_limit {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => heightMass F W k n.factorial *
      (u k n.factorial)^Module.finrank ℤ W.toAffine.Point)
      atTop (𝓝 (density F W)) := by
  have hh := (((theta_limit W).comp (level_top.const_mul_atTop hk)).pow 2).mul
    (Count.sha_inverse F W)
  rw [density,← Real.sq_sqrt (mordellWeilRegulator_pos W).le,← div_pow]
  exact hh.congr' (Eventually.of_forall (fun n =>
    (scaled_mass F W k (Nat.factorial_ne_zero n)).symm))

theorem density_ne_iff : density F W ≠ 0 ↔ Finite (pointSha F W) := by
  have ht := tor_pos F W
  have hr := mordellWeilRegulator_pos W
  cases finite_or_infinite (pointSha F W) with
  | inl hf =>
    have ha : 0 < Nat.card (pointSha F W) := Nat.card_pos
    exact iff_of_true (by unfold density; positivity) hf
  | inr hi => simp [density, Nat.card_eq_zero_of_infinite,hi]

theorem density_formula [Finite (pointSha F W)] :
    density F W * bsdLeadingTerm F W = omega F W := by
  have ht : (tor F W:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (tor_pos F W).ne'
  have hr := (mordellWeilRegulator_pos W).ne'
  have ha : (Nat.card (pointSha F W):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [density,bsdLeadingTerm]
  change _ * (_ * omega F W * _ / (tor F W:ℝ)^2) = _
  field_simp

end Projection.Thermal
