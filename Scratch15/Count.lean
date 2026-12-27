module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Unramified
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-! The count uses the native all-place Selmer group. Only the upper
bound and the identification of the limiting coefficient use finiteness
of the full Tate–Shafarevich group. The field is given inside ℂ as
in the Core Kummer sequence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic Selmer
open scoped Classical

namespace Projection.Count

private theorem multiple_kills {G : Type} [AddCommGroup G] {n : ℕ}
    (h : Nat.card G ∣ n) (x : G) : n • x = 0 := by
  obtain ⟨d,rfl⟩ := h
  rw [Nat.mul_comm, mul_smul, card_nsmul_eq_zero', smul_zero]

private theorem torsion_le {G : Type} [AddCommGroup G] {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := G) n).ker ≤ AddCommGroup.torsion G := by
  intro x hx
  exact (AddCommGroup.mem_torsion x).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,Nat.pos_of_ne_zero hn,hx⟩)

private theorem kernel_eq_torsion {G : Type} [AddCommGroup G] {n : ℕ} (hn : n ≠ 0)
    (h : Nat.card (AddCommGroup.torsion G) ∣ n) :
    (nsmulAddMonoidHom (α := G) n).ker = AddCommGroup.torsion G := by
  apply le_antisymm (torsion_le hn)
  intro x hx
  exact congrArg (fun y : AddCommGroup.torsion G => (y : G))
    (multiple_kills h ⟨x,hx⟩)

variable (F : IntermediateField ℚ ℂ) [NumberField F]
  (W : WeierstrassCurve F) [W.IsElliptic]

def slope (n : ℕ) : ℝ :=
  Real.log (Nat.card (pointSelmerN F W n)) / Real.log n

def mass : ℕ := Nat.card (AddCommGroup.torsion W.toAffine.Point) * Nat.card (pointSha F W)

theorem lower {n : ℕ} (hn : n ≠ 0) :
    n ^ Module.finrank ℤ W.toAffine.Point ≤ Nat.card (pointSelmerN F W n) :=
  pow_finrank_le_card_pointSelmerN F W hn

theorem exact_count {n : ℕ} (hn : n ≠ 0) (h : mass F W ∣ n) :
    Nat.card (pointSelmerN F W n) =
      n ^ Module.finrank ℤ W.toAffine.Point * mass F W := by
  unfold mass at *
  erw [card_pointSelmerN F W hn, kernel_eq_torsion (G:=BasePoints W) hn (dvd_of_mul_right_dvd h)]
  have hh : pointShaN F W n = ⊤ := by
    apply (AddSubgroup.eq_top_iff' _).mpr
    intro x
    change (n : ℤ) • x = 0
    rw [natCast_zsmul]
    exact multiple_kills (dvd_of_mul_left_dvd h) x
  rw [hh, AddSubgroup.card_top, mul_assoc]
  rfl

variable [Finite (pointSha F W)]

theorem mass_pos : 0 < mass F W := by
  let : Finite (AddCommGroup.torsion W.toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  exact Nat.mul_pos Nat.card_pos Nat.card_pos

theorem upper {n : ℕ} (hn : n ≠ 0) :
    Nat.card (pointSelmerN F W n) ≤ n ^ Module.finrank ℤ W.toAffine.Point * mass F W := by
  let : Finite (AddCommGroup.torsion W.toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  rw [card_pointSelmerN F W hn, mul_assoc]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
  · exact Nat.card_le_card_of_injective (AddSubgroup.inclusion (torsion_le (G:=W.toAffine.Point) hn))
      (AddSubgroup.inclusion_injective _)
  · exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem factorial_count :
    ∀ᶠ n : ℕ in atTop, Nat.card (pointSelmerN F W n.factorial) =
      n.factorial ^ Module.finrank ℤ W.toAffine.Point * mass F W := by
  filter_upwards [eventually_ge_atTop (mass F W)] with n hn
  exact exact_count F W (Nat.factorial_ne_zero n) (Nat.dvd_factorial (mass_pos F W) hn)

theorem slope_tendsto :
    Tendsto (slope F W) atTop (𝓝 (Module.finrank ℤ W.toAffine.Point : ℝ)) := by
  let r : ℝ := Module.finrank ℤ W.toAffine.Point
  have ht : Tendsto (fun n : ℕ => r + Real.log (mass F W) / Real.log n) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x:=r) (f:=atTop (α:=ℕ))).add
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
        (Real.log (mass F W)))
  have hh : ∀ᶠ n : ℕ in atTop, r ≤ slope F W n ∧
      slope F W n ≤ r + Real.log (mass F W) / Real.log n := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : 0 < n := lt_trans Nat.zero_lt_one hn
    have hd : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlo : (n:ℝ) ^ Module.finrank ℤ W.toAffine.Point ≤
        (Nat.card (pointSelmerN F W n) : ℝ) := by exact_mod_cast lower F W hn'.ne'
    have hup : (Nat.card (pointSelmerN F W n) : ℝ) ≤
        (n:ℝ) ^ Module.finrank ℤ W.toAffine.Point * mass F W := by
      exact_mod_cast upper F W hn'.ne'
    have hpos : 0 < (n:ℝ) ^ Module.finrank ℤ W.toAffine.Point := by positivity
    have hm : 0 < (mass F W:ℝ) := by exact_mod_cast mass_pos F W
    constructor
    · refine (le_div_iff₀ hd).mpr ?_
      simpa [r, Real.log_pow] using Real.log_le_log hpos hlo
    · refine (div_le_iff₀ hd).mpr ?_
      rw [add_mul, div_mul_cancel₀ _ hd.ne']
      simpa [r, Real.log_mul hpos.ne' hm.ne', Real.log_pow] using
        Real.log_le_log (hpos.trans_le hlo) hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

end Projection.Count
