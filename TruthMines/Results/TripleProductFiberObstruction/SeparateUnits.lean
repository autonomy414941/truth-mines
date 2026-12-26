/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.UnitsCoordinates
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The angular characters separate the units

Use finite quotients by the strict unit filtration. Extend the finite
characters to the field, with the actual smoothness condition of the
local factors.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Filter Topology
open TruthMines.Results.SelfDualConverseSharpness

private def level (n : ℕ) : Subgroup Units₀ :=
  (unitFiltrationPlus ground ground n (Nat.cast_nonneg n)).comap (unitGroup0 ground).subtype

private lemma level_mem (n : ℕ) (x : Units₀) :
    x ∈ level n ↔ ‖(x.val : K) - 1‖ < unifNorm ground ^ n := by
  rw [← Real.rpow_natCast]
  rfl

private lemma level_open (n : ℕ) : IsOpen (level n : Set Units₀) := by
  have he : (level n : Set Units₀) = {x : Units₀ | ‖(x.val : K) - 1‖ < unifNorm ground ^ n} :=
    Set.ext (level_mem n)
  rw [he]
  exact isOpen_lt (((Units.continuous_val.comp continuous_subtype_val).sub
    continuous_const).norm) continuous_const

private lemma finite_level (n : ℕ) : Finite (Units₀ ⧸ level n) := by
  let _ := QuotientGroup.discreteTopology (level_open n)
  exact finite_of_compact_of_discrete

private lemma level_lift (n : ℕ) {t : Kˣ}
    (ht : (t : K) - 1 ∈ idealPow ground ((n+1 : ℕ) : ℤ)) :
    unitPart t ∈ level n := by
  rw [mem_idealPow_iff, zpow_natCast] at ht
  have hn := (pow_lt_one₀ (unifNorm_pos ground).le (unifNorm_lt_one ground)
    (by omega : n+1 ≠ 0))
  let u : Units₀ := ⟨t, norm_one_of_norm_sub_one_lt (ht.trans_lt hn)⟩
  change unitPart u.val ∈ level n
  rw [unitPart_unit, level_mem]
  rw [pow_succ] at ht
  exact ht.trans_lt (mul_lt_of_lt_one_right (pow_pos (unifNorm_pos ground) _) (unifNorm_lt_one ground))

private lemma angular_extension (n : ℕ) (φ : AddChar (Additive (Units₀ ⧸ level n)) ℂ) :
    ∃ χ : Angular, ∀ u : Units₀, (χ.char.toHom u.val : ℂ) = φ (Additive.ofMul (u : Units₀ ⧸ level n)) := by
  let π := (QuotientGroup.mk' (level n)).comp unitPart
  let ρ : Kˣ →* ℂ :=
    { toFun := fun t => φ (Additive.ofMul (π t))
      map_one' := by rw [map_one]; exact φ.map_zero_eq_one
      map_mul' x y := by rw [map_mul]; exact φ.map_add_eq_mul _ _ }
  have h (t : Kˣ) (ht : unitPart t ∈ level n) : ρ.toHomUnits t = 1 := by
    apply Units.ext
    change φ (Additive.ofMul (π t)) = 1
    rw [show π t = 1 from (QuotientGroup.eq_one_iff (unitPart t)).mpr ht]
    exact φ.map_zero_eq_one
  let χ : BaseChar := ⟨ρ.toHomUnits,n+1,by omega,fun t ht => h t (level_lift n ht)⟩
  let _ := finite_level n
  refine ⟨⟨χ,fun t => φ.norm_apply (Additive.ofMul (π t)),
    h _ (by rw [unitPart_prime]; exact Subgroup.one_mem _)⟩,?_⟩
  intro u
  change φ (Additive.ofMul (π u.val)) = _
  unfold π
  rw [MonoidHom.comp_apply,unitPart_unit]
  rfl

public lemma angular_separates {x y : Units₀} (hne : x ≠ y) :
    ∃ χ : Angular, (χ.char.toHom x.val : ℂ) ≠ (χ.char.toHom y.val : ℂ) := by
  let t := x / y
  have h : (t.val : K) ≠ 1 := fun he =>
    hne (div_eq_one.mp (Subtype.ext (Units.ext he) : x/y = 1))
  have hn := tendsto_pow_atTop_nhds_zero_of_lt_one (unifNorm_pos ground).le (unifNorm_lt_one ground)
  obtain ⟨n,hn⟩ := (hn.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr h)))).exists
  let _ := finite_level n
  have ha : Additive.ofMul (t : Units₀ ⧸ level n) ≠ 0 := by
    intro h0
    have hh := (QuotientGroup.eq_one_iff t).mp (show (t : Units₀ ⧸ level n) = 1 from h0)
    exact hn.not_ge ((level_mem n t).mp hh).le
  obtain ⟨φ,hφ⟩ := (AddChar.exists_apply_ne_zero (α := Additive (Units₀ ⧸ level n)) (a := Additive.ofMul (t : Units₀ ⧸ level n))).mpr ha
  obtain ⟨χ,hχ⟩ := angular_extension n φ
  refine ⟨χ,fun he => hφ ?_⟩
  rw [← hχ]
  unfold t
  rw [Subgroup.coe_div,map_div,Units.val_div_eq_div_val,he,
    div_self (Units.ne_zero _)]

end TruthMines.Results.TripleProductFiberObstruction.Chart
