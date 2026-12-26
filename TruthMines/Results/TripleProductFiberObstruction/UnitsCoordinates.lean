/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Channels
public import TruthMines.Results.TripleProductFiberObstruction.Residue

/-!
# All angular characters and all valuation shells

The uniformizer is 19 on the ground field. Use the genuine unit
subgroup and the splitting by this uniformizer.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Topology Filter
open TruthMines.Results.SelfDualConverseSharpness

public lemma prime_order : ordInt ground (uniformizer19 ground) = 1 :=
  order_prime bot_le

private lemma ord_product (x y : Kˣ) :
    ordInt ground (x*y) = ordInt ground x + ordInt ground y := by
  apply zpow_unifNorm_inj ground
  rw [zpow_add₀ (unifNorm_ne_zero ground),← norm_eq_unifNorm_zpow,
    ← norm_eq_unifNorm_zpow,← norm_eq_unifNorm_zpow,Units.val_mul,norm_mul]

@[expose] public def unitPart : Kˣ →* Units₀ where
  toFun x := ⟨x / uniformizer19 ground ^ ordInt ground x,by
    change ‖((x / uniformizer19 ground ^ ordInt ground x : Kˣ) : K)‖ = 1
    rw [Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val,norm_div,norm_zpow,
      norm_eq_unifNorm_zpow,norm_eq_unifNorm_zpow,prime_order,zpow_one,
      div_self (zpow_ne_zero _ (unifNorm_ne_zero ground))]⟩
  map_one' := by
    apply Subtype.ext
    change (1 : Kˣ) / uniformizer19 ground ^ ordInt ground 1 = 1
    rw [(ordInt_eq_zero_iff _ _).mpr (by simp),zpow_zero,div_one]
  map_mul' x y := by
    apply Subtype.ext
    change (x*y) / uniformizer19 ground ^ ordInt ground (x*y) =
      x / uniformizer19 ground ^ ordInt ground x * (y / uniformizer19 ground ^ ordInt ground y)
    rw [ord_product,zpow_add,mul_div_mul_comm]

public lemma unitPart_unit (u : Units₀) : unitPart u.val = u := by
  apply Subtype.ext
  change u.val / uniformizer19 ground ^ ordInt ground u.val = u.val
  rw [(ordInt_eq_zero_iff _ _).mpr u.property,zpow_zero,div_one]

public lemma unitPart_prime : unitPart (uniformizer19 ground) = 1 := by
  apply Subtype.ext
  change uniformizer19 ground / uniformizer19 ground ^ ordInt ground (uniformizer19 ground) = 1
  rw [prime_order,zpow_one,div_self']

public lemma point_unit (t : Kˣ) : point (ordInt ground t) (unitPart t) = t := by
  unfold point
  exact mul_div_cancel _ _

public lemma continuous_point (m : ℤ) : Continuous (point m) :=
  continuous_const.mul continuous_subtype_val

public lemma continuous_char (χ : BaseChar) :
    Continuous (fun t : Units₀ => (χ.toHom t.val : ℂ)) := by
  have hc : Continuous χ.toHom := by
    apply continuous_of_continuousAt_one
    obtain ⟨m,_,h⟩ := χ.smooth'
    have hf : Continuous (fun t : Kˣ => ‖(t : K)-1‖) :=
      (Units.continuous_val.sub continuous_const).norm
    have h1 := hf.tendsto 1
    simp only [Units.val_one,sub_self,norm_zero] at h1
    apply (continuousAt_const (y := (1 : ℂˣ))).congr
    filter_upwards [h1.eventually (gt_mem_nhds
      (zpow_pos (unifNorm_pos ground) (m : ℤ)))] with x hx
    exact (h x hx.le).symm
  exact Units.continuous_val.comp (hc.comp continuous_subtype_val)

end TruthMines.Results.TripleProductFiberObstruction.Chart
