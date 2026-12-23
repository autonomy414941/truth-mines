module

public import TruthMines.BiquadraticDicksonK3.Middle
public import TruthMines.BiquadraticDicksonK3.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Recovering the covering coordinates

The signed discriminant separates the two quadratic roots. It gives
`y⁸` rationally. The only remaining choices on the product are then an
eighth root and a tenth root.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K L : Type*} [Field K] [Field L]

namespace Source

variable {p : Parameters K} (P : Source p)

theorem recover_x : P.x = P.z * (p.a * P.y) :=
  (div_mul_cancel₀ _ (mul_ne_zero p.a_ne P.y_ne)).symm

theorem recover_v : P.v₁ = P.s * (p.d * P.v₂) :=
  (div_mul_cancel₀ _ (mul_ne_zero p.d_ne P.v₂_ne)).symm

theorem difference :
    P.W * (1 - p.t) - (1 + p.t) + p.d ^ 10 * P.s ^ 10 * (1 + p.u) =
      2 * (p.d ^ 10 * P.s ^ 10 - p.a ^ 8 * P.z ^ 8) * P.y ^ 8 := by
  have he : P.v₁ ^ 10 / P.v₂ ^ 10 * branch p.u P.y = branch p.t P.x := by
    rw [← P.second, ← P.first, div_mul_cancel₀ _ (pow_ne_zero _ P.v₂_ne)]
  have hm : p.d ^ 10 * P.s ^ 10 = P.v₁ ^ 10 / P.v₂ ^ 10 := by
    rw [P.recover_v, mul_pow, mul_pow]
    field_simp [P.v₂_ne]
  have hz : p.a ^ 8 * P.z ^ 8 * P.y ^ 8 = P.x ^ 8 := by
    rw [P.recover_x, mul_pow, mul_pow]
    ring
  rw [hm, W, div_mul_cancel₀ _ p.one_t, delta]
  unfold branch at he
  linear_combination -he + 2 * hz

theorem recover_power [CharZero K]
    (hn : p.d ^ 10 * P.s ^ 10 ≠ p.a ^ 8 * P.z ^ 8) :
    P.y ^ 8 =
      (P.W * (1 - p.t) - (1 + p.t) + p.d ^ 10 * P.s ^ 10 * (1 + p.u)) /
        (2 * (p.d ^ 10 * P.s ^ 10 - p.a ^ 8 * P.z ^ 8)) := by
  rw [P.difference, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn))]

end Source

theorem Independent.monomial_ne [CharZero K] {i : K →+* L} {x y : L}
    (h : Independent i x y) {a b : K} (hb : b ≠ 0) {m n : ℕ} (hn : 0 < n) :
    i b * y ^ n ≠ i a * x ^ m := by
  obtain ⟨j, ⟨g⟩⟩ := h.embeddings
  intro e
  let c := (RatFunc.C a * (RatFunc.X : RatFunc K) ^ m) / RatFunc.C b
  have he : RatFunc.X ^ n = RatFunc.C c := by
    apply g.hom.injective
    rw [map_pow, g.variable_eq, g.constants]
    unfold c
    rw [map_div₀, map_mul, map_pow, j.variable_eq, j.constants, j.constants, ← e,
      mul_div_cancel_left₀ _ (by simpa using i.injective.ne hb)]
  apply (RatFunc.transcendental_X (K := RatFunc K)).pow hn
  rw [he, ← RatFunc.algebraMap_eq_C]
  exact isAlgebraic_algebraMap _

namespace Parameters

variable [CharZero K] (p : Parameters K)

theorem recovers_y : p.generic.y ^ 8 ∈ p.middleMap.fieldRange := by
  let S := p.middleMap.fieldRange
  have hm (c : Base K) : p.ratioMap.hom c ∈ S :=
    RingHom.mem_fieldRange.mpr ⟨p.baseIntoMiddle c, p.middle_base c⟩
  have hc (k : K) : p.const k ∈ S := by rw [← p.ratioMap.constants k]; exact hm _
  have hz : p.generic.z ∈ S := by rw [← p.ratioMap.first]; exact hm _
  have hs : p.generic.s ∈ S := by rw [← p.ratioMap.second]; exact hm _
  have hw : p.generic.W ∈ S := RingHom.mem_fieldRange.mpr ⟨p.signed, p.middle_root⟩
  have h₂ : (2 : p.Product) ∈ S := by rw [one_add_one_eq_two.symm]; exact S.add_mem S.one_mem S.one_mem
  have h₀ : p.const p.d ^ 10 * p.generic.s ^ 10 ≠ p.const p.a ^ 8 * p.generic.z ^ 8 := by
    rw [← map_pow, ← map_pow p.const]
    exact p.ratios.monomial_ne (pow_ne_zero _ p.d_ne) (by decide)
  rw [p.generic.recover_power h₀]
  have h₁ := S.mul_mem (S.pow_mem (hc p.d) 10) (S.pow_mem hs 10)
  exact S.div_mem
    (S.add_mem (S.sub_mem (S.mul_mem hw (S.sub_mem S.one_mem (hc p.t)))
      (S.add_mem S.one_mem (hc p.t))) (S.mul_mem h₁ (S.add_mem S.one_mem (hc p.u))))
    (S.mul_mem h₂ (S.sub_mem h₁ (S.mul_mem (S.pow_mem (hc p.a) 8) (S.pow_mem hz 8))))

theorem middle_bound :
    0 < fieldDegree p.middleMap ∧ fieldDegree p.middleMap ≤ 8 * 10 := by
  have hconst (S : Subfield p.Product) (h : ∀ a, p.middleMap a ∈ S) (k : K) :
      p.const k ∈ S := by
    rw [← p.ratioMap.constants k, ← p.middle_base]
    exact h _
  apply fieldDegree_bound p.middleMap p.generic.y p.generic.v₂
  · obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.mp p.recovers_y
    exact Bound.power (by decide) hc.symm
  · intro S hs hy
    have hh : branch (p.const p.u) p.generic.y ∈ S := by
      have ht := hconst S hs p.u
      exact S.add_mem (S.sub_mem (S.pow_mem hy 8) (S.add_mem S.one_mem ht))
        (S.div_mem ht (S.pow_mem hy 8))
    exact Bound.power (a := ⟨_, hh⟩) (by decide) p.generic.second
  · intro S hs hy hv
    have hc := hconst S hs
    have hz : p.generic.z ∈ S := by rw [← p.ratioMap.first, ← p.middle_base]; exact hs _
    have hr : p.generic.s ∈ S := by rw [← p.ratioMap.second, ← p.middle_base]; exact hs _
    apply p.generators (closed_mem S) hc _ hy _ hv
    · rw [p.generic.recover_x]
      exact S.mul_mem hz (S.mul_mem (hc p.a) hy)
    · rw [p.generic.recover_v]
      exact S.mul_mem hr (S.mul_mem (hc p.d) hv)

end Parameters


end TruthMines.BiquadraticDicksonK3
