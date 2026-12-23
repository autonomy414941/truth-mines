module

public import TruthMines.OddRamifiedKugaSatake.Detection
public import TruthMines.OddRamifiedKugaSatake.HodgeEnd

/-!
# Exact real multiplication on periods at irrational slopes

Every rational Hodge endomorphism is scalar over the given real
quadratic field. In particular these periods have no additional
complex multiplication. The argument works at every slope outside
the countable embedded field, with no genericity axiom.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open scoped QuadraticAlgebra

variable {t : ℝ} {u : ℚ}

/-- The fixed axis can have no component on the varying axis under
any rational endomorphism preserving their span. -/
theorem fixed_axis_rational (ht : t ∉ Set.range sigma) (L : Module.End ℚ Six)
    (a b : ℝ) (h : L.baseChange ℝ (plus v₁) = b • axis t + a • plus v₁) :
    b = 0 ∧ ∃ c : E ℚ, sigma c = a := by
  let k := fun i => value (component i) L v₁
  have hc (i : Fin 3) : sigma (k i) =
      b * (sigma (v₀ i) + t * sigma (v₂ i)) + a * sigma (v₁ i) := by
    have he := congrArg (evaluateReal (component i)) h
    rw [evaluate_plus, axis, map_add, map_smul, map_add, map_smul, map_smul,
      component_plus, component_plus, component_plus, smul_eq_mul, smul_eq_mul, smul_eq_mul] at he
    exact he
  have h₀ : sigma (k 0) = b := by simpa [v₀, v₁, v₂] using hc 0
  have h₁ : sigma (k 1) = a := by simpa [v₀, v₁, v₂] using hc 1
  have h₂ : sigma (k 2) = b * t := by simpa [v₀, v₁, v₂] using hc 2
  obtain ⟨_, he⟩ := slope_split ht (-(k 2)) (k 0) (by rw [map_neg, h₀, h₂]; ring)
  exact ⟨by rw [← h₀, he, map_zero], k 1, h₁⟩

theorem scalar_on_plane (h : 0 < R u (axis t)) (ht : t ∉ Set.range sigma)
    (L : Module.End ℚ Six) (hl : IsHodge (periodAt u t h) L) :
    ∃ c : E ℚ, L.baseChange ℝ (axis t) = sigma c • axis t ∧
      L.baseChange ℝ (plus v₁) = sigma c • plus v₁ := by
  obtain ⟨a, b, hx, hy⟩ := hl.1
  let m := axScale u t
  let n := fixScale u
  have hm : m ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr h)
  have hn : n ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (fixed_pos u))
  change L.baseChange ℝ (m • axis t) = a • (m • axis t) + b • (n • plus v₁) at hx
  change L.baseChange ℝ (n • plus v₁) = (-b) • (m • axis t) + a • (n • plus v₁) at hy
  rw [map_smul] at hx hy
  have hy' : L.baseChange ℝ (plus v₁) =
      (n⁻¹ * (-b * m)) • axis t + a • plus v₁ := by
    rw [← inv_smul_smul₀ hn (L.baseChange ℝ (plus v₁)), hy, smul_add,
      smul_comm a n, inv_smul_smul₀ hn, smul_smul (-b), smul_smul]
  obtain ⟨hz, c, hc⟩ := fixed_axis_rational ht L a _ hy'
  have hb : b = 0 :=
    neg_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero hn))).resolve_right hm)
  rw [hb, zero_smul, add_zero, smul_comm a m] at hx
  rw [hz, zero_smul, zero_add] at hy'
  refine ⟨c, ?_, hc.symm ▸ hy'⟩
  rw [hc, ← inv_smul_smul₀ hm (L.baseChange ℝ (axis t)), hx, inv_smul_smul₀ hm]

theorem three_basis_zero (L : Module.End ℚ Six)
    (h₀ : L v₀ = 0 ∧ L (act Six v₀) = 0)
    (h₁ : L v₁ = 0 ∧ L (act Six v₁) = 0)
    (h₂ : L v₂ = 0 ∧ L (act Six v₂) = 0) : L = 0 := by
  have aux (v : Six) (hv : L v = 0 ∧ L (act Six v) = 0) (a : E ℚ) : L (a • v) = 0 := by
    change L (fieldMap Six a v) = 0
    rw [fieldMap_apply, map_add, map_smul, map_smul, hv.1, hv.2, smul_zero, smul_zero, zero_add]
  apply LinearMap.ext
  intro x
  change L x = 0
  have he : x = x 0 • v₀ + x 1 • v₁ + x 2 • v₂ := by
    funext i
    fin_cases i <;> simp [v₀, v₁, v₂]
  rw [he, map_add, map_add, aux _ h₀, aux _ h₁, aux _ h₂, zero_add, zero_add]

/-- The Hodge endomorphism algebra at every such period is precisely E. -/
theorem exact_endomorphisms (h : 0 < R u (axis t)) (ht : t ∉ Set.range sigma)
    (L : Module.End ℚ Six) :
    IsHodge (periodAt u t h) L ↔ ∃ c : E ℚ, L = fieldMap Six c := by
  constructor
  · intro hl
    obtain ⟨c, hx, hy⟩ := scalar_on_plane h ht L hl
    let M := L - fieldMap Six c
    have hx' : M.baseChange ℝ (axis t) = 0 := by
      rw [show M = L - fieldMap Six c from rfl, LinearMap.baseChange_sub,
        LinearMap.sub_apply, hx, fieldMap_eigen c (axis_eigen t), sub_self]
    have hy' : M.baseChange ℝ (plus v₁) = 0 := by
      rw [show M = L - fieldMap Six c from rfl, LinearMap.baseChange_sub,
        LinearMap.sub_apply, hy, fieldMap_eigen c (plus_eigen v₁), sub_self]
    obtain ⟨h₀, h₂⟩ := vanish_slope ht M v₀ v₂ hx'
    exact ⟨c, sub_eq_zero.mp (three_basis_zero M h₀ (vanish_plus M _ hy') h₂)⟩
  · rintro ⟨c, rfl⟩
    exact fieldMap_hodge _ _

end KS

end TruthMines.OddRamifiedKugaSatake
