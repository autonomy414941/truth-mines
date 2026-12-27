module

public import Scratch15.Transfer
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Normalize an analytic sample using the whole finite Selmer group.
This criterion does not put a conjectural rank in the sampled expression.
The finiteness hypothesis throughout concerns the all-place group. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
open Filter Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic Selmer
open scoped Classical

namespace Projection

namespace Count
variable (F : IntermediateField ℚ ℂ) [NumberField F]
  (W : WeierstrassCurve F) [W.IsElliptic]

def sample (M : ℂ → ℂ) (d : ℕ) : ℂ :=
  Nat.card (pointSelmerN F W d) * M (1 + (d : ℂ)⁻¹)

def normed (M : ℂ → ℂ) (r : ℕ) : ℂ → ℂ :=
  M / ((· - (1 : ℂ)) ^ r)

def nodes (d : ℕ) : ℂ := 1 + (d : ℂ)⁻¹

theorem nodes_limit : Tendsto nodes atTop (𝓝[≠] 1) := by
  have h := Germ.path.comp (tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  unfold nodes
  simpa [Function.comp_def] using h

variable {M : ℂ → ℂ}

theorem normed_order (hm : MeromorphicAt M 1) (r : ℕ) :
    meromorphicOrderAt (normed M r) 1 = 0 ↔
      meromorphicOrderAt M 1 = (r:ℤ) := by
  rw [normed, meromorphicOrderAt_div hm (by fun_prop), meromorphicOrderAt_pow_id_sub_const]
  exact LinearOrderedAddCommGroupWithTop.sub_eq_zero (a:=((r:ℤ) : WithTop ℤ))
    WithTop.coe_ne_top

theorem normed_limit (hm : MeromorphicAt M 1) {r : ℕ}
    (hr : meromorphicOrderAt M 1 = (r:ℤ)) :
    Tendsto (normed M r) (𝓝[≠] 1) (𝓝 (meromorphicTrailingCoeffAt M 1)) := by
  have h := hm.tendsto_nhds_meromorphicTrailingCoeffAt
  rw [hr, WithTop.untop₀_coe, zpow_neg, zpow_natCast] at h
  refine h.congr' ?_
  filter_upwards with s
  simp [normed,div_eq_mul_inv,mul_comm]

theorem order_of_subsequence {α : Type} {l : Filter α} [l.NeBot] {z : α → ℂ}
    (hz : Tendsto z l (𝓝[≠] 1)) (hm : MeromorphicAt M 1)
    {r : ℕ} {c : ℂ} (hc : c ≠ 0) (h : Tendsto (normed M r ∘ z) l (𝓝 c)) :
    meromorphicOrderAt M 1 = (r:ℤ) := by
  refine (normed_order hm r).mp ?_
  rcases lt_trichotomy (meromorphicOrderAt (normed M r) 1) 0 with hn|he|hp
  · exfalso
    apply not_tendsto_atTop_of_tendsto_nhds h.norm
    rw [tendsto_norm_atTop_iff_cobounded]
    exact (tendsto_cobounded_of_meromorphicOrderAt_neg hn).comp hz
  · exact he
  · exact (hc (tendsto_nhds_unique h ((tendsto_zero_of_meromorphicOrderAt_pos hp).comp hz))).elim

theorem sample_eq {n : ℕ} (hn : n ≠ 0) (hd : mass F W ∣ n) :
    sample F W M n =
      (mass F W : ℂ) * normed M (Module.finrank ℤ W.toAffine.Point) (nodes n) := by
  rw [sample, exact_count F W hn hd]
  simp [normed, nodes,div_eq_mul_inv,inv_pow,mul_left_comm,mul_comm]

variable [Finite (pointSha F W)]

theorem sample_eventually (M : ℂ → ℂ) :
    (sample F W M ∘ Nat.factorial) =ᶠ[atTop]
    fun n => (mass F W : ℂ) * normed M (Module.finrank ℤ W.toAffine.Point)
      (nodes (Nat.factorial n)) := by
  filter_upwards [eventually_ge_atTop (mass F W)] with n hn
  exact sample_eq F W (Nat.factorial_ne_zero n) (Nat.dvd_factorial (mass_pos F W) hn)

theorem sample_limit (hm : MeromorphicAt M 1)
    (h : meromorphicOrderAt M 1 = (Module.finrank ℤ W.toAffine.Point : ℤ)) :
    Tendsto (sample F W M ∘ Nat.factorial) atTop
      (𝓝 ((mass F W : ℂ) * meromorphicTrailingCoeffAt M 1)) := by
  refine Tendsto.congr' (sample_eventually F W M).symm ?_
  exact ((normed_limit hm h).comp (nodes_limit.comp factorial_tendsto_atTop)).const_mul _

theorem order_iff_sample (hm : MeromorphicAt M 1) :
    meromorphicOrderAt M 1 = (Module.finrank ℤ W.toAffine.Point : ℤ) ↔
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (sample F W M ∘ Nat.factorial) atTop (𝓝 c) := by
  have hpos : (mass F W:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mass_pos F W).ne'
  constructor
  · intro h
    exact ⟨_, mul_ne_zero hpos (hm.meromorphicTrailingCoeffAt_ne_zero
      (by rw [h]; exact WithTop.coe_ne_top)), sample_limit F W hm h⟩
  · rintro ⟨c,hc,ht⟩
    refine order_of_subsequence (nodes_limit.comp factorial_tendsto_atTop) hm
      (div_ne_zero hc hpos) ?_
    refine (ht.div_const _).congr' ?_
    filter_upwards [sample_eventually F W M] with n hn
    simp only [hn,Function.comp_apply]
    field_simp

end Count
end Projection
