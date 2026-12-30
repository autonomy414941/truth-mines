module

public import TruthMines.Results.LacunarySeries.Window
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Realizing the windows by finite expansions

Compress the prefix to one algebraic coefficient. Keep one term per
label in the middle window. The upper boundary tends to infinity,
so for any prescribed precision the discarded tail is negligible
at all sufficiently large depths.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K]

variable {u : ℕ → ℕ} {ρ : ℝ} {s : Scale} {c : ℕ → K} {α : K} {σ : K →+* ℂ}
variable {S : Marks K} {f : Frame S s} {r : ℝ}

open MvPolynomial


/-- A term in the middle window still carries its entire algebraic power. -/
def middle (hα : Supported S α) (c : ℕ → K) (hr : r ∈ profile u s) : Term S s where
  b := 1
  mem := one_mem _
  c n := c (index u s r n)
  u n := α ^ exponent u s r n
  supp n := hα.pow _
  w := r • vector S α
  slope v := by
    refine ((normalized hr).mul_const (vector S α v)).congr fun n => ?_
    rw [vector_pow, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]

theorem middle_cost (hα : Supported S α) (hu : Hadamard u ρ) (hc : Small u c)
    (hr : r ∈ profile u s) {h : ℝ} (hh : 0 < h) : (middle hα c hr).Cost h := by
  filter_upwards [s.positive, (hc.at_label hu hr).eventually_lt_const hh] with n ht hn
  exact ((div_lt_iff₀ ht).mp hn).le

theorem middle_value (hα : Supported S α) (c : ℕ → K) (hr : r ∈ profile u s)
    (σ : K →+* ℂ) (n : ℕ) :
    (middle hα c hr).value σ n = σ (c (index u s r n) * α ^ exponent u s r n) :=
  one_mul _

private theorem prefix_piece (f : Frame S s) (hu : Hadamard u ρ)
    {b H : ℝ} (hb : Geometric u (fun n => f.σ (c n * α ^ u n)) b)
    (hH : ∀ x : ℝ, 0 ≤ x → height (hu.prefix α c x) ≤ H * x) {R : ℝ} (hR : 0 < R) :
    ∃ z : Piece f, z.t.Cost (H * R) ∧ z.labels = 0 ∧
      z.symbol = s.embed (∑' n, f.σ (c n * α ^ u n)) ∧
      ∀ n, z.value n = f.σ (hu.prefix α c (R * s.t n)) := by
  let t : Term S s := { (1 : Term S s) with c := fun n => hu.prefix α c (R * s.t n) }
  have hv : t.value f.σ = fun n => f.σ (hu.prefix α c (R * s.t n)) := by
    ext; simp [Term.value, Term.x, t]
  have hp := mul_pos hb.pos hR
  obtain ⟨hs, he⟩ := Scale.red_limit (half_pos hp) (hb.approximate hu hR (half_lt_self hp) s)
  rw [← hv] at hs he
  refine ⟨Piece.base f t rfl hs, ?_, rfl, Piece.symbol_base he, congrFun hv⟩
  filter_upwards [s.positive] with n ht
  rw [mul_assoc]
  exact hH _ (mul_pos hR ht).le

/-- Only the symbolic representation of each middle term depends on
whether the series is the distinguished one. -/
theorem expand_series (hu : Hadamard u ρ) (hα : Supported S α) (h : ‖f.σ α‖ < 1)
    (hc : Small u c) {D : ℕ} {L : ℝ → MvPolynomial ℝ s.Residue}
    (hm : ∀ r (hr : r ∈ profile u s), ∃ z : Piece f, z.t = middle hα c hr ∧
      z.labels.card ≤ D ∧ z.symbol = L r) (a : ℝ) :
    Expands f a D (∑' n, f.σ (c n * α ^ u n))
      (fun k => s.embed (∑' n, f.σ (c n * α ^ u n)) + ∑ r ∈ (hu.gaps s).band k, L r) := by
  obtain ⟨b,hb⟩ := hc.geometric hu hα.ne h
  obtain ⟨H,hH,hp⟩ := hc.prefix hu α
  let g := hu.gaps s
  obtain ⟨q,hq,hq'⟩ := g.card_bound
  have hρ := zero_lt_one.trans hu.gt
  refine ⟨_, hq.add (Mild.const 1), H * ρ, by positivity, ?_⟩
  filter_upwards [hq', g.ordered,
    (g.tends_infty.const_mul_atTop hb.pos).eventually (eventually_gt_atTop a)] with k hqk hk ha
  obtain ⟨z,hz,hl,he,hv⟩ := prefix_piece f hu hb hp (g.positive (-k))
  let A := g.band k
  have hr (r : A) := ((g.mem_band k r.val).mp r.property).1
  choose w hw hw' hw'' using fun r : A => hm r (hr r)
  let Z : Option A → Piece f := fun i => i.elim z w
  refine ⟨Option A, inferInstance, Z, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left hqk _
  · rintro (_ | r)
    · apply hz.mono
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (g.upper _) hH.le
    · change (w r).t.Cost _
      rw [hw]
      exact middle_cost hα hu hc _ (by positivity)
  · rintro (_ | r)
    · change z.labels.card ≤ D
      simp [hl]
    · exact hw' r
  · rw [Fintype.sum_option, ← Finset.sum_coe_sort A L]
    exact congrArg₂ (· + ·) he (Finset.sum_congr rfl fun r _ => hw'' r)
  · refine Decays.congr (hb.approximate hu (g.positive k) ha s) ?_
    filter_upwards [hu.complete_prefix α c k hk] with n hn
    simp only [Finset.sum_apply, Fintype.sum_option, Z, Option.elim, hv]
    simp_rw [Piece.value, hw, middle_value]
    rw [Finset.sum_coe_sort A (fun r => f.σ (c (index u s r n) * α ^ exponent u s r n)),
      ← map_sum, ← map_add, hn]

end TruthMines.LacunarySeries
