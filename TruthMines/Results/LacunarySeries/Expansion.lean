module

public import TruthMines.Results.LacunarySeries.Piece
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Algebra of finite expansions of increasing precision

There are two parameters. For fixed real `k` the scale tends to infinity
along the ultrafilter. Each algebraic coefficient costs at most a constant
times `exp (-k)` per unit of scale. Then `k` tends to infinity. The number
of terms grows subexponentially in `k`, so even its cube can be absorbed
in the cost. The symbols keep track of the labels in each product.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type} [Fintype d]

open MvPolynomial

variable {s : Scale} {f : Frame S s} {a : ℝ} {D D' : ℕ} {x y : ℂ}
  {Y Z : ℝ → MvPolynomial ℝ s.Residue}


/-- A bound for the number of terms in an expansion. -/
def Mild (q : ℝ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → Tendsto (fun k => q k * exp (-b * k)) atTop (𝓝 0)

namespace Mild

variable {q r : ℝ → ℝ}

theorem const (a : ℝ) : Mild (fun _ => a) := by
  intro b hb
  simpa using (tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hb))).const_mul a

theorem id : Mild (fun k => k) := by
  intro b hb
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hb)).const_mul b⁻¹
  simpa [Function.comp_def, ← mul_assoc, hb.ne', neg_mul] using ht

theorem add (hq : Mild q) (hr : Mild r) : Mild (fun k => q k + r k) := by
  intro b hb
  simpa only [add_mul, add_zero] using (hq b hb).add (hr b hb)

theorem mul (hq : Mild q) (hr : Mild r) : Mild (fun k => q k * r k) := by
  intro b hb
  have h := (hq _ (half_pos hb)).mul (hr _ (half_pos hb))
  rw [zero_mul] at h
  refine h.congr fun k => ?_
  rw [mul_mul_mul_comm, ← exp_add]
  congr 2
  ring

theorem shrink (hq : Mild q) (S : Marks K) (H : ℝ) :
    Tendsto (fun k => radius S (q k) (H * exp (-k))) atTop (𝓝 0) := by
  have hp := hq.add (const 1)
  have ht := hp.mul ((const (Fintype.card S + 1)).mul
    (((hp.mul hq).add (const 5)).mul (const H)))
  simpa only [radius_eq, mul_assoc, neg_mul, one_mul] using ht 1 one_pos

end Mild

/-- An expansion of `x` accurate to rate `a` with at most `D` labels per
term. Its formal polynomial `Y k` can depend on the truncation depth. -/
def Expands (f : Frame S s) (a : ℝ) (D : ℕ) (x : ℂ)
    (Y : ℝ → MvPolynomial ℝ s.Residue) : Prop :=
  ∃ q, Mild q ∧ ∃ H : ℝ, 0 < H ∧ ∀ᶠ k in (atTop : Filter ℝ),
    ∃ (d : Type) (_ : Fintype d) (z : d → Piece f),
      Fintype.card d ≤ q k ∧ (∀ i, (z i).t.Cost (H * exp (-k))) ∧
      (∀ i, (z i).labels.card ≤ D) ∧ (∑ i, (z i).symbol) = Y k ∧
      Approximates s a (∑ i, (z i).value) x

namespace Expands

theorem mono (hx : Expands f a D x Y) (hle : D ≤ D') : Expands f a D' x Y := by
  obtain ⟨q,hq,H,hH,h⟩ := hx
  refine ⟨q,hq,H,hH,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨d,hd,z,hc,hz,hl,hy,hv⟩ := hk
  exact ⟨d,hd,z,hc,hz,fun i => (hl i).trans hle,hy,hv⟩

theorem add (hx : Expands f a D x Y) (hy : Expands f a D y Z) :
    Expands f a D (x+y) (fun k => Y k + Z k) := by
  obtain ⟨q,hq,H,hH,h⟩ := hx
  obtain ⟨q',hq',H',hH',h'⟩ := hy
  refine ⟨_,hq.add hq',H+H',by positivity,?_⟩
  filter_upwards [h, h'] with k hk hk'
  obtain ⟨d,hd,z,hc,hz,hl,he,hv⟩ := hk
  obtain ⟨e,he',w,hc',hw,hl',hf,hu⟩ := hk'
  refine ⟨d ⊕ e, inferInstance, Sum.elim z w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Nat.cast_add]
    exact add_le_add hc hc'
  · rw [add_mul]
    rintro (i | j)
    · exact (hz i).mono (le_add_of_nonneg_right (by positivity))
    · exact (hw j).mono (le_add_of_nonneg_left (by positivity))
  · rintro (i | j)
    exacts [hl i, hl' j]
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) he hf
  · rw [Fintype.sum_sum_type]
    exact hv.add hu

theorem mul (hx : Expands f a D x Y) (hy : Expands f a D' y Z) (ha : 0 ≤ a) :
    Expands f a (D+D') (x*y) (fun k => Y k * Z k) := by
  obtain ⟨q,hq,H,hH,h⟩ := hx
  obtain ⟨q',hq',H',hH',h'⟩ := hy
  refine ⟨_,hq.mul hq',H+H',by positivity,?_⟩
  filter_upwards [h, h'] with k hk hk'
  obtain ⟨d,hd,z,hc,hz,hl,he,hv⟩ := hk
  obtain ⟨e,he',w,hc',hw,hl',hf,hu⟩ := hk'
  refine ⟨d × e, inferInstance, fun ij => z ij.1 * w ij.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hc hc' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hc)
  · rw [add_mul]
    exact fun ij => (hz ij.1).mul (hw ij.2)
  · intro ij
    rw [Piece.mul_labels, Multiset.card_add]
    exact add_le_add (hl _) (hl' _)
  · simp only [Fintype.sum_prod_type, Piece.symbol_mul, ← Finset.sum_mul_sum, he, hf]
  · simp only [Fintype.sum_prod_type, Piece.value_mul, ← Finset.sum_mul_sum]
    exact hv.mul hu ha

end Expands

/-- Inclusion of the constant field in the formal polynomial ring. -/
def Scale.embed (s : Scale) : ℂ →+* MvPolynomial ℝ s.Residue :=
  C.comp (algebraMap ℂ s.Residue)

/-- Constants and prefixes have no labels and zero logarithmic vector. -/
def Piece.base (f : Frame S s) (t : Term S s) (hw : t.w = 0)
    (hs : Slow s (t.value f.σ)) : Piece f where
  t := t
  labels := 0
  mem := by simp
  a := t.value f.σ
  slow := hs
  eq := fun n => by simp [Frame.common]
  cone := by simp [hw]
  visible := by simp [hw]

theorem Piece.symbol_base {t : Term S s} {hw : t.w = 0} {hs : Slow s (t.value f.σ)}
    (he : s.red (t.value f.σ) = algebraMap ℂ s.Residue x) :
    (Piece.base f t hw hs).symbol = s.embed x := by
  simp [Piece.base, Piece.symbol, Multiset.toFinsupp_zero, Scale.embed, he]

namespace Expands

theorem period (f : Frame S s) (a : ℝ) (hx : x ∈ PeriodComplex) :
    Expands f a 0 x (fun _ => s.embed x) := by
  let t : Term S s := { (1 : Term S s) with b := x, mem := hx }
  have hv : t.value f.σ = fun _ => x := by ext; simp [Term.value, Term.x, t]
  have hs : Slow s (t.value f.σ) := hv.symm ▸ slow_const s x
  let z := Piece.base f t rfl hs
  refine ⟨_, Mild.const 1, 1, one_pos, .of_forall fun k =>
    ⟨Unit, inferInstance, fun _ => z, by simp, ?_, fun _ => le_rfl, ?_, ?_⟩⟩
  · exact fun _ => (Term.cost_one (S := S)).mono (by positivity)
  · rw [Fintype.sum_unique]
    exact Piece.symbol_base (by rw [hv, Scale.red_const])
  · rw [Fintype.sum_unique, show z.value = _ from hv]
    exact approximates_const s a x

theorem adjoin {U : Set ℂ} (ha : 0 ≤ a)
    (hU : ∀ z ∈ U, Expands f a 0 z (fun _ => s.embed z))
    (hx : x ∈ Algebra.adjoin PeriodComplex U) : Expands f a 0 x (fun _ => s.embed x) := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact hU z hz
  | algebraMap r => exact period f a r.property
  | add z w _ _ hz hw => simpa only [map_add] using hz.add hw
  | mul z w _ _ hz hw => simpa only [map_mul, zero_add] using hz.mul hw ha

/-- Extract an exactly vanishing subsum at any prescribed point of the
distinguished ray, with a prescribed tolerance in the logarithmic vector. -/
theorem extract {x δ : ℝ} (hδ : 0 < δ)
    (ha : -(evaluation S f.σ).val.weight * a < (x • f.V) (evaluation S f.σ))
    (hx : Expands f a D 0 Y) :
    ∀ᶠ k in (atTop : Filter ℝ),
      ∃ (d : Type) (_ : Fintype d) (z : d → Piece f) (A : Finset d),
        (∀ i, (z i).labels.card ≤ D) ∧ (∑ i, (z i).symbol) = Y k ∧
        (∀ i, (z i).t.w = x • f.V → i ∈ A) ∧
        (∀ i ∈ A, ‖(z i).t.w - x • f.V‖ < δ) ∧
        ∀ᶠ n in s.along, ∑ i ∈ A, (z i).value n = 0 := by
  obtain ⟨q,hq,H,hH,h⟩ := hx
  let p := x • f.V
  let v := evaluation S f.σ
  have ht := hq.shrink S H
  have hp : 0 < (p v + v.val.weight * a) / 2 := by
    change -v.val.weight * a < p v at ha
    linarith
  filter_upwards [h, ht.eventually_lt_const hδ, ht.eventually_lt_const hp] with k hk hδ' hr
  obtain ⟨d,hd,z,hc,hz,hl',he,hv⟩ := hk
  have he' : Decays s a (∑ i, (z i).value) := by simpa only [Approximates, sub_zero] using hv
  obtain ⟨A,hi,hn,hs⟩ := separation (z := fun i => (z i).t) f.σ hz
    (by positivity) hc p (by
      filter_upwards [he'.bound, s.positive] with n hh ht' hpos
      rw [Finset.sum_apply] at hh
      have hh' := log_le_log hpos hh
      rw [log_exp] at hh'
      refine (mul_le_mul_of_nonneg_left hh' v.val.weight_pos.le).trans_lt ?_
      rw [← mul_assoc]
      exact (mul_lt_mul_iff_left₀ ht').mpr (by change v.val.weight * -a < p v - _; linarith))
  exact ⟨d,hd,z,A,hl',he,hi,fun i h => (hn i h).trans_lt hδ',hs⟩

/-- The subspace estimate applies once the approximation rate beats
the target coordinate by a fixed positive margin. -/
theorem vanishing {B : Multiset ℝ} (hb : Isolated f.E D B)
    (ha : -(evaluation S f.σ).val.weight * a < (B.sum • f.V) (evaluation S f.σ))
    (hx : Expands f a D 0 Y) :
    ∀ᶠ k in (atTop : Filter ℝ), (Y k).coeff B.toFinsupp = 0 := by
  obtain ⟨δ,hδ,hl⟩ := Piece.nearby hb
  filter_upwards [extract hδ ha hx] with k hk
  obtain ⟨d,hd,z,A,hl',he,hi,hn,hs⟩ := hk
  rw [← he]
  exact Piece.symbol_zero hb.mem A hi (fun i h => hl _ (hl' i) (hn i h)) hs

end Expands

end TruthMines.LacunarySeries
