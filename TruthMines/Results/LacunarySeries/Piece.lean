module

public import TruthMines.Results.LacunarySeries.Residue
public import TruthMines.Results.LacunarySeries.Separation
public import TruthMines.Results.LacunarySeries.Substitution
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Keeping track of an exposed ray in a product

For the distinguished series record each exponent in the middle window
by its own variable. The other series contribute no labels. Their middle
terms have positive value under the exposing functional and vanish in
the residue field. A uniform cone inequality ensures that a vector near
the distinguished ray cannot hide a large sum from other rays.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type} [Fintype d]


/-- The ray of interest and the factors common to terms with a given label. -/
structure Frame (S : Marks K) (s : Scale) where
  σ : K →+* ℂ
  E : Set ℝ
  V : S → ℝ
  ne : V ≠ 0
  F : (S → ℝ) →L[ℝ] ℝ
  kills : F V = 0
  c : ℝ
  nonneg : 0 ≤ c
  factor : ℝ → ℕ → ℂ
  nz : ∀ r ∈ E, ∀ n, factor r n ≠ 0

variable {s : Scale} {f : Frame S s}

def Frame.common (f : Frame S s) (B : Multiset ℝ) (n : ℕ) : ℂ :=
  (B.map fun r => f.factor r n).prod

theorem Frame.common_ne {B : Multiset ℝ} (hb : ∀ r ∈ B, r ∈ f.E) (n : ℕ) :
    f.common B n ≠ 0 := by
  induction B using Multiset.induction_on with
  | empty => simp [common]
  | cons r B ih =>
    simp only [common, Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (f.nz r (hb _ (Multiset.mem_cons_self _ _)) n)
      (ih fun _ hr => hb _ (Multiset.mem_cons_of_mem hr))

/-- After taking out the common factors the remaining coefficient is
subexponential. It can survive reduction only on the indicated ray. -/
structure Piece (f : Frame S s) where
  t : Term S s
  labels : Multiset ℝ
  mem : ∀ r ∈ labels, r ∈ f.E
  a : ℕ → ℂ
  slow : Slow s a
  eq : ∀ n, t.value f.σ n = a n * f.common labels n
  cone : ‖t.w - labels.sum • f.V‖ ≤ f.c * f.F t.w
  visible : s.red a ≠ 0 → t.w = labels.sum • f.V

namespace Piece

def symbol (z : Piece f) : MvPolynomial ℝ s.Residue :=
  MvPolynomial.monomial z.labels.toFinsupp (s.red z.a)

def value (z : Piece f) : ℕ → ℂ := z.t.value f.σ

instance : Mul (Piece f) where
  mul x y := {
    t := x.t * y.t
    labels := x.labels + y.labels
    mem := fun r hr => (Multiset.mem_add.mp hr).elim (x.mem r) (y.mem r)
    a := x.a * y.a
    slow := x.slow.mul y.slow
    eq := fun n => by
      rw [Term.value_mul, x.eq, y.eq, Pi.mul_apply]
      simp only [Frame.common, Multiset.map_add, Multiset.prod_add]
      ring
    cone := by
      rw [Term.mul_w, Multiset.sum_add, add_smul, add_sub_add_comm, map_add, mul_add]
      exact (norm_add_le _ _).trans (add_le_add x.cone y.cone)
    visible := fun h => by
      rw [Scale.red_mul x.slow y.slow] at h
      rw [Term.mul_w, x.visible (left_ne_zero_of_mul h), y.visible (right_ne_zero_of_mul h),
        Multiset.sum_add, add_smul]
  }

@[simp] theorem mul_t (x y : Piece f) : (x * y).t = x.t * y.t := rfl
@[simp] theorem mul_labels (x y : Piece f) : (x * y).labels = x.labels + y.labels := rfl

@[simp] theorem value_mul (x y : Piece f) : (x * y).value = x.value * y.value :=
  funext fun _ => Term.value_mul _ _ _ _

@[simp] theorem symbol_mul (x y : Piece f) : (x * y).symbol = x.symbol * y.symbol := by
  simp only [symbol, mul_labels, Multiset.toFinsupp_add, MvPolynomial.monomial_mul_monomial]
  rw [← Scale.red_mul x.slow y.slow]
  rfl

open MvPolynomial in
theorem coeff_symbol (z : Piece f) (B : Multiset ℝ) :
    z.symbol.coeff B.toFinsupp = if z.labels = B then s.red z.a else 0 := by
  simp [symbol, coeff_monomial, eq_comm]

theorem distance (z : Piece f) (x : ℝ) :
    |z.labels.sum - x| * ‖f.V‖ ≤ (f.c * ‖f.F‖ + 1) * ‖z.t.w - x • f.V‖ := by
  have hb : f.F z.t.w ≤ ‖f.F‖ * ‖z.t.w - x • f.V‖ := by
    have h := f.F.le_opNorm (z.t.w - x • f.V)
    rw [map_sub, map_smul, f.kills, smul_zero, sub_zero, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  rw [← Real.norm_eq_abs, ← norm_smul, sub_smul, add_mul, one_mul, mul_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ z.t.w _).trans ?_
  rw [norm_sub_rev _ z.t.w]
  exact add_le_add_left (z.cone.trans (mul_le_mul_of_nonneg_left hb f.nonneg)) _

/-- Closeness in the logarithmic vector space forces exact equality
of label multisets at an isolated sum. -/
theorem nearby {B : Multiset ℝ} {D : ℕ} (hb : Isolated f.E D B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Piece f, z.labels.card ≤ D →
      ‖z.t.w - B.sum • f.V‖ < δ → z.labels = B := by
  obtain ⟨ε, hε, hu⟩ := hb.unique
  have hc : 0 < f.c * ‖f.F‖ + 1 := by have := f.nonneg; positivity
  have hv := norm_pos_iff.mpr f.ne
  refine ⟨ε * ‖f.V‖ / (f.c * ‖f.F‖ + 1), by positivity, fun z hd hz =>
    hu _ z.mem hd ((mul_lt_mul_iff_left₀ hv).mp ((z.distance _).trans_lt ?_))⟩
  exact (lt_div_iff₀' hc).mp hz

variable {z : d → Piece f} {B : Multiset ℝ}

theorem symbol_zero (hb : ∀ r ∈ B, r ∈ f.E) (A : Finset d)
    (hi : ∀ i, (z i).t.w = B.sum • f.V → i ∈ A)
    (hl : ∀ i ∈ A, (z i).labels = B)
    (hz : ∀ᶠ n in s.along, ∑ i ∈ A, (z i).value n = 0) :
    (∑ i, (z i).symbol).coeff B.toFinsupp = 0 := by
  have he : (∑ i ∈ A, (z i).a) =ᶠ[s.along] 0 := by
    filter_upwards [hz] with n hn
    rw [Pi.zero_apply, Finset.sum_apply]
    apply (mul_eq_zero.mp (show (∑ i ∈ A, (z i).a n) * f.common B n = 0 by
      rw [Finset.sum_mul, ← hn]
      exact Finset.sum_congr rfl fun i h => by rw [value, (z i).eq, hl i h])).resolve_right
      (Frame.common_ne hb n)
  have he' := Scale.red_fast (fast_of_eventually_zero he)
  rw [Scale.red_sum A (fun i => (z i).slow)] at he'
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_symbol]
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · exact Eq.trans (Finset.sum_congr rfl fun i h => ite_eq_left (hl i h)) he'
  · intro i _ h
    split
    · rename_i hB
      exact by_contra fun hn => h (hi _ (by rw [(z i).visible hn, hB]))
    · rfl

end Piece

end TruthMines.LacunarySeries
