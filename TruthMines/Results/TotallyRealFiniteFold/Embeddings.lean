module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Real embeddings and units

We work with one signed evaluation at each infinite place. Dirichlet units
supply algebraic integers large at one prescribed place and small elsewhere.
The same units balance a positive element by reducing its trace.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Filter Topology

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- Evaluation with sign, indexed by infinite places. -/
def realPlace (v : InfinitePlace K) : K →+* ℝ :=
  InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)

/-- Evaluation of algebraic integers. -/
def ev (v : InfinitePlace K) : 𝓞 K →+* ℝ :=
  (realPlace v).comp (algebraMap (𝓞 K) K)

lemma ev_injective (v : InfinitePlace K) : Function.Injective (ev v) :=
  (realPlace v).injective.comp (IsFractionRing.injective (𝓞 K) K)

omit [NumberField K] in
lemma abs_ev (v : InfinitePlace K) (x : 𝓞 K) : |ev v x| = v (x : K) := by
  rw [← Real.norm_eq_abs]
  exact InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal v) _

lemma finite_box (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (B : ℝ) :
    {x : 𝓞 K | ∀ v, |ev v x| ≤ B}.Finite := by
  apply Set.Finite.of_finite_image (f := fun x : 𝓞 K => (x : K)) _ Subtype.val_injective.injOn
  apply (Embeddings.finite_of_norm_le K ℂ B).subset
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x.2, fun φ => ?_⟩
  have hh := hx (InfinitePlace.mk φ)
  rw [abs_ev, InfinitePlace.apply] at hh
  exact hh

lemma prod_ev_ge_one {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ ∏ v, |ev v x| := by
  simp_rw [abs_ev]
  have h := InfinitePlace.prod_eq_abs_norm (x : K)
  simp only [IsTotallyReal.mult_eq, pow_one] at h
  rw [h, ← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

lemma prod_ev_unit (u : (𝓞 K)ˣ) : (∏ v, |ev v u.val|) = 1 := by
  simp_rw [abs_ev]
  have h := InfinitePlace.prod_eq_abs_norm (u : K)
  rw [NumberField.Units.norm, Rat.cast_one] at h
  simpa only [IsTotallyReal.mult_eq, pow_one] using h

/-- A common upper bound for a finite collection of real numbers. -/
lemma upper {α : Type*} [Finite α] (f : α → ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i, f i ≤ B := by
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 b, le_max_left _ _, fun i => (hb ⟨i, rfl⟩).trans (le_max_right _ _)⟩

lemma contracting_unit (v : InfinitePlace K) :
    ∃ u : (𝓞 K)ˣ, 1 ≤ |ev v u.val| ∧ ∀ w, w ≠ v → |ev w u.val| < 1 / 4 := by
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K v
  have hlt (w : InfinitePlace K) (hw : w ≠ v) : w u < 1 := by
    exact (Real.log_neg_iff (NumberField.Units.pos_at_place u w)).mp (hu w hw)
  have he : ∀ᶠ n : ℕ in atTop, ∀ w : InfinitePlace K, w ≠ v → w u ^ n < 1 / 4 := by
    rw [Filter.eventually_all]
    intro w
    by_cases hw : w = v
    · exact Eventually.of_forall (fun n h => (h hw).elim)
    · exact (tendsto_pow_atTop_nhds_zero_of_lt_one
        (NumberField.Units.pos_at_place u w).le (hlt w hw)).eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)) |>.mono (fun _ h _ => h)
  obtain ⟨n, hn⟩ := he.exists
  refine ⟨u ^ n, ?_, ?_⟩
  · rw [_root_.Units.val_pow_eq_pow_val, map_pow, abs_pow, abs_ev]
    exact one_le_pow₀ (InfinitePlace.one_le_of_lt_one u.ne_zero (fun {w} hw => hlt w hw))
  · intro w hw
    rw [_root_.Units.val_pow_eq_pow_val, map_pow, abs_pow, abs_ev]
    exact hn w hw

theorem expanding_element (v : InfinitePlace K) :
    ∃ a : 𝓞 K, 1 < ev v a ∧ ∀ w, w ≠ v → 0 < ev w a ∧ ev w a < 1 / 4 := by
  obtain ⟨u, hu, hc⟩ := contracting_unit v
  refine ⟨2 * u.val ^ 2, ?_, ?_⟩
  · rw [map_mul, map_ofNat, map_pow, ← sq_abs]
    nlinarith
  · intro w hw
    have hn : ev w u.val ≠ 0 := (map_ne_zero_iff (ev w) (ev_injective w)).mpr u.ne_zero
    rw [map_mul, map_ofNat, map_pow, ← sq_abs]
    constructor
    · positivity
    · nlinarith [hc w hw, abs_nonneg (ev w u.val)]

end TruthMines.Results.TotallyRealFiniteFold
