module

public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.Northcott
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.PowerClasses
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.TwoDescent

/-!
# Mordell–Weil for split Weierstrass models over number fields

For `y² = (x - e₁)(x - e₂)(x - e₃)` over a number field `L`, the `x - e₁` descent value of every
point has even order at each prime where the `eᵢ` are integral and their differences are units.
Hence the pair of descent maps lands in the finite group `L(S, 2)²`, so `2 E(L)` has finite index
(weak Mordell–Weil), and the naive-height descent gives finite generation of `E(L)`.

Reference: Silverman, *The Arithmetic of Elliptic Curves*, Proposition X.1.4 and Theorem VIII.1.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open NumberField WeierstrassCurve WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

namespace IsSplitModel

variable {L : Type*} [Field L] [NumberField L] [DecidableEq L]
  {W : WeierstrassCurve L} {e₁ e₂ e₃ : L}

/-- At a prime where the roots are integral and their differences are units, every descent value
has even order. -/
theorem even_ordPlace_descentValue (h : IsSplitModel W e₁ e₂ e₃) (v : FinitePlace L)
    (h₁ : 0 ≤ ordPlace v e₁) (h₂ : 0 ≤ ordPlace v e₂) (h₃ : 0 ≤ ordPlace v e₃)
    (h₁₂ : ordPlace v (e₁ - e₂) = 0) (h₁₃ : ordPlace v (e₁ - e₃) = 0)
    (h₂₃ : ordPlace v (e₂ - e₃) = 0) (P : W.toAffine.Point) :
    Even (ordPlace v (h.descentValue P)) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · simp [descentValue, ordPlace_one]
  have heq := (h.equation_iff x y).mp hxy.1
  simp only [descentValue]
  split_ifs with hx₁
  · rw [special, ordPlace_mul v (sub_ne_zero.mpr h.ne₁₂) (sub_ne_zero.mpr h.ne₁₃), h₁₂, h₁₃]
    exact ⟨0, by simp⟩
  by_cases hx₂ : x = e₂
  · rw [hx₂, ← neg_sub, ordPlace_neg, h₁₂]
    exact ⟨0, by simp⟩
  by_cases hx₃ : x = e₃
  · rw [hx₃, ← neg_sub, ordPlace_neg, h₁₃]
    exact ⟨0, by simp⟩
  have ha₁ : x - e₁ ≠ 0 := sub_ne_zero.mpr hx₁
  have ha₂ : x - e₂ ≠ 0 := sub_ne_zero.mpr hx₂
  have ha₃ : x - e₃ ≠ 0 := sub_ne_zero.mpr hx₃
  have hy : y ≠ 0 := by
    rintro rfl
    have h0 : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by rw [← heq]; ring
    simp [ha₁, ha₂, ha₃] at h0
  have hsum : 2 * ordPlace v y =
      ordPlace v (x - e₁) + ordPlace v (x - e₂) + ordPlace v (x - e₃) := by
    have := congrArg (ordPlace v) heq
    rw [ordPlace_pow v hy, ordPlace_mul v (mul_ne_zero ha₁ ha₂) ha₃, ordPlace_mul v ha₁ ha₂] at this
    push_cast at this
    linarith
  have key : ∀ {a b c : L}, a + b = c → c ≠ 0 →
      ordPlace v a ≤ ordPlace v c ∨ ordPlace v b ≤ ordPlace v c := by
    intro a b c hc hc0
    subst hc
    exact ordPlace_add v hc0
  have u₁ := key (a := x) (b := -e₁) (by ring) ha₁
  have u₂ := key (a := x) (b := -e₂) (by ring) ha₂
  have u₃ := key (a := x) (b := -e₃) (by ring) ha₃
  rw [ordPlace_neg] at u₁ u₂ u₃
  have d₁₂ := key (a := x - e₂) (b := -(x - e₁)) (by ring) (sub_ne_zero.mpr h.ne₁₂)
  have d₁₃ := key (a := x - e₃) (b := -(x - e₁)) (by ring) (sub_ne_zero.mpr h.ne₁₃)
  have d₂₃ := key (a := x - e₃) (b := -(x - e₂)) (by ring) (sub_ne_zero.mpr h.ne₂₃)
  rw [ordPlace_neg, h₁₂] at d₁₂
  rw [ordPlace_neg, h₁₃] at d₁₃
  rw [ordPlace_neg, h₂₃] at d₂₃
  rw [Int.even_iff]
  by_cases hneg : ordPlace v x < 0
  · have hx0 : x ≠ 0 := by
      rintro rfl
      rw [ordPlace_zero] at hneg
      omega
    have w₁ := key (a := x - e₁) (b := e₁) (by ring) hx0
    have w₂ := key (a := x - e₂) (b := e₂) (by ring) hx0
    have w₃ := key (a := x - e₃) (b := e₃) (by ring) hx0
    omega
  · omega

omit [DecidableEq L] in
/-- The finite set of primes outside of which the roots are integral with unit differences. -/
lemma finite_badPrimes (e₁ e₂ e₃ : L) :
    {v : FinitePlace L | ¬(ordPlace v e₁ = 0 ∧ ordPlace v e₂ = 0 ∧
      ordPlace v e₃ = 0 ∧ ordPlace v (e₁ - e₂) = 0 ∧ ordPlace v (e₁ - e₃) = 0 ∧
      ordPlace v (e₂ - e₃) = 0)}.Finite :=
  Filter.eventually_cofinite.mp ((eventually_ordPlace_eq_zero e₁).and
    ((eventually_ordPlace_eq_zero e₂).and ((eventually_ordPlace_eq_zero e₃).and
      ((eventually_ordPlace_eq_zero (e₁ - e₂)).and ((eventually_ordPlace_eq_zero (e₁ - e₃)).and
        (eventually_ordPlace_eq_zero (e₂ - e₃)))))))

lemma descentFun_mem_powClassSet (h : IsSplitModel W e₁ e₂ e₃)
    (S : Finset (FinitePlace L))
    (hS : ∀ v ∉ S, 0 ≤ ordPlace v e₁ ∧ 0 ≤ ordPlace v e₂ ∧ 0 ≤ ordPlace v e₃ ∧
      ordPlace v (e₁ - e₂) = 0 ∧ ordPlace v (e₁ - e₃) = 0 ∧ ordPlace v (e₂ - e₃) = 0)
    (P : W.toAffine.Point) :
    (show Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range from h.descentFun P) ∈ powClassSet S 2 := by
  refine ⟨Units.mk0 (h.descentValue P) (h.descentValue_ne_zero P), rfl, fun v hv => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hS v hv
  have := h.even_ordPlace_descentValue v h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ P
  rw [Units.val_mk0]
  exact_mod_cast even_iff_two_dvd.mp this

/-- **Weak Mordell–Weil** for a split model over a number field: `2 E(L)` has finite index. -/
theorem finiteIndex_two_nsmul (h : IsSplitModel W e₁ e₂ e₃) :
    (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.FiniteIndex := by
  classical
  let S := (finite_badPrimes e₁ e₂ e₃).toFinset
  have hgood : ∀ v ∉ S, ordPlace v e₁ = 0 ∧ ordPlace v e₂ = 0 ∧ ordPlace v e₃ = 0 ∧
      ordPlace v (e₁ - e₂) = 0 ∧ ordPlace v (e₁ - e₃) = 0 ∧ ordPlace v (e₂ - e₃) = 0 := by
    intro v hv
    by_contra hc
    exact hv ((finite_badPrimes e₁ e₂ e₃).mem_toFinset.mpr hc)
  have hS : ∀ v ∉ S, 0 ≤ ordPlace v e₁ ∧ 0 ≤ ordPlace v e₂ ∧ 0 ≤ ordPlace v e₃ ∧
      ordPlace v (e₁ - e₂) = 0 ∧ ordPlace v (e₁ - e₃) = 0 ∧ ordPlace v (e₂ - e₃) = 0 := by
    intro v hv
    obtain ⟨g₁, g₂, g₃, g₁₂, g₁₃, g₂₃⟩ := hgood v hv
    exact ⟨g₁.ge, g₂.ge, g₃.ge, g₁₂, g₁₃, g₂₃⟩
  have hS' : ∀ v ∉ S, 0 ≤ ordPlace v e₂ ∧ 0 ≤ ordPlace v e₁ ∧ 0 ≤ ordPlace v e₃ ∧
      ordPlace v (e₂ - e₁) = 0 ∧ ordPlace v (e₂ - e₃) = 0 ∧ ordPlace v (e₁ - e₃) = 0 := by
    intro v hv
    obtain ⟨g₁, g₂, g₃, g₁₂, g₁₃, g₂₃⟩ := hS v hv
    refine ⟨g₂, g₁, g₃, ?_, g₂₃, g₁₃⟩
    rw [← neg_sub, ordPlace_neg, g₁₂]
  let φ := h.descent.prod h.swap₁₂.descent
  have hT := finite_powClassSet (K := L) S two_pos
  let T : Set (SquareClass L) := powClassSet S 2
  have hrange : Set.range φ ⊆
      (fun p : SquareClass L × SquareClass L => (Additive.ofMul p.1, Additive.ofMul p.2)) ''
        (T ×ˢ T) := by
    rintro _ ⟨P, rfl⟩
    exact ⟨(h.descentFun P, h.swap₁₂.descentFun P),
      ⟨h.descentFun_mem_powClassSet S hS P, h.swap₁₂.descentFun_mem_powClassSet S hS' P⟩, rfl⟩
  have hfin : (Set.range φ).Finite := ((hT.prod hT).image _).subset hrange
  have : Finite φ.range := by
    rw [← AddMonoidHom.coe_range] at hfin
    exact hfin.to_subtype
  have hker : φ.ker ≤ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range := by
    intro P hP
    rw [AddMonoidHom.mem_ker, AddMonoidHom.prod_apply, Prod.mk_eq_zero] at hP
    obtain ⟨hP₁, hP₂⟩ := hP
    rw [descent_apply, ofMul_eq_zero] at hP₁ hP₂
    obtain ⟨Q, hQ⟩ := h.exists_two_nsmul_eq_of_descent two_ne_zero P hP₁ hP₂
    exact ⟨Q, hQ⟩
  exact AddSubgroup.finiteIndex_of_le hker

/-- **Mordell–Weil** for a split model of an elliptic curve over a number field. -/
theorem fg [W.IsElliptic] (h : IsSplitModel W e₁ e₂ e₃) : AddGroup.FG W.toAffine.Point := by
  have : W.toAffine.IsElliptic := by change W.IsElliptic; infer_instance
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  have hnonneg : ∀ P : W.toAffine.Point, 0 ≤ P.naiveHeight :=
    fun P ↦ P.naiveHeight_eq_logHeight ▸ Height.logHeight_nonneg P.xRep
  exact AddCommGroup.fg_of_descent' h.finiteIndex_two_nsmul hnonneg hC

end IsSplitModel

end TruthMines.Core.NumberTheory.EllipticArithmetic
