module

public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.Northcott
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.PowerClasses
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.TwoDescent

/-!
# Mordell–Weil for split Weierstrass models over number fields

For `y² = (x - e₁)(x - e₂)(x - e₃)` over a number field `L`, the `x - e₁` descent value of every
point has even order at each prime where the three differences `eᵢ - eⱼ` have a common even order,
in particular where they are units.
Hence the pair of descent maps lands in the square of Mathlib's Selmer group `L⟮S, 2⟯`, which
is finite, so `2 E(L)` has finite index, at most `#L⟮S, 2⟯²`
(weak Mordell–Weil, `IsSplitModel.index_two_nsmul_le`), and the naive-height descent gives
finite generation of `E(L)`.

Reference: Silverman, *The Arithmetic of Elliptic Curves*, Proposition X.1.4 and Theorem VIII.1.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open SingleFold.Descent (Classes)

namespace IsSplitModel

variable {L : Type*} [Field L] [NumberField L] [DecidableEq L]
  {W : WeierstrassCurve L} {e₁ e₂ e₃ : L}

/-- At a prime where the three root differences have a common even order `2k`, every descent
value has even order. The condition does not change under `x ↦ u² x + r`, which multiplies the
differences by `u²`; for `k = 0` it says that the differences are units. -/
theorem even_ordPlace_descentValue (h : IsSplitModel W e₁ e₂ e₃) (v : FinitePlace L) (k : ℤ)
    (h₁₂ : ordPlace v (e₁ - e₂) = 2 * k) (h₁₃ : ordPlace v (e₁ - e₃) = 2 * k)
    (h₂₃ : ordPlace v (e₂ - e₃) = 2 * k) (P : W.toAffine.Point) :
    Even (ordPlace v (h.descentValue P)) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · simp [descentValue, ordPlace_one]
  have heq := (h.equation_iff x y).mp hxy.1
  simp only [descentValue]
  split_ifs with hx₁
  · rw [special, ordPlace_mul v (sub_ne_zero.mpr h.ne₁₂) (sub_ne_zero.mpr h.ne₁₃), h₁₂, h₁₃]
    exact ⟨2 * k, rfl⟩
  by_cases hx₂ : x = e₂
  · rw [hx₂, ← neg_sub, ordPlace_neg, h₁₂]
    exact ⟨k, two_mul k⟩
  by_cases hx₃ : x = e₃
  · rw [hx₃, ← neg_sub, ordPlace_neg, h₁₃]
    exact ⟨k, two_mul k⟩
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
  have d₁₂ := key (a := x - e₂) (b := -(x - e₁)) (by ring) (sub_ne_zero.mpr h.ne₁₂)
  have d₁₃ := key (a := x - e₃) (b := -(x - e₁)) (by ring) (sub_ne_zero.mpr h.ne₁₃)
  have d₂₃ := key (a := x - e₃) (b := -(x - e₂)) (by ring) (sub_ne_zero.mpr h.ne₂₃)
  have u₁₂ := key (a := x - e₁) (b := e₁ - e₂) (by ring) ha₂
  have u₁₃ := key (a := x - e₁) (b := e₁ - e₃) (by ring) ha₃
  have u₂₁ := key (a := x - e₂) (b := -(e₁ - e₂)) (by ring) ha₁
  have u₃₁ := key (a := x - e₃) (b := -(e₁ - e₃)) (by ring) ha₁
  rw [ordPlace_neg, h₁₂] at d₁₂ u₂₁
  rw [ordPlace_neg, h₁₃] at d₁₃ u₃₁
  rw [ordPlace_neg, h₂₃] at d₂₃
  rw [h₁₂] at u₁₂
  rw [h₁₃] at u₁₃
  rw [Int.even_iff]
  omega

omit [DecidableEq L] in
/-- The set of primes at which one of `e₁`, `e₂`, `e₃`, `e₁ - e₂`, `e₁ - e₃`, `e₂ - e₃` has nonzero
order is finite. As `ordPlace w 0 = 0`, a zero root or a zero difference imposes no condition. -/
lemma finite_badPrimes (e₁ e₂ e₃ : L) :
    {v : HeightOneSpectrum (𝓞 L) | ¬(ordPlace (FinitePlace.mk v) e₁ = 0 ∧
      ordPlace (FinitePlace.mk v) e₂ = 0 ∧ ordPlace (FinitePlace.mk v) e₃ = 0 ∧
      ordPlace (FinitePlace.mk v) (e₁ - e₂) = 0 ∧ ordPlace (FinitePlace.mk v) (e₁ - e₃) = 0 ∧
      ordPlace (FinitePlace.mk v) (e₂ - e₃) = 0)}.Finite := by
  have hfin : {w : FinitePlace L | ¬(ordPlace w e₁ = 0 ∧ ordPlace w e₂ = 0 ∧
      ordPlace w e₃ = 0 ∧ ordPlace w (e₁ - e₂) = 0 ∧ ordPlace w (e₁ - e₃) = 0 ∧
      ordPlace w (e₂ - e₃) = 0)}.Finite :=
    Filter.eventually_cofinite.mp ((eventually_ordPlace_eq_zero e₁).and
      ((eventually_ordPlace_eq_zero e₂).and ((eventually_ordPlace_eq_zero e₃).and
        ((eventually_ordPlace_eq_zero (e₁ - e₂)).and ((eventually_ordPlace_eq_zero (e₁ - e₃)).and
          (eventually_ordPlace_eq_zero (e₂ - e₃)))))))
  have hinj : Function.Injective (FinitePlace.mk (K := L)) :=
    Function.LeftInverse.injective (g := FinitePlace.maximalIdeal) FinitePlace.maximalIdeal_mk
  exact hfin.preimage hinj.injOn

/-- If the three root differences have a common even order at every prime outside `S`, the
descent values lie in Mathlib's Selmer group `L⟮S, 2⟯`. -/
lemma descentFun_mem_selmerGroup (h : IsSplitModel W e₁ e₂ e₃)
    (S : Set (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ v ∉ S, ∃ k : ℤ, ordPlace (FinitePlace.mk v) (e₁ - e₂) = 2 * k ∧
      ordPlace (FinitePlace.mk v) (e₁ - e₃) = 2 * k ∧ ordPlace (FinitePlace.mk v) (e₂ - e₃) = 2 * k)
    (P : W.toAffine.Point) :
    h.descentFun P ∈ IsDedekindDomain.selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2) := by
  have hcl : h.descentFun P = ((Units.mk0 _ (h.descentValue_ne_zero P) : Lˣ) :
      Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) := dite_eq_right (h.descentValue_ne_zero P)
  rw [hcl, mk_mem_selmerGroup_iff]
  intro v hv
  obtain ⟨k, h₁₂, h₁₃, h₂₃⟩ := hS v hv
  have := h.even_ordPlace_descentValue (FinitePlace.mk v) k h₁₂ h₁₃ h₂₃ P
  rw [Units.val_mk0]
  exact_mod_cast even_iff_two_dvd.mp this

/-- **Weak Mordell–Weil, quantitative form.** For a split model over a number field and a finite
set `S` of primes outside which the three root differences have a common even order, the descent
maps at `e₁` and `e₂` embed `E(L) / 2 E(L)` into `L⟮S, 2⟯ × L⟮S, 2⟯`: the index of `2 E(L)` is
finite and at most `#L⟮S, 2⟯²`. -/
theorem index_two_nsmul_le (h : IsSplitModel W e₁ e₂ e₃) {S : Set (HeightOneSpectrum (𝓞 L))}
    (hSfin : S.Finite)
    (hS : ∀ v ∉ S, ∃ k : ℤ, ordPlace (FinitePlace.mk v) (e₁ - e₂) = 2 * k ∧
      ordPlace (FinitePlace.mk v) (e₁ - e₃) = 2 * k ∧ ordPlace (FinitePlace.mk v) (e₂ - e₃) = 2 * k) :
    (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.FiniteIndex ∧
      (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index ≤
        Nat.card (IsDedekindDomain.selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2)) ^ 2 := by
  classical
  have hS' : ∀ v ∉ S, ∃ k : ℤ, ordPlace (FinitePlace.mk v) (e₂ - e₁) = 2 * k ∧
      ordPlace (FinitePlace.mk v) (e₂ - e₃) = 2 * k ∧
      ordPlace (FinitePlace.mk v) (e₁ - e₃) = 2 * k := by
    intro v hv
    obtain ⟨k, g₁₂, g₁₃, g₂₃⟩ := hS v hv
    refine ⟨k, ?_, g₂₃, g₁₃⟩
    rw [← neg_sub, ordPlace_neg, g₁₂]
  have : Finite (IsDedekindDomain.selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2)) :=
    finite_selmerGroup hSfin two_pos
  let d : W.toAffine.Point → IsDedekindDomain.selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2) ×
      IsDedekindDomain.selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2) := fun P =>
    (⟨h.descentFun P, h.descentFun_mem_selmerGroup S hS P⟩,
      ⟨h.swap₁₂.descentFun P, h.swap₁₂.descentFun_mem_selmerGroup S hS' P⟩)
  have hd : ∀ P Q, d P = d Q → (QuotientAddGroup.mk P :
      W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range) =
        QuotientAddGroup.mk Q := by
    intro P Q hPQ
    have hd₁ : h.descentFun P = h.descentFun Q := congrArg (fun p => (p.1 : Classes L)) hPQ
    have hd₂ : h.swap₁₂.descentFun P = h.swap₁₂.descentFun Q :=
      congrArg (fun p => (p.2 : Classes L)) hPQ
    have h₁ : h.descent (-P + Q) = 0 := by
      rw [map_add, map_neg, descent_apply, descent_apply, hd₁]
      exact neg_add_cancel (G := Additive (Classes L)) _
    have h₂ : h.swap₁₂.descent (-P + Q) = 0 := by
      rw [map_add, map_neg, descent_apply, descent_apply, hd₂]
      exact neg_add_cancel (G := Additive (Classes L)) _
    rw [descent_apply, ofMul_eq_zero] at h₁ h₂
    obtain ⟨R, hR⟩ := h.exists_two_nsmul_eq_of_descent two_ne_zero (-P + Q) h₁ h₂
    exact QuotientAddGroup.eq.mpr ⟨R, hR⟩
  let s : IsDedekindDomain.selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2) ×
      IsDedekindDomain.selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2) →
      W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range := fun p =>
    if hp : ∃ P, d P = p then QuotientAddGroup.mk hp.choose else 0
  have hs : Function.Surjective s := by
    intro c
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hp : ∃ P', d P' = d P := ⟨P, rfl⟩
    exact ⟨d P, (dite_eq_left hp).trans (hd _ _ hp.choose_spec)⟩
  have : Finite (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range) :=
    Finite.of_surjective s hs
  refine ⟨AddSubgroup.finiteIndex_of_finite_quotient, ?_⟩
  calc (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index
      ≤ Nat.card (IsDedekindDomain.selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2) ×
          IsDedekindDomain.selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2)) :=
        Nat.card_le_card_of_surjective s hs
    _ = Nat.card (IsDedekindDomain.selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2)) ^ 2 := by
        rw [Nat.card_prod, sq]

/-- **Weak Mordell–Weil** for a split model over a number field: `2 E(L)` has finite index. -/
theorem finiteIndex_two_nsmul (h : IsSplitModel W e₁ e₂ e₃) :
    (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.FiniteIndex :=
  (h.index_two_nsmul_le (finite_badPrimes e₁ e₂ e₃) fun _ hv =>
    have ⟨_, _, _, g₁₂, g₁₃, g₂₃⟩ := not_not.mp hv
    ⟨0, g₁₂, g₁₃, g₂₃⟩).1

/-- **Mordell–Weil** for a split model of an elliptic curve over a number field. -/
theorem fg [W.IsElliptic] (h : IsSplitModel W e₁ e₂ e₃) : AddGroup.FG W.toAffine.Point := by
  have : W.toAffine.IsElliptic := by change W.IsElliptic; infer_instance
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  have hnonneg : ∀ P : W.toAffine.Point, 0 ≤ P.naiveHeight :=
    fun P ↦ P.naiveHeight_eq_logHeight ▸ Height.logHeight_nonneg P.xRep
  exact AddCommGroup.fg_of_descent' h.finiteIndex_two_nsmul hnonneg hC

end IsSplitModel

end TruthMines.Core.NumberTheory.EllipticArithmetic
