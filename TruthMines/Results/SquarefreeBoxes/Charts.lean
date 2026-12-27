module

public import TruthMines.Results.SquarefreeBoxes.Blocks
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.VerticalPivot

/-!
# Logarithmic Jacobians of triangular polynomial charts

Keep the common base variables as the first coordinates and apply one
polynomial to each vertical variable. Differentiating the coefficients
only contributes terms in the upper right block.
-/

@[expose] public section

open Module TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Transcendence.Fields
  TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
  KaehlerDifferential

noncomputable section
namespace SquarefreeBoxes

abbrev Poly (σ : Type) := Polynomial (MvPolynomial σ ℤ)
variable {σ ι K L : Type}

section Eval
variable [CommRing K] [CommRing L]

def atBase (p : Poly σ) (t : σ → K) : Polynomial K :=
  p.map (MvPolynomial.aeval t).toRingHom

def value (p : Poly σ) (z : σ ⊕ ι → K) (j : ι) : K :=
  (atBase p (z ∘ Sum.inl)).eval (z (.inr j))

def chart (q : ι → Poly σ) (z : σ ⊕ ι → K) : σ ⊕ ι → K :=
  Sum.elim (z ∘ Sum.inl) (fun j => value (q j) z j)

lemma map_atBase (p : Poly σ) (t : σ → K) (φ : K →+* L) :
    (atBase p t).map φ = atBase p (φ ∘ t) := by
  let ψ : K →ₐ[ℤ] L := φ.toIntAlgHom
  simp only [atBase, Polynomial.map_map]
  rw [show φ.comp (MvPolynomial.aeval t).toRingHom = (ψ.comp (MvPolynomial.aeval t)).toRingHom
    from rfl, MvPolynomial.comp_aeval]
  rfl

lemma map_value (p : Poly σ) (z : σ ⊕ ι → K) (j : ι) (φ : K →+* L) :
    φ (value p z j) = value p (φ ∘ z) j := by
  unfold value
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, map_atBase]
  rfl

lemma map_chart (q : ι → Poly σ) (z : σ ⊕ ι → K) (j : σ ⊕ ι) (φ : K →+* L) :
    φ (chart q z j) = chart q (φ ∘ z) j := by
  cases j with
  | inl => rfl
  | inr j => exact map_value (q j) z j φ

lemma atBase_derivative (p : Poly σ) (t : σ → K) :
    atBase (Polynomial.derivative p) t = Polynomial.derivative (atBase p t) :=
  (Polynomial.derivative_map _ _).symm

end Eval

variable [Field K] [Fintype σ] [Fintype ι]

def jac (q : ι → Poly σ) (z : σ ⊕ ι → K) : K :=
  (∏ i, (z (.inl i))⁻¹) * ∏ j,
    (value (q j) z j)⁻¹ * value (Polynomial.derivative (q j)) z j

lemma map_jac [Field L] (q : ι → Poly σ) (z : σ ⊕ ι → K) (φ : K →+* L) :
    φ (jac q z) = jac q (φ ∘ z) := by
  simp only [jac, map_mul, map_prod, map_inv₀, map_value, Function.comp_apply]

variable [CharZero K]

omit [Fintype σ] in
lemma coeff_mem (p : Poly σ) (t : σ → K) (n : ℕ) :
    (atBase p t).coeff n ∈ Algebra.adjoin ℚ (Set.range t) := by
  let S := Algebra.adjoin ℚ (Set.range t)
  let w : σ → S := fun i => ⟨t i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have he := map_atBase p w S.val.toRingHom
  change _ ∈ S
  change (atBase p (S.val.toRingHom ∘ w)).coeff n ∈ S
  rw [← he, Polynomial.coeff_map]
  exact ((atBase p w).coeff n).property

theorem jac_eq_det [DecidableEq σ] [DecidableEq ι] (q : ι → Poly σ) (z : σ ⊕ ι → K)
    (hz : IsTranscendenceBasis ℚ z) :
    jac q z = (kaehlerBasis hz).det (fun j => dlog ℚ (chart q z j)) := by
  symm
  unfold jac
  refine det_blocks _ _ _ _ (fun i => ?_) (fun j => ?_)
  · rw [kaehlerBasis_apply]
    rfl
  · rw [kaehlerBasis_apply]
    simp only [chart, Sum.elim_inr, value, atBase_derivative, dlog, mul_smul, ← smul_sub]
    have h := D_eval_sub (Set.range (z ∘ Sum.inl)) _ (coeff_mem (q j) _) (z (.inr j))
    rw [dSpan_range] at h
    simp only [kaehlerBasis_apply]
    exact Submodule.smul_mem _ _ h

end SquarefreeBoxes
