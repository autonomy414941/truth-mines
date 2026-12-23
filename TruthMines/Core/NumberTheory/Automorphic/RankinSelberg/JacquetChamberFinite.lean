/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.PositiveParabolic
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WhittakerChamber
public import TruthMines.Core.NumberTheory.Automorphic.Iwasawa

/-!
# A uniform annihilator for the genuine finite-place Jacquet shift

The argument uses finite generation, admissibility and the adopted
finite-place Iwasawa theorem; it does not assume an asymptotic expansion.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix Filter NumberField Topology Representation
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- The genuine positive maximal-parabolic translation on ordinary
Jacquet coinvariants. -/
noncomputable def finitePlaceMaximalJacquetShift {n : ℕ} (p : ℕ) (a : Fvˣ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL n v) V) :
    Module.End ℂ (Coinvariants (ρ.comp ((maximalParabolicPattern n p).grp Fv).subtype)) :=
  jacquetShift ρ _ (maximalParabolicDiagonal v p a)
    (diag_conj_mem_maximalParabolicRadical (fun i => if i.val < p then a else 1))

/-- One monic polynomial annihilates the actual positive maximal Jacquet
translation for an admissible finitely generated representation. The
denominator derived from it need not vary with the Whittaker vector. -/
theorem finitePlaceMaximalJacquetShift_monic {n p : ℕ} (hp : p ≤ n)
    (a : Fvˣ) (ha : ‖a.val‖ ≤ 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL n v) V) (hρ : IsSmooth ρ)
    (hadm : ∀ (J : Subgroup (FinitePlaceGL n v)),
      IsCompact (J : Set (FinitePlaceGL n v)) → IsOpen (J : Set (FinitePlaceGL n v)) →
        Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype)))
    {I : Type*} [Finite I] (generators : I → V)
    (hgen : Submodule.span ℂ (Set.range
        (fun gi : FinitePlaceGL n v × I => ρ gi.1 (generators gi.2))) = ⊤) :
    ∃ P : Polynomial ℂ, P.Monic ∧ Polynomial.aeval (finitePlaceMaximalJacquetShift v p a ρ) P = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, n = p + q := ⟨n - p, by omega⟩
  let G := FinitePlaceGL (p + q) v
  let S : Set G := ⋂ i : I, (ρ.stabilizer (generators i) : Set G)
  have hSo : IsOpen S := isOpen_iInter_of_finite fun i => hρ (generators i)
  have hS1 : (1 : G) ∈ S := Set.mem_iInter.mpr fun _ => Subgroup.one_mem _
  obtain ⟨r₀, hr₀, _, hsmall⟩ :=
    exists_finitePlacePrincipalCongruence_subset v (hSo.mem_nhds hS1)
  obtain ⟨ε, hε, hfactor⟩ := exists_maximalParabolic_positive_factorization v p q a ha
  let r := min r₀ (min ε 1)
  have hr : 0 < r := lt_min hr₀ (lt_min hε zero_lt_one)
  let J₀ := finitePlacePrincipalCongruence (n := p + q) v hr
  let J := J₀.toSubgroup
  let U := (maximalParabolicPattern (p + q) p).grp Fv
  let M := upperBorel (F := Fv) (p + q)
  have hJc : IsCompact (J : Set G) := finitePlacePrincipalCongruence_isCompact v hr
  have hJo : IsOpen (J : Set G) := J₀.isOpen
  let _ : Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype)) := hadm J hJc hJo
  have hJS : (J : Set G) ⊆ S := by
    intro g hg
    obtain ⟨hgK, hgr⟩ := (mem_finitePlacePrincipalCongruence v hr g).1 hg
    exact hsmall ((mem_finitePlacePrincipalCongruence v hr₀ g).2
      ⟨hgK, fun i j => (hgr i j).trans (min_le_left _ _)⟩)
  have hgenJ : Submodule.span ℂ (Set.range
      (fun a : U × M × ↥(Representation.invariants (ρ.comp J.subtype)) =>
        ρ (a.1.val * a.2.1.val) a.2.2.val)) = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, i⟩, rfl⟩
    obtain ⟨b, hb, k, hk, rfl⟩ := finitePlace_iwasawa (p + q) v g
    have hw : ρ k (generators i) ∈ Representation.invariants (ρ.comp J.subtype) := by
      intro j
      have hki := (finitePlaceIntegralSubgroup (p + q) v).inv_mem hk
      have hj : k⁻¹ * j.val * k ∈ J := by
        change k⁻¹ * j.val * k ∈ finitePlacePrincipalCongruence v hr
        simpa only [inv_inv] using finitePlacePrincipalCongruence_conj v hr hki j.property
      have hf : ρ (k⁻¹ * j.val * k) (generators i) = generators i :=
        Set.mem_iInter.mp (hJS hj) i
      change ρ j.val (ρ k (generators i)) = _
      rw [← Module.End.mul_apply, ← map_mul,
        show j.val * k = k * (k⁻¹ * j.val * k) from by simp [mul_assoc],
        map_mul, Module.End.mul_apply, hf]
    apply Submodule.subset_span
    refine ⟨⟨1, ⟨b, hb⟩, ⟨ρ k (generators i), hw⟩⟩, ?_⟩
    simp [map_mul, Module.End.mul_apply]
  exact jacquetShift_monic_of_generated ρ hρ U J M hJc (maximalParabolicDiagonal v p a)
    (diag_conj_mem_maximalParabolicRadical (fun i => if i.val < p then a else 1))
    (hfactor hr (min_le_right _ _)) (upperBorel_conj_mem_maximalParabolicRadical v)
    (maximalParabolicDiagonal_mul_borel_mod_radical v a) hgenJ


/-- A single polynomial depending only on the representation and root
works for every actual Whittaker vector and every torus path contracting
that root. Both signs of the standard character are allowed. -/
theorem exists_finitePlace_whittaker_root_recurrence {n : ℕ} (i : Fin n)
    (a : Fvˣ) (ha : ‖a.val‖ ≤ 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL (n + 1) v) V) (hρ : IsSmooth ρ)
    (hadm : ∀ (J : Subgroup (FinitePlaceGL (n + 1) v)),
      IsCompact (J : Set (FinitePlaceGL (n + 1) v)) →
        IsOpen (J : Set (FinitePlaceGL (n + 1) v)) →
          Module.Finite ℂ ↥(Representation.invariants (ρ.comp J.subtype)))
    {I : Type*} [Finite I] (generators : I → V)
    (hgen : Submodule.span ℂ (Set.range
        (fun gi : FinitePlaceGL (n + 1) v × I => ρ gi.1 (generators gi.2))) = ⊤) :
    ∃ P : Polynomial ℂ, P.Monic ∧
      ∀ {A : Type*} (L : Filter A) (d : A → Fin (n + 1) → Fvˣ),
        Filter.Tendsto (fun x => ‖(d x i.castSucc / d x i.succ).val‖) L (𝓝 (0 : ℝ)) →
        ∀ (ell : V →ₗ[ℂ] ℂ) (χ : Gn.N (n + 1) Fv →* ℂˣ),
          (∀ u, Whittaker.upperUnipotentWhittakerCharacter v (n + 1) u = 1 → χ u = 1) →
          (∀ (u : Gn.N (n + 1) Fv) (w : V), ell (ρ u.val w) = (χ u).val * ell w) →
          ∀ w : V, ∀ᶠ x in L,
            ell (ρ (Gn.diag (d x)) (Polynomial.aeval
              (ρ (maximalParabolicDiagonal v (i.val + 1) a)) P w)) = 0 := by
  obtain ⟨P, hP, hann⟩ := finitePlaceMaximalJacquetShift_monic v
    (show i.val + 1 ≤ n + 1 by omega) a ha ρ hρ hadm generators hgen
  refine ⟨P, hP, fun L d hd ell χ hχ hcov w => ?_⟩
  exact eventually_aeval_whittaker_eq_zero v L i d hd ρ ell χ hχ hcov
    (maximalParabolicDiagonal v (i.val + 1) a)
    (diag_conj_mem_maximalParabolicRadical (fun j => if j.val < i.val + 1 then a else 1))
    P hann w

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
