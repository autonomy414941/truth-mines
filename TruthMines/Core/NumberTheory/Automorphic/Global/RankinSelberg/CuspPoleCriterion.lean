/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.PeterssonResidue
public import TruthMines.Core.NumberTheory.Automorphic.Global.CompressedCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalAction

/-! # A pole detects genuine unitary equivalence of the cuspidal summands
The normalized orthogonal projection is a unitary equivariant map when two
irreducible summands are not orthogonal. Apply the analytic pole criterion to their
actual realization in the cuspidal Petersson space, not to preassigned labels.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace
open Set
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {G E F : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

/-- Topological irreducibility, expressed by the dense orbit span of each nonzero vector. -/
def HasDenseNonzeroOrbitSpan (ρ : G →* (E →L[ℂ] E)) : Prop :=
  ∀ x : E, x ≠ 0 → (Submodule.span ℂ (Set.range fun g => ρ g x)).topologicalClosure = ⊤

/-- Unitary equivalence means existence of an actual surjective linear isometry
intertwining every group element. -/
def HasUnitaryIntertwiner (ρ : G →* (E →L[ℂ] E)) (π : G →* (F →L[ℂ] F)) : Prop :=
  ∃ U : E ≃ₗᵢ[ℂ] F, ∀ g v, U (ρ g v) = π g (U v)

private theorem full_commutant_scalar [Nontrivial E] (ρ : G →* (E →L[ℂ] E))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (hir : ∀ x : E, x ≠ 0 → (Submodule.span ℂ (Set.range fun g => ρ g x)).topologicalClosure = ⊤)
    (A : E →L[ℂ] E) (hA : ∀ g x, A (ρ g x) = ρ g (A x)) :
    ∃ c : ℂ, ∀ x, A x = c • x := by
  let T : Submodule ℂ E := ⊤
  let : CompleteSpace T := (show IsClosed (T : Set E) from isClosed_univ).completeSpace_coe
  let : Nontrivial T := (Submodule.topEquiv : T ≃ₗ[ℂ] E).toEquiv.nontrivial
  let B := A.restrict (p := T) (q := T) (fun _ _ => Submodule.mem_top)
  have proj (v : E) : (T.orthogonalProjectionOnto v : E) = v := by
    exact congrArg Subtype.val (T.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨v,Submodule.mem_top⟩ : T))
  have hO (g : G) (v : T) : (orbitCompression ρ T g v : E) = ρ g v.val := proj _
  have hB : ∀ g, Commute B (orbitCompression ρ T g) := by
    intro g
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change A (orbitCompression ρ T g v : E) = (orbitCompression ρ T g (B v) : E)
    rw [hO,hO]
    exact hA _ _
  obtain ⟨c,hc⟩ := compressed_eq_scalar ρ hu T hir B hB
  refine ⟨c,fun x => ?_⟩
  have e := congrArg Subtype.val (DFunLike.congr_fun hc (⟨x,Submodule.mem_top⟩ : T))
  change (B ⟨x,Submodule.mem_top⟩ : E) = c • x
  simpa only [Algebra.algebraMap_eq_smul_one,smul_apply,
    one_apply_eq_self,Submodule.coe_smul_of_tower] using e

/-- A nonzero bounded intertwiner between irreducible unitary Hilbert representations
has a positive scalar multiple which is an onto unitary intertwiner. -/
theorem exists_unitary_intertwiner_of_nonzero_bounded [Nontrivial E]
    (ρ : G →* (E →L[ℂ] E)) (τ : G →* (F →L[ℂ] F))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) (hv : ∀ g, (τ g).adjoint = τ g⁻¹)
    (hρ : ∀ x : E, x ≠ 0 → (Submodule.span ℂ (Set.range fun g => ρ g x)).topologicalClosure = ⊤)
    (hτ : ∀ x : F, x ≠ 0 → (Submodule.span ℂ (Set.range fun g => τ g x)).topologicalClosure = ⊤)
    (A : E →L[ℂ] F) (hA : A ≠ 0) (hi : ∀ g, A.comp (ρ g) = (τ g).comp A) :
    ∃ U : E ≃ₗᵢ[ℂ] F, ∀ g x, U (ρ g x) = τ g (U x) := by
  have hi' (g : G) : A.adjoint.comp (τ g) = (ρ g).comp A.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint (hi g⁻¹)
    simpa only [ContinuousLinearMap.adjoint_comp,hu,hv,inv_inv] using h.symm
  have hcomm (g : G) (x : E) :
      (A.adjoint.comp A) (ρ g x) = ρ g ((A.adjoint.comp A) x) := by
    calc A.adjoint (A (ρ g x)) = A.adjoint (τ g (A x)) :=
          congrArg A.adjoint (DFunLike.congr_fun (hi g) x)
      _ = ρ g (A.adjoint (A x)) := DFunLike.congr_fun (hi' g) (A x)
  obtain ⟨c,hc⟩ := full_commutant_scalar ρ hu hρ _ hcomm
  have key (x : E) : ‖A x‖ ^ 2 = c.re * ‖x‖ ^ 2 := by
    rw [A.apply_norm_sq_eq_inner_adjoint_right,hc,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change Complex.re (c * ((‖x‖ : ℂ)^2)) = _
    rw [← Complex.ofReal_pow,Complex.mul_re]; simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  obtain ⟨x₀,hx₀⟩ : ∃ x, A x ≠ 0 := by
    by_contra! h; exact hA (ContinuousLinearMap.ext h)
  have hpos : 0 < c.re := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖x₀‖)
    linarith [key x₀, sq_pos_of_pos (norm_pos_iff.mpr hx₀)]
  let s := Real.sqrt c.re
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s^2 = c.re := Real.sq_sqrt hpos.le
  let U : E →ₗᵢ[ℂ] F := {
    toLinearMap := (s⁻¹ : ℂ) • A.toLinearMap
    norm_map' := fun x => by
      change ‖(s⁻¹ : ℂ) • A x‖ = ‖x‖
      rw [norm_smul, norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
      have he : ‖A x‖ = s*‖x‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg x))).mp
        rw [mul_pow,hs2]; exact key x
      rw [he,←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul] }
  have hU (g : G) (x : E) : U (ρ g x) = τ g (U x) := by
    change (s⁻¹ : ℂ) • A (ρ g x) = τ g ((s⁻¹ : ℂ) • A x)
    rw [map_smul]; exact congrArg _ (DFunLike.congr_fun (hi g) x)
  have hx : x₀ ≠ 0 := fun h => hx₀ (h ▸ map_zero A)
  have hxU : U x₀ ≠ 0 := fun h => hx (U.injective (h.trans U.map_zero.symm))
  have hr : Submodule.span ℂ (Set.range fun g => τ g (U x₀)) ≤ U.toLinearMap.range := by
    apply Submodule.span_le.mpr; rintro _ ⟨g,rfl⟩
    exact ⟨ρ g x₀,hU g x₀⟩
  have hcl : IsClosed (U.toLinearMap.range : Set F) := U.isometry.isClosedEmbedding.isClosed_range
  have htop := Submodule.topologicalClosure_minimal _ hr hcl
  rw [hτ _ hxU] at htop
  have sur : Function.Surjective U := LinearMap.range_eq_top.mp (top_unique htop)
  exact ⟨LinearIsometryEquiv.ofSurjective U sur,hU⟩

/-- Nonorthogonal irreducible constituents of one unitary realization are equivalent.
This is the representation-theoretic implication needed by the global residue criterion;
different nonorthogonal vectors themselves are not asserted to be equal. -/
theorem unitaryEquiv_of_nonorthogonal_constituents
    (ρ : G →* (E →L[ℂ] E)) (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (S T : ClosedSubmodule ℂ E) [Nontrivial S]
    (hS : ∀ g x, x ∈ S → ρ g x ∈ S) (hT : ∀ g x, x ∈ T → ρ g x ∈ T)
    (hirS : ∀ x : S, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g => closedAction ρ S hS g x)).topologicalClosure = ⊤)
    (hirT : ∀ x : T, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g => closedAction ρ T hT g x)).topologicalClosure = ⊤)
    {x : S} {y : T} (hn : inner ℂ (y : E) (x : E) ≠ 0) :
    ∃ U : S ≃ₗᵢ[ℂ] T, ∀ g v, U (closedAction ρ S hS g v) = closedAction ρ T hT g (U v) := by
  let : CompleteSpace T.toSubmodule := T.isClosed.completeSpace_coe
  let A := T.toSubmodule.orthogonalProjectionOnto.comp S.toSubmodule.subtypeL
  have hA : A ≠ 0 := by
    intro he
    have hv := DFunLike.congr_fun he x
    change T.toSubmodule.orthogonalProjectionOnto x.val = 0 at hv
    exact hn (by rw [← T.toSubmodule.inner_orthogonalProjectionOnto_eq_of_mem_left y x.val,
      hv,inner_zero_right])
  have emb (g : G) : T.toSubmodule.subtypeL.comp (closedAction ρ T hT g) =
      (ρ g).comp T.toSubmodule.subtypeL := rfl
  have proj (g : G) : T.toSubmodule.orthogonalProjectionOnto.comp (ρ g) =
      (closedAction ρ T hT g).comp T.toSubmodule.orthogonalProjectionOnto := by
    have he := congrArg ContinuousLinearMap.adjoint (emb g⁻¹)
    simpa only [ContinuousLinearMap.adjoint_comp,T.toSubmodule.adjoint_subtypeL,hu,
      closedAction_unitary ρ T hT hu,inv_inv] using he.symm
  apply exists_unitary_intertwiner_of_nonzero_bounded _ _
    (closedAction_unitary ρ S hS hu) (closedAction_unitary ρ T hT hu) hirS hirT A hA
  intro g
  apply ContinuousLinearMap.ext
  intro z
  exact DFunLike.congr_fun (proj g) z.val

open NumberField _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic

/-- A pole of the actual integral pairing detects equivalence of the true irreducible
cuspidal summands containing the two Petersson vectors. Unlike an abstract residue
assumption, the premise concerns the actual meromorphic integral. -/
theorem cuspPair_not_analytic_implies_equivalent
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 0 < n)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ →* Circle)
    (S T : ClosedSubmodule ℂ (cuspHilbert μ)) [Nontrivial S]
    (hS : ∀ g v, v ∈ S → cuspHilbertAction μ hn χ g v ∈ S)
    (hT : ∀ g v, v ∈ T → cuspHilbertAction μ hn χ g v ∈ T)
    (hIrS : HasDenseNonzeroOrbitSpan (G := AdelicGL n K) (E := ↥S) (closedAction (cuspHilbertAction μ hn χ) S hS))
    (hIrT : HasDenseNonzeroOrbitSpan (G := AdelicGL n K) (E := ↥T) (closedAction (cuspHilbertAction μ hn χ) T hT))
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (f h : squareIntegrableCusp μ)
    (hf : HasQuotientHeightMoments μ f.val.val) (hh : HasQuotientHeightMoments μ h.val.val)
    (x : S) (y : T) (hx : x.val.val = cuspToL2 μ f) (hy : y.val.val = cuspToL2 μ h)
    {s : ℂ} (hPole : ¬ AnalyticAt ℂ (globalRankinSelberg Φ ω
      (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)) s) :
    ω = 1 ∧ (s = 0 ∨ s = 1) ∧
      HasUnitaryIntertwiner (G := AdelicGL n K) (E := ↥S) (F := ↥T)
        (closedAction (cuspHilbertAction μ hn χ) S hS)
        (closedAction (cuspHilbertAction μ hn χ) T hT) := by
  have hloc : ¬ (ω = 1 → s ≠ 0 ∧ s ≠ 1) := fun he => hPole
    (analyticAt_globalRankinSelberg hn hΦ ω _ _ he)
  by_cases hω : ω = 1
  · subst ω
    have hp : s = 0 ∨ s = 1 := by by_contra! hs; exact hloc (fun _ => hs)
    refine ⟨rfl,hp,?_⟩
    apply unitaryEquiv_of_nonorthogonal_constituents (cuspHilbertAction μ hn χ)
      (cuspHilbertAction_unitary μ hn χ) S T hS hT hIrS hIrT (x := x) (y := y)
    change inner ℂ y.val.val x.val.val ≠ 0
    rw [hx,hy]
    exact fun he => hPole (cuspPair_entire_of_orthogonal hn hΦ f h hf hh he s)
  · exact (hloc (fun he => (hω he).elim)).elim

end TruthMines.Core.NumberTheory.Automorphic.Global
