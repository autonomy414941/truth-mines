module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarGNS.States

/-!
# The Gelfand–Naimark–Segal (GNS) representation theorem

This module completes Mathlib's GNS construction (`PositiveLinearMap.PreGNS`,
`PositiveLinearMap.GNS`, `PositiveLinearMap.leftMulMapPreGNS`,
`PositiveLinearMap.gnsNonUnitalStarAlgHom`, and `PositiveLinearMap.gnsStarAlgHom`) on a unital
C*-algebra `A` with a positive linear functional `f : A →ₚ[ℂ] ℂ`:

- The left kernel `leftKernel f = {a : A | f (star a * a) = 0}`, its left-ideal property,
  its Cauchy–Schwarz characterization, and the isometric dense embedding of `A ⧸ leftKernel f`
  into `f.GNS`.
- The cyclic vector `gnsCyclicVector f`, the vector-state identity
  `⟪gnsCyclicVector f, f.gnsStarAlgHom a (gnsCyclicVector f)⟫_ℂ = f a`, and the norm identity
  `‖gnsCyclicVector f‖ ^ 2 = (f 1).re` (unit norm when `IsState f`).
- Contractivity `‖f.gnsNonUnitalStarAlgHom a‖ ≤ ‖a‖` and `‖f.gnsStarAlgHom a‖ ≤ ‖a‖`, and
  continuity of `f.gnsStarAlgHom`.
- Cyclicity of `gnsCyclicVector f` (`IsCyclicRep`) and the packaged GNS representation theorem
  `exists_gns_representation`.
- Uniqueness up to unitary equivalence of cyclic GNS representations (`gnsIntertwiningEquiv`,
  `gnsIntertwining_unique`, and `gns_unitary_equiv_of_cyclic`).

## References

* I. M. Gelfand and M. A. Naimark, *On the imbedding of normed rings into the ring of operators in
  Hilbert space*, Mat. Sb. 12 (1943), 197–213.
* I. E. Segal, *Irreducible representations of operator algebras*, Bull. AMS 53 (1947), 73–88.
* M. Takesaki, *Theory of Operator Algebras I*, Theorem I.9.14.
* J. Dixmier, *C*-Algebras*, Theorem 2.4.4.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap UniformSpace Completion
open scoped ComplexOrder InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras

section NonUnitalContractivity

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Contractivity of Mathlib's non-unital GNS representation:
`‖f.gnsNonUnitalStarAlgHom a‖ ≤ ‖a‖`. -/
theorem norm_gnsNonUnitalStarAlgHom_le (f : A →ₚ[ℂ] ℂ) (a : A) :
    ‖f.gnsNonUnitalStarAlgHom a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x => ?_
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_le (f.gnsNonUnitalStarAlgHom a).continuous.norm
      (continuous_const.mul continuous_norm)
  | ih x =>
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, Completion.norm_coe,
      Completion.norm_coe]
    have h := (f.leftMulMapPreGNS a).le_opNorm x
    have hbound : ‖f.leftMulMapPreGNS a‖ ≤ ‖a‖ :=
      LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _
    exact h.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg x))

end NonUnitalContractivity

section UnitalGNS

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The **left kernel** (GNS null ideal) `{a : A | f (star a * a) = 0}` of a positive linear
functional `f : A →ₚ[ℂ] ℂ`, bundled as a `ℂ`-submodule of `A`. -/
def leftKernel (f : A →ₚ[ℂ] ℂ) : Submodule ℂ A where
  carrier := {a : A | f (star a * a) = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    have hcs := norm_map_star_mul_sq_le_re f a b
    have hcs' := norm_map_star_mul_sq_le_re f b a
    have ha' : f (star a * a) = 0 := ha
    have hb' : f (star b * b) = 0 := hb
    have ha0 : (f (star a * a)).re = 0 := by rw [ha']; rfl
    have hb0 : (f (star b * b)).re = 0 := by rw [hb']; rfl
    rw [ha0, zero_mul] at hcs
    rw [hb0, zero_mul] at hcs'
    have hab : f (star a * b) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (f (star a * b))])
    have hba : f (star b * a) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (f (star b * a))])
    change f (star (a + b) * (a + b)) = 0
    simp [star_add, add_mul, mul_add, hab, hba, ha', hb']
  smul_mem' c {a} ha := by
    have ha' : f (star a * a) = 0 := ha
    change f (star (c • a) * (c • a)) = 0
    simp [star_smul, ha']

theorem mem_leftKernel_iff (f : A →ₚ[ℂ] ℂ) {a : A} :
    a ∈ leftKernel f ↔ f (star a * a) = 0 := Iff.rfl

/-- Cauchy–Schwarz characterization of the left kernel. -/
theorem mem_leftKernel_iff_forall_mul_eq_zero (f : A →ₚ[ℂ] ℂ) {x : A} :
    x ∈ leftKernel f ↔ ∀ a : A, f (star a * x) = 0 := by
  constructor
  · intro hx a
    have hcs := norm_map_star_mul_sq_le_re f a x
    have hx0 : (f (star x * x)).re = 0 := by rw [(mem_leftKernel_iff f).mp hx]; rfl
    rw [hx0, mul_zero] at hcs
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f (star a * x))])
  · intro h
    exact h x

/-- The left kernel is a left ideal of `A`. -/
theorem mul_mem_leftKernel (f : A →ₚ[ℂ] ℂ) (a : A) {x : A} (hx : x ∈ leftKernel f) :
    a * x ∈ leftKernel f := by
  rw [mem_leftKernel_iff_forall_mul_eq_zero] at hx ⊢
  intro b
  rw [← mul_assoc, show star b * a = star (star a * b) by simp]
  exact hx (star a * b)

/-- The `PreGNS` seminorm vanishes at `f.toPreGNS x` if and only if `x ∈ leftKernel f`. -/
theorem norm_toPreGNS_eq_zero_iff (f : A →ₚ[ℂ] ℂ) (x : A) :
    ‖f.toPreGNS x‖ = 0 ↔ x ∈ leftKernel f := by
  rw [← sq_eq_zero_iff, ← Complex.ofReal_eq_zero, Complex.ofReal_pow,
    PositiveLinearMap.preGNS_norm_sq, PositiveLinearMap.ofPreGNS_toPreGNS, mem_leftKernel_iff]

/-- The image of `x` in the GNS Hilbert space vanishes if and only if `x ∈ leftKernel f`. -/
theorem coe_toPreGNS_eq_zero_iff (f : A →ₚ[ℂ] ℂ) (x : A) :
    ((f.toPreGNS x : f.PreGNS) : f.GNS) = 0 ↔ x ∈ leftKernel f := by
  rw [← norm_eq_zero, Completion.norm_coe, norm_toPreGNS_eq_zero_iff]

/-- The natural linear map from the quotient `A ⧸ leftKernel f` into `f.GNS`. -/
def gnsQuotientMap (f : A →ₚ[ℂ] ℂ) : (A ⧸ leftKernel f) →ₗ[ℂ] f.GNS :=
  (leftKernel f).liftQ
    ((Completion.toComplL : f.PreGNS →L[ℂ] f.GNS).toLinearMap.comp f.toPreGNS.toLinearMap)
    (fun x hx => (coe_toPreGNS_eq_zero_iff f x).mpr hx)

@[simp]
theorem gnsQuotientMap_mk (f : A →ₚ[ℂ] ℂ) (x : A) :
    gnsQuotientMap f (Submodule.Quotient.mk x) = ((f.toPreGNS x : f.PreGNS) : f.GNS) := rfl

/-- The quotient map `A ⧸ leftKernel f → f.GNS` is injective. -/
theorem gnsQuotientMap_injective (f : A →ₚ[ℂ] ℂ) : Function.Injective (gnsQuotientMap f) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [gnsQuotientMap_mk, coe_toPreGNS_eq_zero_iff] at hq
    exact (Submodule.Quotient.mk_eq_zero (leftKernel f)).mpr hq

/-- The quotient map `A ⧸ leftKernel f → f.GNS` has dense range. -/
theorem denseRange_gnsQuotientMap (f : A →ₚ[ℂ] ℂ) : DenseRange (gnsQuotientMap f) := by
  have heq : Set.range (gnsQuotientMap f) = Set.range ((↑) : f.PreGNS → f.GNS) := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Submodule.Quotient.induction_on with
      | H x => exact ⟨f.toPreGNS x, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk (f.ofPreGNS y), by simp⟩
  rw [DenseRange, heq]
  exact Completion.denseRange_coe

/-- The quotient pre-Hilbert inner product on `A ⧸ leftKernel f` induced by `f`. -/
def gnsQuotientInner (f : A →ₚ[ℂ] ℂ) (q r : A ⧸ leftKernel f) : ℂ :=
  ⟪gnsQuotientMap f q, gnsQuotientMap f r⟫_ℂ

@[simp]
theorem gnsQuotientInner_mk (f : A →ₚ[ℂ] ℂ) (x y : A) :
    gnsQuotientInner f (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      f (star x * y) := by
  simp [gnsQuotientInner, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]

/-- The GNS cyclic vector `ξ_f = [1]` in `f.GNS`. -/
def gnsCyclicVector (f : A →ₚ[ℂ] ℂ) : f.GNS :=
  ((f.toPreGNS (1 : A) : f.PreGNS) : f.GNS)

@[simp]
theorem gnsStarAlgHom_apply_cyclicVector (f : A →ₚ[ℂ] ℂ) (a : A) :
    f.gnsStarAlgHom a (gnsCyclicVector f) = ((f.toPreGNS a : f.PreGNS) : f.GNS) := by
  simp [gnsCyclicVector, PositiveLinearMap.gnsStarAlgHom_apply,
    PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
    PositiveLinearMap.leftMulMapPreGNS_apply]

/-- **Vector-state identity**: `⟪ξ_f, π_f(a) ξ_f⟫_ℂ = f a`. -/
theorem inner_gnsStarAlgHom_cyclicVector (f : A →ₚ[ℂ] ℂ) (a : A) :
    ⟪gnsCyclicVector f, f.gnsStarAlgHom a (gnsCyclicVector f)⟫_ℂ = f a := by
  simp [gnsCyclicVector, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]

/-- Squared norm of the cyclic vector equals `(f 1).re`. -/
theorem norm_gnsCyclicVector_sq (f : A →ₚ[ℂ] ℂ) :
    ‖gnsCyclicVector f‖ ^ 2 = (f 1).re := by
  have h := inner_gnsStarAlgHom_cyclicVector f 1
  rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
  have hr := congr_arg Complex.re h
  norm_cast at hr

/-- For a state `f`, the cyclic vector `ξ_f` has unit norm. -/
theorem norm_gnsCyclicVector_eq_one {f : A →ₚ[ℂ] ℂ} (hf : IsState f) :
    ‖gnsCyclicVector f‖ = 1 := by
  have h := norm_gnsCyclicVector_sq f
  rw [hf.map_one, Complex.one_re] at h
  nlinarith [norm_nonneg (gnsCyclicVector f)]

/-- Contractivity of the unital GNS representation: `‖f.gnsStarAlgHom a‖ ≤ ‖a‖`. -/
theorem norm_gnsStarAlgHom_le (f : A →ₚ[ℂ] ℂ) (a : A) :
    ‖f.gnsStarAlgHom a‖ ≤ ‖a‖ :=
  norm_gnsNonUnitalStarAlgHom_le f a

/-- The unital GNS representation bundled as a continuous linear map. -/
def gnsStarAlgHomCLM (f : A →ₚ[ℂ] ℂ) : A →L[ℂ] (f.GNS →L[ℂ] f.GNS) :=
  LinearMap.mkContinuous
    { toFun := f.gnsStarAlgHom
      map_add' := map_add f.gnsStarAlgHom
      map_smul' := map_smul f.gnsStarAlgHom }
    1 fun a => by simpa using norm_gnsStarAlgHom_le f a

@[simp]
theorem gnsStarAlgHomCLM_apply (f : A →ₚ[ℂ] ℂ) (a : A) :
    gnsStarAlgHomCLM f a = f.gnsStarAlgHom a := rfl

theorem gnsStarAlgHom_continuous (f : A →ₚ[ℂ] ℂ) : Continuous f.gnsStarAlgHom :=
  (gnsStarAlgHomCLM f).continuous

/-- A vector `ξ : H` is **cyclic** for a unital `*`-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`
if the orbit `{π a ξ | a : A}` is dense in `H`. -/
def IsCyclicRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Prop :=
  Dense (Set.range fun a : A => π a ξ)

/-- The orbit of `gnsCyclicVector f` under `f.gnsStarAlgHom` is dense in `f.GNS`. -/
theorem isCyclicRep_gns (f : A →ₚ[ℂ] ℂ) :
    IsCyclicRep f.gnsStarAlgHom (gnsCyclicVector f) := by
  have hrange : Set.range (fun a : A => f.gnsStarAlgHom a (gnsCyclicVector f)) =
      Set.range ((↑) : f.PreGNS → f.GNS) := by
    ext z
    simp only [Set.mem_range, gnsStarAlgHom_apply_cyclicVector]
    exact ⟨fun ⟨a, ha⟩ => ⟨f.toPreGNS a, ha⟩, fun ⟨y, hy⟩ => ⟨f.ofPreGNS y, by simpa using hy⟩⟩
  rw [IsCyclicRep, hrange]
  exact Completion.denseRange_coe

/-- Closed linear span of the GNS orbit equals `⊤`. -/
theorem topologicalClosure_gnsOrbit_eq_top (f : A →ₚ[ℂ] ℂ) :
    (Submodule.span ℂ (Set.range fun a : A => f.gnsStarAlgHom a (gnsCyclicVector f))).topologicalClosure = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  change x ∈ closure (Submodule.span ℂ (Set.range fun a : A => f.gnsStarAlgHom a (gnsCyclicVector f)) : Set f.GNS)
  exact (isCyclicRep_gns f).mono Submodule.subset_span x

/-- **GNS Representation Theorem**: every positive linear functional `f : A →ₚ[ℂ] ℂ` on a unital
C*-algebra `A` is implemented as the vector state `a ↦ ⟪ξ, π a ξ⟫_ℂ` of a contractive cyclic
unital `*`-representation `π : A →⋆ₐ[ℂ] (f.GNS →L[ℂ] f.GNS)` with `‖ξ‖ ^ 2 = (f 1).re` (and
`‖ξ‖ = 1` when `f` is a state). -/
theorem exists_gns_representation (f : A →ₚ[ℂ] ℂ) :
    ∃ (π : A →⋆ₐ[ℂ] (f.GNS →L[ℂ] f.GNS)) (ξ : f.GNS),
      IsCyclicRep π ξ ∧
      (∀ a : A, ⟪ξ, π a ξ⟫_ℂ = f a) ∧
      (∀ a : A, ‖π a‖ ≤ ‖a‖) ∧
      ‖ξ‖ ^ 2 = (f 1).re :=
  ⟨f.gnsStarAlgHom, gnsCyclicVector f, isCyclicRep_gns f,
    inner_gnsStarAlgHom_cyclicVector f, norm_gnsStarAlgHom_le f, norm_gnsCyclicVector_sq f⟩

def gnsIntertwiningPre (f : A →ₚ[ℂ] ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hvec : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = f a) : f.PreGNS →ₗᵢ[ℂ] H where
  toFun x := π (f.ofPreGNS x) ξ
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj,
      Complex.ofReal_pow, Complex.ofReal_pow]
    have hlhs : ((‖π (f.ofPreGNS x) ξ‖ : ℂ) ^ 2) =
        ⟪π (f.ofPreGNS x) ξ, π (f.ofPreGNS x) ξ⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    have hrhs : ((‖x‖ : ℂ) ^ 2) = f (star (f.ofPreGNS x) * f.ofPreGNS x) := by
      simpa [Complex.ofReal_pow] using PositiveLinearMap.preGNS_norm_sq f x
    change ((‖π (f.ofPreGNS x) ξ‖ : ℂ) ^ 2) = ↑‖x‖ ^ 2
    rw [hlhs, hrhs, ← hvec]
    rw [map_mul, show ∀ S T : H →L[ℂ] H, (S * T) ξ = S (T ξ) from fun _ _ => rfl,
      map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

def gnsIntertwiningIso (f : A →ₚ[ℂ] ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hvec : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = f a) : f.GNS →ₗᵢ[ℂ] H where
  toLinearMap := (gnsIntertwiningPre f π ξ hvec).toContinuousLinearMap.fromCompletion.toLinearMap
  norm_map' z := by
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (gnsIntertwiningPre f π ξ hvec).toContinuousLinearMap.fromCompletion.continuous.norm
        continuous_norm
    | ih x =>
      change ‖(gnsIntertwiningPre f π ξ hvec).toContinuousLinearMap.fromCompletion (x : f.GNS)‖ =
        ‖(x : f.GNS)‖
      rw [ContinuousLinearMap.fromCompletion_apply_coe, Completion.norm_coe]
      exact (gnsIntertwiningPre f π ξ hvec).norm_map x

/-- Construct the unitary intertwining operator `U : f.GNS ≃ₗᵢ[ℂ] H` from the canonical GNS
representation to any cyclic `*`-representation `(H, π, ξ)` implementing `f`. -/
def gnsIntertwiningEquiv (f : A →ₚ[ℂ] ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hcyc : IsCyclicRep π ξ) (hvec : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = f a) :
    f.GNS ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (gnsIntertwiningIso f π ξ hvec) <| by
    let U_iso := gnsIntertwiningIso f π ξ hvec
    have hcl : IsClosed (Set.range U_iso) := U_iso.isometry.isClosedEmbedding.isClosed_range
    have hsub : Set.range (fun a : A => π a ξ) ⊆ Set.range U_iso := by
      rintro _ ⟨a, rfl⟩
      refine ⟨((f.toPreGNS a : f.PreGNS) : f.GNS), ?_⟩
      change (gnsIntertwiningPre f π ξ hvec).toContinuousLinearMap.fromCompletion
        ((f.toPreGNS a : f.PreGNS) : f.GNS) = π a ξ
      rw [ContinuousLinearMap.fromCompletion_apply_coe]
      rfl
    intro y
    exact hcl.closure_subset_iff.mpr hsub (hcyc y)

@[simp]
theorem gnsIntertwiningEquiv_apply_coe (f : A →ₚ[ℂ] ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hcyc : IsCyclicRep π ξ) (hvec : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = f a) (x : A) :
    gnsIntertwiningEquiv f π ξ hcyc hvec ((f.toPreGNS x : f.PreGNS) : f.GNS) = π x ξ := by
  change (gnsIntertwiningPre f π ξ hvec).toContinuousLinearMap.fromCompletion
      ((f.toPreGNS x : f.PreGNS) : f.GNS) = π x ξ
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

@[simp]
theorem gnsIntertwiningEquiv_cyclicVector (f : A →ₚ[ℂ] ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hcyc : IsCyclicRep π ξ) (hvec : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = f a) :
    gnsIntertwiningEquiv f π ξ hcyc hvec (gnsCyclicVector f) = ξ := by
  simp [gnsCyclicVector]

/-- The unitary operator `gnsIntertwiningEquiv` intertwines `f.gnsStarAlgHom` and `π`. -/
theorem gnsIntertwiningEquiv_intertwines (f : A →ₚ[ℂ] ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hcyc : IsCyclicRep π ξ) (hvec : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = f a) (a : A) (z : f.GNS) :
    gnsIntertwiningEquiv f π ξ hcyc hvec (f.gnsStarAlgHom a z) =
      π a (gnsIntertwiningEquiv f π ξ hcyc hvec z) := by
  let U := gnsIntertwiningEquiv f π ξ hcyc hvec
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (U.continuous.comp (f.gnsStarAlgHom a).continuous)
      ((π a).continuous.comp U.continuous)
  | ih x =>
    have hx := gnsIntertwiningEquiv_apply_coe f π ξ hcyc hvec (f.ofPreGNS x)
    have hax := gnsIntertwiningEquiv_apply_coe f π ξ hcyc hvec (a * f.ofPreGNS x)
    have hfx : f.gnsStarAlgHom a (x : f.GNS) = ((f.toPreGNS (a * f.ofPreGNS x) : f.PreGNS) : f.GNS) := by
      simp [PositiveLinearMap.gnsStarAlgHom_apply,
        PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
        PositiveLinearMap.leftMulMapPreGNS_apply]
    change U (f.gnsStarAlgHom a (x : f.GNS)) = π a (U (x : f.GNS))
    rw [hfx, hax, show (x : f.GNS) = ((f.toPreGNS (f.ofPreGNS x) : f.PreGNS) : f.GNS) by simp, hx,
      map_mul]; rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- Uniqueness of the intertwining operator between cyclic GNS representations. -/
theorem gnsIntertwining_unique {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ξ₁ : H₁) (hcyc₁ : IsCyclicRep π₁ ξ₁)
    (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (ξ₂ : H₂)
    {U V : H₁ ≃ₗᵢ[ℂ] H₂}
    (hUξ : U ξ₁ = ξ₂) (hUint : ∀ a x, U (π₁ a x) = π₂ a (U x))
    (hVξ : V ξ₁ = ξ₂) (hVint : ∀ a x, V (π₁ a x) = π₂ a (V x)) :
    U = V := by
  ext z
  have hcl : IsClosed {w : H₁ | U w = V w} := isClosed_eq U.continuous V.continuous
  have hsub : Set.range (fun a : A => π₁ a ξ₁) ⊆ {w : H₁ | U w = V w} := by
    rintro _ ⟨a, rfl⟩
    change U (π₁ a ξ₁) = V (π₁ a ξ₁)
    rw [hUint, hVint, hUξ, hVξ]
  exact hcl.closure_subset_iff.mpr hsub (hcyc₁ z)

/-- **Unitary equivalence of cyclic GNS representations**: any two cyclic unital
`*`-representations `(H₁, π₁, ξ₁)` and `(H₂, π₂, ξ₂)` implementing the same positive linear
functional `f : A →ₚ[ℂ] ℂ` are uniquely unitarily equivalent via an intertwiner taking `ξ₁` to
`ξ₂`. -/
theorem gns_unitary_equiv_of_cyclic (f : A →ₚ[ℂ] ℂ)
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ξ₁ : H₁)
    (hcyc₁ : IsCyclicRep π₁ ξ₁) (hvec₁ : ∀ a : A, ⟪ξ₁, π₁ a ξ₁⟫_ℂ = f a)
    (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (ξ₂ : H₂)
    (hcyc₂ : IsCyclicRep π₂ ξ₂) (hvec₂ : ∀ a : A, ⟪ξ₂, π₂ a ξ₂⟫_ℂ = f a) :
    ∃! U : H₁ ≃ₗᵢ[ℂ] H₂,
      U ξ₁ = ξ₂ ∧ ∀ (a : A) (x : H₁), U (π₁ a x) = π₂ a (U x) := by
  let U₁ := gnsIntertwiningEquiv f π₁ ξ₁ hcyc₁ hvec₁
  let U₂ := gnsIntertwiningEquiv f π₂ ξ₂ hcyc₂ hvec₂
  let U : H₁ ≃ₗᵢ[ℂ] H₂ := U₁.symm.trans U₂
  have hUξ : U ξ₁ = ξ₂ := by
    simp only [U, LinearIsometryEquiv.trans_apply]
    have h1 : U₁.symm ξ₁ = gnsCyclicVector f := by
      rw [← gnsIntertwiningEquiv_cyclicVector f π₁ ξ₁ hcyc₁ hvec₁,
        LinearIsometryEquiv.symm_apply_apply]
    rw [h1, gnsIntertwiningEquiv_cyclicVector]
  have hUint : ∀ (a : A) (x : H₁), U (π₁ a x) = π₂ a (U x) := by
    intro a x
    simp only [U, LinearIsometryEquiv.trans_apply]
    have h1 : U₁.symm (π₁ a x) = f.gnsStarAlgHom a (U₁.symm x) := by
      apply U₁.injective
      rw [LinearIsometryEquiv.apply_symm_apply, gnsIntertwiningEquiv_intertwines,
        LinearIsometryEquiv.apply_symm_apply]
    rw [h1, gnsIntertwiningEquiv_intertwines]
  refine ⟨U, ⟨hUξ, hUint⟩, ?_⟩
  rintro V ⟨hVξ, hVint⟩
  exact gnsIntertwining_unique π₁ ξ₁ hcyc₁ π₂ ξ₂ hVξ hVint hUξ hUint

end UnitalGNS

end TruthMines.Core.OperatorTheory.OperatorAlgebras
