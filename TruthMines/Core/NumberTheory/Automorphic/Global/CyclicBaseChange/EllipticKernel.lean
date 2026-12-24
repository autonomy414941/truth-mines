/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.NormOneCompact
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticCyclicVector
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.NormOneGalois
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.VectorHaar
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Regular elliptic twisted kernel compactness

The determinant-module-one compact-test form of the compactness argument
underlying Arthur--Clozel, Chapter I, Section 2, Lemma 2.6 (p. 15).
The regular elliptic condition is irreducibility of the rational norm
characteristic polynomial over the base field. It excludes central and
other nonregular classes, for which the uniform compactness assertion
need not hold. This package uses the actual norm-one group and compactly
supported tests; the general central-character trace formula is separate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

section
open Matrix Polynomial Module Function NumberField Set Topology _root_.MeasureTheory
open scoped Classical ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic.Global

variable {F E : Type*} [Field F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] [IsGalois F E]
variable (σ : Gal(E/F)) (n : ℕ)
local notation "V" => Fin n → Adele E
local notation "G" => normOneGL n E
local notation "B" => GeneralLinearGroup (Fin n) E
local notation "ι" => rationalNormOneGL n E
local notation "Γ" => MonoidHom.range (rationalNormOneGL n E)
local notation "Q" => normOneAutomorphicQuotient n E
local notation "α" => galNormOne σ n

/-- Genuine adelic version of the matrix semilinear action. -/
def adelicSemi (a : G) (x : V) : V :=
  a.val.val *ᵥ (fun i => Adele.galRingAut σ (x i))

omit [FiniteDimensional F E] [IsGalois F E] in
private theorem continuous_adelicSemi :
    Continuous (fun p : G × V => adelicSemi σ n p.1 p.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : G × V => ∑ j,
    p.1.val.val i j * Adele.galRingAut σ (p.2 j))
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul
  · have hm : Continuous (fun p : G × V => p.1.val.val) :=
      (show Continuous (fun g : AdelicGL n E => g.val) from Units.continuous_val).comp
        (continuous_subtype_val.comp continuous_fst)
    exact (continuous_apply j).comp ((continuous_apply i).comp hm)
  · exact (Adele.continuous_mapRing σ.toRingHom).comp ((continuous_apply j).comp continuous_snd)

omit [FiniteDimensional F E] [IsGalois F E] in
private theorem diagVec_semi (a : B) (x : Fin n → E) :
    diagVec (Fin n) E (semilinearEnd σ n a x) =
      adelicSemi σ n (ι a) (diagVec (Fin n) E x) := by
  change (algebraMap E (Adele E)) ∘ (a.val *ᵥ (fun j => σ (x j))) = _
  funext i
  change algebraMap E (Adele E) ((a.val *ᵥ (fun j => σ (x j))) i) = _
  rw [RingHom.map_mulVec]
  apply congrArg (fun z : V => z i)
  apply congrArg₂ Matrix.mulVec
  · ext k l
    rfl
  · funext k
    exact (Adele.mapRing_algebraMap σ.toRingHom (x k)).symm

omit [FiniteDimensional F E] [IsGalois F E] in
/-- The exact semilinear intertwining identity along a twisted
conjugation, in the actual matrix and adele rings. -/
private theorem equivariance (g : G) (a : B) (x : V) :
    (vectorEquiv n g.val).symm (adelicSemi σ n (ι a) x) =
      adelicSemi σ n (g⁻¹ * ι a * α g) ((vectorEquiv n g.val).symm x) := by
  have hσ (h : G) (z : V) :
      (fun i => Adele.galRingAut σ ((h.val.val *ᵥ z) i)) =
        (α h).val.val *ᵥ (fun i => Adele.galRingAut σ (z i)) := by
    funext i
    change (Adele.galRingAut σ).toRingHom ((h.val.val *ᵥ z) i) = _
    rw [RingHom.map_mulVec]
    rfl
  simp only [vectorEquiv_symm_apply]
  change (g⁻¹ : G).val.val *ᵥ ((ι a).val.val *ᵥ _) =
    ((g⁻¹ * ι a * α g : G).val.val) *ᵥ
      (fun i => Adele.galRingAut σ (((g⁻¹ : G).val.val *ᵥ x) i))
  rw [hσ]
  simp only [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, map_inv]
  have h : (α g).val.val * (↑(α g)⁻¹ : AdelicGL n E).val = 1 := (α g).val.mul_inv
  rw [Matrix.mulVec_mulVec _ (α g).val.val (↑(α g)⁻¹ : AdelicGL n E).val, h, Matrix.one_mulVec]

omit [FiniteDimensional F E] [IsGalois F E] in
private theorem equivariance_iterates (g : G) (a : B) (x : Fin n → E) (j : ℕ) :
    (vectorEquiv n g.val).symm
      (diagVec (Fin n) E ((semilinearEnd σ n a : _ → _)^[j] x)) =
    (adelicSemi σ n (g⁻¹ * ι a * α g))^[j]
      ((vectorEquiv n g.val).symm (diagVec (Fin n) E x)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      diagVec_semi, equivariance, ih]

private def iterBox (D : Set G) (C : Set V) : ℕ → Set V
  | 0 => C
  | j+1 => (fun p : G × V => adelicSemi σ n p.1 p.2) '' (D ×ˢ iterBox D C j)

omit [FiniteDimensional F E] [IsGalois F E] in
private theorem iterBox_compact {D : Set G} (hD : IsCompact D) {C : Set V}
    (hC : IsCompact C) (j : ℕ) :
    IsCompact (iterBox σ n D C j) := by
  induction j with
  | zero => exact hC
  | succ j hj => exact (hD.prod hj).image (continuous_adelicSemi σ n)

omit [FiniteDimensional F E] [IsGalois F E] in
private theorem iterate_mem_iterBox {D : Set G} {C : Set V} (a : G)
    (ha : a ∈ D) (x : V) (hx : x ∈ C) (j : ℕ) :
    (adelicSemi σ n a)^[j] x ∈ iterBox σ n D C j := by
  induction j with
  | zero => exact hx
  | succ j hj => exact ⟨(a,(adelicSemi σ n a)^[j] x),⟨ha,hj⟩,
      (Function.iterate_succ_apply' _ _ _).symm⟩

/-- Compactness of the support of all rational elliptic twists, uniformly
over all rational matrices with a regular elliptic norm class. The
actual determinant-module-one group preserves the additive vector Haar. -/
theorem regularElliptic_normOne_support_compact (hσ : Subgroup.zpowers σ = ⊤)
    (hn : 0 < n) {D : Set G} (hD : IsCompact D) :
    ∃ L : Set Q, IsCompact L ∧ ∀ (a : B), regularEllipticNorm σ n hσ a →
      ∀ g : G, g⁻¹ * ι a * α g ∈ D → inverseCoset Γ g ∈ L := by
  obtain ⟨C,hC,hCshort⟩ := exists_shortVector (K:=E) n hn
  let H (j : Fin n) := iterBox σ n D C j.val
  let M : Set (Matrix (Fin n) (Fin n) (Adele E)) := Matrix.transpose '' univ.pi H
  have hM : IsCompact M := (isCompact_univ_pi (fun j : Fin n => iterBox_compact σ n hD hC j.val)).image
    continuous_id.matrix_transpose
  let X : Set (AdelicGL n E) := {g | g.val ∈ M ∧ determinantModulus n E g = 1}
  have hX : IsCompact X := isCompact_normOne_entries n hM
  let X₁ : Set G := Subtype.val ⁻¹' X
  have hX₁ : IsCompact X₁ :=
    (isClosed_normOneGL (K:=E) n).isClosedEmbedding_subtypeVal.isCompact_preimage hX
  let L : Set Q := inverseCoset Γ '' X₁⁻¹
  refine ⟨L,hX₁.inv.image ((continuous_inverseCoset Γ)),?_⟩
  intro a ha g hg
  obtain ⟨x,hx,hxC⟩ := hCshort g.val (map_vectorEquiv_normOne n g)
  obtain ⟨b,hb⟩ := exists_cyclic_matrix σ n hσ a ha x hx
  let z : G := g⁻¹ * ι b
  have hz (j : Fin n) : z.val.val.col j ∈ H j := by
    have hcol : z.val.val.col j =
        (vectorEquiv n g.val).symm
          (diagVec (Fin n) E ((semilinearEnd σ n a : _ → _)^[j.val] x)) := by
      funext i
      change ((g⁻¹ : G).val.val * (ι b).val.val) i j = _
      rw [vectorEquiv_symm_apply]
      simp only [Matrix.mul_apply,mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      change algebraMap E (Adele E) (b k j) = _
      rw [hb]
      rfl
    rw [hcol,equivariance_iterates]
    exact iterate_mem_iterBox σ n _ hg _ hxC j.val
  have hzX : z ∈ X₁ := by
    refine ⟨?_,z.property⟩
    refine ⟨z.val.val.transpose, ?_, Matrix.transpose_transpose _⟩
    intro j _
    exact hz j
  refine ⟨z⁻¹,?_,?_⟩
  · exact Set.inv_mem_inv.2 hzX
  · change inverseCoset Γ ((g⁻¹ * ι b)⁻¹) = _
    rw [_root_.mul_inv_rev,inv_inv]
    exact inverseCoset_subgroup_mul Γ ⟨(ι b)⁻¹,⟨b⁻¹,map_inv ι b⟩⟩ g
end

section
open Matrix NumberField Set Topology _root_.MeasureTheory Function Filter
open scoped Classical ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
variable (σ : Gal(E/F)) (n : ℕ) (hσ : Subgroup.zpowers σ = ⊤)
local notation "G" => normOneGL n E
local notation "B" => GeneralLinearGroup (Fin n) E
local notation "ι" => rationalNormOneGL n E
local notation "Γ" => MonoidHom.range (rationalNormOneGL n E)
local notation "Q" => normOneAutomorphicQuotient n E
local notation "α" => galNormOne σ n
local notation "β" => glCoefficients n σ

omit [NumberField E] in
private theorem regularEllipticNorm_twisted (a b : B) :
    regularEllipticNorm σ n hσ (b⁻¹*a*β b) ↔ regularEllipticNorm σ n hσ a := by
  have hn := (cyclicNorm_isConj_iff_twistedConj σ n a (b⁻¹*a*β b)).2 ⟨b,rfl⟩
  have hc := rational_norm_unique σ n a _ _ (rationalNormRepresentative_spec σ hσ n a)
    (hn.trans (rationalNormRepresentative_spec σ hσ n (b⁻¹*a*β b)))
  obtain ⟨u,hu⟩ := isConj_iff.mp hc
  have h := congrArg (fun r : GeneralLinearGroup (Fin n) F => r.val.charpoly) hu
  change (u.val * (rationalNormRepresentative σ hσ n a).val * (↑u⁻¹ : Matrix (Fin n) (Fin n) F)).charpoly =
    (rationalNormRepresentative σ hσ n (b⁻¹*a*β b)).val.charpoly at h
  rw [GeneralLinearGroup.coe_inv,Matrix.charpoly_units_conj] at h
  unfold regularEllipticNorm
  rw [← h]

/-- Elliptic term in the actual rational twisted diagonal. -/
def regularEllipticTerm {W : Type*} [Zero W] (f : G → W) (a : B) (g : G) : W :=
  if regularEllipticNorm σ n hσ a then f (g⁻¹ * ι a * α g) else 0

omit [NumberField F] in
private theorem continuous_regularEllipticTerm {W : Type*} [Zero W] [TopologicalSpace W]
    {f : G → W} (hf : Continuous f) (a : B) :
    Continuous (regularEllipticTerm σ n hσ f a) := by
  unfold regularEllipticTerm
  by_cases ha : regularEllipticNorm σ n hσ a
  · simp only [ha, ite_true]
    exact hf.comp ((continuous_inv.mul continuous_const).mul (continuous_galNormOne σ n))
  · simp only [ha, ite_false]
    exact continuous_const

theorem regularEllipticTerm_translate {W : Type*} [Zero W]
    (f : G → W) (a b : B) (g : G) :
    regularEllipticTerm σ n hσ f a (ι b*g) =
      regularEllipticTerm σ n hσ f (b⁻¹*a*β b) g := by
  unfold regularEllipticTerm
  rw [regularEllipticNorm_twisted]
  congr 1
  rw [_root_.mul_inv_rev,map_mul,galNormOne_rational,map_mul,map_mul,map_inv]
  group

def regularEllipticKernelAmbient {W : Type*} [AddCommMonoid W] [TopologicalSpace W]
    (f : G → W) (g : G) : W := ∑' a : B, regularEllipticTerm σ n hσ f a g

theorem regularEllipticKernelAmbient_invariant {W : Type*} [AddCommMonoid W]
    [TopologicalSpace W] (f : G → W) (u : Γ) (g : G) :
    regularEllipticKernelAmbient σ n hσ f ((u : G)*g) =
      regularEllipticKernelAmbient σ n hσ f g := by
  obtain ⟨b,hb⟩ := u.property
  unfold regularEllipticKernelAmbient
  simp_rw [← hb,regularEllipticTerm_translate]
  let e : B ≃ B := (Equiv.mulLeft b⁻¹).trans (Equiv.mulRight (β b))
  exact e.tsum_eq (fun a => regularEllipticTerm σ n hσ f a g)

/-- The rational regular elliptic kernel on the actual automorphic quotient. -/
def regularEllipticKernel {W : Type*} [AddCommMonoid W] [TopologicalSpace W]
    (f : G → W) : Q → W :=
  descend Γ (regularEllipticKernelAmbient σ n hσ f)
    (regularEllipticKernelAmbient_invariant σ n hσ f)

theorem rationalNormOneGL_injective : Injective ι :=
  fun _ _ h => rationalGL_injective n E (congrArg Subtype.val h)

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
private theorem finite_matrix_window {L D : Set G}
    (hL : IsCompact L) (hD : IsCompact D) :
    (ι ⁻¹' (L * D * (α '' L)⁻¹)).Finite := by
  let P := L * D * (α '' L)⁻¹
  have hp : IsCompact P := (hL.mul hD).mul (hL.image (continuous_galNormOne σ n)).inv
  have hc : IsCompact (P ∩ (Γ : Set G)) := hp.inter_right (rationalNormOneClosed (K:=E) n)
  have hd : IsDiscrete (P ∩ (Γ : Set G)) :=
    (SetLike.isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology Γ)).mono inter_subset_right
  exact ((hc.finite hd).preimage (rationalNormOneGL_injective (E:=E) n).injOn).subset
    (fun b hb => ⟨hb,⟨b,rfl⟩⟩)

omit [NumberField F] in
/-- On a compact set of ambient representatives, one finite set of rational
matrices accounts for every nonzero twisted diagonal term. -/
theorem regularEllipticTerm_finite_window {W : Type*} [Zero W] {f : G → W}
    {L D : Set G} (hL : IsCompact L) (hD : IsCompact D)
    (hf : Function.support f ⊆ D) :
    ∃ T : Finset B, ∀ g ∈ L, ∀ a ∉ T, regularEllipticTerm σ n hσ f a g = 0 := by
  let P := ι ⁻¹' (L * D * (α '' L)⁻¹)
  have hp : P.Finite := finite_matrix_window σ n hL hD
  refine ⟨hp.toFinset,?_⟩
  intro g hg a ha
  by_contra hne
  have hel : regularEllipticNorm σ n hσ a := by
    by_contra hh
    exact hne (by simp [regularEllipticTerm,hh])
  have hd : g⁻¹ * ι a * α g ∈ D :=
    hf (by simpa [regularEllipticTerm,hel] using hne)
  apply ha
  apply hp.mem_toFinset.2
  change ι a ∈ L * D * (α '' L)⁻¹
  refine ⟨g*(g⁻¹*ι a*α g),Set.mul_mem_mul hg hd,(α g)⁻¹,?_,?_⟩
  · exact Set.inv_mem_inv.2 ⟨g,hg,rfl⟩
  · group

/-- The finite-window proof establishes actual continuity of the elliptic
diagonal sum, without assuming global trace-class convergence. -/
theorem continuous_regularEllipticKernel {W : Type*} [AddCommMonoid W] [TopologicalSpace W]
    [T2Space W] [ContinuousAdd W] {f : G → W} (hf : Continuous f)
    (hfs : HasCompactSupport f) : Continuous (regularEllipticKernel σ n hσ f) := by
  have hcont : Continuous (regularEllipticKernelAmbient σ n hσ f) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    obtain ⟨L,hL,hg⟩ := exists_compact_mem_nhds g
    obtain ⟨T,hT⟩ := regularEllipticTerm_finite_window σ n hσ hL hfs
      (subset_closure : Function.support f ⊆ tsupport f)
    have he : ∀ x ∈ L, regularEllipticKernelAmbient σ n hσ f x =
        ∑ a ∈ T, regularEllipticTerm σ n hσ f a x := by
      intro x hx
      unfold regularEllipticKernelAmbient
      exact tsum_eq_sum (hT x hx)
    exact (continuousAt_congr (eventually_of_mem hg he)).2
      (continuous_finsetSum _ fun a _ => continuous_regularEllipticTerm σ n hσ hf a).continuousAt
  apply (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr
  have he : regularEllipticKernel σ n hσ f ∘ QuotientGroup.mk =
      (regularEllipticKernelAmbient σ n hσ f) ∘ Inv.inv := by
    funext g
    change descend Γ (regularEllipticKernelAmbient σ n hσ f)
      (regularEllipticKernelAmbient_invariant σ n hσ f) (inverseCoset Γ g⁻¹) = _
    rw [descend_inverseCoset]
    rfl
  rw [he]
  exact hcont.comp continuous_inv

/-- Compact support of the actual regular elliptic kernel, uniformly for all
regular elliptic norm classes. The matrix Jacobian input will be discharged
by the native global Fourier transformation law. -/
theorem hasCompactSupport_regularEllipticKernel {W : Type*} [AddCommMonoid W]
    [TopologicalSpace W] {f : G → W} (hn : 0 < n) (hfs : HasCompactSupport f) :
    HasCompactSupport (regularEllipticKernel σ n hσ f) := by
  obtain ⟨L,hL,hLs⟩ := regularElliptic_normOne_support_compact σ n hσ hn hfs
  refine hL.of_isClosed_subset isClosed_closure (closure_minimal ?_ hL.isClosed)
  intro q hq
  obtain ⟨g,rfl⟩ := inverseCoset_surj Γ q
  by_contra hnq
  apply hq
  unfold regularEllipticKernel
  rw [descend_inverseCoset]
  have hzero (a : B) : regularEllipticTerm σ n hσ f a g = 0 := by
    unfold regularEllipticTerm
    by_cases ha : regularEllipticNorm σ n hσ a
    · simp only [ha, ite_true]
      by_contra hne
      exact hnq (hLs a ha g (subset_closure hne))
    · simp [ha]
  simp [regularEllipticKernelAmbient,hzero]

theorem integrable_regularEllipticKernel {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → W} (hf : Continuous f) (hn : 0 < n) (hfs : HasCompactSupport f) :
    Integrable (regularEllipticKernel σ n hσ f) (normOneAutomorphicMeasure n μ) :=
  (continuous_regularEllipticKernel σ n hσ hf hfs).integrable_of_hasCompactSupport
    (hasCompactSupport_regularEllipticKernel σ n hσ hn hfs)

/-- For a fixed compactly supported adelic test only finitely many actual
rational elliptic twisted conjugacy classes occur anywhere on the
automorphic quotient, not just in individual compact patches. -/
theorem finite_regularElliptic_classes {W : Type*} [Zero W] [TopologicalSpace W]
    {f : G → W} (hn : 0 < n) (hfs : HasCompactSupport f) :
    ∃ T : Finset (Quotient (cyclicTwistedSetoid σ n)), ∀ (a : B) (g : G),
      regularEllipticTerm σ n hσ f a g ≠ 0 → Quotient.mk _ a ∈ T := by
  obtain ⟨C,hC,hCs⟩ := regularElliptic_normOne_support_compact σ n hσ hn hfs
  obtain ⟨L,hL,hCL⟩ := exists_compact_lift Γ hC
  obtain ⟨T,hT⟩ := regularEllipticTerm_finite_window σ n hσ hL hfs
    (subset_closure : Function.support f ⊆ tsupport f)
  refine ⟨T.image (Quotient.mk (cyclicTwistedSetoid σ n)),?_⟩
  intro a g hne
  have ha : regularEllipticNorm σ n hσ a := by
    by_contra hh
    exact hne (by simp [regularEllipticTerm,hh])
  have hd : g⁻¹ * ι a * α g ∈ tsupport f :=
    subset_closure (by simpa [regularEllipticTerm,ha] using hne)
  obtain ⟨r,hr,he⟩ := hCL (hCs a ha g hd)
  obtain ⟨b,hb⟩ := (inverseCoset_eq_iff Γ r g).mp he
  obtain ⟨u,hu⟩ := b.property
  rw [hb,← hu,regularEllipticTerm_translate] at hne
  have hmem : u⁻¹*a*β u ∈ T := by
    by_contra hh
    exact hne (hT r hr _ hh)
  apply Finset.mem_image.2
  refine ⟨u⁻¹*a*β u,hmem,?_⟩
  exact (Quotient.sound ((cyclicTwistedSetoid_iff σ n a _).2 ⟨u,rfl⟩)).symm
end

section
open NumberField Set Matrix _root_.MeasureTheory
open scoped Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset

/-- Compactness of the actual norm-one idele class quotient, the rank-one
case of regular-elliptic compactness. -/
theorem compactSpace_normOneAutomorphicQuotient_rankOne (K : Type*) [Field K] [NumberField K] :
    CompactSpace (normOneAutomorphicQuotient 1 K) := by
  let σ : Gal(K/K) := 1
  have hσ : Subgroup.zpowers σ = ⊤ := by
    apply top_unique
    intro x _
    have hx : x = 1 := by
      ext y
      simpa using x.commutes y
    rw [hx]
    exact Subgroup.one_mem _
  let a : Matrix.GeneralLinearGroup (Fin 1) K := 1
  have ha : regularEllipticNorm σ 1 hσ a := by
    unfold regularEllipticNorm
    apply Polynomial.irreducible_of_degree_eq_one
    simp [Matrix.charpoly_degree_eq_dim]
  obtain ⟨L,hL,hcover⟩ := regularElliptic_normOne_support_compact σ 1 hσ
    (by decide) (isCompact_singleton (x:= (1 : normOneGL 1 K)))
  have he : L = univ := Set.eq_univ_of_forall fun q => by
    obtain ⟨g,rfl⟩ := inverseCoset_surj (MonoidHom.range (rationalNormOneGL 1 K)) q
    apply hcover a ha g
    have hg : galNormOne σ 1 g = g := by
      apply Subtype.ext
      change adelicGalois 1 σ g.val = g.val
      rw [show σ = 1 from rfl,map_one,MulAut.one_apply]
    simp [a,hg]
  exact ⟨he ▸ hL⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
