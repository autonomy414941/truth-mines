/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm
public import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TruthMines.Core.MeasureTheory.GeneralWeilIntegration
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalQuotient

/-! # Semisimple cyclic orbital convergence

Arthur--Clozel I §3, actual closed twisted conjugacy orbits. A separable
annihilator provides an invertible intertwiner near any boundary point.
The actual centralizer quotient is homeomorphic to its closed orbit,
so compactly supported tests have absolutely convergent orbital integrals
for the canonical unimodular Weil normalization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial Set Function Topology
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.SemisimpleOrbital

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The intertwining divided difference on powers, defined by the
recurrence obtained by subtracting two ordered powers. -/
private def powerBridge (a b : A) : ℕ → A
  | 0 => 0
  | k+1 => a * powerBridge a b k + b^k

private theorem powerBridge_relation (a b : A) (k : ℕ) :
    a*powerBridge a b k - powerBridge a b k*b = a^k-b^k := by
  induction k with
  | zero => simp [powerBridge]
  | succ k ih =>
    rw [powerBridge]
    calc
      _ = a*(a*powerBridge a b k-powerBridge a b k*b) + a*b^k-b^(k+1) := by
        rw [pow_succ b k]
        noncomm_ring
      _ = _ := by rw [ih, pow_succ' a k, pow_succ' b k]; noncomm_ring

private theorem powerBridge_diagonal_succ (a : A) (k : ℕ) :
    powerBridge a a (k+1) = (k+1 : ℕ) • a^k := by
  induction k with
  | zero => simp [powerBridge]
  | succ k ih =>
    rw [powerBridge,ih]
    rw [nsmul_eq_mul,nsmul_eq_mul,pow_succ' a k]
    have h : Commute a (Nat.cast (k+1) : A) := (Nat.cast_commute (k+1) a).symm
    rw [← mul_assoc,h.eq]
    push_cast
    noncomm_ring

/-- Linear extension of the intertwining power difference to a polynomial. -/
private def polyBridge (P : F[X]) (a b : A) : A :=
  P.sum fun k c => algebraMap F A c * powerBridge a b k

private theorem polyBridge_add (P Q : F[X]) (a b : A) :
    polyBridge (P+Q) a b = polyBridge P a b + polyBridge Q a b := by
  exact Polynomial.sum_add_index P Q _ (by simp) (by intro n x y; simp [map_add,add_mul])

private theorem polyBridge_monomial (k : ℕ) (c : F) (a b : A) :
    polyBridge (monomial k c) a b = algebraMap F A c * powerBridge a b k :=
  Polynomial.sum_monomial_index c _ (by simp)

private theorem polyBridge_relation (P : F[X]) (a b : A) :
    a*polyBridge P a b - polyBridge P a b*b = aeval a P - aeval b P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [polyBridge_add,map_add,map_add,mul_add,add_mul]
    calc
      _ = (a * polyBridge P a b - polyBridge P a b * b) +
          (a * polyBridge Q a b - polyBridge Q a b * b) := by abel
      _ = _ := by rw [hP,hQ]; abel
  | monomial k c =>
    rw [polyBridge_monomial,Polynomial.aeval_monomial,Polynomial.aeval_monomial]
    change a*(algebraMap F A c*powerBridge a b k) -
      (algebraMap F A c*powerBridge a b k)*b =
      algebraMap F A c*a^k-algebraMap F A c*b^k
    calc
      _ = algebraMap F A c*(a*powerBridge a b k-powerBridge a b k*b) := by
        rw [← mul_assoc,← (Algebra.commutes c a)]
        noncomm_ring
      _ = _ := by rw [powerBridge_relation,mul_sub]

private theorem polyBridge_diagonal (P : F[X]) (a : A) :
    polyBridge P a a = aeval a (derivative P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [polyBridge_add,derivative_add,map_add,hP,hQ]
  | monomial k c =>
    cases k with
    | zero => rw [polyBridge_monomial]; simp [powerBridge]
    | succ k =>
      rw [polyBridge_monomial,powerBridge_diagonal_succ,derivative_monomial]
      simp only [Polynomial.aeval_monomial, Nat.add_sub_cancel, map_mul,
        map_natCast, nsmul_eq_mul, mul_assoc]

private theorem aeval_intertwine (P : F[X]) {a b u : A} (h : a*u = u*b) :
    aeval a P*u = u*aeval b P := by
  have hp : ∀ k : ℕ, a^k*u = u*b^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' a k, pow_succ' b k, mul_assoc,ih,←mul_assoc,h,mul_assoc]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,add_mul,mul_add,hP,hQ]
  | monomial k c =>
    rw [Polynomial.aeval_monomial,Polynomial.aeval_monomial]
    change (algebraMap F A c*a^k)*u = u*(algebraMap F A c*b^k)
    rw [mul_assoc,hp,←mul_assoc,Algebra.commutes c u,mul_assoc]

private theorem aeval_derivative_isUnit (P : F[X]) (hP : P.Separable) {b : A}
    (hb : aeval b P = 0) : IsUnit (aeval b P.derivative) := by
  obtain ⟨r,s,hrs⟩ := (Polynomial.separable_def' P).mp hP
  have hv : aeval b s * aeval b P.derivative = 1 := by
    have hh := congrArg (aeval b) hrs
    simpa [map_add,map_mul,hb] using hh
  have hw : aeval b P.derivative * aeval b s = 1 := by
    rw [← map_mul, mul_comm, map_mul, hv]
  exact ⟨⟨_,_,hw,hv⟩,rfl⟩

section Topology
variable [TopologicalSpace A] [IsTopologicalRing A]

private theorem continuous_powerBridge (b : A) (k : ℕ) :
    Continuous (fun a : A => powerBridge a b k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [powerBridge]
    exact (continuous_id.mul ih).add continuous_const

private theorem continuous_polyBridge (P : F[X]) (b : A) :
    Continuous (fun a : A => polyBridge P a b) := by
  unfold polyBridge Polynomial.sum
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_powerBridge b i)

/-- A separable polynomial annihilator implies closed conjugacy orbit
in an algebra with a topologically open group of units. -/
theorem isClosed_conjugacy_of_separable_annihilator [T2Space A]
    (hopen : IsOpen {x : A | IsUnit x}) (a : Aˣ) (P : F[X])
    (hP : P.Separable) (ha : aeval a.val P = 0) :
    IsClosed {b : Aˣ | IsConj a b} := by
  apply isClosed_of_closure_subset
  intro b hb
  have hc : ∀ x : Aˣ, IsConj a x → aeval x.val P = 0 := by
    intro x hx
    obtain ⟨g,hg⟩ := isConj_iff.mp hx
    have hg' : x*g = g*a := by rw [←hg]; group
    have h : x.val*g.val = g.val*a.val := congrArg Units.val hg'
    have t := aeval_intertwine P h
    rw [ha,mul_zero] at t
    have ht := congrArg (fun y => y * (g⁻¹).val) t
    simpa [mul_assoc,←Units.val_mul] using ht
  have hzero : IsClosed {x : Aˣ | aeval x.val P = 0} :=
    isClosed_eq (P.continuous_aeval.comp Units.continuous_val) continuous_const
  have hbzero : aeval b.val P = 0 :=
    closure_minimal (fun x hx => hc x hx) hzero hb
  let V : Set Aˣ := {x | IsUnit (polyBridge P x.val b.val)}
  have hV : IsOpen V := hopen.preimage ((continuous_polyBridge P b.val).comp Units.continuous_val)
  have hbV : b ∈ V := by
    change IsUnit (polyBridge P b.val b.val)
    rw [polyBridge_diagonal]
    exact aeval_derivative_isUnit P hP hbzero
  obtain ⟨x,hxV,hx⟩ := mem_closure_iff.mp hb V hV hbV
  obtain ⟨u,hu⟩ := hxV
  have hbridge := polyBridge_relation P x.val b.val
  rw [hc x hx,hbzero,sub_self,sub_eq_zero,←hu] at hbridge
  have hconj : IsConj x b := isConj_iff.mpr ⟨u⁻¹,Units.ext (by
    change (u⁻¹).val * x.val * u.val = b.val
    rw [mul_assoc,hbridge,←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul])⟩
  exact hx.trans hconj

end Topology

section OrbitMap
open MulAction
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SigmaCompactSpace G] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X]

/-- Closed orbits of a sigma-compact group acting continuously on a
locally compact Hausdorff space have their actual quotient topology. -/
def orbitQuotientHomeomorph (x : X) (hc : IsClosed (orbit G x)) :
    (G ⧸ stabilizer G x) ≃ₜ orbit G x := by
  let e := (orbitEquivQuotientStabilizer G x).symm
  letI : LocallyCompactSpace (orbit G x) := hc.locallyCompactSpace
  letI : ContinuousSMul G (orbit G x) := ⟨by
    apply Continuous.subtype_mk
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)⟩
  letI : BaireSpace (orbit G x) := inferInstance
  let p : G → orbit G x := fun g => g • ⟨x, mem_orbit_self x⟩
  have hp : IsOpenMap p := isOpenMap_smul_of_sigmaCompact _
  have he : e ∘ (QuotientGroup.mk : G → G ⧸ stabilizer G x) = p := by
    funext g
    apply Subtype.ext
    rfl
  have hcont : Continuous e := by
    apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    rw [he]
    exact continuous_id.smul continuous_const
  have hopen : IsOpenMap e := by
    intro U hU
    have h := hp ((QuotientGroup.mk : G → G ⧸ stabilizer G x) ⁻¹' U)
      (hU.preimage (QuotientGroup.continuous_mk))
    rw [←he, image_comp] at h
    have hsur : (QuotientGroup.mk : G → G ⧸ stabilizer G x) ''
        ((QuotientGroup.mk : G → G ⧸ stabilizer G x) ⁻¹' U) = U := by
      ext u
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact hg
      · intro hu
        obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective u
        exact ⟨g,hu,rfl⟩
    rw [hsur] at h
    exact h
  exact ⟨e,hcont,e.continuous_symm_iff.mpr hopen⟩

theorem closedEmbedding_ofQuotientStabilizer (x : X) (hc : IsClosed (orbit G x)) :
    IsClosedEmbedding (ofQuotientStabilizer G x) := by
  exact hc.isClosedEmbedding_subtypeVal.comp (orbitQuotientHomeomorph x hc).isClosedEmbedding

end OrbitMap

section Matrix
open Matrix
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
variable {K E : Type*} [Field K] [NormedField E] [Algebra K E]


theorem continuous_glCoefficients (σ : Gal(E/K)) (n : ℕ) (hσ : Continuous σ) :
    Continuous (glCoefficients n σ) := by
  have hv : Continuous (fun g : GeneralLinearGroup (Fin n) E =>
      (glCoefficients n σ g).val) := by
    apply continuous_matrix
    intro i j
    exact hσ.comp ((Units.continuous_val (M := Matrix (Fin n) (Fin n) E)).matrix_elem i j)
  apply Units.continuous_iff.mpr
  refine ⟨hv,?_⟩
  have he : (fun g : GeneralLinearGroup (Fin n) E =>
      ((glCoefficients n σ g)⁻¹).val) =
      (fun g : GeneralLinearGroup (Fin n) E => (glCoefficients n σ g).val) ∘ Inv.inv := by
    funext g
    simp [←map_inv,Function.comp_apply]
  rw [he]
  exact hv.comp continuous_inv

theorem continuous_twistedNorm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (τ : MulAut G) (hτ : Continuous τ) (r : ℕ) :
    Continuous (twistedNorm τ r) := by
  have hp : ∀ k : ℕ, Continuous (τ^k : MulAut G) := by
    intro k
    induction k with
    | zero => exact continuous_id
    | succ k ih =>
      rw [pow_succ', MulAut.coe_mul]
      exact hτ.comp ih
  induction r with
  | zero => exact continuous_const
  | succ r ih =>
    simp only [twistedNorm]
    exact ih.mul (hp r)

theorem isClosed_matrix_twistedOrbit [FiniteDimensional K E] [Infinite K] (σ : Gal(E/K)) (n : ℕ) (hσ : Continuous σ)
    (δ : GeneralLinearGroup (Fin n) E) (P : E[X]) (hP : P.Separable)
    (ha : aeval (cyclicNorm σ n δ).val P = 0) :
    IsClosed {x | ∃ g : GeneralLinearGroup (Fin n) E,
      g⁻¹ * δ * glCoefficients n σ g = x} := by
  have hu : IsOpen {x : Matrix (Fin n) (Fin n) E | IsUnit x} := by
    have he : {x : Matrix (Fin n) (Fin n) E | IsUnit x} = det ⁻¹' {0}ᶜ := by
      ext x; simp [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    rw [he]
    exact isClosed_singleton.isOpen_compl.preimage continuous_id.matrix_det
  have hclosed := isClosed_conjugacy_of_separable_annihilator hu
    (cyclicNorm σ n δ) P hP ha
  have he : {x | ∃ g : GeneralLinearGroup (Fin n) E,
       g⁻¹ * δ * glCoefficients n σ g = x} =
      cyclicNorm σ n ⁻¹' {b | IsConj (cyclicNorm σ n δ) b} := by
    ext x
    exact (cyclicNorm_isConj_iff_twistedConj σ n δ x).symm
  rw [he]
  exact hclosed.preimage (continuous_twistedNorm _ (continuous_glCoefficients σ n hσ) _)

/-- The native twisted centralizer is exactly the stabilizer of the
native twisted action. -/
theorem matrix_twistedCentralizer_stabilizer (σ : Gal(E/K)) (n : ℕ)
    (δ : GeneralLinearGroup (Fin n) E) :
    twistedCentralizer σ n δ =
    @MulAction.stabilizer _ _ _ (frobTwistAction (glCoefficients n σ)) δ := by
  ext g
  rw [mem_twistedCentralizer_iff]
  change δ * glCoefficients n σ g = g * δ ↔ g * δ * (glCoefficients n σ g)⁻¹ = δ
  rw [mul_inv_eq_iff_eq_mul, eq_comm]

/-- The quotient by the actual twisted centralizer, not a parametrizing
surrogate, mapped to the genuine matrix orbit. -/
def matrixTwistedOrbitMap (σ : Gal(E/K)) (n : ℕ)
    (δ : GeneralLinearGroup (Fin n) E) :
    GeneralLinearGroup (Fin n) E ⧸ twistedCentralizer σ n δ →
      GeneralLinearGroup (Fin n) E :=
  letI := frobTwistAction (glCoefficients n σ)
  MulAction.ofQuotientStabilizer _ δ ∘
    Subgroup.quotientEquivOfEq (matrix_twistedCentralizer_stabilizer σ n δ)

open TruthMines.Core.MeasureTheory.InverseCoset in
@[simp] theorem matrixTwistedOrbitMap_inverseCoset (σ : Gal(E/K)) (n : ℕ)
    (δ g : GeneralLinearGroup (Fin n) E) :
    matrixTwistedOrbitMap σ n δ (inverseCoset _ g) = g⁻¹*δ*glCoefficients n σ g := by
  change g⁻¹*δ*(glCoefficients n σ g⁻¹)⁻¹ = _
  rw [map_inv,inv_inv]

/-- Closed orbit with the quotient topology for a separable norm over a
local field. -/
theorem isClosedEmbedding_matrixTwistedOrbitMap [FiniteDimensional K E] [Infinite K]
    (σ : Gal(E/K)) (n : ℕ) (hσ : Continuous σ)
    [LocallyCompactSpace (GeneralLinearGroup (Fin n) E)]
    [SigmaCompactSpace (GeneralLinearGroup (Fin n) E)]
    (δ : GeneralLinearGroup (Fin n) E) (P : E[X]) (hP : P.Separable)
    (ha : aeval (cyclicNorm σ n δ).val P = 0) :
    IsClosedEmbedding (matrixTwistedOrbitMap σ n δ) := by
  let act := frobTwistAction (glCoefficients n σ)
  let : SMul (GeneralLinearGroup (Fin n) E) (GeneralLinearGroup (Fin n) E) :=
    act.toSemigroupAction.toSMul
  let : MulAction (GeneralLinearGroup (Fin n) E) (GeneralLinearGroup (Fin n) E) := act
  let : ContinuousSMul (GeneralLinearGroup (Fin n) E)
      (GeneralLinearGroup (Fin n) E) :=
    ⟨by
      change Continuous (fun p : GeneralLinearGroup (Fin n) E × GeneralLinearGroup (Fin n) E =>
        p.1*p.2*(glCoefficients n σ p.1)⁻¹)
      exact (continuous_fst.mul continuous_snd).mul
        (((continuous_glCoefficients σ n hσ).comp continuous_fst).inv)⟩
  have he : MulAction.orbit (GeneralLinearGroup (Fin n) E) δ =
      {x | ∃ g : GeneralLinearGroup (Fin n) E,
         g⁻¹ * δ * glCoefficients n σ g = x} := by
    ext x
    constructor
    · rintro ⟨g,hg⟩
      refine ⟨g⁻¹,?_⟩
      change g * δ * (glCoefficients n σ g)⁻¹ = x at hg
      simpa using hg
    · rintro ⟨g,hg⟩
      refine ⟨g⁻¹,?_⟩
      change g⁻¹ * δ * (glCoefficients n σ g⁻¹)⁻¹ = x
      simpa using hg
  have hc := isClosed_matrix_twistedOrbit σ n hσ δ P hP ha
  rw [← he] at hc
  have h := closedEmbedding_ofQuotientStabilizer (G := GeneralLinearGroup (Fin n) E) δ hc
  unfold matrixTwistedOrbitMap
  have htransport {H₁ H₂ : Subgroup (GeneralLinearGroup (Fin n) E)} (e : H₁ = H₂) :
      IsClosedEmbedding (Subgroup.quotientEquivOfEq e) := by
    subst H₂
    have hq : (Subgroup.quotientEquivOfEq (rfl : H₁=H₁) :
        (GeneralLinearGroup (Fin n) E ⧸ H₁) → _) = id := by
      funext q
      induction q using Quotient.inductionOn' with
      | _ g => rfl
    rw [hq]
    exact IsClosedEmbedding.id
  exact h.comp (htransport (matrix_twistedCentralizer_stabilizer σ n δ))

end Matrix


section OrbitalConvergence
open Matrix _root_.MeasureTheory _root_.MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.MeasureTheory.Weil
variable {K E : Type*} [Field K] [NormedField E] [Algebra K E]
variable (σ : Gal(E/K)) (n : ℕ) (hσ : Continuous σ)
local notation "G" => GeneralLinearGroup (Fin n) E

theorem isClosed_matrix_twistedCentralizer (hσ : Continuous σ) (δ : G) :
    IsClosed (twistedCentralizer σ n δ : Set G) := by
  have he : (twistedCentralizer σ n δ : Set G) =
      {g | δ * glCoefficients n σ g = g*δ} :=
    Set.ext fun g => mem_twistedCentralizer_iff
  rw [he]
  exact isClosed_eq (continuous_const.mul (continuous_glCoefficients σ n hσ))
    (continuous_id.mul continuous_const)

variable [FiniteDimensional K E] [Infinite K]
    [LocallyCompactSpace (GeneralLinearGroup (Fin n) E)]
    [SecondCountableTopology (GeneralLinearGroup (Fin n) E)]
    [MeasurableSpace (GeneralLinearGroup (Fin n) E)]
    [BorelSpace (GeneralLinearGroup (Fin n) E)]

/-- Absolute convergence of the genuine semisimple twisted orbital
integral for continuous compactly supported complex tests, with the
usual unimodular centralizer Haar normalization. -/
theorem integrable_semisimple_matrixTwistedOrbital (δ : G) (P : E[X])
    (hP : P.Separable) (ha : aeval (cyclicNorm σ n δ).val P = 0)
    (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (twistedCentralizer σ n δ))
    [η.IsHaarMeasure] [IsMulRightInvariant η]
    {f : G → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (f ∘ matrixTwistedOrbitMap σ n δ)
      (quotientMeasureLCSC (twistedCentralizer σ n δ) μ η
        (isClosed_matrix_twistedCentralizer σ n hσ δ)) := by
  let H := twistedCentralizer σ n δ
  let hH : IsClosed (H : Set G) := isClosed_matrix_twistedCentralizer σ n hσ δ
  let : IsClosed (H : Set G) := hH
  let : PolishSpace G := polish_of_lcsc_group G
  let : BorelSpace (G ⧸ H) := CosetSpace.borelSpace
  let : IsFiniteMeasureOnCompacts (quotientMeasureLCSC H μ η hH) :=
    quotientMeasureLCSC_finiteOnCompacts H μ η hH
  have he := isClosedEmbedding_matrixTwistedOrbitMap σ n hσ δ P hP ha
  have hs : HasCompactSupport (f ∘ matrixTwistedOrbitMap σ n δ) := by
    apply HasCompactSupport.of_support_subset_isCompact (he.isCompact_preimage hfs)
    intro q hq
    change matrixTwistedOrbitMap σ n δ q ∈ tsupport f
    exact subset_tsupport f hq
  exact (hf.comp he.continuous).integrable_of_hasCompactSupport hs

end OrbitalConvergence

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.SemisimpleOrbital
