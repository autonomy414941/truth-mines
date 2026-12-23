/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels
import TruthMines.Core.NumberTheory.Arith.Thesis.FourierSeries
import TruthMines.Core.NumberTheory.Arith.Thesis.Poisson

/-!
# Global generic characters, Fourier–Whittaker expansion, and rank-two Whittaker periodization

1. Constructs the canonical all-rank global generic character
   `globalGenericChar n K : Gn.N n (Adele K) →* ℂˣ`, proves its continuity,
   triviality on `Gn.N n K`, non-degeneracy on every simple root, and exact
   compatibility (`globalGenericChar_comp_finitePlaceInversionEmbed`) with
   `Whittaker.StandardCharacter.standardGenericCharacter` at every finite place,
   and defines the all-rank global Whittaker functional `globalWhittakerCoeff`
   with left `Gn.N n (Adele K)`-covariance (`globalWhittakerCoeff_unipotent_mul`)
   and right-translation equivariance (`globalWhittakerCoeff_mulRight`).
2. Proves the all-rank mirabolic–Weyl automorphy and cuspidality criterion
   `mirabolic_and_lastSwap_isCuspidal_iff` as a corollary of
   `mirabolic_and_lastSwap_closure_eq_top` and
   `isCuspidalAutomorphicFunction_iff_maximalConstantTerms_eq_zero`.
3. At rank `2`, proves the global Fourier–Whittaker expansion
   `rankTwo_fourierWhittaker_expansion` (under `Kˣ`-summability of Whittaker
   coefficients), unconditional Whittaker injectivity on continuous cuspidal
   functions `rankTwo_cuspidal_eq_zero_iff_whittaker_eq_zero`, an explicit
   nonzero global Whittaker satisfiability theorem
   `exists_ne_zero_isGlobalRankTwoWhittakerFunction` (`W 1 = 1`), and
   under local normal `Kˣ`-summability (existence of a neighborhood-uniform
   summable majorant along `diag(α, 1)`), the Jacquet–Langlands rank-two
   mirabolic Whittaker periodization criterion `mirabolicWhittakerPeriod_isCuspidal_iff`
   together with one-directional cuspidal-to-Whittaker recovery
   `isGlobalRankTwoWhittakerFunction_of_cuspidal` (from the proof of Theorem 11.3
   in Jacquet–Langlands, *Automorphic Forms on GL(2)*, LNM 114 (1970), §11,
   pp. 183–184).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix Filter MeasureTheory Set NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal

section GlobalGenericCharAndWhittaker

/-- Sum of the superdiagonal simple-root entries `∑_{i=0}^{n-2} u_{i, i+1}` of an
upper unitriangular matrix `u ∈ Gn.N n R`. -/
def globalSimpleRootSum {n : ℕ} {R : Type*} [CommRing R] (u : Gn.N n R) : R :=
  ∑ i : Fin (n - 1), u.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

@[simp] theorem globalSimpleRootSum_one (n : ℕ) (R : Type*) [CommRing R] :
    globalSimpleRootSum (1 : Gn.N n R) = 0 := by
  dsimp [globalSimpleRootSum]
  refine Finset.sum_eq_zero fun i _ => ?_
  change (1 : Matrix (Fin n) (Fin n) R) ⟨i.val, _⟩ ⟨i.val + 1, _⟩ = 0
  exact Matrix.one_apply_ne fun h => by
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

theorem globalSimpleRootSum_mul {n : ℕ} {R : Type*} [CommRing R] (u v : Gn.N n R) :
    globalSimpleRootSum (u * v) = globalSimpleRootSum u + globalSimpleRootSum v := by
  dsimp [globalSimpleRootSum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let rIdx : Fin n := ⟨i.val, by omega⟩
  let cIdx : Fin n := ⟨i.val + 1, by omega⟩
  have hlt : (Pattern.full n).lt rIdx cIdx := by
    change rIdx < cIdx
    exact Fin.lt_def.mpr (by dsimp [rIdx, cIdx]; omega)
  change (u.val.val * v.val.val) rIdx cIdx = u.val rIdx cIdx + v.val rIdx cIdx
  rw [u.property.mul_apply_of_lt v.property hlt]
  have hemp : (Pattern.full n).between rIdx cIdx = ∅ := by
    ext k
    simp only [Pattern.mem_between, Pattern.full_lt, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    have hv1 : rIdx.val < k.val := h1
    have hv2 : k.val < cIdx.val := h2
    dsimp [rIdx, cIdx] at hv1 hv2
    omega
  rw [hemp, Finset.sum_empty, add_zero]

/-- Elementary simple-root upper unipotent matrix `I_n + x E_{i, i+1} ∈ Gn.N n R`. -/
def simpleRootUnipotent {n : ℕ} {R : Type*} [CommRing R] (i : Fin (n - 1)) (x : R) :
    Gn.N n R :=
  let rIdx : Fin n := ⟨i.val, by omega⟩
  let cIdx : Fin n := ⟨i.val + 1, by omega⟩
  PatternUnipotent.grpOfCoords (Pattern.full n) fun ij => if ij.1 = (rIdx, cIdx) then x else 0

@[simp] theorem globalSimpleRootSum_simpleRootUnipotent {n : ℕ} {R : Type*} [CommRing R]
    (i : Fin (n - 1)) (x : R) :
    globalSimpleRootSum (simpleRootUnipotent i x) = x := by
  dsimp [globalSimpleRootSum, simpleRootUnipotent]
  rw [Finset.sum_eq_single i]
  · have hlt : (Pattern.full n).lt ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    rw [PatternUnipotent.grpOfCoords_apply_of_lt (Pattern.full n) _ hlt]
    simp
  · intro j _ hji
    have hlt : (Pattern.full n).lt ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    rw [PatternUnipotent.grpOfCoords_apply_of_lt (Pattern.full n) _ hlt]
    have hne : ((⟨j.val, by omega⟩ : Fin n), (⟨j.val + 1, by omega⟩ : Fin n)) ≠
        (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩) := by
      intro h
      have hv := congrArg (fun p : Fin n × Fin n => p.1.val) h
      exact hji (Fin.ext hv)
    simp [hne]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

section AdelicGeneric

variable {K : Type*} [Field K] [NumberField K]

/-- Canonical global generic character `ψ_N : N_n(𝔸_K) →* ℂˣ` trivial on `N_n(K)`
and non-degenerate on every simple root. -/
def globalGenericChar (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Gn.N n (Adele K) →* ℂˣ where
  toFun u := Units.mk0 (Adele.psi (globalSimpleRootSum u))
    (norm_ne_zero_iff.mp (by rw [Adele.norm_psi]; exact one_ne_zero))
  map_one' := by
    apply Units.ext
    change Adele.psi (globalSimpleRootSum (1 : Gn.N n (Adele K))) = 1
    rw [globalSimpleRootSum_one, AddChar.map_zero_eq_one]
  map_mul' u v := by
    apply Units.ext
    change Adele.psi (globalSimpleRootSum (u * v)) =
      Adele.psi (globalSimpleRootSum u) * Adele.psi (globalSimpleRootSum v)
    rw [globalSimpleRootSum_mul, AddChar.map_add_eq_mul]

@[simp] theorem globalGenericChar_val {n : ℕ} (u : Gn.N n (Adele K)) :
    (globalGenericChar n K u : ℂ) = Adele.psi (globalSimpleRootSum u) := rfl

@[simp] theorem globalGenericChar_inv_val {n : ℕ} (u : Gn.N n (Adele K)) :
    ((globalGenericChar n K u)⁻¹ : ℂˣ).val = Adele.psi (-globalSimpleRootSum u) := by
  have hmul : ((globalGenericChar n K u)⁻¹ : ℂˣ).val * (globalGenericChar n K u : ℂ) = 1 :=
    Units.inv_mul (globalGenericChar n K u)
  have hpsi : Adele.psi (-globalSimpleRootSum u) * (globalGenericChar n K u : ℂ) = 1 := by
    rw [globalGenericChar_val, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one]
  exact mul_right_cancel₀ (globalGenericChar n K u).ne_zero (hmul.trans hpsi.symm)

theorem continuous_globalGenericChar (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Continuous (globalGenericChar n K) := by
  have hsum_cont : Continuous (globalSimpleRootSum : Gn.N n (Adele K) → Adele K) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hval : Continuous (fun u : Gn.N n (Adele K) =>
        (u.val.val : Matrix (Fin n) (Fin n) (Adele K))) :=
      (Units.continuous_val : Continuous fun g : AdelicGL n K => g.val).comp continuous_subtype_val
    exact (continuous_apply ⟨i.val + 1, by omega⟩).comp
      ((continuous_apply ⟨i.val, by omega⟩).comp hval)
  apply Units.continuous_iff.mpr
  refine ⟨Adele.continuous_psi.comp hsum_cont, ?_⟩
  have hinv_eq : (fun u : Gn.N n (Adele K) => ((globalGenericChar n K u)⁻¹ : ℂˣ).val) =
      fun u => Adele.psi (-globalSimpleRootSum u) :=
    funext globalGenericChar_inv_val
  rw [hinv_eq]
  exact Adele.continuous_psi.comp hsum_cont.neg

/-- `globalGenericChar n K` vanishes identically (takes multiplicative value `1`)
on `N_n(K)`. -/
@[simp] theorem globalGenericChar_embedRational {n : ℕ} (γ : Gn.N n K) :
    globalGenericChar n K (PatternUnipotent.embedRational (Pattern.full n) K γ) = 1 := by
  apply Units.ext
  rw [globalGenericChar_val, Units.val_one]
  have hsum : globalSimpleRootSum (PatternUnipotent.embedRational (Pattern.full n) K γ) =
      algebraMap K (Adele K) (globalSimpleRootSum γ) := by
    dsimp [globalSimpleRootSum]
    rw [map_sum]
    rfl
  rw [hsum]
  exact Adele.psi_diag _

/-- Non-vacuity / genericity witness: `globalGenericChar n K` is nontrivial on
every simple root `i : Fin (n - 1)`. -/
theorem exists_globalGenericChar_simpleRoot_ne_one {n : ℕ} (i : Fin (n - 1)) :
    ∃ x : Adele K, globalGenericChar n K (simpleRootUnipotent i x) ≠ 1 := by
  obtain ⟨x, hx⟩ := Thesis.psi_nondegenerate (K := K) 1 one_ne_zero
  rw [map_one, one_mul] at hx
  refine ⟨x, fun h => hx ?_⟩
  have hv := congrArg Units.val h
  simpa [globalGenericChar_val, globalSimpleRootSum_simpleRootUnipotent] using hv

/-- All-rank global Whittaker functional
`W_φ(g) = ∫_{N_n(K) \ N_n(𝔸_K)} φ(u g) ψ_N(u)⁻¹ du` on `AdelicGL n K`. -/
def globalWhittakerCoeff {n : ℕ} (φ : AdelicGL n K → ℂ) (g : AdelicGL n K) : ℂ :=
  ∫ u in PatternUnipotent.fundamentalDomain (Pattern.full n) K,
    φ (u.val * g) * ((globalGenericChar n K u)⁻¹ : ℂˣ).val
      ∂(PatternUnipotent.adelicHaar (Pattern.full n) K)

theorem globalWhittakerCoeff_eq_setIntegral {n : ℕ}
    {D : Set (Gn.N n (Adele K))}
    (hD : IsFundamentalDomain (PatternUnipotent.rationalSubgroup (Pattern.full n) K) D
      (PatternUnipotent.adelicHaar (Pattern.full n) K))
    {φ : AdelicGL n K → ℂ}
    (hφ : ∀ (γ : Gn.N n K) (h : AdelicGL n K), φ (rationalGL n K γ.val * h) = φ h)
    (g : AdelicGL n K) :
    globalWhittakerCoeff φ g =
      ∫ u in D, φ (u.val * g) * ((globalGenericChar n K u)⁻¹ : ℂˣ).val
        ∂(PatternUnipotent.adelicHaar (Pattern.full n) K) := by
  refine (PatternUnipotent.isFundamentalDomain_fundamentalDomain (Pattern.full n) K).setIntegral_eq hD ?_
  rintro ⟨_, ⟨γ, rfl⟩⟩ u
  change φ (((PatternUnipotent.embedRational (Pattern.full n) K γ).val * u.val) * g) *
      ((globalGenericChar n K (PatternUnipotent.embedRational (Pattern.full n) K γ * u))⁻¹ : ℂˣ).val = _
  rw [map_mul, _root_.mul_inv_rev, globalGenericChar_embedRational, inv_one, mul_one]
  change φ ((rationalGL n K γ.val * u.val) * g) * _ = _
  rw [mul_assoc, hφ γ (u.val * g)]

/-- All-rank left unipotent covariance of the global Whittaker coefficient:
`W_φ(u₀ g) = ψ_N(u₀) W_φ(g)` for every `u₀ ∈ Gn.N n (Adele K)` (including non-abelian
ranks `n ≥ 3`). -/
theorem globalWhittakerCoeff_unipotent_mul {n : ℕ}
    {φ : AdelicGL n K → ℂ}
    (hφ : ∀ (γ : Gn.N n K) (h : AdelicGL n K), φ (rationalGL n K γ.val * h) = φ h)
    (u₀ : Gn.N n (Adele K)) (g : AdelicGL n K) :
    globalWhittakerCoeff φ (u₀.val * g) =
      (globalGenericChar n K u₀ : ℂ) * globalWhittakerCoeff φ g := by
  let F : Gn.N n (Adele K) → ℂ :=
    fun u => φ (u.val * g) * ((globalGenericChar n K u)⁻¹ : ℂˣ).val
  have hF_inv : ∀ (γ : PatternUnipotent.rationalSubgroup (Pattern.full n) K) (u : Gn.N n (Adele K)),
      F (γ • u) = F u := by
    rintro ⟨_, ⟨γ, rfl⟩⟩ u
    change φ (((PatternUnipotent.embedRational (Pattern.full n) K γ).val * u.val) * g) *
        ((globalGenericChar n K (PatternUnipotent.embedRational (Pattern.full n) K γ * u))⁻¹ : ℂˣ).val =
      φ (u.val * g) * ((globalGenericChar n K u)⁻¹ : ℂˣ).val
    rw [map_mul, _root_.mul_inv_rev, globalGenericChar_embedRational, inv_one, mul_one]
    change φ ((rationalGL n K γ.val * u.val) * g) * _ = _
    rw [mul_assoc, hφ γ (u.val * g)]
  have hpt : ∀ u : Gn.N n (Adele K),
      φ (u.val * (u₀.val * g)) * ((globalGenericChar n K u)⁻¹ : ℂˣ).val =
        (globalGenericChar n K u₀ : ℂ) * F (u * u₀) := by
    intro u
    dsimp only [F]
    have hassoc : u.val * (u₀.val * g) = (u * u₀).val * g := (mul_assoc u.val u₀.val g).symm
    have hchar : ((globalGenericChar n K u)⁻¹ : ℂˣ).val =
        (globalGenericChar n K u₀ : ℂ) * ((globalGenericChar n K (u * u₀))⁻¹ : ℂˣ).val := by
      have hu : globalGenericChar n K u₀ * (globalGenericChar n K (u * u₀))⁻¹ =
          (globalGenericChar n K u)⁻¹ := by
        rw [map_mul, _root_.mul_inv_rev, mul_inv_cancel_left]
      exact (congrArg Units.val hu).symm
    rw [hassoc, hchar]
    ring
  dsimp only [globalWhittakerCoeff]
  simp_rw [hpt]
  rw [integral_const_mul,
    PatternUnipotent.setIntegral_mul_right_fundamentalDomain (Pattern.full n) F hF_inv u₀]

/-- Right-translation equivariance of the global Whittaker functional:
`W_{R(h)φ}(g) = W_φ(g * h)` for all `g, h : AdelicGL n K`. -/
theorem globalWhittakerCoeff_mulRight {n : ℕ}
    (φ : AdelicGL n K → ℂ) (h g : AdelicGL n K) :
    globalWhittakerCoeff (fun x => φ (x * h)) g = globalWhittakerCoeff φ (g * h) := by
  dsimp [globalWhittakerCoeff]
  simp only [mul_assoc]

/-- Over any field `F`, `globalSimpleRootSum` agrees with
`Whittaker.StandardCharacter.simpleRootSum` on `inversionUnipotent F Fin.revPerm`. -/
theorem globalSimpleRootSum_eq_simpleRootSum {F : Type*} [Field F] {n : ℕ}
    (u : Intertwining.inversionUnipotent F (Fin.revPerm (n := n))) :
    globalSimpleRootSum
      ⟨u.val, Whittaker.Exhaustion.longestInversion_eq_upperUnipotent (F := F) (n := n) ▸ u.property⟩ =
      Whittaker.StandardCharacter.simpleRootSum u := by
  dsimp [globalSimpleRootSum, Whittaker.StandardCharacter.simpleRootSum]
  refine Finset.sum_bij (fun (i : Fin (n - 1)) _ =>
    ((⟨i.val, by omega⟩ : Fin n), (⟨i.val + 1, by omega⟩ : Fin n))) ?_ ?_ ?_ ?_
  · intro i _
    simp [Whittaker.StandardCharacter.simpleRootPairs, Intertwining.IsSimpleRoot]
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg (fun p : Fin n × Fin n => p.1.val) h)
  · rintro ⟨a, b⟩ hab
    have hs : a.val + 1 = b.val := (Finset.mem_filter.mp hab).2
    have ha_lt : a.val < n - 1 := by have := b.isLt; omega
    refine ⟨⟨a.val, ha_lt⟩, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · rfl
    · exact Fin.ext hs
  · intro i _
    rfl

/-- Single-place unipotent inclusion `Gn.N n v.Completion →* Gn.N n (Adele K)`. -/
def placeUnipotentEmbed (n : ℕ) (v : Place K) :
    Gn.N n v.Completion →* Gn.N n (Adele K) where
  toFun u := ⟨placeGLEmbed n v u.val, by
    rw [Gn.mem_N]
    intro i j hij
    apply Adele.ext
    intro w
    change (adelicGLEval n w (placeGLEmbed n v u.val)).val i j =
      ((1 : Matrix (Fin n) (Fin n) (Adele K)) i j) w
    rcases eq_or_ne w v with rfl | hwv
    · rw [adelicGLEval_placeGLEmbed_same, (Gn.mem_N u.val).mp u.property hij]
      by_cases heq : i = j
      · subst heq; simp
      · simp [Matrix.one_apply_ne heq]
    · rw [adelicGLEval_placeGLEmbed_ne n hwv]
      by_cases heq : i = j
      · subst heq; simp
      · simp [Matrix.one_apply_ne heq]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (placeGLEmbed n v)
  map_mul' u₁ u₂ := by
    apply Subtype.ext
    exact map_mul (placeGLEmbed n v) u₁.val u₂.val

/-- Finite-place unipotent inclusion from `inversionUnipotent ((Place.fin v).Completion) Fin.revPerm`
into `Gn.N n (Adele K)`. -/
def finitePlaceInversionEmbed (n : ℕ) (v : FinPlace K) :
    Intertwining.inversionUnipotent ((Place.fin v).Completion) (Fin.revPerm (n := n)) →*
      Gn.N n (Adele K) :=
  (placeUnipotentEmbed n (Place.fin v)).comp
    (Subgroup.inclusion (Whittaker.Exhaustion.longestInversion_eq_upperUnipotent
      (F := (Place.fin v).Completion) (n := n)).le)

/-- Local–global compatibility: restricting `globalGenericChar n K` to any finite place
`v : FinPlace K` recovers `Whittaker.StandardCharacter.standardGenericCharacter v`. -/
theorem globalGenericChar_comp_finitePlaceInversionEmbed (n : ℕ) (v : FinPlace K) :
    (globalGenericChar n K).comp (finitePlaceInversionEmbed n v) =
      Whittaker.StandardCharacter.standardGenericCharacter (n := n) v := by
  ext u
  rw [MonoidHom.comp_apply, globalGenericChar_val]
  change Adele.psi (globalSimpleRootSum (finitePlaceInversionEmbed n v u)) =
    (Place.fin v).psi (Whittaker.StandardCharacter.simpleRootSum u)
  have hsum : globalSimpleRootSum (finitePlaceInversionEmbed n v u) =
      Adele.single (Place.fin v)
        (globalSimpleRootSum
          ⟨u.val, Whittaker.Exhaustion.longestInversion_eq_upperUnipotent
            (F := (Place.fin v).Completion) (n := n) ▸ u.property⟩) := by
    dsimp [globalSimpleRootSum, finitePlaceInversionEmbed, placeUnipotentEmbed]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    exact placeGLEmbed_apply_entry_eq_single n (Place.fin v) u.val _ _ hne
  rw [hsum, Adele.psi_single, globalSimpleRootSum_eq_simpleRootSum]

end AdelicGeneric

end GlobalGenericCharAndWhittaker

section AllRankMirabolicConverse

variable {K : Type*} [Field K] [NumberField K]

/-- Left invariance under the rational mirabolic subgroup `P_n(K) ≤ GL_n(K)`. -/
def IsLeftMirabolicInvariant {n : ℕ} (φ : AdelicGL n K → ℂ) : Prop :=
  ∀ ⦃γ : GeneralLinearGroup (Fin n) K⦄, γ ∈ mirabolicSubgroup n K →
    ∀ g : AdelicGL n K, φ (rationalGL n K γ * g) = φ g

private def leftRationalStabilizer {n : ℕ} (φ : AdelicGL n K → ℂ) :
    Subgroup (GeneralLinearGroup (Fin n) K) where
  carrier := {γ | ∀ g : AdelicGL n K, φ (rationalGL n K γ * g) = φ g}
  one_mem' g := by simp
  mul_mem' {γ₁ γ₂} h₁ h₂ g := by
    rw [map_mul, mul_assoc, h₁, h₂]
  inv_mem' {γ} h g := by
    have h1 := h ((rationalGL n K γ)⁻¹ * g)
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h1
    rw [map_inv]
    exact h1.symm

/-- A function on `AdelicGL (m + 2) K` is left-invariant under all of `GL_{m+2}(K)`
if and only if it is left-invariant under `mirabolicSubgroup (m + 2) K` and under
the single adjacent Weyl transposition `lastAdjacentSwap m`. -/
theorem isLeftRationalGLInvariant_iff_mirabolic_and_lastSwap {m : ℕ}
    (φ : AdelicGL (m + 2) K → ℂ) :
    IsLeftRationalGLInvariant φ ↔
      IsLeftMirabolicInvariant φ ∧
        ∀ g : AdelicGL (m + 2) K,
          φ (rationalGL (m + 2) K (Gn.perm K (lastAdjacentSwap m)) * g) = φ g := by
  constructor
  · intro h
    exact ⟨fun γ _ g => h γ g, fun g => h _ g⟩
  · rintro ⟨hmir, hswap⟩
    intro γ g
    have hle : Subgroup.closure
        ((mirabolicSubgroup (m + 2) K : Set (GeneralLinearGroup (Fin (m + 2)) K)) ∪
          {Gn.perm K (lastAdjacentSwap m)}) ≤ leftRationalStabilizer φ := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases hx with hxP | hxw
      · exact fun h => hmir hxP h
      · rw [Set.mem_singleton_iff.mp hxw]
        exact hswap
    rw [mirabolic_and_lastSwap_closure_eq_top m K] at hle
    exact hle (Subgroup.mem_top γ) g

/-- At rank `2`, left `GL_2(K)`-invariance is equivalent to left `P_2(K)`-invariance
(under the mirabolic subgroup `mirabolicSubgroup 2 K` fixing `(0, 1)`, without
requiring central-character invariance on the full upper-triangular Borel subgroup)
plus left invariance under `weylElement2 K = ((0, 1), (-1, 0))` (strengthening the
Borel-and-Weyl generation step in the proof of Theorem 11.3 in Jacquet–Langlands,
*Automorphic Forms on GL(2)*, LNM 114 (1970), §11, p. 184). -/
theorem isLeftRationalGLInvariant2_iff_mirabolic_and_weyl2
    (φ : AdelicGL 2 K → ℂ) :
    IsLeftRationalGLInvariant φ ↔
      IsLeftMirabolicInvariant φ ∧
        ∀ g : AdelicGL 2 K, φ (rationalGL 2 K (weylElement2 K) * g) = φ g := by
  constructor
  · intro h
    exact ⟨fun γ _ g => h γ g, fun g => h _ g⟩
  · rintro ⟨hmir, hweyl⟩
    intro γ g
    have hle : Subgroup.closure
        ((mirabolicSubgroup 2 K : Set (GeneralLinearGroup (Fin 2) K)) ∪
          {weylElement2 K}) ≤ leftRationalStabilizer φ := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases hx with hxP | hxw
      · exact fun h => hmir hxP h
      · rw [Set.mem_singleton_iff.mp hxw]
        exact hweyl
    rw [mirabolic2_and_weyl2_closure_eq_top K] at hle
    exact hle (Subgroup.mem_top γ) g

/-- **All-rank mirabolic–Weyl automorphy and cuspidality criterion**
(corollary of `mirabolic_and_lastSwap_closure_eq_top` and
`isCuspidalAutomorphicFunction_iff_maximalConstantTerms_eq_zero`):
for every `m : ℕ`, a continuous left-`P_{m+2}(K)`-invariant function
`U : AdelicGL (m + 2) K → ℂ` satisfies `IsCuspidalAutomorphicFunction U` if and only if
it is left-invariant under the single adjacent Weyl swap `lastAdjacentSwap m` and its
`m + 1` standard maximal parabolic constant terms vanish identically. -/
theorem mirabolic_and_lastSwap_isCuspidal_iff {m : ℕ}
    {U : AdelicGL (m + 2) K → ℂ}
    (hcont : Continuous U) (hmir : IsLeftMirabolicInvariant U) :
    IsCuspidalAutomorphicFunction U ↔
      (∀ g : AdelicGL (m + 2) K,
        U (rationalGL (m + 2) K (Gn.perm K (lastAdjacentSwap m)) * g) = U g) ∧
      (∀ (p : ℕ), 1 ≤ p → p < m + 2 → ∀ g : AdelicGL (m + 2) K,
        PatternUnipotent.constantTerm (maximalParabolicPattern (m + 2) p) U g = 0) := by
  constructor
  · intro hU
    refine ⟨fun g => hU.left_invariant _ g, ?_⟩
    intro p hp1 hpm g
    exact hU.maximalConstantTerm_eq_zero hp1 hpm g
  · rintro ⟨hswap, hmax⟩
    have hinv : IsLeftRationalGLInvariant U :=
      (isLeftRationalGLInvariant_iff_mirabolic_and_lastSwap U).mpr ⟨hmir, hswap⟩
    exact (isCuspidalAutomorphicFunction_iff_maximalConstantTerms_eq_zero hcont hinv).mpr hmax

end AllRankMirabolicConverse

section RankTwoFourierWhittakerAndConverse

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  have h01 : v = 0 ∨ v = 1 := by omega
  rcases h01 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

instance uniquePatternFull2Index : Unique (PatternUnipotent.Index (Pattern.full 2)) where
  default := ⟨(0, 1), show (0 : Fin 2) < 1 by decide⟩
  uniq ij := by
    rcases ij with ⟨⟨i, j⟩, hij⟩
    have hlt : i.val < j.val := hij
    have hi := i.isLt
    have hj := j.isLt
    have hi0 : i = 0 := Fin.ext (by omega)
    have hj1 : j = 1 := Fin.ext (by omega)
    exact Subtype.ext (Prod.ext hi0 hj1)

theorem maximalParabolicPattern_two_one :
    maximalParabolicPattern 2 1 = Pattern.full 2 := by
  apply Pattern.ext_lt
  intro i j
  rw [maximalParabolicPattern_lt, Pattern.full_lt, Fin.lt_def]
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- Upper unipotent matrix `((1, x), (0, 1)) ∈ Gn.N 2 R`. -/
def upperUnipotent2 {R : Type*} [CommRing R] (x : R) : Gn.N 2 R :=
  PatternUnipotent.grpOfCoords (Pattern.full 2) fun _ => x

@[simp] theorem upperUnipotent2_apply_zero_zero {R : Type*} [CommRing R] (x : R) :
    (upperUnipotent2 x).val 0 0 = 1 :=
  (upperUnipotent2 x).property.diag 0

@[simp] theorem upperUnipotent2_apply_zero_one {R : Type*} [CommRing R] (x : R) :
    (upperUnipotent2 x).val 0 1 = x :=
  PatternUnipotent.grpOfCoords_apply_of_lt (Pattern.full 2) _ (show (0 : Fin 2) < 1 by decide)

@[simp] theorem upperUnipotent2_apply_one_zero {R : Type*} [CommRing R] (x : R) :
    (upperUnipotent2 x).val 1 0 = 0 := by
  rw [(upperUnipotent2 x).property (show ¬ ((1 : Fin 2) < 0) by decide)]
  exact Matrix.one_apply_ne (by decide)

@[simp] theorem upperUnipotent2_apply_one_one {R : Type*} [CommRing R] (x : R) :
    (upperUnipotent2 x).val 1 1 = 1 :=
  (upperUnipotent2 x).property.diag 1

@[simp] theorem upperUnipotent2_zero (R : Type*) [CommRing R] :
    upperUnipotent2 (0 : R) = 1 := by
  apply Subtype.ext
  apply Units.ext
  exact (upperUnipotent2 (0 : R)).property.ext_mat (Pattern.full 2).fits_one fun i j hij => by
    have heq : (⟨(i, j), hij⟩ : (PatternUnipotent.Index (Pattern.full 2))) = default := Subsingleton.elim _ _
    have hi : i = 0 := congrArg (fun p : (PatternUnipotent.Index (Pattern.full 2)) => p.1.1) heq
    have hj : j = 1 := congrArg (fun p : (PatternUnipotent.Index (Pattern.full 2)) => p.1.2) heq
    subst hi hj
    change (upperUnipotent2 (0 : R)).val 0 1 = (1 : Matrix (Fin 2) (Fin 2) R) 0 1
    rw [upperUnipotent2_apply_zero_one, Matrix.one_apply_ne (by decide)]

theorem upperUnipotent2_add {R : Type*} [CommRing R] (x y : R) :
    upperUnipotent2 (x + y) = upperUnipotent2 x * upperUnipotent2 y := by
  apply Subtype.ext
  apply Units.ext
  exact (upperUnipotent2 (x + y)).property.ext_mat
    ((upperUnipotent2 x * upperUnipotent2 y).property) fun i j hij => by
      have heq : (⟨(i, j), hij⟩ : (PatternUnipotent.Index (Pattern.full 2))) = default := Subsingleton.elim _ _
      have hi : i = 0 := congrArg (fun p : (PatternUnipotent.Index (Pattern.full 2)) => p.1.1) heq
      have hj : j = 1 := congrArg (fun p : (PatternUnipotent.Index (Pattern.full 2)) => p.1.2) heq
      subst hi hj
      change (upperUnipotent2 (x + y)).val 0 1 =
        ((upperUnipotent2 x).val.val * (upperUnipotent2 y).val.val) 0 1
      rw [upperUnipotent2_apply_zero_one,
        (upperUnipotent2 x).property.mul_apply_of_lt (upperUnipotent2 y).property hij,
        upperUnipotent2_apply_zero_one, upperUnipotent2_apply_zero_one]
      have hemp : (Pattern.full 2).between 0 1 = ∅ := by
        ext k
        simp only [Pattern.mem_between, Pattern.full_lt, Finset.notMem_empty, iff_false, not_and]
        intro h1 h2
        have hv1 : (0 : ℕ) < k.val := h1
        have hv2 : k.val < 1 := h2
        omega
      rw [hemp, Finset.sum_empty, add_zero]

@[simp] theorem globalSimpleRootSum_upperUnipotent2 {R : Type*} [CommRing R] (x : R) :
    globalSimpleRootSum (upperUnipotent2 x) = x := by
  dsimp [globalSimpleRootSum]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · exact upperUnipotent2_apply_zero_one x
  · intro b _ hb
    exact (hb (Fin.ext (by have := b.isLt; omega))).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Mirabolic torus embedding `diag(α, 1) ∈ GL_2(R)`. -/
def diagFirst2 {R : Type*} [CommRing R] (α : Rˣ) : GeneralLinearGroup (Fin 2) R :=
  Gn.diag ![α, 1]

theorem diagFirst2_mem_mirabolicSubgroup {R : Type*} [CommRing R] (α : Rˣ) :
    diagFirst2 α ∈ mirabolicSubgroup 2 R :=
  diag_mem_mirabolicSubgroup_of_last_eq_one rfl

@[simp] theorem diagFirst2_one (R : Type*) [CommRing R] :
    diagFirst2 (1 : Rˣ) = 1 := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [diagFirst2, Gn.val_diag]

theorem diagFirst2_mul {R : Type*} [CommRing R] (α β : Rˣ) :
    diagFirst2 (α * β) = diagFirst2 α * diagFirst2 β := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [diagFirst2, Gn.val_diag, Units.val_mul]

theorem diagFirst2_mul_upperUnipotent2 {R : Type*} [CommRing R] (α : Rˣ) (x : R) :
    diagFirst2 α * (upperUnipotent2 x).val =
      (upperUnipotent2 (α.val * x)).val * diagFirst2 α := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [Units.val_mul, Units.val_mul, diagFirst2, Gn.val_diag, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [upperUnipotent2_apply_zero_zero, upperUnipotent2_apply_zero_one,
      upperUnipotent2_apply_one_zero, upperUnipotent2_apply_one_one]

/-- Every element `γ ∈ mirabolicSubgroup 2 F` over a field `F` factors as
`((1, b), (0, 1)) * diag(β, 1)`. -/
theorem mirabolicSubgroup2_eq_upperUnipotent2_mul_diagFirst2 {F : Type*} [Field F]
    {γ : GeneralLinearGroup (Fin 2) F} (hγ : γ ∈ mirabolicSubgroup 2 F) :
    ∃ (b : F) (β : Fˣ), γ = (upperUnipotent2 b).val * diagFirst2 β := by
  have h10 : γ 1 0 = 0 := by
    have h := (mem_mirabolicSubgroup_succ γ).mp hγ 0
    simpa [Fin.last] using h
  have h11 : γ 1 1 = 1 := by
    have h := (mem_mirabolicSubgroup_succ γ).mp hγ 1
    simpa [Fin.last, Matrix.one_apply] using h
  have hdet : γ.val.det = γ 0 0 := by
    rw [Matrix.det_fin_two, h10, h11]
    ring
  have h00_ne : γ 0 0 ≠ 0 := by
    rw [← hdet]
    exact GeneralLinearGroup.det_ne_zero γ
  let β : Fˣ := Units.mk0 (γ 0 0) h00_ne
  refine ⟨γ 0 1, β, ?_⟩
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [Units.val_mul, diagFirst2, Gn.val_diag, Matrix.mul_diagonal]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [β, h10, h11]

section RankTwoAdelic

variable {K : Type*} [Field K] [NumberField K]

private theorem countable_units_numberField : Countable Kˣ :=
  @Function.Injective.countable _ _ (Idele.principal_countable K) _
    (Idele.principalEquiv K).injective

attribute [local instance] countable_units_numberField

theorem continuous_upperUnipotent2 :
    Continuous (fun x : Adele K => (upperUnipotent2 x : Gn.N 2 (Adele K))) := by
  have hpi : Continuous (fun x : Adele K => (fun _ : (PatternUnipotent.Index (Pattern.full 2)) => x)) :=
    continuous_pi fun _ => continuous_id
  exact (PatternUnipotent.homeomorphCoords (Pattern.full 2) K).symm.continuous.comp hpi

@[simp] theorem rationalGL_upperUnipotent2 (b : K) :
    rationalGL 2 K (upperUnipotent2 b).val =
      (upperUnipotent2 (algebraMap K (Adele K) b)).val := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp

@[simp] theorem rationalGL_diagFirst2_mul_upperUnipotent2 (α : Kˣ) (x : Adele K) :
    rationalGL 2 K (diagFirst2 α) * (upperUnipotent2 x).val =
      (upperUnipotent2 (algebraMap K (Adele K) α.val * x)).val *
        rationalGL 2 K (diagFirst2 α) := by
  let αA : (Adele K)ˣ := Units.map (algebraMap K (Adele K)).toMonoidHom α
  have hdiag : rationalGL 2 K (diagFirst2 α) = diagFirst2 αA := by
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [αA, diagFirst2, Gn.val_diag]
  rw [hdiag]
  exact diagFirst2_mul_upperUnipotent2 αA x

@[simp] theorem globalGenericChar_upperUnipotent2 (x : Adele K) :
    (globalGenericChar 2 K (upperUnipotent2 x) : ℂ) = Adele.psi x := by
  rw [globalGenericChar_val, globalSimpleRootSum_upperUnipotent2]

@[simp] theorem globalGenericChar_upperUnipotent2_inv (x : Adele K) :
    ((globalGenericChar 2 K (upperUnipotent2 x))⁻¹ : ℂˣ).val = Adele.psi (-x) := by
  rw [globalGenericChar_inv_val, globalSimpleRootSum_upperUnipotent2]

/-- At rank `2`, the maximal parabolic `(1, 1)` constant term coincides with the
1D adelic quotient integral `∫_{x ∈ s} φ(u(x) g) dx`. -/
theorem constantTerm2_eq_adeleIntegral
    {s : Set (Adele K)} (hs : MeasurableSet s)
    (hu : ∀ a : Adele K, ∃! h : Adele.principal K, h +ᵥ a ∈ s)
    {φ : AdelicGL 2 K → ℂ}
    (hφ : ∀ (γ : Gn.N 2 K) (h : AdelicGL 2 K), φ (rationalGL 2 K γ.val * h) = φ h)
    (g : AdelicGL 2 K) :
    PatternUnipotent.constantTerm (maximalParabolicPattern 2 1) φ g =
      ∫ x in s, φ ((upperUnipotent2 x).val * g) ∂(Adele.dx K) := by
  rw [maximalParabolicPattern_two_one,
    PatternUnipotent.constantTerm_eq_coordIntegral (Pattern.full 2) hs hu hφ g]
  let e := (MeasurableEquiv.funUnique (PatternUnipotent.Index (Pattern.full 2)) (Adele K)).symm
  have hmp_e : MeasurePreserving e (Adele.dx K)
      (Measure.pi fun _ : (PatternUnipotent.Index (Pattern.full 2)) => Adele.dx K) := by
    convert (measurePreserving_funUnique (Adele.dx K) (PatternUnipotent.Index (Pattern.full 2))).symm
  have himg : e '' s = Set.pi Set.univ (fun _ : (PatternUnipotent.Index (Pattern.full 2)) => s) := by
    ext f
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      exact hx
    · intro hf
      refine ⟨f default, hf default, ?_⟩
      funext i
      rw [Subsingleton.elim i default]
      rfl
  have mp := hmp_e.restrict_image_emb e.measurableEmbedding s
  rw [← himg]
  exact (mp.integral_comp e.measurableEmbedding
    fun f : (PatternUnipotent.Index (Pattern.full 2)) → Adele K => φ ((PatternUnipotent.grpOfCoords (Pattern.full 2) f).val * g)).symm

/-- At rank `2`, `globalWhittakerCoeff φ g` coincides with the 1D adelic Fourier
integral `∫_{x ∈ s} φ(u(x) g) ψ(-x) dx`. -/
theorem globalWhittakerCoeff2_eq_adeleIntegral
    {s : Set (Adele K)} (hs : MeasurableSet s)
    (hu : ∀ a : Adele K, ∃! h : Adele.principal K, h +ᵥ a ∈ s)
    {φ : AdelicGL 2 K → ℂ}
    (hφ : ∀ (γ : Gn.N 2 K) (h : AdelicGL 2 K), φ (rationalGL 2 K γ.val * h) = φ h)
    (g : AdelicGL 2 K) :
    globalWhittakerCoeff φ g =
      ∫ x in s, φ ((upperUnipotent2 x).val * g) * Adele.psi (-x) ∂(Adele.dx K) := by
  have hD : IsFundamentalDomain (PatternUnipotent.rationalSubgroup (Pattern.full 2) K)
      (PatternUnipotent.domainOfSet (Pattern.full 2) s) (PatternUnipotent.adelicHaar (Pattern.full 2) K) :=
    PatternUnipotent.isFundamentalDomain_domainOfSet (Pattern.full 2) hs hu
  rw [globalWhittakerCoeff_eq_setIntegral hD hφ g]
  let e1 := (PatternUnipotent.homeomorphCoords (Pattern.full 2) K).symm.toMeasurableEquiv
  let e2 := (MeasurableEquiv.funUnique (PatternUnipotent.Index (Pattern.full 2)) (Adele K)).symm
  let e := e2.trans e1
  have hmp2 : MeasurePreserving e2 (Adele.dx K)
      (Measure.pi fun _ : (PatternUnipotent.Index (Pattern.full 2)) => Adele.dx K) := by
    convert (measurePreserving_funUnique (Adele.dx K) (PatternUnipotent.Index (Pattern.full 2))).symm
  have hmp : MeasurePreserving e (Adele.dx K) (PatternUnipotent.adelicHaar (Pattern.full 2) K) :=
    (PatternUnipotent.measurePreserving_homeomorphCoords_symm (Pattern.full 2) K).comp hmp2
  have himg : e '' s = PatternUnipotent.domainOfSet (Pattern.full 2) s := by
    ext u
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      intro ij _
      change (PatternUnipotent.homeomorphCoords (Pattern.full 2) K)
        ((PatternUnipotent.homeomorphCoords (Pattern.full 2) K).symm (e2 x)) ij ∈ s
      rw [(PatternUnipotent.homeomorphCoords (Pattern.full 2) K).apply_symm_apply]
      exact hx
    · intro hu_mem
      refine ⟨(PatternUnipotent.homeomorphCoords (Pattern.full 2) K u) default, hu_mem default (Set.mem_univ _), ?_⟩
      change e1 (e2 ((PatternUnipotent.homeomorphCoords (Pattern.full 2) K u) default)) = u
      have he2 : e2 ((PatternUnipotent.homeomorphCoords (Pattern.full 2) K u) default) =
          PatternUnipotent.homeomorphCoords (Pattern.full 2) K u := by
        funext ij
        rw [Subsingleton.elim ij default]
        rfl
      rw [he2]
      exact (PatternUnipotent.homeomorphCoords (Pattern.full 2) K).symm_apply_apply u
  have mp := hmp.restrict_image_emb e.measurableEmbedding s
  rw [← himg, ← mp.integral_comp e.measurableEmbedding
    (fun u : Gn.N 2 (Adele K) => φ (u.val * g) * ((globalGenericChar 2 K u)⁻¹ : ℂˣ).val)]
  refine setIntegral_congr_fun hs fun x _ => ?_
  have he_eq : e x = upperUnipotent2 x := rfl
  rw [he_eq, globalGenericChar_upperUnipotent2_inv]

/-- Nontrivial rational additive characters integrate to `0` on `𝔸_K / K`. -/
theorem integral_psi_rational_mul_eq_zero
    {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K))
    {a : K} (ha : a ≠ 0) :
    (∫ x in s, Adele.psi (algebraMap K (Adele K) a * x) ∂(Adele.dx K)) = 0 := by
  let χa : Adele K → ℂ := fun x => Adele.psi (algebraMap K (Adele K) a * x)
  have hper : ∀ (h : Adele.principal K) (x : Adele K), χa (h +ᵥ x) = χa x := by
    rintro ⟨_, b, rfl⟩ x
    change Adele.psi (algebraMap K (Adele K) a * (algebraMap K (Adele K) b + x)) =
      Adele.psi (algebraMap K (Adele K) a * x)
    rw [mul_add, AddChar.map_add_eq_mul, ← (algebraMap K (Adele K)).map_mul,
      Adele.psi_diag, one_mul]
  obtain ⟨x₀, hx₀⟩ := Thesis.psi_nondegenerate (K := K) a ha
  have hshift := (Thesis.shift_add hs χa hper x₀).2
  have hmul : (fun x : Adele K => χa (x₀ + x)) = fun x => χa x₀ * χa x := by
    funext x
    dsimp [χa]
    rw [mul_add, AddChar.map_add_eq_mul]
  rw [hmul, integral_const_mul] at hshift
  by_contra hne
  exact hx₀ (mul_right_cancel₀ hne (hshift.trans (one_mul _).symm))

private theorem hasSum_field_zero_add_units {F : Type*} [Field F]
    {c : F → ℂ} (hsum : Summable (fun α : Fˣ => c α.val)) :
    Summable c ∧ (∑' a : F, c a) = c 0 + ∑' α : Fˣ, c α.val := by
  classical
  let c₁ : F → ℂ := fun a => if a = 0 then c 0 else 0
  let c₂ : F → ℂ := fun a => if a = 0 then 0 else c a
  have hc₁ : HasSum c₁ (c 0) := hasSum_ite_eq (0 : F) (c 0)
  have hcomp : (c₂ ∘ (Units.val : Fˣ → F)) = fun α : Fˣ => c α.val := by
    funext α
    dsimp [c₂]
    rw [ite_eq_right α.ne_zero]
  have hsupp : ∀ a ∉ Set.range (Units.val : Fˣ → F), c₂ a = 0 := by
    intro a ha
    dsimp [c₂]
    by_cases h0 : a = 0
    · simp [h0]
    · exact (ha ⟨Units.mk0 a h0, rfl⟩).elim
  have hc₂ : HasSum c₂ (∑' α : Fˣ, c α.val) :=
    (Units.val_injective.hasSum_iff hsupp).mp (hcomp.symm ▸ hsum.hasSum)
  have htot : HasSum (fun a : F => c₁ a + c₂ a) (c 0 + ∑' α : Fˣ, c α.val) :=
    hc₁.add hc₂
  have heq : (fun a : F => c₁ a + c₂ a) = c := by
    funext a
    by_cases h0 : a = 0 <;> simp [c₁, c₂, h0]
  rw [heq] at htot
  exact ⟨htot.summable, htot.tsum_eq⟩

/-- For a left-`P_2(K)`-invariant function `φ : AdelicGL 2 K → ℂ`, the `α`-th Fourier
mode along `N_2(K) \ N_2(𝔸_K)` equals `W_φ(diag(α, 1) g)`. -/
theorem fourierCoeff2_eq_globalWhittakerCoeff
    {s : Set (Adele K)} (hs : MeasurableSet s)
    (hu : ∀ a : Adele K, ∃! h : Adele.principal K, h +ᵥ a ∈ s)
    {φ : AdelicGL 2 K → ℂ} (hmir : IsLeftMirabolicInvariant φ)
    (α : Kˣ) (g : AdelicGL 2 K) :
    (∫ x in s, φ ((upperUnipotent2 x).val * g) *
      Adele.psi (-(algebraMap K (Adele K) α.val * x)) ∂(Adele.dx K)) =
    globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g) := by
  have hN_inv : ∀ (γ : Gn.N 2 K) (h : AdelicGL 2 K), φ (rationalGL 2 K γ.val * h) = φ h :=
    fun γ h => hmir (N_le_mirabolicSubgroup 2 K γ.property) h
  rw [globalWhittakerCoeff2_eq_adeleIntegral hs hu hN_inv]
  let m := mulRationalUnitAdeleEquiv α
  have hmp_m : MeasurePreserving m (Adele.dx K) (Adele.dx K) :=
    adele_measurePreserving_mul_rationalUnit α
  have hs_dom : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
    .mk' hs.nullMeasurableSet hu
  have hsm_dom : IsAddFundamentalDomain (Adele.principal K) (m '' s) (Adele.dx K) :=
    isAddFundamentalDomain_image_mul_rationalUnit α hs hu
  let G : Adele K → ℂ :=
    fun y => φ ((upperUnipotent2 y).val * (rationalGL 2 K (diagFirst2 α) * g)) * Adele.psi (-y)
  have hG_per : ∀ (h : Adele.principal K) (y : Adele K), G (h +ᵥ y) = G y := by
    rintro ⟨_, b, rfl⟩ y
    change φ ((upperUnipotent2 (algebraMap K (Adele K) b + y)).val *
        (rationalGL 2 K (diagFirst2 α) * g)) * Adele.psi (-(algebraMap K (Adele K) b + y)) =
      φ ((upperUnipotent2 y).val * (rationalGL 2 K (diagFirst2 α) * g)) * Adele.psi (-y)
    rw [upperUnipotent2_add]
    change φ (((upperUnipotent2 (algebraMap K (Adele K) b)).val * (upperUnipotent2 y).val) *
        (rationalGL 2 K (diagFirst2 α) * g)) * Adele.psi (-(algebraMap K (Adele K) b + y)) = _
    rw [← rationalGL_upperUnipotent2 b, mul_assoc, hN_inv (upperUnipotent2 b),
      neg_add, AddChar.map_add_eq_mul, ← map_neg, Adele.psi_diag, one_mul]
  have hpt : ∀ x : Adele K,
      φ ((upperUnipotent2 x).val * g) * Adele.psi (-(algebraMap K (Adele K) α.val * x)) =
        G (m x) := by
    intro x
    dsimp [G]
    have hd_mem : diagFirst2 α ∈ mirabolicSubgroup 2 K := diagFirst2_mem_mirabolicSubgroup α
    have hconj : (upperUnipotent2 (m x)).val * (rationalGL 2 K (diagFirst2 α) * g) =
        rationalGL 2 K (diagFirst2 α) * ((upperUnipotent2 x).val * g) := by
      change (upperUnipotent2 (algebraMap K (Adele K) α.val * x)).val *
        (rationalGL 2 K (diagFirst2 α) * g) = _
      rw [← mul_assoc, ← rationalGL_diagFirst2_mul_upperUnipotent2, mul_assoc]
    rw [hconj, hmir hd_mem ((upperUnipotent2 x).val * g)]
    rfl
  simp_rw [hpt]
  have mp_res := hmp_m.restrict_image_emb m.toHomeomorph.toMeasurableEquiv.measurableEmbedding s
  rw [mp_res.integral_comp m.toHomeomorph.toMeasurableEquiv.measurableEmbedding G]
  exact hsm_dom.setIntegral_eq hs_dom hG_per

/-- **Rank-2 global Fourier–Whittaker expansion** (`[JL70, §11]` / `[Shalika 1974]`):
for every continuous left-`P_2(K)`-invariant function `φ : AdelicGL 2 K → ℂ`
(in particular every continuous left-`GL_2(K)`-invariant function) and every
`g ∈ AdelicGL 2 K` at which the global Whittaker coefficients are summable over `Kˣ`,
`φ(g) = C_{1,1} φ(g) + ∑_{α ∈ Kˣ} W_φ(diag(α, 1) g)`. -/
theorem rankTwo_fourierWhittaker_expansion
    {φ : AdelicGL 2 K → ℂ} (hcont : Continuous φ) (hmir : IsLeftMirabolicInvariant φ)
    (g : AdelicGL 2 K)
    (hsum : Summable (fun α : Kˣ =>
      globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g))) :
    φ g = PatternUnipotent.constantTerm (maximalParabolicPattern 2 1) φ g +
      ∑' α : Kˣ, globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g) := by
  classical
  obtain ⟨s, hs_meas, -, hu⟩ := exists_compact_exact_adele_domain K
  have hs_dom : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
    .mk' hs_meas.nullMeasurableSet hu
  have hvol : Adele.dx K s ≠ ⊤ := by
    rw [adele_dx_domain_eq_one hs_dom]
    exact ENNReal.one_ne_top
  have hN_inv : ∀ (γ : Gn.N 2 K) (h : AdelicGL 2 K), φ (rationalGL 2 K γ.val * h) = φ h :=
    fun γ h => hmir (N_le_mirabolicSubgroup 2 K γ.property) h
  let D := algebraMap K (Adele K)
  let χ (a : K) : AddChar (Adele K) ℂ :=
    { toFun := fun x => Adele.psi (D a * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  let f : Adele K → ℂ := fun x => φ ((upperUnipotent2 x).val * g)
  have hf_cont : Continuous f :=
    hcont.comp ((continuous_subtype_val.comp continuous_upperUnipotent2).mul continuous_const)
  have hf_per : ∀ (h : Adele.principal K) (x : Adele K), f (h +ᵥ x) = f x := by
    rintro ⟨_, b, rfl⟩ x
    dsimp [f]
    change φ ((upperUnipotent2 (D b + x)).val * g) = _
    rw [upperUnipotent2_add]
    change φ (((upperUnipotent2 (D b)).val * (upperUnipotent2 x).val) * g) = _
    rw [← rationalGL_upperUnipotent2 b, mul_assoc, hN_inv (upperUnipotent2 b)]
  let c : K → ℂ := fun a =>
    if ha : a = 0 then PatternUnipotent.constantTerm (maximalParabolicPattern 2 1) φ g
    else globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 (Units.mk0 a ha)) * g)
  have hc_units : (fun α : Kˣ => c α.val) =
      fun α : Kˣ => globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g) := by
    funext α
    dsimp [c]
    rw [dite_eq_right α.ne_zero]
    simp
  obtain ⟨hc_sum, hc_tsum⟩ := hasSum_field_zero_add_units (c := c) (hc_units.symm ▸ hsum)
  have := Adele.compact_quotient K
  have hχ_per (a : K) (h : Adele.principal K) : χ a h = 1 := by
    obtain ⟨_, b, rfl⟩ := h
    change Adele.psi (D a * D b) = 1
    rw [← map_mul]
    exact Adele.psi_diag _
  have hseries := Thesis.quotient_series hs_dom hvol χ
    (fun _ => Adele.continuous_psi.comp (continuous_const.mul continuous_id))
    (fun x => by change Adele.psi (D 0 * x) = 1; simp)
    (fun a b x => by change Adele.psi (D (a + b) * x) = _; rw [map_add, add_mul, AddChar.map_add_eq_mul]; rfl)
    (fun _ _ => Adele.norm_psi _)
    hχ_per
    (fun x hx => Adele.psi_separates x fun a => by rw [mul_comm]; exact hx a)
    Thesis.psi_nondegenerate
    f hf_cont hf_per c hc_sum ?_
  · rw [adele_dx_domain_real_eq_one hs_dom, Complex.ofReal_one, one_mul] at hseries
    have hf0 : f 0 = φ g := by
      dsimp [f]
      rw [upperUnipotent2_zero]
      simp
    rw [hf0] at hseries
    rw [← hseries, hc_tsum]
    have hc0 : c 0 = PatternUnipotent.constantTerm (maximalParabolicPattern 2 1) φ g := by simp [c]
    rw [hc0, hc_units]
  · intro a
    by_cases ha : a = 0
    · subst ha
      dsimp [c]
      rw [dite_eq_left rfl, constantTerm2_eq_adeleIntegral hs_meas hu hN_inv g]
      refine setIntegral_congr_fun hs_meas fun x _ => ?_
      change f x * Adele.psi (D (-0) * x) = f x
      simp
    · dsimp [c]
      rw [dite_eq_right ha]
      have hneg : ∀ x : Adele K, (χ (-a)) x = Adele.psi (-(D a * x)) := by
        intro x
        change Adele.psi (D (-a) * x) = _
        rw [map_neg, neg_mul]
      simp_rw [hneg]
      exact fourierCoeff2_eq_globalWhittakerCoeff hs_meas hu hmir (Units.mk0 a ha) g

/-- For a cuspidal automorphic function `φ` on `AdelicGL 2 K`,
`φ(g) = ∑_{α ∈ Kˣ} W_φ(diag(α, 1) g)` whenever the Whittaker coefficients at `g` are summable. -/
theorem rankTwo_cuspidal_fourierWhittaker_expansion
    {φ : AdelicGL 2 K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (g : AdelicGL 2 K)
    (hsum : Summable (fun α : Kˣ =>
      globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g))) :
    φ g = ∑' α : Kˣ, globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g) := by
  have hmir : IsLeftMirabolicInvariant φ := fun γ _ h => hφ.left_invariant γ h
  rw [rankTwo_fourierWhittaker_expansion hφ.continuous hmir g hsum,
    hφ.maximalConstantTerm_eq_zero (le_refl 1) (by omega : 1 < 2) g, zero_add]

/-- **Unconditional rank-2 global Whittaker injectivity**:
a continuous cuspidal function `φ : AdelicGL 2 K → ℂ` vanishes identically if and only
if its global Whittaker functional `globalWhittakerCoeff φ` vanishes identically
(compare Jacquet–Langlands, *Automorphic Forms on GL(2)*, LNM 114 (1970), §11, p. 178
in the 1970 typeset edition). -/
theorem rankTwo_cuspidal_eq_zero_iff_whittaker_eq_zero
    {φ : AdelicGL 2 K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ) :
    φ = 0 ↔ globalWhittakerCoeff φ = 0 := by
  constructor
  · rintro rfl
    funext g
    simp [globalWhittakerCoeff]
  · intro hW
    funext g
    have hsum : Summable (fun α : Kˣ =>
        globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g)) := by
      simp [hW]
    rw [rankTwo_cuspidal_fourierWhittaker_expansion hφ g hsum]
    simp [hW]

/-- A continuous global generic Whittaker function on `AdelicGL 2 K` satisfying
local normal `Kˣ`-summability (a neighborhood-uniform summable majorant `B : Kˣ → ℝ`)
along the mirabolic torus `diag(α, 1)`. -/
structure IsGlobalRankTwoWhittakerFunction (W : AdelicGL 2 K → ℂ) : Prop where
  continuous : Continuous W
  unipotent_mul :
    ∀ (x : Adele K) (g : AdelicGL 2 K),
      W ((upperUnipotent2 x).val * g) = Adele.psi x * W g
  locally_normal_summable :
    ∀ g₀ : AdelicGL 2 K, ∃ V ∈ 𝓝 g₀, ∃ B : Kˣ → ℝ,
      Summable B ∧ ∀ α : Kˣ, ∀ g ∈ V, ‖W (rationalGL 2 K (diagFirst2 α) * g)‖ ≤ B α

/-- The mirabolic Whittaker periodization `U_W(g) = ∑_{α ∈ Kˣ} W(diag(α, 1) g)`. -/
def mirabolicWhittakerPeriod (W : AdelicGL 2 K → ℂ) (g : AdelicGL 2 K) : ℂ :=
  ∑' α : Kˣ, W (rationalGL 2 K (diagFirst2 α) * g)

/-- Uniform `Kˣ`-summability bound for a `IsGlobalRankTwoWhittakerFunction` on any
compact subset of `AdelicGL 2 K`. -/
private theorem exists_compact_uniform_bound
    {W : AdelicGL 2 K → ℂ} (hW : IsGlobalRankTwoWhittakerFunction W)
    {C : Set (AdelicGL 2 K)} (hC : IsCompact C) :
    ∃ B : Kˣ → ℝ, (∀ α : Kˣ, 0 ≤ B α) ∧ Summable B ∧
      ∀ α : Kˣ, ∀ g ∈ C, ‖W (rationalGL 2 K (diagFirst2 α) * g)‖ ≤ B α := by
  classical
  choose V hV_nhds B hB_sum hB_bound using hW.locally_normal_summable
  have hopen : ∀ g₀ : AdelicGL 2 K, IsOpen (interior (V g₀)) := fun _ => isOpen_interior
  have hcov : C ⊆ ⋃ g₀ : AdelicGL 2 K, interior (V g₀) :=
    fun g₀ _ => Set.mem_iUnion.mpr ⟨g₀, mem_interior_iff_mem_nhds.mpr (hV_nhds g₀)⟩
  obtain ⟨F, hF_cov⟩ := hC.elim_finite_subcover (fun g₀ => interior (V g₀)) hopen hcov
  have hB_nonneg : ∀ (g₀ : AdelicGL 2 K) (α : Kˣ), 0 ≤ B g₀ α :=
    fun g₀ α => (norm_nonneg _).trans (hB_bound g₀ α g₀ (mem_of_mem_nhds (hV_nhds g₀)))
  let BK : Kˣ → ℝ := fun α => ∑ g₀ ∈ F, B g₀ α
  refine ⟨BK, fun α => Finset.sum_nonneg fun g₀ _ => hB_nonneg g₀ α,
    summable_sum fun g₀ _ => hB_sum g₀, ?_⟩
  intro α g hg
  obtain ⟨g₀, hg₀_mem, hg_in⟩ := Set.mem_iUnion₂.mp (hF_cov hg)
  have h1 : ‖W (rationalGL 2 K (diagFirst2 α) * g)‖ ≤ B g₀ α :=
    hB_bound g₀ α g (interior_subset hg_in)
  exact h1.trans (Finset.single_le_sum (fun x _ => hB_nonneg x α) hg₀_mem)

theorem continuous_mirabolicWhittakerPeriod
    {W : AdelicGL 2 K → ℂ} (hW : IsGlobalRankTwoWhittakerFunction W) :
    Continuous (mirabolicWhittakerPeriod W) := by
  refine continuous_iff_continuousAt.mpr fun g₀ => ?_
  obtain ⟨V, hV_nhds, B, hB_sum, hB_bound⟩ := hW.locally_normal_summable g₀
  refine (continuousOn_tsum
    (fun α => (hW.continuous.comp (continuous_const.mul continuous_id)).continuousOn)
    hB_sum fun α g hg => hB_bound α g hg).continuousAt hV_nhds

/-- `mirabolicWhittakerPeriod W` is automatically left-invariant under `P_2(K)`. -/
theorem isLeftMirabolicInvariant_mirabolicWhittakerPeriod
    {W : AdelicGL 2 K → ℂ} (hW : IsGlobalRankTwoWhittakerFunction W) :
    IsLeftMirabolicInvariant (mirabolicWhittakerPeriod W) := by
  intro γ hγ g
  obtain ⟨b, β, rfl⟩ := mirabolicSubgroup2_eq_upperUnipotent2_mul_diagFirst2 hγ
  dsimp [mirabolicWhittakerPeriod]
  have hterm : ∀ α : Kˣ,
      W (rationalGL 2 K (diagFirst2 α) *
        (rationalGL 2 K ((upperUnipotent2 b).val * diagFirst2 β) * g)) =
      W (rationalGL 2 K (diagFirst2 (α * β)) * g) := by
    intro α
    rw [map_mul, ← mul_assoc, ← mul_assoc, rationalGL_upperUnipotent2 b,
      rationalGL_diagFirst2_mul_upperUnipotent2, ← map_mul, mul_assoc, mul_assoc,
      hW.unipotent_mul, Adele.psi_diag, one_mul, ← mul_assoc, ← map_mul, ← diagFirst2_mul]
  simp_rw [hterm]
  exact (Equiv.mulRight β).tsum_eq fun α => W (rationalGL 2 K (diagFirst2 α) * g)

/-- The maximal parabolic `(1, 1)` constant term of `mirabolicWhittakerPeriod W`
vanishes identically (from the proof of Theorem 11.3 in Jacquet–Langlands,
*Automorphic Forms on GL(2)*, LNM 114 (1970), §11; compare Lemma 6.1 of
Cogdell–Piatetski-Shapiro, *Publ. Math. IHÉS* 79 (1994), p. 177). -/
theorem constantTerm_mirabolicWhittakerPeriod_eq_zero
    {W : AdelicGL 2 K → ℂ} (hW : IsGlobalRankTwoWhittakerFunction W)
    (g : AdelicGL 2 K) :
    PatternUnipotent.constantTerm (maximalParabolicPattern 2 1) (mirabolicWhittakerPeriod W) g = 0 := by
  obtain ⟨s, hs_meas, ⟨S_comp, hS_comp, hsS⟩, hu⟩ := exists_compact_exact_adele_domain K
  have hs_dom : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
    .mk' hs_meas.nullMeasurableSet hu
  have hmir := isLeftMirabolicInvariant_mirabolicWhittakerPeriod hW
  have hN_inv : ∀ (γ : Gn.N 2 K) (h : AdelicGL 2 K),
      mirabolicWhittakerPeriod W (rationalGL 2 K γ.val * h) = mirabolicWhittakerPeriod W h :=
    fun γ h => hmir (N_le_mirabolicSubgroup 2 K γ.property) h
  rw [constantTerm2_eq_adeleIntegral hs_meas hu hN_inv g]
  let orbitMap : Adele K → AdelicGL 2 K := fun x => (upperUnipotent2 x).val * g
  have horbit_cont : Continuous orbitMap :=
    (continuous_subtype_val.comp continuous_upperUnipotent2).mul continuous_const
  obtain ⟨BK, hBK_nonneg, hBK_sum, hBK_bound⟩ :=
    exists_compact_uniform_bound hW (hS_comp.image horbit_cont)
  let ν : Measure (Adele K) := (Adele.dx K).restrict s
  let term (α : Kˣ) (x : Adele K) : ℂ :=
    W (rationalGL 2 K (diagFirst2 α) * ((upperUnipotent2 x).val * g))
  have hterm_meas : ∀ α : Kˣ, AEStronglyMeasurable (term α) ν := fun α =>
    (hW.continuous.comp (continuous_const.mul horbit_cont)).aestronglyMeasurable
  have hterm_lint : (∑' α : Kˣ, ∫⁻ x, ‖term α x‖ₑ ∂ν) ≠ ⊤ := by
    have hle_each : ∀ α : Kˣ, (∫⁻ x, ‖term α x‖ₑ ∂ν) ≤ ENNReal.ofReal (BK α) := by
      intro α
      have hae : ∀ᵐ x ∂ν, ‖term α x‖ₑ ≤ ENNReal.ofReal (BK α) := by
        rw [ae_restrict_iff' hs_meas]
        refine Eventually.of_forall fun x hx => ?_
        have hn : ‖term α x‖ₑ = ENNReal.ofReal ‖term α x‖ :=
          (ENNReal.ofReal_coe_nnreal).symm
        rw [hn]
        exact ENNReal.ofReal_le_ofReal
          (hBK_bound α (orbitMap x) ⟨x, hsS hx, rfl⟩)
      calc
        (∫⁻ x, ‖term α x‖ₑ ∂ν) ≤ ∫⁻ _, ENNReal.ofReal (BK α) ∂ν := lintegral_mono_ae hae
        _ = ENNReal.ofReal (BK α) * ν Set.univ := by simp
        _ = ENNReal.ofReal (BK α) := by
          dsimp [ν]
          rw [Measure.restrict_apply_univ, adele_dx_domain_eq_one hs_dom, mul_one]
    have htsum_le : (∑' α : Kˣ, ∫⁻ x, ‖term α x‖ₑ ∂ν) ≤
        ENNReal.ofReal (∑' α : Kˣ, BK α) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hBK_nonneg hBK_sum]
      exact ENNReal.tsum_le_tsum hle_each
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
  change (∫ x, (∑' α : Kˣ, term α x) ∂ν) = 0
  rw [integral_tsum hterm_meas hterm_lint]
  have hzero_each : ∀ α : Kˣ, (∫ x, term α x ∂ν) = 0 := by
    intro α
    have hpt : ∀ x : Adele K,
        term α x = W (rationalGL 2 K (diagFirst2 α) * g) *
          Adele.psi (algebraMap K (Adele K) α.val * x) := by
      intro x
      dsimp [term]
      rw [← mul_assoc, rationalGL_diagFirst2_mul_upperUnipotent2, mul_assoc,
        hW.unipotent_mul, mul_comm]
    simp_rw [hpt]
    dsimp [ν]
    rw [integral_const_mul, integral_psi_rational_mul_eq_zero hs_dom α.ne_zero, mul_zero]
  simp_rw [hzero_each, tsum_zero]

/-- The global Whittaker functional of `mirabolicWhittakerPeriod W` recovers `W` identically. -/
theorem globalWhittakerCoeff_mirabolicWhittakerPeriod
    {W : AdelicGL 2 K → ℂ} (hW : IsGlobalRankTwoWhittakerFunction W)
    (g : AdelicGL 2 K) :
    globalWhittakerCoeff (mirabolicWhittakerPeriod W) g = W g := by
  classical
  obtain ⟨s, hs_meas, ⟨S_comp, hS_comp, hsS⟩, hu⟩ := exists_compact_exact_adele_domain K
  have hs_dom : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
    .mk' hs_meas.nullMeasurableSet hu
  have hmir := isLeftMirabolicInvariant_mirabolicWhittakerPeriod hW
  have hN_inv : ∀ (γ : Gn.N 2 K) (h : AdelicGL 2 K),
      mirabolicWhittakerPeriod W (rationalGL 2 K γ.val * h) = mirabolicWhittakerPeriod W h :=
    fun γ h => hmir (N_le_mirabolicSubgroup 2 K γ.property) h
  rw [globalWhittakerCoeff2_eq_adeleIntegral hs_meas hu hN_inv g]
  let orbitMap : Adele K → AdelicGL 2 K := fun x => (upperUnipotent2 x).val * g
  have horbit_cont : Continuous orbitMap :=
    (continuous_subtype_val.comp continuous_upperUnipotent2).mul continuous_const
  obtain ⟨BK, hBK_nonneg, hBK_sum, hBK_bound⟩ :=
    exists_compact_uniform_bound hW (hS_comp.image horbit_cont)
  let ν : Measure (Adele K) := (Adele.dx K).restrict s
  let term (α : Kˣ) (x : Adele K) : ℂ :=
    W (rationalGL 2 K (diagFirst2 α) * ((upperUnipotent2 x).val * g)) * Adele.psi (-x)
  have hterm_eq : ∀ x : Adele K,
      mirabolicWhittakerPeriod W ((upperUnipotent2 x).val * g) * Adele.psi (-x) =
        ∑' α : Kˣ, term α x := by
    intro x
    dsimp [mirabolicWhittakerPeriod, term]
    rw [tsum_mul_right]
  simp_rw [hterm_eq]
  have hterm_meas : ∀ α : Kˣ, AEStronglyMeasurable (term α) ν := fun α =>
    ((hW.continuous.comp (continuous_const.mul horbit_cont)).mul
      (Adele.continuous_psi.comp continuous_neg)).aestronglyMeasurable
  have hterm_lint : (∑' α : Kˣ, ∫⁻ x, ‖term α x‖ₑ ∂ν) ≠ ⊤ := by
    have hle_each : ∀ α : Kˣ, (∫⁻ x, ‖term α x‖ₑ ∂ν) ≤ ENNReal.ofReal (BK α) := by
      intro α
      have hae : ∀ᵐ x ∂ν, ‖term α x‖ₑ ≤ ENNReal.ofReal (BK α) := by
        rw [ae_restrict_iff' hs_meas]
        refine Eventually.of_forall fun x hx => ?_
        have hn : ‖term α x‖ₑ = ENNReal.ofReal ‖term α x‖ :=
          (ENNReal.ofReal_coe_nnreal).symm
        rw [hn]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [term]
        rw [norm_mul, Adele.norm_psi, mul_one]
        exact hBK_bound α (orbitMap x) ⟨x, hsS hx, rfl⟩
      calc
        (∫⁻ x, ‖term α x‖ₑ ∂ν) ≤ ∫⁻ _, ENNReal.ofReal (BK α) ∂ν := lintegral_mono_ae hae
        _ = ENNReal.ofReal (BK α) * ν Set.univ := by simp
        _ = ENNReal.ofReal (BK α) := by
          dsimp [ν]
          rw [Measure.restrict_apply_univ, adele_dx_domain_eq_one hs_dom, mul_one]
    have htsum_le : (∑' α : Kˣ, ∫⁻ x, ‖term α x‖ₑ ∂ν) ≤
        ENNReal.ofReal (∑' α : Kˣ, BK α) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hBK_nonneg hBK_sum]
      exact ENNReal.tsum_le_tsum hle_each
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
  change (∫ x, (∑' α : Kˣ, term α x) ∂ν) = W g
  rw [integral_tsum hterm_meas hterm_lint, tsum_eq_single (1 : Kˣ)]
  · have hpt1 : ∀ x : Adele K, term 1 x = W g := by
      intro x
      dsimp [term]
      rw [diagFirst2_one, map_one, one_mul, hW.unipotent_mul, mul_right_comm,
        ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]
    simp_rw [hpt1]
    dsimp [ν]
    rw [setIntegral_const, adele_dx_domain_real_eq_one hs_dom, one_smul]
  · intro α hα1
    have hpt : ∀ x : Adele K,
        term α x = W (rationalGL 2 K (diagFirst2 α) * g) *
          Adele.psi (algebraMap K (Adele K) (α.val - 1) * x) := by
      intro x
      dsimp [term]
      rw [← mul_assoc, rationalGL_diagFirst2_mul_upperUnipotent2, mul_assoc,
        hW.unipotent_mul]
      have hpsi : Adele.psi (algebraMap K (Adele K) α.val * x) * Adele.psi (-x) =
          Adele.psi (algebraMap K (Adele K) (α.val - 1) * x) := by
        rw [← AddChar.map_add_eq_mul, map_sub, sub_mul, map_one, one_mul, sub_eq_add_neg]
      rw [mul_comm (Adele.psi _) (W _), mul_assoc, hpsi]
    simp_rw [hpt]
    have hne : α.val - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h => hα1 (Units.ext h)
    dsimp [ν]
    rw [integral_const_mul, integral_psi_rational_mul_eq_zero hs_dom hne, mul_zero]

/-- **Jacquet–Langlands rank-two mirabolic Whittaker periodization criterion**
(algebraic and Fourier periodization step in the proof of Theorem 11.3 of
Jacquet–Langlands, *Automorphic Forms on GL(2)*, LNM 114 (1970), §11, pp. 183–184 in
the 1970 typeset edition): for any `W : AdelicGL 2 K → ℂ` satisfying
`IsGlobalRankTwoWhittakerFunction W` (including local normal `Kˣ`-summability via a
neighborhood-uniform summable majorant along `diag(α, 1)`), its mirabolic Whittaker
periodization `U_W(g) = ∑_{α ∈ Kˣ} W(diag(α, 1) g)` satisfies
`IsCuspidalAutomorphicFunction U_W` if and only if `U_W(w₂ g) = U_W(g)` for all
`g ∈ AdelicGL 2 K`, where `w₂ = weylElement2 K = ((0, 1), (-1, 0))`. -/
theorem mirabolicWhittakerPeriod_isCuspidal_iff
    {W : AdelicGL 2 K → ℂ} (hW : IsGlobalRankTwoWhittakerFunction W) :
    IsCuspidalAutomorphicFunction (mirabolicWhittakerPeriod W) ↔
      ∀ g : AdelicGL 2 K,
        mirabolicWhittakerPeriod W (rationalGL 2 K (weylElement2 K) * g) =
          mirabolicWhittakerPeriod W g := by
  have hcont := continuous_mirabolicWhittakerPeriod hW
  have hmir := isLeftMirabolicInvariant_mirabolicWhittakerPeriod hW
  constructor
  · intro hcusp g
    exact hcusp.left_invariant (weylElement2 K) g
  · intro hweyl
    have hinv : IsLeftRationalGLInvariant (mirabolicWhittakerPeriod W) :=
      (isLeftRationalGLInvariant2_iff_mirabolic_and_weyl2 _).mpr ⟨hmir, hweyl⟩
    refine (isCuspidalAutomorphicFunction_iff_maximalConstantTerms_eq_zero hcont hinv).mpr ?_
    intro p hp1 hp2 g
    have hp_eq : p = 1 := by omega
    subst hp_eq
    exact constantTerm_mirabolicWhittakerPeriod_eq_zero hW g

private theorem continuous_setIntegral_of_compact_superset
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y]
    {μ : Measure X} {s : Set X} (hs_meas : MeasurableSet s)
    (hs_lt_top : μ s < ⊤) (hvol_one : μ.real s = 1)
    {S_comp : Set X} (hS_comp : IsCompact S_comp) (hsS : s ⊆ S_comp)
    {F : X → Y → ℂ} (hF : Continuous (fun p : X × Y => F p.1 p.2)) :
    Continuous (fun y : Y => ∫ x in s, F x y ∂μ) := by
  have hint : ∀ y : Y, IntegrableOn (fun x => F x y) s μ := by
    intro y
    have hfy_cont : Continuous (fun x : X => F x y) :=
      hF.comp (continuous_id.prodMk continuous_const)
    let Cy : ℝ := sSup (insert 0 ((fun x : X => ‖F x y‖) '' S_comp))
    have hbdd : BddAbove (insert 0 ((fun x : X => ‖F x y‖) '' S_comp)) :=
      ((hS_comp.image hfy_cont.norm).bddAbove).insert 0
    refine IntegrableOn.of_bound hs_lt_top hfy_cont.aestronglyMeasurable Cy ?_
    rw [ae_restrict_iff' hs_meas]
    exact Eventually.of_forall fun x hx =>
      le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨x, hsS hx, rfl⟩)
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 2 := half_pos hε
  have hdiff_cont : Continuous (fun p : X × Y => ‖F p.1 p.2 - F p.1 y₀‖) :=
    (hF.sub (hF.comp (continuous_fst.prodMk continuous_const))).norm
  have htube : ∀ x ∈ S_comp,
      {p : X × Y | ‖F p.1 p.2 - F p.1 y₀‖ < ε / 2} ∈ 𝓝 (x, y₀) := by
    intro x _
    refine (isOpen_lt hdiff_cont continuous_const).mem_nhds ?_
    change ‖F x y₀ - F x y₀‖ < ε / 2
    rwa [sub_self, norm_zero]
  choose Ux Vx hUx_open hUx_mem hVx_open hVx_mem hsub using fun x (hx : x ∈ S_comp) =>
    mem_nhds_prod_iff'.mp (htube x hx)
  obtain ⟨G, hG_cov⟩ := hS_comp.elim_nhds_subcover'
    (fun x hx => Ux x hx) (fun x hx => (hUx_open x hx).mem_nhds (hUx_mem x hx))
  have hV_nhds : (⋂ i ∈ G, Vx i.1 i.2) ∈ 𝓝 y₀ :=
    (biInter_finset_mem G).mpr fun i _ => (hVx_open i.1 i.2).mem_nhds (hVx_mem i.1 i.2)
  filter_upwards [hV_nhds] with y hy
  have hpt_le : ∀ x ∈ s, ‖F x y - F x y₀‖ ≤ ε / 2 := by
    intro x hx
    obtain ⟨i, hiG, hxi⟩ := Set.mem_iUnion₂.mp (hG_cov (hsS hx))
    have hyi : y ∈ Vx i.1 i.2 := Set.mem_iInter₂.mp hy i hiG
    have hmem : (x, y) ∈ Ux i.1 i.2 ×ˢ Vx i.1 i.2 := ⟨hxi, hyi⟩
    have hlt : ‖F x y - F x y₀‖ < ε / 2 := hsub i.1 i.2 hmem
    exact le_of_lt hlt
  rw [dist_eq_norm, ← integral_sub (hint y) (hint y₀)]
  calc
    ‖∫ x in s, (F x y - F x y₀) ∂μ‖ ≤ (ε / 2) * μ.real s :=
      norm_setIntegral_le_of_norm_le_const hs_lt_top hpt_le
    _ = ε / 2 := by rw [hvol_one, mul_one]
    _ < ε := half_lt_self hε

/-- One-directional cuspidal-to-Whittaker recovery for `GL_2(𝔸_K)`:
if `φ` satisfies `IsCuspidalAutomorphicFunction φ` and `globalWhittakerCoeff φ` admits a
neighborhood-uniform summable majorant over `Kˣ` along `diag(α, 1)` (local normal
summability), then `globalWhittakerCoeff φ` satisfies `IsGlobalRankTwoWhittakerFunction`
and its mirabolic periodization `mirabolicWhittakerPeriod (globalWhittakerCoeff φ)`
recovers `φ`. -/
theorem isGlobalRankTwoWhittakerFunction_of_cuspidal
    {φ : AdelicGL 2 K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (hloc : ∀ g₀ : AdelicGL 2 K, ∃ V ∈ 𝓝 g₀, ∃ B : Kˣ → ℝ,
      Summable B ∧ ∀ α : Kˣ, ∀ g ∈ V,
        ‖globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g)‖ ≤ B α) :
    IsGlobalRankTwoWhittakerFunction (globalWhittakerCoeff φ) ∧
      mirabolicWhittakerPeriod (globalWhittakerCoeff φ) = φ := by
  have hN_inv : ∀ (γ : Gn.N 2 K) (h : AdelicGL 2 K), φ (rationalGL 2 K γ.val * h) = φ h :=
    fun γ h => hφ.left_invariant γ.val h
  have hW_cont : Continuous (globalWhittakerCoeff φ) := by
    obtain ⟨s, hs_meas, ⟨S_comp, hS_comp, hsS⟩, hu⟩ := exists_compact_exact_adele_domain K
    have hs_dom : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
      .mk' hs_meas.nullMeasurableSet hu
    have hs_lt_top : (Adele.dx K) s < ⊤ := by
      rw [adele_dx_domain_eq_one hs_dom]
      exact ENNReal.one_lt_top
    have heq : globalWhittakerCoeff φ =
        fun g => ∫ x in s, φ ((upperUnipotent2 x).val * g) * Adele.psi (-x) ∂(Adele.dx K) :=
      funext fun g => globalWhittakerCoeff2_eq_adeleIntegral hs_meas hu hN_inv g
    rw [heq]
    exact continuous_setIntegral_of_compact_superset hs_meas hs_lt_top
      (adele_dx_domain_real_eq_one hs_dom) hS_comp hsS
      ((hφ.continuous.comp
        (((continuous_subtype_val.comp continuous_upperUnipotent2).comp continuous_fst).mul
          continuous_snd)).mul
        ((Adele.continuous_psi.comp continuous_neg).comp continuous_fst))
  refine ⟨⟨hW_cont, ?_, hloc⟩, ?_⟩
  · intro x g
    rw [globalWhittakerCoeff_unipotent_mul hN_inv (upperUnipotent2 x) g,
      globalGenericChar_upperUnipotent2]
  · funext g
    obtain ⟨V, hV_nhds, B, hB_sum, hB_bound⟩ := hloc g
    have hsum_g : Summable (fun α : Kˣ =>
        globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g)) :=
      hB_sum.of_norm_bounded fun α => hB_bound α g (mem_of_mem_nhds hV_nhds)
    exact (rankTwo_cuspidal_fourierWhittaker_expansion hφ g hsum_g).symm

section NonzeroRankTwoWhittakerWitness

private theorem continuous_if_isClopen {Y : Type*} [TopologicalSpace Y]
    {S : Set Y} (hS : IsClopen S) [DecidablePred (· ∈ S)]
    {f₁ f₂ : Y → ℂ} (hf₁ : ContinuousOn f₁ S) (hf₂ : Continuous f₂) :
    Continuous (fun y => if y ∈ S then f₁ y else f₂ y) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  by_cases hy₀ : y₀ ∈ S
  · have hnhds : S ∈ 𝓝 y₀ := hS.2.mem_nhds hy₀
    refine ((hf₁ y₀ hy₀).continuousAt hnhds).congr ?_
    filter_upwards [hnhds] with y hy
    simp [hy]
  · have hnhds : Sᶜ ∈ 𝓝 y₀ := hS.compl.2.mem_nhds hy₀
    refine hf₂.continuousAt.congr ?_
    filter_upwards [hnhds] with y hy
    have hnot : y ∉ S := hy
    simp [hnot]

private theorem continuous_placeGL_val (v : Place K) :
    Continuous (fun g : PlaceGL 2 v => (g.val : Matrix (Fin 2) (Fin 2) v.Completion)) :=
  Units.continuous_val

private theorem continuous_placeGL_entry (v : Place K) (i j : Fin 2) :
    Continuous (fun g : PlaceGL 2 v => g i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuous_placeGL_val v))

private def finWhittakerSetA (v : FinPlace K) : Set (FinitePlaceGL 2 v) :=
  {g | ‖g.val.det‖ = 1 ∧ ‖g 1 0‖ ≤ 1 ∧ ‖g 1 1‖ = 1}

private def finWhittakerSetB (v : FinPlace K) : Set (FinitePlaceGL 2 v) :=
  {g | ‖g.val.det‖ = 1 ∧ ‖g 1 0‖ = 1 ∧ ‖g 1 1‖ < 1}

private theorem isClopen_norm_eq_one_fin (v : FinPlace K) :
    IsClopen {x : (Place.fin v).Completion | ‖x‖ = 1} := by
  have heq : {x : (Place.fin v).Completion | ‖x‖ = 1} =
      Metric.closedBall (0 : (Place.fin v).Completion) 1 \
        Metric.ball (0 : (Place.fin v).Completion) 1 := by
    ext x
    change ‖x‖ = 1 ↔ x ∈ Metric.closedBall 0 1 ∧ x ∉ Metric.ball 0 1
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right]
    exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => le_antisymm h1 (not_lt.mp h2)⟩
  rw [heq]
  exact (IsUltrametricDist.isClopen_closedBall 0 one_ne_zero).diff
    (IsUltrametricDist.isClopen_ball 0 1)

private theorem isClopen_finWhittakerSetA (v : FinPlace K) :
    IsClopen (finWhittakerSetA v) := by
  have hdet : Continuous (fun g : FinitePlaceGL 2 v => g.val.det) :=
    (continuous_placeGL_val (Place.fin v)).matrix_det
  have h10 := continuous_placeGL_entry (Place.fin v) 1 0
  have h11 := continuous_placeGL_entry (Place.fin v) 1 1
  have hc1 : IsClopen {g : FinitePlaceGL 2 v | ‖g.val.det‖ = 1} :=
    (isClopen_norm_eq_one_fin v).preimage hdet
  have hc2 : IsClopen {g : FinitePlaceGL 2 v | ‖g 1 0‖ ≤ 1} := by
    have he : {g : FinitePlaceGL 2 v | ‖g 1 0‖ ≤ 1} =
        (fun g : FinitePlaceGL 2 v => g 1 0) ⁻¹' Metric.closedBall 0 1 := by
      ext g; simp [dist_zero_right]
    rw [he]
    exact (IsUltrametricDist.isClopen_closedBall 0 one_ne_zero).preimage h10
  have hc3 : IsClopen {g : FinitePlaceGL 2 v | ‖g 1 1‖ = 1} :=
    (isClopen_norm_eq_one_fin v).preimage h11
  exact hc1.inter (hc2.inter hc3)

private theorem isClopen_finWhittakerSetB (v : FinPlace K) :
    IsClopen (finWhittakerSetB v) := by
  have hdet : Continuous (fun g : FinitePlaceGL 2 v => g.val.det) :=
    (continuous_placeGL_val (Place.fin v)).matrix_det
  have h10 := continuous_placeGL_entry (Place.fin v) 1 0
  have h11 := continuous_placeGL_entry (Place.fin v) 1 1
  have hc1 : IsClopen {g : FinitePlaceGL 2 v | ‖g.val.det‖ = 1} :=
    (isClopen_norm_eq_one_fin v).preimage hdet
  have hc2 : IsClopen {g : FinitePlaceGL 2 v | ‖g 1 0‖ = 1} :=
    (isClopen_norm_eq_one_fin v).preimage h10
  have hc3 : IsClopen {g : FinitePlaceGL 2 v | ‖g 1 1‖ < 1} := by
    have he : {g : FinitePlaceGL 2 v | ‖g 1 1‖ < 1} =
        (fun g : FinitePlaceGL 2 v => g 1 1) ⁻¹' Metric.ball 0 1 := by
      ext g; simp [dist_zero_right]
    rw [he]
    exact (IsUltrametricDist.isClopen_ball 0 1).preimage h11
  exact hc1.inter (hc2.inter hc3)

private def localWhittakerFin (v : FinPlace K) (g : FinitePlaceGL 2 v) : ℂ := by
  classical
  exact if g ∈ finWhittakerSetA v then (Place.fin v).psi (g 0 1 / g 1 1)
    else if g ∈ finWhittakerSetB v then (Place.fin v).psi (g 0 0 / g 1 0)
    else 0

private theorem continuous_localWhittakerFin (v : FinPlace K) :
    Continuous (localWhittakerFin v) := by
  classical
  have hentry := continuous_placeGL_entry (Place.fin v)
  have hdivB : ContinuousOn (fun g : FinitePlaceGL 2 v => (Place.fin v).psi (g 0 0 / g 1 0))
      (finWhittakerSetB v) := by
    have hd : ContinuousOn (fun g : FinitePlaceGL 2 v => g 0 0 / g 1 0) (finWhittakerSetB v) :=
      (hentry 0 0).continuousOn.div (hentry 1 0).continuousOn fun g hg =>
        norm_ne_zero_iff.mp (by rw [hg.2.1]; exact one_ne_zero)
    exact (Place.continuous_psi (Place.fin v)).comp_continuousOn hd
  have hB : Continuous (fun g : FinitePlaceGL 2 v =>
      if g ∈ finWhittakerSetB v then (Place.fin v).psi (g 0 0 / g 1 0) else 0) :=
    continuous_if_isClopen (isClopen_finWhittakerSetB v) hdivB continuous_const
  have hdivA : ContinuousOn (fun g : FinitePlaceGL 2 v => (Place.fin v).psi (g 0 1 / g 1 1))
      (finWhittakerSetA v) := by
    have hd : ContinuousOn (fun g : FinitePlaceGL 2 v => g 0 1 / g 1 1) (finWhittakerSetA v) :=
      (hentry 0 1).continuousOn.div (hentry 1 1).continuousOn fun g hg =>
        norm_ne_zero_iff.mp (by rw [hg.2.2]; exact one_ne_zero)
    exact (Place.continuous_psi (Place.fin v)).comp_continuousOn hd
  exact continuous_if_isClopen (isClopen_finWhittakerSetA v) hdivA hB

private theorem localWhittakerFin_eq_one_of_mem_integral (v : FinPlace K)
    {k : FinitePlaceGL 2 v} (hk : k ∈ finitePlaceIntegralSubgroup 2 v) :
    localWhittakerFin v k = 1 := by
  classical
  obtain ⟨k₀, rfl⟩ := hk
  let S := (Place.fin v).subring
  let M : Matrix (Fin 2) (Fin 2) (Place.fin v).Completion :=
    (GeneralLinearGroup.map S.subtype k₀).val
  have hentry_mem : ∀ i j : Fin 2, M i j ∈ S := fun i j => (k₀.val i j).property
  have hentry_le : ∀ i j : Fin 2, ‖M i j‖ ≤ 1 := fun i j =>
    (Place.mem_subring_fin v (M i j)).mp (hentry_mem i j)
  have hdet_le : ‖M.det‖ ≤ 1 := by
    have hmem : M.det ∈ S := by
      rw [Matrix.det_fin_two]
      exact S.sub_mem (S.mul_mem (hentry_mem 0 0) (hentry_mem 1 1))
        (S.mul_mem (hentry_mem 0 1) (hentry_mem 1 0))
    exact (Place.mem_subring_fin v M.det).mp hmem
  let Minv : Matrix (Fin 2) (Fin 2) (Place.fin v).Completion :=
    (((GeneralLinearGroup.map S.subtype k₀)⁻¹).val)
  have hinv_mem : ∀ i j : Fin 2, Minv i j ∈ S := by
    intro i j
    have hmap : Minv i j = ((k₀⁻¹).val i j).val := by
      change (((GeneralLinearGroup.map S.subtype k₀)⁻¹).val) i j = _
      rw [← map_inv]
      rfl
    rw [hmap]
    exact ((k₀⁻¹).val i j).property
  have hdet_inv_le : ‖Minv.det‖ ≤ 1 := by
    have hmem : Minv.det ∈ S := by
      rw [Matrix.det_fin_two]
      exact S.sub_mem (S.mul_mem (hinv_mem 0 0) (hinv_mem 1 1))
        (S.mul_mem (hinv_mem 0 1) (hinv_mem 1 0))
    exact (Place.mem_subring_fin v Minv.det).mp hmem
  have hdet_mul : M.det * Minv.det = 1 := by
    dsimp [M, Minv]
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hdet_eq : ‖M.det‖ = 1 := by
    have hprod : ‖M.det‖ * ‖Minv.det‖ = 1 := by
      rw [← norm_mul, hdet_mul, norm_one]
    nlinarith [norm_nonneg M.det, norm_nonneg Minv.det]
  by_cases h11 : ‖M 1 1‖ = 1
  · have hA : GeneralLinearGroup.map S.subtype k₀ ∈ finWhittakerSetA v :=
      ⟨hdet_eq, hentry_le 1 0, h11⟩
    dsimp [localWhittakerFin]
    rw [ite_eq_left hA]
    apply Place.psi_fin_eq_one v
    rw [norm_div, h11, div_one]
    exact hentry_le 0 1
  · have h11_lt : ‖M 1 1‖ < 1 := lt_of_le_of_ne (hentry_le 1 1) h11
    have h10_eq : ‖M 1 0‖ = 1 := by
      have hdet2 : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
      have hprod_lt : ‖M 0 0 * M 1 1‖ < 1 := by
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hentry_le 0 0)) h11_lt
      have hmax : 1 ≤ max ‖M 0 0 * M 1 1‖ ‖M 0 1 * M 1 0‖ := by
        have h1 : 1 = ‖M 0 0 * M 1 1 + -(M 0 1 * M 1 0)‖ := by
          rw [← sub_eq_add_neg, ← hdet2, hdet_eq]
        rw [h1]
        simpa only [norm_neg] using
          IsUltrametricDist.norm_add_le_max (M 0 0 * M 1 1) (-(M 0 1 * M 1 0))
      have hprod2 : 1 ≤ ‖M 0 1 * M 1 0‖ := by
        rcases le_max_iff.mp hmax with h | h
        · linarith
        · exact h
      rw [norm_mul] at hprod2
      have hle1 : ‖M 0 1‖ * ‖M 1 0‖ ≤ 1 * ‖M 1 0‖ :=
        mul_le_mul_of_nonneg_right (hentry_le 0 1) (norm_nonneg _)
      exact le_antisymm (hentry_le 1 0) (by linarith)
    have hnotA : GeneralLinearGroup.map S.subtype k₀ ∉ finWhittakerSetA v :=
      fun h => h11 h.2.2
    have hB : GeneralLinearGroup.map S.subtype k₀ ∈ finWhittakerSetB v :=
      ⟨hdet_eq, h10_eq, h11_lt⟩
    dsimp [localWhittakerFin]
    rw [ite_eq_right hnotA, ite_eq_left hB]
    apply Place.psi_fin_eq_one v
    rw [norm_div, h10_eq, div_one]
    exact hentry_le 0 0

private theorem norm_localWhittakerFin_le_one (v : FinPlace K) (g : FinitePlaceGL 2 v) :
    ‖localWhittakerFin v g‖ ≤ 1 := by
  classical
  dsimp [localWhittakerFin]
  split_ifs
  · rw [Place.norm_psi]
  · rw [Place.norm_psi]
  · simp

private theorem norm_det_eq_one_of_localWhittakerFin_ne_zero (v : FinPlace K)
    {g : FinitePlaceGL 2 v} (h : localWhittakerFin v g ≠ 0) :
    ‖g.val.det‖ = 1 := by
  classical
  dsimp [localWhittakerFin] at h
  split_ifs at h with hA hB
  · exact hA.1
  · exact hB.1
  · exact (h rfl).elim

private theorem localWhittakerFin_unipotent_mul (v : FinPlace K)
    (x : (Place.fin v).Completion) (g : FinitePlaceGL 2 v) :
    localWhittakerFin v ((upperUnipotent2 x).val * g) =
      (Place.fin v).psi x * localWhittakerFin v g := by
  classical
  let u := (upperUnipotent2 x).val
  have hdet_u : u.val.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [u]
  have hdet : ((u * g).val).det = g.val.det := by
    rw [Units.val_mul, Matrix.det_mul, hdet_u, one_mul]
  have h10 : (u * g) 1 0 = g 1 0 := by
    simp [u, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (u * g) 1 1 = g 1 1 := by
    simp [u, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h00 : (u * g) 0 0 = g 0 0 + x * g 1 0 := by
    simp [u, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (u * g) 0 1 = g 0 1 + x * g 1 1 := by
    simp [u, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hmemA : (u * g ∈ finWhittakerSetA v) ↔ (g ∈ finWhittakerSetA v) := by
    change (‖((u * g).val).det‖ = 1 ∧ ‖(u * g) 1 0‖ ≤ 1 ∧ ‖(u * g) 1 1‖ = 1) ↔
      (‖g.val.det‖ = 1 ∧ ‖g 1 0‖ ≤ 1 ∧ ‖g 1 1‖ = 1)
    rw [hdet, h10, h11]
  have hmemB : (u * g ∈ finWhittakerSetB v) ↔ (g ∈ finWhittakerSetB v) := by
    change (‖((u * g).val).det‖ = 1 ∧ ‖(u * g) 1 0‖ = 1 ∧ ‖(u * g) 1 1‖ < 1) ↔
      (‖g.val.det‖ = 1 ∧ ‖g 1 0‖ = 1 ∧ ‖g 1 1‖ < 1)
    rw [hdet, h10, h11]
  have hgoal :
      (if (u * g) ∈ finWhittakerSetA v then (Place.fin v).psi ((u * g) 0 1 / (u * g) 1 1)
        else if (u * g) ∈ finWhittakerSetB v then (Place.fin v).psi ((u * g) 0 0 / (u * g) 1 0)
        else 0) =
      (Place.fin v).psi x *
        (if g ∈ finWhittakerSetA v then (Place.fin v).psi (g 0 1 / g 1 1)
        else if g ∈ finWhittakerSetB v then (Place.fin v).psi (g 0 0 / g 1 0)
        else 0) := by
    by_cases hA : g ∈ finWhittakerSetA v
    · rw [ite_eq_left (hmemA.mpr hA), ite_eq_left hA, h01, h11]
      have hg11_ne : g 1 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hA.2.2]; exact one_ne_zero)
      have hdiv : (g 0 1 + x * g 1 1) / g 1 1 = x + g 0 1 / g 1 1 := by
        rw [add_div, mul_div_cancel_right₀ x hg11_ne, add_comm]
      rw [hdiv, AddChar.map_add_eq_mul]
    · rw [ite_eq_right (mt hmemA.mp hA), ite_eq_right hA]
      by_cases hB : g ∈ finWhittakerSetB v
      · rw [ite_eq_left (hmemB.mpr hB), ite_eq_left hB, h00, h10]
        have hg10_ne : g 1 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hB.2.1]; exact one_ne_zero)
        have hdiv : (g 0 0 + x * g 1 0) / g 1 0 = x + g 0 0 / g 1 0 := by
          rw [add_div, mul_div_cancel_right₀ x hg10_ne, add_comm]
        rw [hdiv, AddChar.map_add_eq_mul]
      · rw [ite_eq_right (mt hmemB.mp hB), ite_eq_right hB, mul_zero]
  simpa only [localWhittakerFin, u] using hgoal

private def tentCutoff (t : ℝ) : ℝ :=
  max 0 (1 - 2 * |t - 1|)

private theorem continuous_tentCutoff : Continuous tentCutoff :=
  continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs))

private theorem tentCutoff_one : tentCutoff 1 = 1 := by
  simp [tentCutoff]

private theorem tentCutoff_nonneg (t : ℝ) : 0 ≤ tentCutoff t :=
  le_max_left 0 _

private theorem tentCutoff_le_one (t : ℝ) : tentCutoff t ≤ 1 := by
  refine max_le zero_le_one ?_
  have h := abs_nonneg (t - 1)
  linarith

private theorem tentCutoff_eq_zero_of_lt_half {t : ℝ} (ht : t < 1 / 2) :
    tentCutoff t = 0 := by
  refine max_eq_left ?_
  have habs : 1 / 2 < |t - 1| := by
    rw [abs_of_neg (by linarith)]
    linarith
  linarith

private theorem tentCutoff_eq_zero_of_gt_two {t : ℝ} (ht : 2 < t) :
    tentCutoff t = 0 := by
  refine max_eq_left ?_
  have habs : 1 < |t - 1| := by
    rw [abs_of_pos (by linarith)]
    linarith
  linarith

private def localWhittakerInf (w : NumberField.InfinitePlace K)
    (g : PlaceGL 2 (Place.inf w)) : ℂ :=
  (((tentCutoff ‖g 1 1‖ * tentCutoff ‖g.val.det‖ : ℝ) : ℂ)) *
    (Place.inf w).psi (g 0 1 / g 1 1)

private theorem continuous_localWhittakerInf (w : NumberField.InfinitePlace K) :
    Continuous (localWhittakerInf w) := by
  have h01 := continuous_placeGL_entry (Place.inf w) 0 1
  have h11 := continuous_placeGL_entry (Place.inf w) 1 1
  have hdet : Continuous (fun g : PlaceGL 2 (Place.inf w) => g.val.det) :=
    (continuous_placeGL_val (Place.inf w)).matrix_det
  have hamp : Continuous (fun g : PlaceGL 2 (Place.inf w) =>
      (((tentCutoff ‖g 1 1‖ * tentCutoff ‖g.val.det‖ : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.comp
      ((continuous_tentCutoff.comp h11.norm).mul (continuous_tentCutoff.comp hdet.norm))
  refine continuous_iff_continuousAt.mpr fun g₀ => ?_
  by_cases hg₀ : g₀ 1 1 = 0
  · have hopen : IsOpen {g : PlaceGL 2 (Place.inf w) | ‖g 1 1‖ < 1 / 2} :=
      isOpen_lt h11.norm continuous_const
    have hmem : g₀ ∈ {g : PlaceGL 2 (Place.inf w) | ‖g 1 1‖ < 1 / 2} := by
      change ‖g₀ 1 1‖ < 1 / 2
      rw [hg₀, norm_zero]
      norm_num
    refine (continuous_const : Continuous fun _ : PlaceGL 2 (Place.inf w) => (0 : ℂ)).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hmem] with g hg
    dsimp [localWhittakerInf]
    rw [tentCutoff_eq_zero_of_lt_half hg]
    simp
  · refine hamp.continuousAt.mul ?_
    exact ((Place.continuous_psi (Place.inf w)).continuousAt).comp
      (h01.continuousAt.div h11.continuousAt hg₀)

private theorem localWhittakerInf_one (w : NumberField.InfinitePlace K) :
    localWhittakerInf w 1 = 1 := by
  let e : PlaceGL 2 (Place.inf w) := 1
  change (((tentCutoff ‖e 1 1‖ * tentCutoff ‖e.val.det‖ : ℝ) : ℂ)) *
    (Place.inf w).psi (e 0 1 / e 1 1) = 1
  have h11 : e 1 1 = 1 := rfl
  have h01 : e 0 1 = 0 := rfl
  have hdet : e.val.det = 1 := Matrix.det_one
  rw [h11, h01, hdet, norm_one, tentCutoff_one, zero_div, AddChar.map_zero_eq_one]
  simp

private theorem norm_localWhittakerInf_le_one (w : NumberField.InfinitePlace K)
    (g : PlaceGL 2 (Place.inf w)) :
    ‖localWhittakerInf w g‖ ≤ 1 := by
  dsimp [localWhittakerInf]
  rw [norm_mul, Place.norm_psi, mul_one, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (tentCutoff_nonneg _) (tentCutoff_nonneg _))]
  have h1 := tentCutoff_le_one ‖g 1 1‖
  have h2 := tentCutoff_le_one ‖g.val.det‖
  have h0 := tentCutoff_nonneg ‖g.val.det‖
  nlinarith

private theorem norm_det_le_two_of_localWhittakerInf_ne_zero (w : NumberField.InfinitePlace K)
    {g : PlaceGL 2 (Place.inf w)} (h : localWhittakerInf w g ≠ 0) :
    ‖g.val.det‖ ≤ 2 := by
  by_contra hgt
  apply h
  dsimp [localWhittakerInf]
  rw [tentCutoff_eq_zero_of_gt_two (lt_of_not_ge hgt)]
  simp

private theorem localWhittakerInf_unipotent_mul (w : NumberField.InfinitePlace K)
    (x : (Place.inf w).Completion) (g : PlaceGL 2 (Place.inf w)) :
    localWhittakerInf w ((upperUnipotent2 x).val * g) =
      (Place.inf w).psi x * localWhittakerInf w g := by
  let u := (upperUnipotent2 x).val
  have hdet_u : u.val.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [u]
  have hdet : ((u * g).val).det = g.val.det := by
    rw [Units.val_mul, Matrix.det_mul, hdet_u, one_mul]
  have h11 : (u * g) 1 1 = g 1 1 := by
    simp [u, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (u * g) 0 1 = g 0 1 + x * g 1 1 := by
    simp [u, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  change (((tentCutoff ‖(u * g) 1 1‖ * tentCutoff ‖((u * g).val).det‖ : ℝ) : ℂ)) *
      (Place.inf w).psi ((u * g) 0 1 / (u * g) 1 1) =
    (Place.inf w).psi x *
      ((((tentCutoff ‖g 1 1‖ * tentCutoff ‖g.val.det‖ : ℝ) : ℂ)) *
        (Place.inf w).psi (g 0 1 / g 1 1))
  rw [hdet, h11, h01]
  by_cases hg11 : g 1 1 = 0
  · rw [hg11, norm_zero, tentCutoff_eq_zero_of_lt_half (by norm_num)]
    simp
  · have hdiv : (g 0 1 + x * g 1 1) / g 1 1 = x + g 0 1 / g 1 1 := by
      rw [add_div, mul_div_cancel_right₀ x hg11, add_comm]
    rw [hdiv, AddChar.map_add_eq_mul]
    ring

private def localWhittakerPlace : ∀ v : Place K, PlaceGL 2 v → ℂ
  | .fin v => localWhittakerFin v
  | .inf w => localWhittakerInf w

private theorem continuous_localWhittakerPlace (v : Place K) :
    Continuous (localWhittakerPlace (K := K) v) := by
  cases v with
  | fin v => exact continuous_localWhittakerFin v
  | inf w => exact continuous_localWhittakerInf w

private theorem eventually_localWhittakerPlace_eq_one :
    ∀ᶠ v : Place K in cofinite, ∀ k ∈ (placeGLSubgroup 2 v : Set (PlaceGL 2 v)),
      localWhittakerPlace v k = 1 := by
  filter_upwards [Place.eventually_not_isInf] with v hv k hk
  cases v with
  | inf w => exact (hv rfl).elim
  | fin v => exact localWhittakerFin_eq_one_of_mem_integral v hk

private theorem finite_mulSupport_localWhittakerPlace (g : AdelicGL 2 K) :
    Function.HasFiniteMulSupport (fun v : Place K => localWhittakerPlace v (adelicGLEval 2 v g)) := by
  show ∀ᶠ v : Place K in cofinite, localWhittakerPlace v (adelicGLEval 2 v g) = 1
  filter_upwards [(adelicGLToPlaces g).property, eventually_localWhittakerPlace_eq_one] with v hv h1
  exact h1 _ hv

private def sampleRankTwoWhittaker (g : AdelicGL 2 K) : ℂ :=
  ∏ᶠ v : Place K, localWhittakerPlace v (adelicGLEval 2 v g)

private theorem sampleRankTwoWhittaker_one :
    sampleRankTwoWhittaker (1 : AdelicGL 2 K) = 1 := by
  dsimp [sampleRankTwoWhittaker]
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  rw [map_one]
  cases v with
  | fin u =>
    exact localWhittakerFin_eq_one_of_mem_integral u (finitePlaceIntegralSubgroup 2 u).one_mem
  | inf w => exact localWhittakerInf_one w

private theorem continuous_sampleRankTwoWhittaker :
    Continuous (sampleRankTwoWhittaker (K := K)) := by
  have heq : (sampleRankTwoWhittaker (K := K)) =
      (fun x : RestrictedAdelicGL 2 K => ∏ᶠ v : Place K, localWhittakerPlace v (x v)) ∘
        (adelicGLRestrictedProductEquiv 2 K) :=
    funext fun _ => rfl
  rw [heq]
  refine (RProd.continuous_tensor (fun v => by
      cases v with
      | inf w => rw [placeGLSubgroup_inf, Subgroup.coe_top]; exact isOpen_univ
      | fin u => simpa only [placeGLSubgroup_fin] using finitePlaceIntegralSubgroup_isOpen 2 u)
    localWhittakerPlace continuous_localWhittakerPlace
    eventually_localWhittakerPlace_eq_one).comp
    (adelicGLRestrictedProductEquiv 2 K).continuous

private theorem norm_sampleRankTwoWhittaker_le_one (g : AdelicGL 2 K) :
    ‖sampleRankTwoWhittaker g‖ ≤ 1 := by
  classical
  have hfin := finite_mulSupport_localWhittakerPlace g
  dsimp [sampleRankTwoWhittaker]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset)
    (fun v hv => hfin.mem_toFinset.mpr hv)]
  rw [norm_prod]
  induction hfin.toFinset using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv]
    have hle : ‖localWhittakerPlace v (adelicGLEval 2 v g)‖ ≤ 1 := by
      cases v with
      | fin u => exact norm_localWhittakerFin_le_one u _
      | inf w => exact norm_localWhittakerInf_le_one w _
    calc
      ‖localWhittakerPlace v (adelicGLEval 2 v g)‖ *
          ∏ u ∈ s, ‖localWhittakerPlace u (adelicGLEval 2 u g)‖
        ≤ 1 * 1 := mul_le_mul hle ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private theorem sampleRankTwoWhittaker_unipotent_mul (x : Adele K) (g : AdelicGL 2 K) :
    sampleRankTwoWhittaker ((upperUnipotent2 x).val * g) =
      Adele.psi x * sampleRankTwoWhittaker g := by
  dsimp [sampleRankTwoWhittaker]
  rw [Adele.psi_def,
    ← finprod_mul_distrib (Adele.finite_psi x) (finite_mulSupport_localWhittakerPlace g)]
  refine finprod_congr fun v => ?_
  rw [map_mul]
  have hu_eval : adelicGLEval 2 v (upperUnipotent2 x).val = (upperUnipotent2 (x v)).val := by
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    change (Adele.eval v).toRingHom ((upperUnipotent2 x).val i j) =
      (upperUnipotent2 (x v)).val i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp
  rw [hu_eval]
  cases v with
  | fin u => exact localWhittakerFin_unipotent_mul u (x (.fin u)) (adelicGLEval 2 (.fin u) g)
  | inf w => exact localWhittakerInf_unipotent_mul w (x (.inf w)) (adelicGLEval 2 (.inf w) g)

private theorem isGlobalRankTwoWhittakerFunction_sampleRankTwoWhittaker :
    IsGlobalRankTwoWhittakerFunction (sampleRankTwoWhittaker (K := K)) where
  continuous := continuous_sampleRankTwoWhittaker
  unipotent_mul := sampleRankTwoWhittaker_unipotent_mul
  locally_normal_summable g₀ := by
    classical
    let dInv : AdelicGL 2 K → Adele K := fun g => ((g⁻¹).val).det
    have hdInv_cont : Continuous dInv :=
      (Units.continuous_coe_inv : Continuous fun g : AdelicGL 2 K => (g⁻¹).val).matrix_det
    let x₀ : Adele K := dInv g₀
    let U₀ : ∀ v : Place K, Set v.Completion := fun v => Metric.closedBall (x₀ v) 1
    have hU₀_eq : ∀ᶠ v : Place K in cofinite, U₀ v = (v.subring : Set v.Completion) := by
      filter_upwards [Place.eventually_not_isInf, Adele.eventually_norm_le x₀] with v hv hx₀
      cases v with
      | inf w => exact (hv rfl).elim
      | fin u =>
        ext y
        change y ∈ U₀ (.fin u) ↔ y ∈ (Place.fin u).subring
        rw [Place.mem_subring_fin]
        simp only [U₀, Metric.mem_closedBall, dist_eq_norm]
        constructor
        · intro hy
          have h1 : ‖y‖ = ‖(y - x₀ (.fin u)) + x₀ (.fin u)‖ := by ring_nf
          rw [h1]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hx₀)
        · intro hy
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le hy ((norm_neg _).trans_le hx₀))
    have hK₀_nhds : Adele.pi U₀ ∈ 𝓝 x₀ :=
      Adele.pi_mem_nhds (fun v => Metric.closedBall_mem_nhds (x₀ v) zero_lt_one)
        (hU₀_eq.mono fun _ h => h.symm.le)
    have hK₀_comp : IsCompact (Adele.pi U₀) :=
      Adele.isCompact_pi (fun v => isCompact_closedBall (x₀ v) 1)
        (hU₀_eq.mono fun _ h => h.le)
    let C_ball : ∀ v : Place K, Set v.Completion := fun v =>
      if v.IsInf then Metric.closedBall 0 2 else Metric.closedBall 0 1
    have hC_eq : ∀ᶠ v : Place K in cofinite, C_ball v = (v.subring : Set v.Completion) := by
      filter_upwards [Place.eventually_not_isInf] with v hv
      cases v with
      | inf w => exact (hv rfl).elim
      | fin u =>
        ext y
        change y ∈ C_ball (.fin u) ↔ y ∈ (Place.fin u).subring
        rw [Place.mem_subring_fin]
        simp [C_ball, Place.IsInf, dist_zero_right]
    have hC_comp : IsCompact (Adele.pi C_ball) :=
      Adele.isCompact_pi
        (fun v => by
          dsimp [C_ball]
          split_ifs <;> exact isCompact_closedBall 0 _)
        (hC_eq.mono fun _ h => h.le)
    let M_comp : Set (Adele K) :=
      (fun p : Adele K × Adele K => p.1 * p.2) '' (Adele.pi C_ball ×ˢ Adele.pi U₀)
    have hM_comp : IsCompact M_comp := (hC_comp.prod hK₀_comp).image continuous_mul
    have hP_closed : IsClosed ((Adele.principal K : AddSubgroup (Adele K)) : Set (Adele K)) :=
      (Adele.principal K).isClosed_of_discreteTopology
    let preP : Set (Adele.principal K) := Subtype.val ⁻¹' M_comp
    have hpreP_comp : IsCompact preP :=
      hP_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hM_comp
    have hpreP_fin : preP.Finite := hpreP_comp.finite_of_discrete
    let S_units : Set Kˣ := (fun α : Kˣ =>
      (⟨algebraMap K (Adele K) α.val, ⟨α.val, rfl⟩⟩ : Adele.principal K)) ⁻¹' preP
    have hS_fin : S_units.Finite :=
      hpreP_fin.preimage (fun α₁ _ α₂ _ h =>
        Units.ext ((algebraMap K (Adele K)).injective (congrArg Subtype.val h)))
    let B : Kˣ → ℝ := fun α => if α ∈ S_units then 1 else 0
    have hB_sum : Summable B :=
      summable_of_ne_finset_zero (s := hS_fin.toFinset) fun α hα => by
        have hnot : α ∉ S_units := fun h => hα (hS_fin.mem_toFinset.mpr h)
        simp [B, hnot]
    refine ⟨dInv ⁻¹' Adele.pi U₀, hdInv_cont.continuousAt hK₀_nhds, B, hB_sum, ?_⟩
    intro α g hg
    let hprod := rationalGL 2 K (diagFirst2 α) * g
    by_cases hW0 : sampleRankTwoWhittaker hprod = 0
    · change ‖sampleRankTwoWhittaker hprod‖ ≤ B α
      rw [hW0, norm_zero]
      dsimp [B]
      split_ifs <;> norm_num
    · have hmem_C : (hprod.val).det ∈ Adele.pi C_ball := by
        intro v
        have hloc_ne : localWhittakerPlace v (adelicGLEval 2 v hprod) ≠ 0 := by
          intro hzero
          apply hW0
          dsimp [sampleRankTwoWhittaker]
          exact finprod_eq_zero _ v hzero (finite_mulSupport_localWhittakerPlace _)
        have hdet_v : ((hprod.val).det) v = ((adelicGLEval 2 v hprod).val).det := by
          change (Adele.eval v).toRingHom ((hprod.val).det) = _
          rw [RingHom.map_det]
          rfl
        cases v with
        | fin u =>
          dsimp [localWhittakerPlace] at hloc_ne
          have h1 := norm_det_eq_one_of_localWhittakerFin_ne_zero u hloc_ne
          change ((hprod.val).det) (.fin u) ∈ C_ball (.fin u)
          dsimp [C_ball]
          rw [ite_eq_right (by simp [Place.IsInf]), Metric.mem_closedBall, dist_zero_right]
          exact le_of_eq (by rw [hdet_v]; exact h1)
        | inf w =>
          dsimp [localWhittakerPlace] at hloc_ne
          have h2 := norm_det_le_two_of_localWhittakerInf_ne_zero w hloc_ne
          change ((hprod.val).det) (.inf w) ∈ C_ball (.inf w)
          dsimp [C_ball]
          rw [ite_eq_left (by simp [Place.IsInf]), Metric.mem_closedBall, dist_zero_right]
          rwa [hdet_v]
      have hα_eq : algebraMap K (Adele K) α.val = (hprod.val).det * dInv g := by
        dsimp [hprod, dInv]
        rw [Matrix.det_mul, mul_assoc, ← Matrix.det_mul,
          Units.mul_inv, Matrix.det_one, mul_one, Matrix.det_fin_two]
        simp [diagFirst2, Gn.val_diag]
      have hα_in : α ∈ S_units :=
        ⟨((hprod.val).det, dInv g), ⟨hmem_C, hg⟩, hα_eq.symm⟩
      change ‖sampleRankTwoWhittaker hprod‖ ≤ B α
      dsimp [B]
      rw [ite_eq_left hα_in]
      exact norm_sampleRankTwoWhittaker_le_one _

/-- Nonzero satisfiability witness for `IsGlobalRankTwoWhittakerFunction`, normalized at `1`. -/
theorem exists_ne_zero_isGlobalRankTwoWhittakerFunction :
    ∃ W : AdelicGL 2 K → ℂ, W ≠ 0 ∧ W 1 = 1 ∧ IsGlobalRankTwoWhittakerFunction W := by
  refine ⟨sampleRankTwoWhittaker, ?_, sampleRankTwoWhittaker_one,
    isGlobalRankTwoWhittakerFunction_sampleRankTwoWhittaker⟩
  intro h
  have h1 : sampleRankTwoWhittaker (1 : AdelicGL 2 K) = 0 := congrFun h 1
  rw [sampleRankTwoWhittaker_one] at h1
  exact one_ne_zero h1

end NonzeroRankTwoWhittakerWitness

end RankTwoAdelic

end RankTwoFourierWhittakerAndConverse

end TruthMines.Core.NumberTheory.Automorphic
