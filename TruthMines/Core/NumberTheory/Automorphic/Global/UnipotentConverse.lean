/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Psi
import TruthMines.Core.NumberTheory.Arith.Thesis.FourierSeries
import TruthMines.Core.NumberTheory.Arith.Thesis.Poisson

/-!
# Global generic characters, Fourier–Whittaker expansion, and mirabolic converse theorems

1. Constructs the canonical all-rank global generic character
   `globalGenericChar n K : Gn.N n (Adele K) →* ℂˣ`, proves its continuity,
   triviality on `Gn.N n K`, and non-degeneracy on every simple root, and defines
   the all-rank global Whittaker functional `globalWhittakerCoeff` with left
   `Gn.N n (Adele K)`-covariance (`globalWhittakerCoeff_unipotent_mul`).
2. Proves the all-rank Cogdell–Piatetski-Shapiro mirabolic-Weyl cuspidality
   criterion `mirabolic_and_lastSwap_isCuspidal_iff` (`[CPS94, Prop. 6.1]`).
3. At rank `2`, proves the global Fourier–Whittaker expansion
   `rankTwo_fourierWhittaker_expansion`, Whittaker injectivity on cuspidal
   functions `rankTwo_cuspidal_eq_zero_iff_whittaker_eq_zero`, and the
   Jacquet–Langlands mirabolic unipotent converse theorem
   `mirabolicWhittakerPeriod_isCuspidal_iff` (`[JL70, §11, Prop. 11.1.1]`).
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
  (Pattern.full n).grpOfCoords fun ij => if ij.1 = (rIdx, cIdx) then x else 0

@[simp] theorem globalSimpleRootSum_simpleRootUnipotent {n : ℕ} {R : Type*} [CommRing R]
    (i : Fin (n - 1)) (x : R) :
    globalSimpleRootSum (simpleRootUnipotent i x) = x := by
  dsimp [globalSimpleRootSum, simpleRootUnipotent]
  rw [Finset.sum_eq_single i]
  · have hlt : (Pattern.full n).lt ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    rw [(Pattern.full n).grpOfCoords_apply_of_lt _ hlt]
    simp
  · intro j _ hji
    have hlt : (Pattern.full n).lt ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    rw [(Pattern.full n).grpOfCoords_apply_of_lt _ hlt]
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

@[simp] theorem norm_globalGenericChar {n : ℕ} (u : Gn.N n (Adele K)) :
    ‖(globalGenericChar n K u : ℂ)‖ = 1 :=
  Adele.norm_psi _

/-- `globalGenericChar n K` vanishes identically (takes multiplicative value `1`)
on `N_n(K)`. -/
@[simp] theorem globalGenericChar_embedRational {n : ℕ} (γ : Gn.N n K) :
    globalGenericChar n K ((Pattern.full n).embedRational K γ) = 1 := by
  apply Units.ext
  rw [globalGenericChar_val, Units.val_one]
  have hsum : globalSimpleRootSum ((Pattern.full n).embedRational K γ) =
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
  simpa [globalGenericChar_val] using hv

/-- All-rank global Whittaker functional
`W_φ(g) = ∫_{N_n(K) \ N_n(𝔸_K)} φ(u g) ψ_N(u)⁻¹ du` on `AdelicGL n K`. -/
def globalWhittakerCoeff {n : ℕ} (φ : AdelicGL n K → ℂ) (g : AdelicGL n K) : ℂ :=
  ∫ u in (Pattern.full n).fundamentalDomain K,
    φ (u.val * g) * ((globalGenericChar n K u)⁻¹ : ℂˣ).val
      ∂((Pattern.full n).adelicHaar K)

theorem globalWhittakerCoeff_eq_setIntegral {n : ℕ}
    {D : Set (Gn.N n (Adele K))}
    (hD : IsFundamentalDomain ((Pattern.full n).rationalSubgroup K) D
      ((Pattern.full n).adelicHaar K))
    {φ : AdelicGL n K → ℂ}
    (hφ : ∀ (γ : Gn.N n K) (h : AdelicGL n K), φ (rationalGL n K γ.val * h) = φ h)
    (g : AdelicGL n K) :
    globalWhittakerCoeff φ g =
      ∫ u in D, φ (u.val * g) * ((globalGenericChar n K u)⁻¹ : ℂˣ).val
        ∂((Pattern.full n).adelicHaar K) := by
  refine ((Pattern.full n).isFundamentalDomain_fundamentalDomain K).setIntegral_eq hD ?_
  rintro ⟨_, ⟨γ, rfl⟩⟩ u
  change φ ((((Pattern.full n).embedRational K γ).val * u.val) * g) *
      ((globalGenericChar n K ((Pattern.full n).embedRational K γ * u))⁻¹ : ℂˣ).val = _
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
  have hF_inv : ∀ (γ : (Pattern.full n).rationalSubgroup K) (u : Gn.N n (Adele K)),
      F (γ • u) = F u := by
    rintro ⟨_, ⟨γ, rfl⟩⟩ u
    change φ ((((Pattern.full n).embedRational K γ).val * u.val) * g) *
        ((globalGenericChar n K ((Pattern.full n).embedRational K γ * u))⁻¹ : ℂˣ).val =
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
    (Pattern.full n).setIntegral_mul_right_fundamentalDomain F hF_inv u₀]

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
the single adjacent Weyl transposition `lastAdjacentSwap m` (`[CPS94, Lemma 6.1]`). -/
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
plus left invariance under `weylElement2 K = ((0, 1), (-1, 0))` (`[JL70, §11]`). -/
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

/-- **All-rank Cogdell–Piatetski-Shapiro mirabolic-Weyl cuspidality criterion**
(`[CPS94, Prop. 6.1]`):
for every `m : ℕ`, a continuous left-`P_{m+2}(K)`-invariant function
`U : AdelicGL (m + 2) K → ℂ` is a genuine left-`GL_{m+2}(K)`-invariant cuspidal
automorphic function along all proper `K`-rational parabolics if and only if it is
invariant under the single adjacent Weyl swap `lastAdjacentSwap m` and its `m + 1`
standard maximal parabolic constant terms vanish identically. -/
theorem mirabolic_and_lastSwap_isCuspidal_iff {m : ℕ}
    {U : AdelicGL (m + 2) K → ℂ}
    (hcont : Continuous U) (hmir : IsLeftMirabolicInvariant U) :
    IsCuspidalAutomorphicFunction U ↔
      (∀ g : AdelicGL (m + 2) K,
        U (rationalGL (m + 2) K (Gn.perm K (lastAdjacentSwap m)) * g) = U g) ∧
      (∀ (p : ℕ), 1 ≤ p → p < m + 2 → ∀ g : AdelicGL (m + 2) K,
        (maximalParabolicPattern (m + 2) p).constantTerm U g = 0) := by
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

/-- The unique strictly upper-triangular coordinate `(0, 1)` of `Pattern.full 2`. -/
def root01 : (Pattern.full 2).Index := ⟨(0, 1), show (0 : Fin 2) < 1 by decide⟩

instance uniquePatternFull2Index : Unique (Pattern.full 2).Index where
  default := root01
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
  (Pattern.full 2).grpOfCoords fun _ => x

@[simp] theorem upperUnipotent2_apply_zero_zero {R : Type*} [CommRing R] (x : R) :
    (upperUnipotent2 x).val 0 0 = 1 :=
  (upperUnipotent2 x).property.diag 0

@[simp] theorem upperUnipotent2_apply_zero_one {R : Type*} [CommRing R] (x : R) :
    (upperUnipotent2 x).val 0 1 = x :=
  (Pattern.full 2).grpOfCoords_apply_of_lt _ (show (0 : Fin 2) < 1 by decide)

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
    have heq : (⟨(i, j), hij⟩ : (Pattern.full 2).Index) = root01 := Subsingleton.elim _ _
    have hi : i = 0 := congrArg (fun p : (Pattern.full 2).Index => p.1.1) heq
    have hj : j = 1 := congrArg (fun p : (Pattern.full 2).Index => p.1.2) heq
    subst hi hj
    change (upperUnipotent2 (0 : R)).val 0 1 = (1 : Matrix (Fin 2) (Fin 2) R) 0 1
    rw [upperUnipotent2_apply_zero_one, Matrix.one_apply_ne (by decide)]

theorem upperUnipotent2_add {R : Type*} [CommRing R] (x y : R) :
    upperUnipotent2 (x + y) = upperUnipotent2 x * upperUnipotent2 y := by
  apply Subtype.ext
  apply Units.ext
  exact (upperUnipotent2 (x + y)).property.ext_mat
    ((upperUnipotent2 x * upperUnipotent2 y).property) fun i j hij => by
      have heq : (⟨(i, j), hij⟩ : (Pattern.full 2).Index) = root01 := Subsingleton.elim _ _
      have hi : i = 0 := congrArg (fun p : (Pattern.full 2).Index => p.1.1) heq
      have hj : j = 1 := congrArg (fun p : (Pattern.full 2).Index => p.1.2) heq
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
    simp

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
  have hpi : Continuous (fun x : Adele K => (fun _ : (Pattern.full 2).Index => x)) :=
    continuous_pi fun _ => continuous_id
  exact ((Pattern.full 2).homeomorphCoords K).symm.continuous.comp hpi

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
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [Units.val_mul, Units.val_mul]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [diagFirst2, Gn.val_diag, Matrix.mul_apply, Fin.sum_univ_two]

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
    (maximalParabolicPattern 2 1).constantTerm φ g =
      ∫ x in s, φ ((upperUnipotent2 x).val * g) ∂(Adele.dx K) := by
  rw [maximalParabolicPattern_two_one,
    (Pattern.full 2).constantTerm_eq_coordIntegral hs hu hφ g]
  let e := (MeasurableEquiv.funUnique (Pattern.full 2).Index (Adele K)).symm
  have hmp_e : MeasurePreserving e (Adele.dx K)
      (Measure.pi fun _ : (Pattern.full 2).Index => Adele.dx K) := by
    convert (measurePreserving_funUnique (Adele.dx K) (Pattern.full 2).Index).symm
  have himg : e '' s = Set.pi Set.univ (fun _ : (Pattern.full 2).Index => s) := by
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
    fun f : (Pattern.full 2).Index → Adele K => φ (((Pattern.full 2).grpOfCoords f).val * g)).symm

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
  have hD : IsFundamentalDomain ((Pattern.full 2).rationalSubgroup K)
      ((Pattern.full 2).domainOfSet s) ((Pattern.full 2).adelicHaar K) :=
    (Pattern.full 2).isFundamentalDomain_domainOfSet hs hu
  rw [globalWhittakerCoeff_eq_setIntegral hD hφ g]
  let e1 := ((Pattern.full 2).homeomorphCoords K).symm.toMeasurableEquiv
  let e2 := (MeasurableEquiv.funUnique (Pattern.full 2).Index (Adele K)).symm
  let e := e2.trans e1
  have hmp2 : MeasurePreserving e2 (Adele.dx K)
      (Measure.pi fun _ : (Pattern.full 2).Index => Adele.dx K) := by
    convert (measurePreserving_funUnique (Adele.dx K) (Pattern.full 2).Index).symm
  have hmp : MeasurePreserving e (Adele.dx K) ((Pattern.full 2).adelicHaar K) :=
    ((Pattern.full 2).measurePreserving_homeomorphCoords_symm K).comp hmp2
  have himg : e '' s = (Pattern.full 2).domainOfSet s := by
    ext u
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      intro ij _
      change ((Pattern.full 2).homeomorphCoords K)
        (((Pattern.full 2).homeomorphCoords K).symm (e2 x)) ij ∈ s
      rw [((Pattern.full 2).homeomorphCoords K).apply_symm_apply]
      exact hx
    · intro hu_mem
      refine ⟨((Pattern.full 2).homeomorphCoords K u) default, hu_mem default (Set.mem_univ _), ?_⟩
      change e1 (e2 (((Pattern.full 2).homeomorphCoords K u) default)) = u
      have he2 : e2 (((Pattern.full 2).homeomorphCoords K u) default) =
          (Pattern.full 2).homeomorphCoords K u := by
        funext ij
        rw [Subsingleton.elim ij default]
        rfl
      rw [he2]
      exact ((Pattern.full 2).homeomorphCoords K).symm_apply_apply u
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
  let m : Adele K ≃ₜ Adele K :=
    { toFun := fun x => algebraMap K (Adele K) α.val * x
      invFun := fun x => algebraMap K (Adele K) (α⁻¹ : Kˣ).val * x
      left_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hmp_m : MeasurePreserving m (Adele.dx K) (Adele.dx K) :=
    Adele.measurePreserving_mul_rationalUnit α
  have hs_dom : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
    .mk' hs.nullMeasurableSet hu
  have hsm_meas : MeasurableSet (m '' s) :=
    m.toMeasurableEquiv.measurableSet_image.mpr hs
  have hsm_dom : IsAddFundamentalDomain (Adele.principal K) (m '' s) (Adele.dx K) := by
    refine .mk' hsm_meas.nullMeasurableSet fun y => ?_
    let pEquiv : Adele.principal K ≃ Adele.principal K :=
      { toFun := fun h => ⟨m.symm h.val, by
          obtain ⟨a, ha⟩ := h.property
          exact ⟨(α⁻¹ : Kˣ).val * a, by change algebraMap K (Adele K) _ = m.symm h.val; rw [map_mul, ha]; rfl⟩⟩
        invFun := fun h => ⟨m h.val, by
          obtain ⟨a, ha⟩ := h.property
          exact ⟨α.val * a, by change algebraMap K (Adele K) _ = m h.val; rw [map_mul, ha]; rfl⟩⟩
        left_inv := fun h => Subtype.ext (m.apply_symm_apply h.val)
        right_inv := fun h => Subtype.ext (m.symm_apply_apply h.val) }
    have hiff : ∀ h : Adele.principal K, h +ᵥ y ∈ m '' s ↔ pEquiv h +ᵥ m.symm y ∈ s := by
      intro h
      change h.val + y ∈ m '' s ↔ m.symm h.val + m.symm y ∈ s
      have hadd : m.symm (h.val + y) = m.symm h.val + m.symm y := mul_add _ h.val y
      rw [← hadd]
      exact ⟨by rintro ⟨z, hz, hmz⟩; rw [← hmz, m.symm_apply_apply]; exact hz,
        fun hz => ⟨m.symm (h.val + y), hz, m.apply_symm_apply _⟩⟩
    obtain ⟨h₀, hh₀, hun⟩ := hu (m.symm y)
    refine ⟨pEquiv.symm h₀, ?_, ?_⟩
    · dsimp only
      rw [hiff, pEquiv.apply_symm_apply]
      exact hh₀
    · intro h hh
      apply pEquiv.injective
      rw [pEquiv.apply_symm_apply]
      exact hun (pEquiv h) ((hiff h).mp hh)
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
  have mp_res := hmp_m.restrict_image_emb m.toMeasurableEquiv.measurableEmbedding s
  rw [mp_res.integral_comp m.toMeasurableEquiv.measurableEmbedding G]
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
    φ g = (maximalParabolicPattern 2 1).constantTerm φ g +
      ∑' α : Kˣ, globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g) := by
  classical
  obtain ⟨s, hs_meas, -, hu⟩ := Adele.exists_compact_exact_domain K
  have hs_dom : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
    .mk' hs_meas.nullMeasurableSet hu
  have hvol : Adele.dx K s ≠ ⊤ := by
    rw [Adele.dx_domain_eq_one hs_dom]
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
    if ha : a = 0 then (maximalParabolicPattern 2 1).constantTerm φ g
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
  · rw [Adele.dx_domain_real_eq_one hs_dom, Complex.ofReal_one, one_mul] at hseries
    have hf0 : f 0 = φ g := by
      dsimp [f]
      rw [upperUnipotent2_zero]
      simp
    rw [hf0] at hseries
    rw [← hseries, hc_tsum]
    have hc0 : c 0 = (maximalParabolicPattern 2 1).constantTerm φ g := by simp [c]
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

/-- **Rank-2 global Whittaker injectivity / multiplicity-one vanishing criterion**:
a cuspidal automorphic function `φ : AdelicGL 2 K → ℂ` with summable Whittaker
coefficients vanishes identically if and only if its global Whittaker functional
`globalWhittakerCoeff φ` vanishes identically. -/
theorem rankTwo_cuspidal_eq_zero_iff_whittaker_eq_zero
    {φ : AdelicGL 2 K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (hsum : ∀ g : AdelicGL 2 K, Summable (fun α : Kˣ =>
      globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g))) :
    φ = 0 ↔ globalWhittakerCoeff φ = 0 := by
  constructor
  · rintro rfl
    funext g
    simp [globalWhittakerCoeff]
  · intro hW
    funext g
    rw [rankTwo_cuspidal_fourierWhittaker_expansion hφ g (hsum g)]
    simp [hW]

/-- A global generic Whittaker function on `AdelicGL 2 K` with rational central
invariance and locally uniform `Kˣ`-summability along the mirabolic torus (`[JL70, §11]`). -/
structure IsGlobalRankTwoWhittakerFunction (W : AdelicGL 2 K → ℂ) : Prop where
  continuous : Continuous W
  unipotent_mul :
    ∀ (x : Adele K) (g : AdelicGL 2 K),
      W ((upperUnipotent2 x).val * g) = Adele.psi x * W g
  rational_center_invariant :
    ∀ (z : Kˣ) (g : AdelicGL 2 K),
      W (rationalGL 2 K (Gn.scalar 2 z) * g) = W g
  locally_uniform_summable :
    ∀ g₀ : AdelicGL 2 K, ∃ V ∈ 𝓝 g₀, ∃ B : Kˣ → ℝ,
      Summable B ∧ ∀ α : Kˣ, ∀ g ∈ V, ‖W (rationalGL 2 K (diagFirst2 α) * g)‖ ≤ B α

/-- Non-vacuity witness for `IsGlobalRankTwoWhittakerFunction`. -/
theorem isGlobalRankTwoWhittakerFunction_zero :
    IsGlobalRankTwoWhittakerFunction (0 : AdelicGL 2 K → ℂ) where
  continuous := continuous_const
  unipotent_mul _ _ := by simp
  rational_center_invariant _ _ := by simp
  locally_uniform_summable g₀ := ⟨Set.univ, Filter.univ_mem, 0, summable_zero, by simp⟩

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
  choose V hV_nhds B hB_sum hB_bound using hW.locally_uniform_summable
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
  obtain ⟨V, hV_nhds, B, hB_sum, hB_bound⟩ := hW.locally_uniform_summable g₀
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

/-- `mirabolicWhittakerPeriod W` is automatically left-invariant under the rational center `Kˣ`. -/
theorem mirabolicWhittakerPeriod_rational_center
    {W : AdelicGL 2 K → ℂ} (hW : IsGlobalRankTwoWhittakerFunction W)
    (z : Kˣ) (g : AdelicGL 2 K) :
    mirabolicWhittakerPeriod W (rationalGL 2 K (Gn.scalar 2 z) * g) =
      mirabolicWhittakerPeriod W g := by
  dsimp [mirabolicWhittakerPeriod]
  refine tsum_congr fun α => ?_
  have hcomm : diagFirst2 α * Gn.scalar 2 z = Gn.scalar 2 z * diagFirst2 α := by
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [diagFirst2, Gn.scalar, GeneralLinearGroup.scalar, Gn.val_diag, mul_comm]
  rw [← mul_assoc, ← map_mul, hcomm, map_mul, mul_assoc, hW.rational_center_invariant]

/-- The maximal parabolic `(1, 1)` constant term of `mirabolicWhittakerPeriod W`
vanishes identically (`[JL70, Prop. 11.1.1]`). -/
theorem constantTerm_mirabolicWhittakerPeriod_eq_zero
    {W : AdelicGL 2 K → ℂ} (hW : IsGlobalRankTwoWhittakerFunction W)
    (g : AdelicGL 2 K) :
    (maximalParabolicPattern 2 1).constantTerm (mirabolicWhittakerPeriod W) g = 0 := by
  obtain ⟨s, hs_meas, ⟨S_comp, hS_comp, hsS⟩, hu⟩ := Adele.exists_compact_exact_domain K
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
          rw [Measure.restrict_apply_univ, Adele.dx_domain_eq_one hs_dom, mul_one]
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
  obtain ⟨s, hs_meas, ⟨S_comp, hS_comp, hsS⟩, hu⟩ := Adele.exists_compact_exact_domain K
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
          rw [Measure.restrict_apply_univ, Adele.dx_domain_eq_one hs_dom, mul_one]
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
    rw [setIntegral_const, Adele.dx_domain_real_eq_one hs_dom, one_smul]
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

/-- **Jacquet–Langlands `GL_2` mirabolic unipotent converse theorem**
(`[JL70, §11, Prop. 11.1.1]`):
for any `W : AdelicGL 2 K → ℂ` satisfying `IsGlobalRankTwoWhittakerFunction W`,
its mirabolic Whittaker periodization `U_W(g) = ∑_{α ∈ Kˣ} W(diag(α, 1) g)` is a
genuine left-`GL_2(K)`-invariant cuspidal automorphic function on `AdelicGL 2 K`
if and only if `U_W(w₂ g) = U_W(g)` for all `g ∈ AdelicGL 2 K`, where
`w₂ = weylElement2 K = ((0, 1), (-1, 0))`. -/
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

/-- Bidirectional `GL_2` global Whittaker–cuspidal correspondence:
every `IsCuspidalAutomorphicFunction φ` with locally uniform `Kˣ`-Whittaker
summability produces a `IsGlobalRankTwoWhittakerFunction (globalWhittakerCoeff φ)`
whose mirabolic periodization equals `φ` and satisfies the `w₂`-functional equation. -/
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
    obtain ⟨s, hs_meas, ⟨S_comp, hS_comp, hsS⟩, hu⟩ := Adele.exists_compact_exact_domain K
    have hs_dom : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
      .mk' hs_meas.nullMeasurableSet hu
    have hs_lt_top : (Adele.dx K) s < ⊤ := by
      rw [Adele.dx_domain_eq_one hs_dom]
      exact ENNReal.one_lt_top
    have heq : globalWhittakerCoeff φ =
        fun g => ∫ x in s, φ ((upperUnipotent2 x).val * g) * Adele.psi (-x) ∂(Adele.dx K) :=
      funext fun g => globalWhittakerCoeff2_eq_adeleIntegral hs_meas hu hN_inv g
    rw [heq]
    exact continuous_setIntegral_of_compact_superset hs_meas hs_lt_top
      (Adele.dx_domain_real_eq_one hs_dom) hS_comp hsS
      ((hφ.continuous.comp
        (((continuous_subtype_val.comp continuous_upperUnipotent2).comp continuous_fst).mul
          continuous_snd)).mul
        ((Adele.continuous_psi.comp continuous_neg).comp continuous_fst))
  refine ⟨⟨hW_cont, ?_, ?_, hloc⟩, ?_⟩
  · intro x g
    rw [globalWhittakerCoeff_unipotent_mul hN_inv (upperUnipotent2 x) g,
      globalGenericChar_upperUnipotent2]
  · intro z g
    obtain ⟨s, hs_meas, -, hu⟩ := Adele.exists_compact_exact_domain K
    rw [globalWhittakerCoeff2_eq_adeleIntegral hs_meas hu hN_inv,
      globalWhittakerCoeff2_eq_adeleIntegral hs_meas hu hN_inv]
    refine setIntegral_congr_fun hs_meas fun x _ => ?_
    have hcomm : (upperUnipotent2 x).val * rationalGL 2 K (Gn.scalar 2 z) =
        rationalGL 2 K (Gn.scalar 2 z) * (upperUnipotent2 x).val := by
      apply Units.ext
      refine Matrix.ext fun i j => ?_
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Gn.scalar, GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    rw [← mul_assoc, hcomm, mul_assoc, hφ.left_invariant (Gn.scalar 2 z)]
  · funext g
    obtain ⟨V, hV_nhds, B, hB_sum, hB_bound⟩ := hloc g
    have hsum_g : Summable (fun α : Kˣ =>
        globalWhittakerCoeff φ (rationalGL 2 K (diagFirst2 α) * g)) :=
      hB_sum.of_norm_bounded fun α => hB_bound α g (mem_of_mem_nhds hV_nhds)
    exact (rankTwo_cuspidal_fourierWhittaker_expansion hφ g hsum_g).symm

end RankTwoAdelic

end RankTwoFourierWhittakerAndConverse

end TruthMines.Core.NumberTheory.Automorphic
