import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Mixed-Characteristic Uniformizer Transfer, Mod-Uniformizer Bockstein Homology, and Codimension-Three UFD Rank Bounds

This module develops the foundational homological machinery for studying the
Buchsbaum–Eisenbud–Horrocks individual rank conjecture (`βᵢ(M) ≥ C(c, i)`) and Avramov's
Total Rank Conjecture (`∑ᵢ βᵢ(M) ≥ 2^c`) under reduction modulo a regular uniformizer `π ∈ m`
(in particular `π = 2` in mixed characteristic `(0, 2)`, the sole remaining open case of the
Total Rank Conjecture after Walker 2017 and VandeBogert–Walker 2025):

1. **Canonical invariance of minimal free resolution ranks**: for any minimal free resolution
   `C` over `(R, m)` with maximal ideal `m`, `C.rank i` equals the `R ⧸ m`-dimension of the
   `i`-th homology of `C ⊗_R (R ⧸ m)`, and any two minimal free resolutions with isomorphic
   `H₀` have identical Betti ranks in every degree (`minimalResolution_rank_eq_of_iso`).
2. **Non-weakening untwisted uniformizer-power transfer reduction**: for any nonzerodivisor
   `π ∈ m`, any `π`-torsion-free `R`-module `L` admitting a minimal free `R`-resolution `G` of
   length `d`, and any exponent `a ≥ 1`, the scalar mapping cone `G.scalarCone (π ^ a)` is a
   minimal free `R`-resolution of `L / π^a L` while `G ⊗_R (R ⧸ (π))` is a minimal free
   `(R ⧸ (π))`-resolution of `L / π L ≅ M / π M`, satisfying
   `β₀^R(M) = β₀^S(M / π M)`, `βᵢ₊₁^R(M) = βᵢ₊₁^S(M / π M) + βᵢ^S(M / π M)`, and
   `∑_{i=0}^{d+1} βᵢ^R(M) = 2 ∑_{j=0}^{d} βⱼ^S(M / π M)`.
   Pascal's identity transfers individual BEH bounds from `S` to `R`, and VandeBogert–Walker's
   characteristic-two bound `≥ 2^d` transfers immediately to the full `2^(d+1)` Total Rank bound
   for all untwisted `2^a`-quotients, reducing the open mixed-characteristic `(0, 2)` problem
   strictly to twisted extensions.
3. **General mod-`π` derived reduction and Bockstein torsion isomorphism**: for an arbitrary free
   `R`-resolution `P` and nonzerodivisor `π`, `P ⊗_R (R ⧸ (π))` is exact in all degrees `≥ 2`
   and `H₁(P ⊗_R (R ⧸ (π)))` is canonically `(R ⧸ (π))`-linearly isomorphic to the `π`-torsion
   submodule `H₀(P)[π]`.
4. **Codimension-three Gorenstein UFD lower bound**: over any UFD domain `(R, m)` whose non-units
   lie in `m` (e.g. any UFD local ring, including mixed characteristic `(0, 2)`), every minimal
   free resolution of length three with `β₀ = β₃ = 1` and coprime defining ideal satisfies
   `β₁ ≥ 3`, `β₂ ≥ 3`, individual BEH bounds `βᵢ ≥ C(3, i)`, and total rank `≥ 8 = 2^3`.
-/

set_option autoImplicit false

namespace TruthMines.BuchsbaumEisenbudHorrocks

open scoped BigOperators

/-- A non-negatively graded complex of finite free `R`-modules `Fin (rank i) → R` with
`R`-linear differentials `diff i : R^(rank (i + 1)) →ₗ[R] R^(rank i)` satisfying
`diff i ∘ diff (i + 1) = 0`. -/
structure BoundedFreeComplex (R : Type*) [CommRing R] where
  rank : ℕ → ℕ
  diff : ∀ i : ℕ, (Fin (rank (i + 1)) → R) →ₗ[R] (Fin (rank i) → R)
  diff_comp_diff : ∀ i : ℕ, (diff i).comp (diff (i + 1)) = 0

namespace BoundedFreeComplex

section GeneralCommRing

variable {R : Type*} [CommRing R]

lemma diff_apply_diff_eq_zero (C : BoundedFreeComplex R) (i : ℕ)
    (v : Fin (C.rank (i + 2)) → R) :
    C.diff i (C.diff (i + 1) v) = 0 := by
  have h := LinearMap.congr_fun (C.diff_comp_diff i) v
  simpa using h

lemma range_le_ker (C : BoundedFreeComplex R) (i : ℕ) :
    LinearMap.range (C.diff (i + 1)) ≤ LinearMap.ker (C.diff i) := by
  rintro _ ⟨v, rfl⟩
  exact C.diff_apply_diff_eq_zero i v

/-- Minimality of a free complex with respect to an ideal `m`: every differential lands in
`m • Fᵢ`. -/
def IsMinimal (m : Ideal R) (C : BoundedFreeComplex R) : Prop :=
  ∀ (i : ℕ) (v : Fin (C.rank (i + 1)) → R) (j : Fin (C.rank i)), C.diff i v j ∈ m

/-- Exactness in all positive homological degrees `i + 1 ≥ 1` (so `C` is a free resolution of
`zerothHomology C`). -/
def IsAcyclicPos (C : BoundedFreeComplex R) : Prop :=
  ∀ i : ℕ, LinearMap.ker (C.diff i) = LinearMap.range (C.diff (i + 1))

/-- Concentration in homological degrees `[0, len]`. -/
def SupportedUpTo (len : ℕ) (C : BoundedFreeComplex R) : Prop :=
  ∀ i : ℕ, len < i → C.rank i = 0

/-- Total Betti rank `∑_{i=0}^{len} rank i` up to degree `len`. -/
def totalRank (len : ℕ) (C : BoundedFreeComplex R) : ℕ :=
  ∑ i ∈ Finset.range (len + 1), C.rank i

/-- Zeroth homology `H₀(C) = R^(rank 0) ⧸ im(diff 0)`. -/
abbrev zerothHomology (C : BoundedFreeComplex R) :=
  (Fin (C.rank 0) → R) ⧸ LinearMap.range (C.diff 0)

/-- Incoming boundary submodule inside `ker(diff i)` at positive degree `i + 1`. -/
def posBoundaries (C : BoundedFreeComplex R) (i : ℕ) :
    Submodule R (LinearMap.ker (C.diff i)) :=
  LinearMap.range ((C.diff (i + 1)).codRestrict (LinearMap.ker (C.diff i)) (fun v =>
    C.range_le_ker i (LinearMap.mem_range_self (C.diff (i + 1)) v)))

/-- Positive-degree homology `H_{i+1}(C) = ker(diff i) ⧸ im(diff (i + 1))`. -/
abbrev posHomology (C : BoundedFreeComplex R) (i : ℕ) :=
  LinearMap.ker (C.diff i) ⧸ C.posBoundaries i

/-- Coordinatewise base change of a `R`-linear map `(Fin a → R) →ₗ[R] (Fin b → R)` along a ring
homomorphism `φ : R →+* S`. -/
def mapLinear {S : Type*} [CommRing S] (φ : R →+* S) {a b : ℕ}
    (f : (Fin a → R) →ₗ[R] (Fin b → R)) :
    (Fin a → S) →ₗ[S] (Fin b → S) where
  toFun v j := ∑ k : Fin a, φ (f (Pi.single k 1) j) * v k
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

lemma mapLinear_apply_map_vec {S : Type*} [CommRing S] (φ : R →+* S) {a b : ℕ}
    (f : (Fin a → R) →ₗ[R] (Fin b → R)) (v : Fin a → R) :
    mapLinear φ f (fun k => φ (v k)) = fun j => φ (f v j) := by
  funext j
  have hv : v = ∑ k : Fin a, v k • Pi.single (M := fun _ => R) k (1 : R) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [mapLinear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma mapLinear_comp {S : Type*} [CommRing S] (φ : R →+* S) {a b c : ℕ}
    (f : (Fin b → R) →ₗ[R] (Fin c → R)) (g : (Fin a → R) →ₗ[R] (Fin b → R)) :
    (mapLinear φ f).comp (mapLinear φ g) = mapLinear φ (f.comp g) := by
  ext l j
  simp only [LinearMap.comp_apply, mapLinear, LinearMap.coe_mk, AddHom.coe_mk]
  have hcol := congr_fun (mapLinear_apply_map_vec φ f (g (Pi.single l 1))) j
  simpa [mapLinear, Pi.single_apply] using hcol

lemma mapLinear_add {S : Type*} [CommRing S] (φ : R →+* S) {a b : ℕ}
    (f g : (Fin a → R) →ₗ[R] (Fin b → R)) :
    mapLinear φ (f + g) = mapLinear φ f + mapLinear φ g := by
  ext k j
  simp [mapLinear, map_add, add_mul, Finset.sum_add_distrib]

lemma mapLinear_sub {S : Type*} [CommRing S] (φ : R →+* S) {a b : ℕ}
    (f g : (Fin a → R) →ₗ[R] (Fin b → R)) :
    mapLinear φ (f - g) = mapLinear φ f - mapLinear φ g := by
  ext k j
  simp [mapLinear, map_sub, sub_mul, Finset.sum_sub_distrib]

lemma mapLinear_id {S : Type*} [CommRing S] (φ : R →+* S) {a : ℕ} :
    mapLinear φ (LinearMap.id : (Fin a → R) →ₗ[R] (Fin a → R)) = LinearMap.id := by
  ext k j
  simp [mapLinear, Pi.single_apply]

/-- Base change `C ⊗_R S` of a bounded free complex along a ring homomorphism `φ : R →+* S`. -/
def mapRing {S : Type*} [CommRing S] (φ : R →+* S) (C : BoundedFreeComplex R) :
    BoundedFreeComplex S where
  rank := C.rank
  diff i := mapLinear φ (C.diff i)
  diff_comp_diff i := by
    rw [mapLinear_comp, C.diff_comp_diff i]
    ext k j
    simp [mapLinear]

@[simp]
lemma mapRing_rank {S : Type*} [CommRing S] (φ : R →+* S) (C : BoundedFreeComplex R) (i : ℕ) :
    (C.mapRing φ).rank i = C.rank i := rfl

lemma mapRing_isMinimal {S : Type*} [CommRing S] (φ : R →+* S) {mR : Ideal R} {mS : Ideal S}
    (hφ : ∀ r ∈ mR, φ r ∈ mS) {C : BoundedFreeComplex R} (hmin : C.IsMinimal mR) :
    (C.mapRing φ).IsMinimal mS := by
  intro i v j
  change ∑ k : Fin (C.rank (i + 1)), φ (C.diff i (Pi.single k 1) j) * v k ∈ mS
  refine Submodule.sum_mem mS fun k _ => ?_
  exact Ideal.mul_mem_right (v k) mS (hφ _ (hmin i (Pi.single k 1) j))

lemma mapLinear_quotient_eq_zero {m : Ideal R} {a b : ℕ}
    (f : (Fin a → R) →ₗ[R] (Fin b → R))
    (hf : ∀ (v : Fin a → R) (j : Fin b), f v j ∈ m) :
    mapLinear (Ideal.Quotient.mk m) f = 0 := by
  ext k j
  have hzero : Ideal.Quotient.mk m (f (Pi.single k 1) j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hf (Pi.single k 1) j)
  simp [mapLinear, Pi.single_apply, hzero]

/-- Reducing a minimal free complex modulo `m` kills every differential identically. -/
theorem mapRing_quotient_diff_eq_zero {m : Ideal R} {C : BoundedFreeComplex R}
    (hmin : C.IsMinimal m) (i : ℕ) :
    (C.mapRing (Ideal.Quotient.mk m)).diff i = 0 :=
  mapLinear_quotient_eq_zero (C.diff i) (hmin i)

/-- Canonical interpretation of `rank 0` for a minimal complex modulo a maximal ideal `m`. -/
theorem finrank_zerothHomology_mod_maximal (m : Ideal R) [m.IsMaximal]
    (C : BoundedFreeComplex R) (hmin : C.IsMinimal m) :
    Module.finrank (R ⧸ m) (C.mapRing (Ideal.Quotient.mk m)).zerothHomology = C.rank 0 := by
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have hd : (C.mapRing (Ideal.Quotient.mk m)).diff 0 = 0 :=
    mapRing_quotient_diff_eq_zero hmin 0
  have hrange : LinearMap.range ((C.mapRing (Ideal.Quotient.mk m)).diff 0) = ⊥ := by
    rw [hd, LinearMap.range_zero]
  let e : (C.mapRing (Ideal.Quotient.mk m)).zerothHomology ≃ₗ[R ⧸ m]
      (Fin (C.rank 0) → R ⧸ m) :=
    (Submodule.quotEquivOfEq _ _ hrange).trans (Submodule.quotEquivOfEqBot _ rfl)
  rw [e.finrank_eq, Module.finrank_pi]
  simp

/-- Canonical interpretation of `rank (i + 1)` for a minimal complex modulo a maximal ideal `m`. -/
theorem finrank_posHomology_mod_maximal (m : Ideal R) [m.IsMaximal]
    (C : BoundedFreeComplex R) (hmin : C.IsMinimal m) (i : ℕ) :
    Module.finrank (R ⧸ m) ((C.mapRing (Ideal.Quotient.mk m)).posHomology i) = C.rank (i + 1) := by
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  set Ck := C.mapRing (Ideal.Quotient.mk m)
  have hd : Ck.diff i = 0 := mapRing_quotient_diff_eq_zero hmin i
  have hd_next : Ck.diff (i + 1) = 0 := mapRing_quotient_diff_eq_zero hmin (i + 1)
  have hker : LinearMap.ker (Ck.diff i) = ⊤ := by
    rw [hd, LinearMap.ker_zero]
  have hbnd : Ck.posBoundaries i = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨v, rfl⟩
    apply Subtype.ext
    change Ck.diff (i + 1) v = 0
    rw [hd_next]
    rfl
  let e : Ck.posHomology i ≃ₗ[R ⧸ m] (Fin (C.rank (i + 1)) → R ⧸ m) :=
    ((Submodule.quotEquivOfEq _ _ hbnd).trans (Submodule.quotEquivOfEqBot _ rfl)).trans
      ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv)
  rw [e.finrank_eq, Module.finrank_pi]
  simp

/-! ### Uniqueness of minimal free resolution ranks -/

/-- Free basis construction of an `R`-linear map `(Fin a → R) →ₗ[R] M` from its values on the
standard basis vectors `Pi.single k 1`. -/
noncomputable def liftFromBasis {M : Type*} [AddCommGroup M] [Module R M] {a : ℕ}
    (vals : Fin a → M) : (Fin a → R) →ₗ[R] M where
  toFun v := ∑ k : Fin a, v k • vals k
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

@[simp]
lemma liftFromBasis_single {M : Type*} [AddCommGroup M] [Module R M] {a : ℕ}
    (vals : Fin a → M) (k : Fin a) :
    liftFromBasis (R := R) vals (Pi.single k 1) = vals k := by
  simp [liftFromBasis, Pi.single_apply]

/-- Inductive existence of a chain map `C → D` up to degree `N` lifting a map `fzero` on degree `0`. -/
lemma exists_chainMap_lift (C D : BoundedFreeComplex R) (hd : D.IsAcyclicPos)
    (fzero : (Fin (C.rank 0) → R) →ₗ[R] (Fin (D.rank 0) → R))
    (hfzero : ∀ v : Fin (C.rank 1) → R, fzero (C.diff 0 v) ∈ LinearMap.range (D.diff 0)) :
    ∀ N : ℕ, ∃ F : ∀ n : ℕ, (Fin (C.rank n) → R) →ₗ[R] (Fin (D.rank n) → R),
      F 0 = fzero ∧
      (∀ n < N, D.diff n ∘ₗ F (n + 1) = F n ∘ₗ C.diff n) ∧
      (∀ v : Fin (C.rank (N + 1)) → R, F N (C.diff N v) ∈ LinearMap.range (D.diff N))
  | 0 => ⟨fun n => if h : n = 0 then h ▸ fzero else 0, by simp, fun _ hn => by omega,
      by simpa using hfzero⟩
  | N + 1 => by
      rcases exists_chainMap_lift C D hd fzero hfzero N with ⟨F, hF0, hcomm, hrng⟩
      let fNext : (Fin (C.rank (N + 1)) → R) →ₗ[R] (Fin (D.rank (N + 1)) → R) :=
        liftFromBasis (fun k => Classical.choose (hrng (Pi.single k 1)))
      have hcommNext : D.diff N ∘ₗ fNext = F N ∘ₗ C.diff N := by
        ext k j
        have hk := Classical.choose_spec (hrng (Pi.single k 1))
        simp [fNext, hk]
      have hrngNext : ∀ w : Fin (C.rank (N + 2)) → R,
          fNext (C.diff (N + 1) w) ∈ LinearMap.range (D.diff (N + 1)) := by
        intro w
        rw [← hd N, LinearMap.mem_ker]
        have hc := LinearMap.congr_fun hcommNext (C.diff (N + 1) w)
        simpa [C.diff_apply_diff_eq_zero N w] using hc
      let F' : ∀ n : ℕ, (Fin (C.rank n) → R) →ₗ[R] (Fin (D.rank n) → R) :=
        fun n => if h : n = N + 1 then h ▸ fNext else F n
      refine ⟨F', ?_, ?_, ?_⟩
      · simp [F', hF0]
      · intro n hn
        by_cases htop : n = N
        · subst htop
          have h1 : F' (n + 1) = fNext := by simp [F']
          have h2 : F' n = F n := by simp [F']
          rw [h1, h2, hcommNext]
        · have hltN : n < N := by omega
          have hne2 : n ≠ N + 1 := by omega
          have h1 : F' (n + 1) = F (n + 1) := by simp [F', htop]
          have h2 : F' n = F n := by simp [F', hne2]
          rw [h1, h2, hcomm n hltN]
      · have htop : F' (N + 1) = fNext := by simp [F']
        rw [htop]
        exact hrngNext

/-- Inductive existence of a chain homotopy up to degree `N` for a chain endomorphism `e` on an
acyclic complex `C` satisfying `e₀(x) ∈ im(diff 0)`. -/
lemma exists_chainHomotopy_upTo (C : BoundedFreeComplex R) (hc : C.IsAcyclicPos)
    {N : ℕ} (e : ∀ n : ℕ, (Fin (C.rank n) → R) →ₗ[R] (Fin (C.rank n) → R))
    (hcomm : ∀ n < N + 1, C.diff n ∘ₗ e (n + 1) = e n ∘ₗ C.diff n)
    (hzero : ∀ x : Fin (C.rank 0) → R, e 0 x ∈ LinearMap.range (C.diff 0)) :
    ∃ (h : ∀ n : ℕ, (Fin (C.rank n) → R) →ₗ[R] (Fin (C.rank (n + 1)) → R)),
      C.diff 0 ∘ₗ h 0 = e 0 ∧
      ∀ n < N, C.diff (n + 1) ∘ₗ h (n + 1) + h n ∘ₗ C.diff n = e (n + 1) := by
  induction N with
  | zero =>
      let h0 : (Fin (C.rank 0) → R) →ₗ[R] (Fin (C.rank 1) → R) :=
        liftFromBasis (fun k => Classical.choose (hzero (Pi.single k 1)))
      have hh0 : C.diff 0 ∘ₗ h0 = e 0 := by
        ext k j
        have hk := Classical.choose_spec (hzero (Pi.single k 1))
        simp [h0, hk]
      exact ⟨fun n => if hp : n = 0 then hp ▸ h0 else 0, by simpa using hh0,
        fun _ hn => by omega⟩
  | succ M ih =>
      rcases ih (fun n hn => hcomm n (by omega)) with ⟨h, hh0, hhm⟩
      have hrngM : ∀ v : Fin (C.rank (M + 1)) → R,
          e (M + 1) v - h M (C.diff M v) ∈ LinearMap.range (C.diff (M + 1)) := by
        intro v
        rw [← hc M, LinearMap.mem_ker, map_sub]
        have hcM := LinearMap.congr_fun (hcomm M (by omega)) v
        simp only [LinearMap.comp_apply] at hcM
        cases M with
        | zero =>
            have h0v := LinearMap.congr_fun hh0 (C.diff 0 v)
            simp only [LinearMap.comp_apply] at h0v
            rw [hcM, h0v, sub_self]
        | succ K =>
            have hKv := LinearMap.congr_fun (hhm K (Nat.lt_succ_self K)) (C.diff (K + 1) v)
            simp only [LinearMap.add_apply, LinearMap.comp_apply,
              C.diff_apply_diff_eq_zero K v, map_zero, add_zero] at hKv
            rw [hcM, hKv, sub_self]
      let hNext : (Fin (C.rank (M + 1)) → R) →ₗ[R] (Fin (C.rank (M + 2)) → R) :=
        liftFromBasis (fun k => Classical.choose (hrngM (Pi.single k 1)))
      have hhNext : C.diff (M + 1) ∘ₗ hNext + h M ∘ₗ C.diff M = e (M + 1) := by
        apply LinearMap.ext
        intro v
        have hv : v = ∑ k : Fin (C.rank (M + 1)), v k • Pi.single (M := fun _ => R) k (1 : R) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.map_smul, LinearMap.map_smul]
        congr 1
        change C.diff (M + 1) (hNext (Pi.single k 1)) + h M (C.diff M (Pi.single k 1)) =
          e (M + 1) (Pi.single k 1)
        have hsingle : hNext (Pi.single k 1) = Classical.choose (hrngM (Pi.single k 1)) :=
          liftFromBasis_single _ k
        have hk : C.diff (M + 1) (Classical.choose (hrngM (Pi.single k 1))) =
            e (M + 1) (Pi.single k 1) - h M (C.diff M (Pi.single k 1)) :=
          Classical.choose_spec (hrngM (Pi.single k 1))
        rw [hsingle, hk, sub_add_cancel]
      let h' : ∀ n : ℕ, (Fin (C.rank n) → R) →ₗ[R] (Fin (C.rank (n + 1)) → R) :=
        fun n => if hp : n = M + 1 then hp ▸ hNext else h n
      refine ⟨h', by simpa [h'] using hh0, ?_⟩
      intro n hn
      by_cases htop : n = M
      · subst htop
        have h1 : h' (n + 1) = hNext := by simp [h']
        have h2 : h' n = h n := by simp [h']
        rw [h1, h2, hhNext]
      · have hltM : n < M := by omega
        have hne2 : n ≠ M + 1 := by omega
        have h1 : h' (n + 1) = h (n + 1) := by simp [h', htop]
        have h2 : h' n = h n := by simp [h', hne2]
        rw [h1, h2, hhm n hltM]

/-- **Uniqueness of Minimal Free Resolution Betti Ranks**: any two minimal free resolutions `C`
and `D` over `(R, m)` (with maximal ideal `m`) having isomorphic zeroth homology have identical
Betti ranks `C.rank i = D.rank i` in every homological degree `i : ℕ`. -/
theorem minimalResolution_rank_eq_of_iso (m : Ideal R) [m.IsMaximal]
    (C D : BoundedFreeComplex R)
    (hCmin : C.IsMinimal m) (hCacyc : C.IsAcyclicPos)
    (hDmin : D.IsMinimal m) (hDacyc : D.IsAcyclicPos)
    (iso : C.zerothHomology ≃ₗ[R] D.zerothHomology) (i : ℕ) :
    C.rank i = D.rank i := by
  let mkC := Submodule.mkQ (LinearMap.range (C.diff 0))
  let mkD := Submodule.mkQ (LinearMap.range (D.diff 0))
  have hliftF : ∀ k : Fin (C.rank 0), ∃ y : Fin (D.rank 0) → R,
      mkD y = iso (mkC (Pi.single k 1)) :=
    fun k => Submodule.Quotient.mk_surjective _ (iso (mkC (Pi.single k 1)))
  let f0 : (Fin (C.rank 0) → R) →ₗ[R] (Fin (D.rank 0) → R) :=
    liftFromBasis (fun k => Classical.choose (hliftF k))
  have hf0_mk : mkD ∘ₗ f0 = iso.toLinearMap ∘ₗ mkC := by
    ext k
    have hk := Classical.choose_spec (hliftF k)
    simpa [f0] using hk
  have hf0_rng : ∀ v : Fin (C.rank 1) → R, f0 (C.diff 0 v) ∈ LinearMap.range (D.diff 0) := by
    intro v
    rw [← Submodule.Quotient.mk_eq_zero]
    have hv := LinearMap.congr_fun hf0_mk (C.diff 0 v)
    have hcv : mkC (C.diff 0 v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self (C.diff 0) v)
    simpa [mkD, mkC, hcv] using hv
  have hliftG : ∀ k : Fin (D.rank 0), ∃ x : Fin (C.rank 0) → R,
      mkC x = iso.symm (mkD (Pi.single k 1)) :=
    fun k => Submodule.Quotient.mk_surjective _ (iso.symm (mkD (Pi.single k 1)))
  let g0 : (Fin (D.rank 0) → R) →ₗ[R] (Fin (C.rank 0) → R) :=
    liftFromBasis (fun k => Classical.choose (hliftG k))
  have hg0_mk : mkC ∘ₗ g0 = iso.symm.toLinearMap ∘ₗ mkD := by
    ext k
    have hk := Classical.choose_spec (hliftG k)
    simpa [g0] using hk
  have hg0_rng : ∀ v : Fin (D.rank 1) → R, g0 (D.diff 0 v) ∈ LinearMap.range (C.diff 0) := by
    intro v
    rw [← Submodule.Quotient.mk_eq_zero]
    have hv := LinearMap.congr_fun hg0_mk (D.diff 0 v)
    have hdv : mkD (D.diff 0 v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self (D.diff 0) v)
    simpa [mkC, mkD, hdv] using hv
  rcases exists_chainMap_lift C D hDacyc f0 hf0_rng (i + 1) with ⟨F, hF0, hFcomm, _⟩
  rcases exists_chainMap_lift D C hCacyc g0 hg0_rng (i + 1) with ⟨G, hG0, hGcomm, _⟩
  let eC : ∀ n : ℕ, (Fin (C.rank n) → R) →ₗ[R] (Fin (C.rank n) → R) :=
    fun n => G n ∘ₗ F n - LinearMap.id
  have heC_comm : ∀ n < i + 1, C.diff n ∘ₗ eC (n + 1) = eC n ∘ₗ C.diff n := by
    intro n hn
    have h1 := hFcomm n hn
    have h2 := hGcomm n hn
    simp only [eC, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [← LinearMap.comp_assoc, h2, LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc]
  have heC_zero : ∀ x : Fin (C.rank 0) → R, eC 0 x ∈ LinearMap.range (C.diff 0) := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero]
    have h1 := LinearMap.congr_fun hf0_mk x
    have h2 := LinearMap.congr_fun hg0_mk (f0 x)
    simp only [LinearMap.comp_apply] at h1 h2
    change mkC (eC 0 x) = 0
    simp [eC, hF0, hG0, map_sub, h2, h1]
  rcases exists_chainHomotopy_upTo C hCacyc eC heC_comm heC_zero with ⟨hC, hhC0, hhCpos⟩
  let eD : ∀ n : ℕ, (Fin (D.rank n) → R) →ₗ[R] (Fin (D.rank n) → R) :=
    fun n => F n ∘ₗ G n - LinearMap.id
  have heD_comm : ∀ n < i + 1, D.diff n ∘ₗ eD (n + 1) = eD n ∘ₗ D.diff n := by
    intro n hn
    have h1 := hGcomm n hn
    have h2 := hFcomm n hn
    simp only [eD, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [← LinearMap.comp_assoc, h2, LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc]
  have heD_zero : ∀ y : Fin (D.rank 0) → R, eD 0 y ∈ LinearMap.range (D.diff 0) := by
    intro y
    rw [← Submodule.Quotient.mk_eq_zero]
    have h1 := LinearMap.congr_fun hg0_mk y
    have h2 := LinearMap.congr_fun hf0_mk (g0 y)
    simp only [LinearMap.comp_apply] at h1 h2
    change mkD (eD 0 y) = 0
    simp [eD, hF0, hG0, map_sub, h2, h1]
  rcases exists_chainHomotopy_upTo D hDacyc eD heD_comm heD_zero with ⟨hD, hhD0, hhDpos⟩
  let φ := Ideal.Quotient.mk m
  have hGF_mod : mapLinear φ (G i) ∘ₗ mapLinear φ (F i) = LinearMap.id := by
    rw [mapLinear_comp]
    have heC_mod : mapLinear φ (eC i) = 0 := by
      cases i with
      | zero =>
          rw [← hhC0, ← mapLinear_comp, mapLinear_quotient_eq_zero (C.diff 0) (hCmin 0),
            LinearMap.zero_comp]
      | succ n =>
          rw [← hhCpos n (Nat.lt_succ_self n), mapLinear_add, ← mapLinear_comp, ← mapLinear_comp,
            mapLinear_quotient_eq_zero (C.diff (n + 1)) (hCmin (n + 1)),
            mapLinear_quotient_eq_zero (C.diff n) (hCmin n)]
          simp
    rw [mapLinear_sub, mapLinear_id] at heC_mod
    exact sub_eq_zero.mp heC_mod
  have hFG_mod : mapLinear φ (F i) ∘ₗ mapLinear φ (G i) = LinearMap.id := by
    rw [mapLinear_comp]
    have heD_mod : mapLinear φ (eD i) = 0 := by
      cases i with
      | zero =>
          rw [← hhD0, ← mapLinear_comp, mapLinear_quotient_eq_zero (D.diff 0) (hDmin 0),
            LinearMap.zero_comp]
      | succ n =>
          rw [← hhDpos n (Nat.lt_succ_self n), mapLinear_add, ← mapLinear_comp, ← mapLinear_comp,
            mapLinear_quotient_eq_zero (D.diff (n + 1)) (hDmin (n + 1)),
            mapLinear_quotient_eq_zero (D.diff n) (hDmin n)]
          simp
    rw [mapLinear_sub, mapLinear_id] at heD_mod
    exact sub_eq_zero.mp heD_mod
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let eqv : (Fin (C.rank i) → R ⧸ m) ≃ₗ[R ⧸ m] (Fin (D.rank i) → R ⧸ m) :=
    LinearEquiv.ofLinearMap (mapLinear φ (F i)) (mapLinear φ (G i)) hFG_mod hGF_mod
  have hfr := eqv.finrank_eq
  simpa [Module.finrank_pi] using hfr

/-! ### Scalar mapping cone and untwisted uniformizer-power transfer reduction -/

/-- Left block projection `(Fin (a + b) → R) →ₗ[R] (Fin a → R)`. -/
def leftBlock (a b : ℕ) : (Fin (a + b) → R) →ₗ[R] (Fin a → R) where
  toFun v j := v (Fin.castAdd b j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right block projection `(Fin (a + b) → R) →ₗ[R] (Fin b → R)`. -/
def rightBlock (a b : ℕ) : (Fin (a + b) → R) →ₗ[R] (Fin b → R) where
  toFun v j := v (Fin.natAdd a j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Block concatenation `(Fin a → R) → (Fin b → R) → (Fin (a + b) → R)`. -/
def joinBlock {a b : ℕ} (u : Fin a → R) (v : Fin b → R) : Fin (a + b) → R :=
  Fin.addCases u v

@[simp]
lemma leftBlock_joinBlock {a b : ℕ} (u : Fin a → R) (v : Fin b → R) :
    leftBlock (R := R) a b (joinBlock u v) = u := by
  ext j
  simp [leftBlock, joinBlock]

@[simp]
lemma rightBlock_joinBlock {a b : ℕ} (u : Fin a → R) (v : Fin b → R) :
    rightBlock (R := R) a b (joinBlock u v) = v := by
  ext j
  simp [rightBlock, joinBlock]

lemma joinBlock_left_right {a b : ℕ} (w : Fin (a + b) → R) :
    joinBlock (leftBlock (R := R) a b w) (rightBlock (R := R) a b w) = w := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [joinBlock, leftBlock]
  · simp [joinBlock, rightBlock]

@[simp]
lemma joinBlock_zero_zero {a b : ℕ} :
    joinBlock (0 : Fin a → R) (0 : Fin b → R) = 0 := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [joinBlock]

lemma joinBlock_eq_zero_iff {a b : ℕ} {u : Fin a → R} {v : Fin b → R} :
    joinBlock u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [h] using (leftBlock_joinBlock (R := R) u v).symm
    · simpa [h] using (rightBlock_joinBlock (R := R) u v).symm
  · rintro ⟨rfl, rfl⟩
    exact joinBlock_zero_zero

/-- Linear block combination `(u, v) ↦ joinBlock (f u + g v) (h v)`. -/
def joinLinear {a b c d : ℕ}
    (f : (Fin a → R) →ₗ[R] (Fin c → R))
    (g : (Fin b → R) →ₗ[R] (Fin c → R))
    (h : (Fin b → R) →ₗ[R] (Fin d → R)) :
    (Fin (a + b) → R) →ₗ[R] (Fin (c + d) → R) where
  toFun w := joinBlock (f (leftBlock a b w) + g (rightBlock a b w)) (h (rightBlock a b w))
  map_add' x y := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [joinBlock, Fin.addCases_left, Pi.add_apply, map_add]
      ring
    · simp only [joinBlock, Fin.addCases_right, Pi.add_apply, map_add]
  map_smul' r x := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [joinBlock, Fin.addCases_left, Pi.add_apply, Pi.smul_apply, map_smul,
        RingHom.id_apply, smul_eq_mul]
      ring
    · simp only [joinBlock, Fin.addCases_right, Pi.smul_apply, map_smul, RingHom.id_apply,
        smul_eq_mul]

/-- Mapping cone of scalar multiplication by `u : R` on a bounded free complex `C`, resolving
`H₀(C) / u H₀(C)` whenever `C` is acyclic in positive degrees and `u` acts injectively on `H₀(C)`. -/
def scalarCone (u : R) (C : BoundedFreeComplex R) : BoundedFreeComplex R where
  rank
    | 0 => C.rank 0
    | i + 1 => C.rank (i + 1) + C.rank i
  diff
    | 0 => C.diff 0 ∘ₗ leftBlock (C.rank 1) (C.rank 0) +
        u • rightBlock (C.rank 1) (C.rank 0)
    | i + 1 => joinLinear (C.diff (i + 1)) (u • LinearMap.id) (- C.diff i)
  diff_comp_diff
    | 0 => by
        apply LinearMap.ext
        intro w
        ext j
        dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.neg_apply, LinearMap.id_apply, LinearMap.zero_apply,
          joinLinear, LinearMap.coe_mk, AddHom.coe_mk]
        rw [leftBlock_joinBlock, rightBlock_joinBlock, map_add, LinearMap.map_smul,
          C.diff_apply_diff_eq_zero]
        simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
    | i + 1 => by
        apply LinearMap.ext
        intro w
        dsimp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply,
          LinearMap.id_apply, joinLinear, LinearMap.coe_mk, AddHom.coe_mk]
        rw [leftBlock_joinBlock, rightBlock_joinBlock]
        apply joinBlock_eq_zero_iff.mpr
        refine ⟨?_, ?_⟩
        · rw [map_add, LinearMap.map_smul, C.diff_apply_diff_eq_zero]
          ext j
          simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          ring
        · rw [map_neg, C.diff_apply_diff_eq_zero]
          simp

@[simp]
lemma scalarCone_rank_zero (u : R) (C : BoundedFreeComplex R) :
    (C.scalarCone u).rank 0 = C.rank 0 := rfl

@[simp]
lemma scalarCone_rank_succ (u : R) (C : BoundedFreeComplex R) (i : ℕ) :
    (C.scalarCone u).rank (i + 1) = C.rank (i + 1) + C.rank i := rfl

lemma scalarCone_supportedUpTo {len : ℕ} (u : R) {C : BoundedFreeComplex R}
    (hsupp : C.SupportedUpTo len) :
    (C.scalarCone u).SupportedUpTo (len + 1) := by
  intro i hi
  cases i with
  | zero => omega
  | succ n =>
      simp [scalarCone, hsupp (n + 1) (by omega), hsupp n (by omega)]

lemma scalarCone_totalRank {len : ℕ} (u : R) {C : BoundedFreeComplex R}
    (hsupp : C.SupportedUpTo len) :
    (C.scalarCone u).totalRank (len + 1) = 2 * C.totalRank len := by
  unfold totalRank
  rw [Finset.sum_range_succ']
  simp only [scalarCone_rank_zero, scalarCone_rank_succ, Finset.sum_add_distrib]
  have hshift : ∑ x ∈ Finset.range (len + 1), C.rank (x + 1) + C.rank 0 =
      ∑ x ∈ Finset.range (len + 1), C.rank x + C.rank (len + 1) := by
    have h1 := Finset.sum_range_succ' C.rank (len + 1)
    have h2 := Finset.sum_range_succ C.rank (len + 1)
    omega
  have htop : C.rank (len + 1) = 0 := hsupp (len + 1) (Nat.lt_succ_self len)
  omega

/-- Minimality of `C.scalarCone u` whenever `C` is minimal with respect to `m` and `u ∈ m`. -/
theorem scalarCone_isMinimal {m : Ideal R} {u : R} (hu : u ∈ m)
    {C : BoundedFreeComplex R} (hmin : C.IsMinimal m) :
    (C.scalarCone u).IsMinimal m := by
  intro i v j
  cases i with
  | zero =>
      change C.diff 0 (leftBlock _ _ v) j + u * rightBlock _ _ v j ∈ m
      exact Ideal.add_mem m (hmin 0 _ j) (Ideal.mul_mem_right _ m hu)
  | succ n =>
      change joinBlock
        (C.diff (n + 1) (leftBlock _ _ v) + u • rightBlock _ _ v)
        (- C.diff n (rightBlock _ _ v)) j ∈ m
      refine Fin.addCases (fun l => ?_) (fun r => ?_) j
      · simp only [joinBlock, Fin.addCases_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact Ideal.add_mem m (hmin (n + 1) _ l) (Ideal.mul_mem_right _ m hu)
      · simp only [joinBlock, Fin.addCases_right, Pi.neg_apply]
        exact Submodule.neg_mem m (hmin n _ r)

/-- Exactness of `C.scalarCone u` in all positive degrees whenever `C` is a resolution and
multiplication by `u` is injective on `H₀(C)`. -/
theorem scalarCone_isAcyclicPos {u : R} {C : BoundedFreeComplex R}
    (hacyc : C.IsAcyclicPos)
    (hinj : ∀ x : Fin (C.rank 0) → R,
      u • x ∈ LinearMap.range (C.diff 0) → x ∈ LinearMap.range (C.diff 0)) :
    (C.scalarCone u).IsAcyclicPos := by
  intro i
  apply le_antisymm _ ((C.scalarCone u).range_le_ker i)
  intro w hw
  rw [LinearMap.mem_ker] at hw
  cases i with
  | zero =>
      set wL := leftBlock (C.rank 1) (C.rank 0) w
      set wR := rightBlock (C.rank 1) (C.rank 0) w
      have hw0 : C.diff 0 wL + u • wR = 0 := hw
      have huR : u • (-wR) ∈ LinearMap.range (C.diff 0) := by
        refine ⟨wL, ?_⟩
        ext j
        have hj := congr_fun hw0 j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
        calc
          C.diff 0 wL j = (C.diff 0 wL j + u * wR j) - u * wR j := by ring
          _ = 0 - u * wR j := by rw [hj]
          _ = u * -wR j := by ring
      rcases hinj (-wR) huR with ⟨y, hy⟩
      have hker : wL - u • y ∈ LinearMap.ker (C.diff 0) := by
        rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul, hy]
        ext j
        have hj := congr_fun hw0 j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul] at hj ⊢
        calc
          C.diff 0 wL j - u * -wR j = C.diff 0 wL j + u * wR j := by ring
          _ = 0 := hj
      rw [hacyc 0] at hker
      rcases hker with ⟨z, hz⟩
      refine ⟨joinBlock z y, ?_⟩
      change joinBlock (C.diff 1 (leftBlock _ _ (joinBlock z y)) +
        u • rightBlock _ _ (joinBlock z y)) (- C.diff 0 (rightBlock _ _ (joinBlock z y))) = w
      rw [leftBlock_joinBlock, rightBlock_joinBlock, hz, sub_add_cancel, hy, neg_neg]
      exact joinBlock_left_right w
  | succ n =>
      set wL := leftBlock (C.rank (n + 2)) (C.rank (n + 1)) w
      set wR := rightBlock (C.rank (n + 2)) (C.rank (n + 1)) w
      have hpair : C.diff (n + 1) wL + u • wR = 0 ∧ - C.diff n wR = 0 :=
        joinBlock_eq_zero_iff.mp hw
      have hwR_ker : wR ∈ LinearMap.ker (C.diff n) := by
        rw [LinearMap.mem_ker]
        exact neg_eq_zero.mp hpair.2
      rw [hacyc n] at hwR_ker
      rcases hwR_ker with ⟨yneg, hyneg⟩
      let y := -yneg
      have hy : - C.diff (n + 1) y = wR := by
        simp [y, hyneg]
      have hwL_ker : wL - u • y ∈ LinearMap.ker (C.diff (n + 1)) := by
        rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul]
        ext j
        have hj := congr_fun hpair.1 j
        have hyj := congr_fun hy j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul] at hj hyj ⊢
        have hyj' : C.diff (n + 1) y j = - wR j := by
          calc
            C.diff (n + 1) y j = - (- C.diff (n + 1) y j) := by ring
            _ = - wR j := by rw [hyj]
        rw [hyj']
        calc
          C.diff (n + 1) wL j - u * -wR j = C.diff (n + 1) wL j + u * wR j := by ring
          _ = 0 := hj
      rw [hacyc (n + 1)] at hwL_ker
      rcases hwL_ker with ⟨z, hz⟩
      refine ⟨joinBlock z y, ?_⟩
      change joinBlock (C.diff (n + 2) (leftBlock _ _ (joinBlock z y)) +
        u • rightBlock _ _ (joinBlock z y)) (- C.diff (n + 1) (rightBlock _ _ (joinBlock z y))) = w
      rw [leftBlock_joinBlock, rightBlock_joinBlock, hz, sub_add_cancel, hy]
      exact joinBlock_left_right w

/-! ### General mod-uniformizer derived reduction, Bockstein torsion isomorphism, and BEH transfer -/

lemma pow_smul_mem_range_imp {π : R} {C : BoundedFreeComplex R}
    (hinj : ∀ x : Fin (C.rank 0) → R,
      π • x ∈ LinearMap.range (C.diff 0) → x ∈ LinearMap.range (C.diff 0)) :
    ∀ (a : ℕ) (x : Fin (C.rank 0) → R),
      (π ^ a) • x ∈ LinearMap.range (C.diff 0) → x ∈ LinearMap.range (C.diff 0)
  | 0, _, hx => by simpa using hx
  | a + 1, x, hx => by
      have hmul : π • ((π ^ a) • x) ∈ LinearMap.range (C.diff 0) := by
        simpa [pow_succ', mul_smul] using hx
      exact pow_smul_mem_range_imp hinj a x (hinj ((π ^ a) • x) hmul)

/-- **Vanishing of Higher Mod-`π` Homology**: for **any** free `R`-resolution `P` (`P.IsAcyclicPos`)
and any nonzerodivisor `π : R`, the reduced complex `P ⊗_R (R ⧸ (π))` is exact in every
homological degree `k + 2 ≥ 2` (`ker (diff (k + 1)) = range (diff (k + 2))`). -/
theorem modUniformizer_acyclic_above_degree_one {π : R}
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    {P : BoundedFreeComplex R} (hP : P.IsAcyclicPos) (k : ℕ) :
    LinearMap.ker ((P.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).diff (k + 1)) =
      LinearMap.range ((P.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).diff (k + 2)) := by
  set Iπ := Ideal.span ({π} : Set R)
  set q := Ideal.Quotient.mk Iπ
  set Pbar := P.mapRing q
  apply le_antisymm _ (Pbar.range_le_ker (k + 1))
  intro vbar hvbar
  rw [LinearMap.mem_ker] at hvbar
  have hlift : ∀ idx : Fin (P.rank (k + 2)), ∃ r : R, q r = vbar idx :=
    fun idx => Ideal.Quotient.mk_surjective (vbar idx)
  let v : Fin (P.rank (k + 2)) → R := fun idx => Classical.choose (hlift idx)
  have hv_eq : (fun idx => q (v idx)) = vbar := by
    ext idx; exact Classical.choose_spec (hlift idx)
  have hdv_mod : ∀ j : Fin (P.rank (k + 1)), P.diff (k + 1) v j ∈ Iπ := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmap := congr_fun (mapLinear_apply_map_vec q (P.diff (k + 1)) v) j
    rw [hv_eq] at hmap
    have hj : Pbar.diff (k + 1) vbar j = 0 := (congr_fun hvbar j).trans rfl
    change q (P.diff (k + 1) v j) = 0
    rw [← hmap]
    exact hj
  have hdiv : ∀ j : Fin (P.rank (k + 1)), ∃ y : R, P.diff (k + 1) v j = π * y := by
    intro j
    rcases Ideal.mem_span_singleton.mp (hdv_mod j) with ⟨y, hy⟩
    exact ⟨y, hy⟩
  let y : Fin (P.rank (k + 1)) → R := fun j => Classical.choose (hdiv j)
  have hy_eq : P.diff (k + 1) v = π • y := by
    ext j; exact Classical.choose_spec (hdiv j)
  have hy_ker : y ∈ LinearMap.ker (P.diff k) := by
    rw [LinearMap.mem_ker]
    ext l
    apply hπ
    have hzero := congr_fun (P.diff_apply_diff_eq_zero k v) l
    rw [hy_eq, LinearMap.map_smul] at hzero
    simpa [Pi.smul_apply, smul_eq_mul] using hzero
  rw [hP k] at hy_ker
  rcases hy_ker with ⟨z, hz⟩
  have hvz_ker : v - π • z ∈ LinearMap.ker (P.diff (k + 1)) := by
    rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul, hz, hy_eq, sub_self]
  rw [hP (k + 1)] at hvz_ker
  rcases hvz_ker with ⟨w, hw⟩
  refine ⟨fun idx => q (w idx), ?_⟩
  have hmap := mapLinear_apply_map_vec q (P.diff (k + 2)) w
  change mapLinear q (P.diff (k + 2)) (fun idx => q (w idx)) = vbar
  rw [hmap, hw, ← hv_eq]
  ext idx
  have hqπ : q π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
  simp [map_sub, map_mul, hqπ]

/-- **Mod-`π` Descent on `π`-Torsion-Free Modules**: if `C` is a free `R`-resolution of a module
on which `π` acts injectively (`π` is a nonzerodivisor on both `R` and `H₀(C)`), then
`C ⊗_R (R ⧸ (π))` is a free `(R ⧸ (π))`-resolution (`IsAcyclicPos`). -/
theorem modUniformizer_isAcyclicPos_of_torsionFree {π : R}
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    {C : BoundedFreeComplex R} (hC : C.IsAcyclicPos)
    (hinj : ∀ x : Fin (C.rank 0) → R,
      π • x ∈ LinearMap.range (C.diff 0) → x ∈ LinearMap.range (C.diff 0)) :
    (C.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).IsAcyclicPos := by
  intro i
  cases i with
  | succ k => exact modUniformizer_acyclic_above_degree_one hπ hC k
  | zero =>
      set Iπ := Ideal.span ({π} : Set R)
      set q := Ideal.Quotient.mk Iπ
      set Cbar := C.mapRing q
      apply le_antisymm _ (Cbar.range_le_ker 0)
      intro vbar hvbar
      rw [LinearMap.mem_ker] at hvbar
      have hlift : ∀ idx : Fin (C.rank 1), ∃ r : R, q r = vbar idx :=
        fun idx => Ideal.Quotient.mk_surjective (vbar idx)
      let v : Fin (C.rank 1) → R := fun idx => Classical.choose (hlift idx)
      have hv_eq : (fun idx => q (v idx)) = vbar := by
        ext idx; exact Classical.choose_spec (hlift idx)
      have hdv_mod : ∀ j : Fin (C.rank 0), C.diff 0 v j ∈ Iπ := by
        intro j
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hmap := congr_fun (mapLinear_apply_map_vec q (C.diff 0) v) j
        rw [hv_eq] at hmap
        have hj : Cbar.diff 0 vbar j = 0 := (congr_fun hvbar j).trans rfl
        change q (C.diff 0 v j) = 0
        rw [← hmap]
        exact hj
      have hdiv : ∀ j : Fin (C.rank 0), ∃ y : R, C.diff 0 v j = π * y := by
        intro j
        rcases Ideal.mem_span_singleton.mp (hdv_mod j) with ⟨y, hy⟩
        exact ⟨y, hy⟩
      let y : Fin (C.rank 0) → R := fun j => Classical.choose (hdiv j)
      have hy_eq : C.diff 0 v = π • y := by
        ext j; exact Classical.choose_spec (hdiv j)
      have hy_rng : y ∈ LinearMap.range (C.diff 0) := by
        apply hinj
        exact ⟨v, hy_eq⟩
      rcases hy_rng with ⟨z, hz⟩
      have hvz_ker : v - π • z ∈ LinearMap.ker (C.diff 0) := by
        rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul, hz, hy_eq, sub_self]
      rw [hC 0] at hvz_ker
      rcases hvz_ker with ⟨w, hw⟩
      refine ⟨fun idx => q (w idx), ?_⟩
      have hmap := mapLinear_apply_map_vec q (C.diff 1) w
      change mapLinear q (C.diff 1) (fun idx => q (w idx)) = vbar
      rw [hmap, hw, ← hv_eq]
      ext idx
      have hqπ : q π = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
      simp [map_sub, map_mul, hqπ]

/-- **Bockstein Torsion Isomorphism (`H₁(P ⊗_R (R ⧸ (π))) ≃ₗ[R] H₀(P)[π]`)**: for any free
`R`-resolution `P` and nonzerodivisor `π : R`, the first mod-`π` homology module is bijectively
and `R`-linearly isomorphic to the `π`-torsion submodule of `H₀(P)` via `[v̄] ↦ [π⁻¹ (d₀ v)]`. -/
noncomputable def modUniformizer_firstHomology_equiv_torsion {π : R}
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    {P : BoundedFreeComplex R} (hP : P.IsAcyclicPos) :
    ((P.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).posHomology 0) ≃ₗ[R]
      LinearMap.ker (LinearMap.lsmul R P.zerothHomology π) := by
  let Iπ := Ideal.span ({π} : Set R)
  let q := Ideal.Quotient.mk Iπ
  let Pbar := P.mapRing q
  let mk0 := Submodule.mkQ (LinearMap.range (P.diff 0))
  let Tors := LinearMap.ker (LinearMap.lsmul R P.zerothHomology π)
  have hlift_div : ∀ vbar ∈ LinearMap.ker (Pbar.diff 0),
      ∃ (v : Fin (P.rank 1) → R) (y : Fin (P.rank 0) → R),
        (fun idx => q (v idx)) = vbar ∧ P.diff 0 v = π • y := by
    intro vbar hvbar
    rw [LinearMap.mem_ker] at hvbar
    have hlift : ∀ idx : Fin (P.rank 1), ∃ r : R, q r = vbar idx :=
      fun idx => Ideal.Quotient.mk_surjective (vbar idx)
    let v : Fin (P.rank 1) → R := fun idx => Classical.choose (hlift idx)
    have hv_eq : (fun idx => q (v idx)) = vbar := by
      ext idx; exact Classical.choose_spec (hlift idx)
    have hdiv : ∀ j : Fin (P.rank 0), ∃ y : R, P.diff 0 v j = π * y := by
      intro j
      have hmem : P.diff 0 v j ∈ Iπ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hmap := congr_fun (mapLinear_apply_map_vec q (P.diff 0) v) j
        rw [hv_eq] at hmap
        have hj : Pbar.diff 0 vbar j = 0 := (congr_fun hvbar j).trans rfl
        change q (P.diff 0 v j) = 0
        rw [← hmap]
        exact hj
      rcases Ideal.mem_span_singleton.mp hmem with ⟨y, hy⟩
      exact ⟨y, hy⟩
    refine ⟨v, fun j => Classical.choose (hdiv j), hv_eq, ?_⟩
    ext j; exact Classical.choose_spec (hdiv j)
  have hwell : ∀ (v₁ v₂ : Fin (P.rank 1) → R) (y₁ y₂ : Fin (P.rank 0) → R),
      (fun idx => q (v₁ idx)) = (fun idx => q (v₂ idx)) →
      P.diff 0 v₁ = π • y₁ → P.diff 0 v₂ = π • y₂ → mk0 y₁ = mk0 y₂ := by
    intro v₁ v₂ y₁ y₂ hq hd₁ hd₂
    have hdiff_mod : ∀ idx : Fin (P.rank 1), ∃ u : R, v₁ idx - v₂ idx = π * u := by
      intro idx
      have hidx : q (v₁ idx - v₂ idx) = 0 := by
        simpa [map_sub, sub_eq_zero] using congr_fun hq idx
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hidx) with ⟨u, hu⟩
      exact ⟨u, hu⟩
    let u : Fin (P.rank 1) → R := fun idx => Classical.choose (hdiff_mod idx)
    have hu_eq : v₁ - v₂ = π • u := by
      ext idx; exact Classical.choose_spec (hdiff_mod idx)
    have hy_rel : y₁ - y₂ = P.diff 0 u := by
      ext j
      rw [← sub_eq_zero]
      apply hπ
      have hd : P.diff 0 (v₁ - v₂) j = P.diff 0 (π • u) j := by rw [hu_eq]
      rw [map_sub, hd₁, hd₂, LinearMap.map_smul] at hd
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢
      calc
        π * (y₁ j - y₂ j - P.diff 0 u j) =
            (π * y₁ j - π * y₂ j) - π * P.diff 0 u j := by ring
        _ = 0 := sub_eq_zero.mpr hd
    rw [← sub_eq_zero, ← map_sub, hy_rel]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self (P.diff 0) u)
  let rawFun : LinearMap.ker (Pbar.diff 0) → Tors := fun x =>
    let y := Classical.choose (Classical.choose_spec (hlift_div x.val x.property))
    ⟨mk0 y, by
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← LinearMap.map_smul]
      have hspec := (Classical.choose_spec (Classical.choose_spec (hlift_div x.val x.property))).2
      rw [← hspec]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self (P.diff 0) _)⟩
  let rawLin : LinearMap.ker (Pbar.diff 0) →ₗ[R] Tors :=
    { toFun := rawFun
      map_add' := fun a b => by
        apply Subtype.ext
        set va := Classical.choose (hlift_div a.val a.property)
        set ya := Classical.choose (Classical.choose_spec (hlift_div a.val a.property))
        have ha := Classical.choose_spec (Classical.choose_spec (hlift_div a.val a.property))
        set vb := Classical.choose (hlift_div b.val b.property)
        set yb := Classical.choose (Classical.choose_spec (hlift_div b.val b.property))
        have hb := Classical.choose_spec (Classical.choose_spec (hlift_div b.val b.property))
        set vab := Classical.choose (hlift_div (a + b).val (a + b).property)
        set yab := Classical.choose (Classical.choose_spec (hlift_div (a + b).val (a + b).property))
        have hab := Classical.choose_spec
          (Classical.choose_spec (hlift_div (a + b).val (a + b).property))
        have hqab : (fun idx => q (vab idx)) = (fun idx => q ((va + vb) idx)) := by
          rw [hab.1]
          ext idx
          have ha_idx := congr_fun ha.1 idx
          have hb_idx := congr_fun hb.1 idx
          change a.val idx + b.val idx = q (va idx + vb idx)
          rw [map_add, ha_idx, hb_idx]
        have hdab : P.diff 0 (va + vb) = π • (ya + yb) := by
          rw [map_add, ha.2, hb.2, smul_add]
        have heq := hwell vab (va + vb) yab (ya + yb) hqab hab.2 hdab
        change mk0 yab = mk0 ya + mk0 yb
        rw [← map_add]
        exact heq
      map_smul' := fun r a => by
        apply Subtype.ext
        set va := Classical.choose (hlift_div a.val a.property)
        set ya := Classical.choose (Classical.choose_spec (hlift_div a.val a.property))
        have ha := Classical.choose_spec (Classical.choose_spec (hlift_div a.val a.property))
        set vra := Classical.choose (hlift_div (r • a).val (r • a).property)
        set yra := Classical.choose (Classical.choose_spec (hlift_div (r • a).val (r • a).property))
        have hra := Classical.choose_spec
          (Classical.choose_spec (hlift_div (r • a).val (r • a).property))
        have hqra : (fun idx => q (vra idx)) = (fun idx => q ((r • va) idx)) := by
          rw [hra.1]
          ext idx
          have ha_idx := congr_fun ha.1 idx
          change (r • a.val) idx = q (r * va idx)
          rw [map_mul, ha_idx]
          rfl
        have hdra : P.diff 0 (r • va) = π • (r • ya) := by
          rw [LinearMap.map_smul, ha.2, smul_comm]
        have heq := hwell vra (r • va) yra (r • ya) hqra hra.2 hdra
        change mk0 yra = r • mk0 ya
        rw [← LinearMap.map_smul]
        exact heq }
  have hker_eq : LinearMap.ker rawLin =
      (Pbar.posBoundaries 0).restrictScalars R := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    set vx := Classical.choose (hlift_div x.val x.property)
    set yx := Classical.choose (Classical.choose_spec (hlift_div x.val x.property))
    have hx := Classical.choose_spec (Classical.choose_spec (hlift_div x.val x.property))
    constructor
    · intro hzero
      have hy_mem : yx ∈ LinearMap.range (P.diff 0) := by
        have hz : mk0 yx = 0 := congr_arg Subtype.val hzero
        exact (Submodule.Quotient.mk_eq_zero _).mp hz
      rcases hy_mem with ⟨u, hu⟩
      have hv_ker : vx - π • u ∈ LinearMap.ker (P.diff 0) := by
        rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul, hu, hx.2, sub_self]
      rw [hP 0] at hv_ker
      rcases hv_ker with ⟨w, hw⟩
      refine ⟨fun idx => q (w idx), ?_⟩
      apply Subtype.ext
      ext idx
      have hmap := congr_fun (mapLinear_apply_map_vec q (P.diff 1) w) idx
      have hqπ : q π = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
      have hw_idx : q (P.diff 1 w idx) = x.val idx := by
        rw [hw]
        change q (vx idx - π * u idx) = x.val idx
        rw [map_sub, map_mul, hqπ, zero_mul, sub_zero]
        exact congr_fun hx.1 idx
      change Pbar.diff 1 (fun i => q (w i)) idx = x.val idx
      change mapLinear q (P.diff 1) (fun i => q (w i)) idx = x.val idx
      rw [hmap, hw_idx]
    · rintro ⟨wbar, hwbar⟩
      have hliftW : ∀ idx : Fin (P.rank 2), ∃ r : R, q r = wbar idx :=
        fun idx => Ideal.Quotient.mk_surjective (wbar idx)
      let w : Fin (P.rank 2) → R := fun idx => Classical.choose (hliftW idx)
      have hw_eq : (fun idx => q (w idx)) = wbar := by
        ext idx; exact Classical.choose_spec (hliftW idx)
      have hqx : (fun idx => q (vx idx)) = (fun idx => q (P.diff 1 w idx)) := by
        rw [hx.1]
        have hval : Pbar.diff 1 wbar = x.val := congr_arg Subtype.val hwbar
        rw [← hval, ← hw_eq]
        change mapLinear q (P.diff 1) (fun idx => q (w idx)) = fun idx => q (P.diff 1 w idx)
        exact mapLinear_apply_map_vec q (P.diff 1) w
      have hdw : P.diff 0 (P.diff 1 w) = π • (0 : Fin (P.rank 0) → R) := by
        rw [P.diff_apply_diff_eq_zero 0 w, smul_zero]
      have heq := hwell vx (P.diff 1 w) yx 0 hqx hx.2 hdw
      apply Subtype.ext
      change mk0 yx = 0
      rw [heq, map_zero]
  have hsurj : Function.Surjective rawLin := by
    rintro ⟨t, ht⟩
    rcases Submodule.Quotient.mk_surjective _ t with ⟨y, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at ht
    have hπy : π • y ∈ LinearMap.range (P.diff 0) :=
      (Submodule.Quotient.mk_eq_zero _).mp (by simpa [mk0, LinearMap.map_smul] using ht)
    rcases hπy with ⟨v, hv⟩
    let vbar : Fin (Pbar.rank 1) → R ⧸ Iπ := fun idx => q (v idx)
    have hvbar_ker : vbar ∈ LinearMap.ker (Pbar.diff 0) := by
      rw [LinearMap.mem_ker]
      have hmap := mapLinear_apply_map_vec q (P.diff 0) v
      change mapLinear q (P.diff 0) (fun idx => q (v idx)) = 0
      rw [hmap, hv]
      ext j
      have hqπ : q π = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
      simp [map_mul, hqπ]
    let x : LinearMap.ker (Pbar.diff 0) := ⟨vbar, hvbar_ker⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    set vx := Classical.choose (hlift_div x.val x.property)
    set yx := Classical.choose (Classical.choose_spec (hlift_div x.val x.property))
    have hx := Classical.choose_spec (Classical.choose_spec (hlift_div x.val x.property))
    have heq := hwell vx v yx y hx.1 hx.2 hv
    exact heq
  let quotEquiv :
      (LinearMap.ker (Pbar.diff 0) ⧸ (Pbar.posBoundaries 0).restrictScalars R) ≃ₗ[R] Tors :=
    (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans (rawLin.quotKerEquivOfSurjective hsurj)
  exact
    { toFun := fun z => quotEquiv z
      invFun := fun t => quotEquiv.symm t
      map_add' := fun a b => quotEquiv.map_add a b
      map_smul' := fun r a => quotEquiv.map_smul r a
      left_inv := quotEquiv.left_inv
      right_inv := quotEquiv.right_inv }

/-- **Non-Weakening Untwisted Uniformizer-Power Individual BEH Transfer**: if `G` is a minimal
free `R`-resolution of length `d` of a `π`-torsion-free module (`π ∈ m` a nonzerodivisor on `R`
and on `H₀(G)`) whose mod-`π` reduction `G ⊗_R (R ⧸ (π))` satisfies the individual
Buchsbaum–Eisenbud–Horrocks bounds `βⱼ ≥ C(d, j)` for all `j ≤ d`, then for every `a ≥ 1`,
`G.scalarCone (π ^ a)` is a minimal free `R`-resolution of length `d + 1` satisfying the
individual Buchsbaum–Eisenbud–Horrocks bounds `βᵢ ≥ C(d + 1, i)` for all `i ≤ d + 1`. -/
theorem untwistedUniformizerPower_beh_transfer {m : Ideal R} {π : R}
    (hπ_mem : π ∈ m) (hπ_reg : ∀ r : R, π * r = 0 → r = 0)
    {G : BoundedFreeComplex R} {d a : ℕ} (ha : 1 ≤ a)
    (hG_min : G.IsMinimal m) (hG_acyc : G.IsAcyclicPos) (hG_supp : G.SupportedUpTo d)
    (hG_tf : ∀ x : Fin (G.rank 0) → R,
      π • x ∈ LinearMap.range (G.diff 0) → x ∈ LinearMap.range (G.diff 0))
    (hbeh_mod : ∀ j : ℕ, j ≤ d →
      Nat.choose d j ≤ (G.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).rank j) :
    (G.scalarCone (π ^ a)).IsMinimal m ∧
      (G.scalarCone (π ^ a)).IsAcyclicPos ∧
      (G.scalarCone (π ^ a)).SupportedUpTo (d + 1) ∧
      (G.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).IsAcyclicPos ∧
      ∀ i : ℕ, i ≤ d + 1 → Nat.choose (d + 1) i ≤ (G.scalarCone (π ^ a)).rank i := by
  have hpow_mem : π ^ a ∈ m := Ideal.pow_mem_of_mem m hπ_mem a ha
  refine ⟨scalarCone_isMinimal hpow_mem hG_min,
    scalarCone_isAcyclicPos hG_acyc (pow_smul_mem_range_imp hG_tf a),
    scalarCone_supportedUpTo (π ^ a) hG_supp,
    modUniformizer_isAcyclicPos_of_torsionFree hπ_reg hG_acyc hG_tf, ?_⟩
  intro i hi
  cases i with
  | zero =>
      have h0 := hbeh_mod 0 (Nat.zero_le d)
      simpa using h0
  | succ k =>
      rw [Nat.choose_succ_succ', scalarCone_rank_succ]
      by_cases hk : k + 1 ≤ d
      · have h1 := hbeh_mod (k + 1) hk
        have h2 := hbeh_mod k (by omega)
        simp only [mapRing_rank] at h1 h2
        omega
      · have hkd : k = d := by omega
        subst hkd
        have h1 : Nat.choose k (k + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)
        have h2 := hbeh_mod k (le_refl k)
        simp only [mapRing_rank] at h2
        omega

/-- **Non-Weakening Untwisted Uniformizer-Power Total Rank Transfer**: under the hypotheses of
`untwistedUniformizerPower_beh_transfer`, VandeBogert–Walker's characteristic-two total-rank bound
`2 ^ d ≤ totalRank d (G ⊗_R (R ⧸ (π)))` transfers immediately to the full conjectured
`2 ^ (d + 1)` Total Rank bound on `G.scalarCone (π ^ a)` for every `a ≥ 1`. -/
theorem untwistedUniformizerPower_totalRank_transfer {m : Ideal R} {π : R}
    (hπ_mem : π ∈ m) (hπ_reg : ∀ r : R, π * r = 0 → r = 0)
    {G : BoundedFreeComplex R} {d a : ℕ} (ha : 1 ≤ a)
    (hG_min : G.IsMinimal m) (hG_acyc : G.IsAcyclicPos) (hG_supp : G.SupportedUpTo d)
    (hG_tf : ∀ x : Fin (G.rank 0) → R,
      π • x ∈ LinearMap.range (G.diff 0) → x ∈ LinearMap.range (G.diff 0))
    (htot_mod : 2 ^ d ≤
      (G.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).totalRank d) :
    (G.scalarCone (π ^ a)).IsMinimal m ∧
      (G.scalarCone (π ^ a)).IsAcyclicPos ∧
      (G.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).IsAcyclicPos ∧
      2 ^ (d + 1) ≤ (G.scalarCone (π ^ a)).totalRank (d + 1) := by
  have hpow_mem : π ^ a ∈ m := Ideal.pow_mem_of_mem m hπ_mem a ha
  refine ⟨scalarCone_isMinimal hpow_mem hG_min,
    scalarCone_isAcyclicPos hG_acyc (pow_smul_mem_range_imp hG_tf a),
    modUniformizer_isAcyclicPos_of_torsionFree hπ_reg hG_acyc hG_tf, ?_⟩
  rw [scalarCone_totalRank (π ^ a) hG_supp, pow_succ']
  have hmod_eq : (G.mapRing (Ideal.Quotient.mk (Ideal.span ({π} : Set R)))).totalRank d =
      G.totalRank d := rfl
  rw [hmod_eq] at htot_mod
  exact Nat.mul_le_mul_left 2 htot_mod

end GeneralCommRing

/-! ### Codimension-three Gorenstein UFD lower bound (`β₁ ≥ 3`, `β₂ ≥ 3`, `∑ βᵢ ≥ 8`) -/

section CodimThreeGorensteinUFD

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

private lemma coprime_linear_syzygy {m : Ideal R}
    (hm_local : ∀ r : R, ¬ IsUnit r → r ∈ m)
    {f g : R} (hg_mem : g ∈ m)
    (hcop : ∀ a ∈ m, ¬ (a ∣ f ∧ a ∣ g))
    {x y : R} (hxy : f * x + g * y = 0) :
    ∃ t : R, x = -g * t ∧ y = f * t := by
  have hf_ne : f ≠ 0 := by
    rintro rfl
    exact hcop g hg_mem ⟨dvd_zero g, dvd_refl g⟩
  have hno_prime : ∀ ⦃p : R⦄, p ∣ f → p ∣ g → ¬ Prime p := by
    intro p hpf hpg hp
    exact hcop p (hm_local p hp.not_isUnit) ⟨hpf, hpg⟩
  have hdvd_mul : f ∣ y * g := by
    refine ⟨-x, ?_⟩
    calc
      y * g = (f * x + g * y) - f * x := by ring
      _ = 0 - f * x := by rw [hxy]
      _ = f * -x := by ring
  rcases UniqueFactorizationMonoid.dvd_of_dvd_mul_left_of_no_prime_factors
      hf_ne hno_prime hdvd_mul with ⟨t, ht⟩
  refine ⟨t, ?_, ht⟩
  apply mul_left_cancel₀ hf_ne
  calc
    f * x = (f * x + g * y) - g * y := by ring
    _ = 0 - g * (f * t) := by rw [hxy, ht]
    _ = f * (-g * t) := by ring

omit [UniqueFactorizationMonoid R] in
private lemma dtwo_generator_no_common_divisor {m : Ideal R}
    (hm_proper : (1 : R) ∉ m)
    {P : BoundedFreeComplex R}
    (hr_top : P.rank 3 = 1)
    (_hmin : P.IsMinimal m)
    (hacyc : P.IsAcyclicPos)
    (hker_top : LinearMap.ker (P.diff 2) = ⊥) :
    let eTop : Fin (P.rank 3) → R := Pi.single ⟨0, hr_top ▸ Nat.zero_lt_one⟩ 1
    (P.diff 2 eTop ≠ 0) ∧
      ∀ a ∈ m, ¬ ∀ j : Fin (P.rank 2), a ∣ P.diff 2 eTop j := by
  intro eTop
  let iTop : Fin (P.rank 3) := ⟨0, hr_top ▸ Nat.zero_lt_one⟩
  have heTop_ne : eTop ≠ 0 := by
    intro h
    have h1 : eTop iTop = (1 : R) := by simp [eTop, iTop]
    rw [h] at h1
    exact one_ne_zero h1.symm
  have hw_ne : P.diff 2 eTop ≠ 0 := by
    intro hw
    have hmem : eTop ∈ LinearMap.ker (P.diff 2) := hw
    rw [hker_top, Submodule.mem_bot] at hmem
    exact heTop_ne hmem
  refine ⟨hw_ne, ?_⟩
  intro a ha hdvd
  have ha_ne : a ≠ 0 := by
    rintro rfl
    apply hw_ne
    ext j
    exact zero_dvd_iff.mp (hdvd j)
  let z : Fin (P.rank 2) → R := fun j => Classical.choose (hdvd j)
  have hz_eq : P.diff 2 eTop = a • z := by
    ext j
    exact Classical.choose_spec (hdvd j)
  have hz_ne : z ≠ 0 := by
    intro h
    apply hw_ne
    rw [hz_eq, h, smul_zero]
  have hz_ker : z ∈ LinearMap.ker (P.diff 1) := by
    rw [LinearMap.mem_ker]
    ext k
    apply mul_left_cancel₀ ha_ne
    have hzero := congr_fun (P.diff_apply_diff_eq_zero 1 eTop) k
    rw [hz_eq, LinearMap.map_smul] at hzero
    simpa [Pi.smul_apply, smul_eq_mul] using hzero
  rw [hacyc 1] at hz_ker
  rcases hz_ker with ⟨u, hu⟩
  have hiTop_uniq : ∀ k : Fin (P.rank 3), k = iTop := by
    intro ⟨idx, hidx⟩
    have hlt1 : idx < 1 := hr_top ▸ hidx
    ext
    dsimp [iTop]
    omega
  have hu_eq : u = u iTop • eTop := by
    ext k
    rw [hiTop_uniq k]
    simp [eTop, iTop]
  rw [hu_eq, LinearMap.map_smul, hz_eq] at hu
  have hcoord : ∃ j : Fin (P.rank 2), z j ≠ 0 := Function.ne_iff.mp hz_ne
  rcases hcoord with ⟨j, hj⟩
  have hmul : (u iTop * a) * z j = 1 * z j := by
    have hju := congr_fun hu j
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using hju
  have hunit : u iTop * a = 1 := mul_right_cancel₀ hj hmul
  exact hm_proper (hunit ▸ Ideal.mul_mem_left m (u iTop) ha)

/-- **First Syzygy Lower Bound (`β₁ ≥ 3`) for Codimension-Three Gorenstein UFD Resolutions**:
any minimal free resolution `P` of length three over `(R, m)` with `β₀ = β₃ = 1`, `ker(d₂) = 0`,
and nonzero coprime defining ideal satisfies `3 ≤ P.rank 1`. -/
theorem codimThreeGorenstein_rank_one_ge_three {m : Ideal R}
    (hm_proper : (1 : R) ∉ m)
    (hm_local : ∀ r : R, ¬ IsUnit r → r ∈ m)
    {P : BoundedFreeComplex R}
    (hr_bot : P.rank 0 = 1) (hr_top : P.rank 3 = 1)
    (hmin : P.IsMinimal m) (hacyc : P.IsAcyclicPos)
    (hker_top : LinearMap.ker (P.diff 2) = ⊥)
    (hnz : ∃ (v : Fin (P.rank 1) → R) (j : Fin (P.rank 0)), P.diff 0 v j ≠ 0)
    (hcop : ∀ a ∈ m, ¬ ∀ (v : Fin (P.rank 1) → R) (j : Fin (P.rank 0)), a ∣ P.diff 0 v j) :
    3 ≤ P.rank 1 := by
  by_contra hlt
  have hcases : P.rank 1 = 0 ∨ P.rank 1 = 1 ∨ P.rank 1 = 2 := by omega
  let jBot : Fin (P.rank 0) := ⟨0, hr_bot ▸ Nat.zero_lt_one⟩
  have hjBot_uniq : ∀ j : Fin (P.rank 0), j = jBot := by
    intro ⟨idx, hidx⟩
    have hlt1 : idx < 1 := hr_bot ▸ hidx
    ext; dsimp [jBot]; omega
  rcases hcases with hr0 | hr1 | hr2
  · rcases hnz with ⟨v, j, hvj⟩
    have hv0 : v = 0 := by
      ext ⟨idx, hidx⟩
      have : idx < 0 := hr0 ▸ hidx
      omega
    rw [hv0, map_zero] at hvj
    exact hvj rfl
  · let iOne : Fin (P.rank 1) := ⟨0, by rw [hr1]; exact Nat.zero_lt_one⟩
    let eOne : Fin (P.rank 1) → R := Pi.single iOne 1
    let f₀ : R := P.diff 0 eOne jBot
    have hf₀_mem : f₀ ∈ m := hmin 0 eOne jBot
    refine hcop f₀ hf₀_mem fun v j => ?_
    rw [hjBot_uniq j]
    have hv_eq : v = v iOne • eOne := by
      ext ⟨idx, hidx⟩
      have hlt1 : idx < 1 := hr1 ▸ hidx
      have h0 : (⟨idx, hidx⟩ : Fin (P.rank 1)) = iOne := by ext; dsimp [iOne]; omega
      rw [h0]
      simp [eOne]
    rw [hv_eq, LinearMap.map_smul]
    exact ⟨v iOne, by simp [f₀, mul_comm]⟩
  · let idxA : Fin (P.rank 1) := ⟨0, by rw [hr2]; decide⟩
    let idxB : Fin (P.rank 1) := ⟨1, by rw [hr2]; decide⟩
    have hAB_ne : idxA ≠ idxB := by
      intro h; have hv := congr_arg Fin.val h; dsimp [idxA, idxB] at hv; omega
    let fA : R := P.diff 0 (Pi.single idxA 1) jBot
    let fB : R := P.diff 0 (Pi.single idxB 1) jBot
    have hfB_mem : fB ∈ m := hmin 0 _ jBot
    have hvec_expand : ∀ v : Fin (P.rank 1) → R,
        v = v idxA • Pi.single idxA 1 + v idxB • Pi.single idxB 1 := by
      intro v
      ext ⟨idx, hidx⟩
      have hlt2 : idx < 2 := hr2 ▸ hidx
      have h01 : idx = 0 ∨ idx = 1 := by omega
      rcases h01 with rfl | rfl
      · change v idxA = v idxA * (Pi.single idxA (1 : R) : Fin (P.rank 1) → R) idxA +
            v idxB * (Pi.single idxB (1 : R) : Fin (P.rank 1) → R) idxA
        simp [hAB_ne]
      · change v idxB = v idxA * (Pi.single idxA (1 : R) : Fin (P.rank 1) → R) idxB +
            v idxB * (Pi.single idxB (1 : R) : Fin (P.rank 1) → R) idxB
        simp [hAB_ne.symm]
    have hcopAB : ∀ a ∈ m, ¬ (a ∣ fA ∧ a ∣ fB) := by
      rintro a ha ⟨hda, hdb⟩
      refine hcop a ha fun v j => ?_
      rw [hjBot_uniq j, hvec_expand v, map_add, LinearMap.map_smul, LinearMap.map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact dvd_add (dvd_mul_of_dvd_right hda _) (dvd_mul_of_dvd_right hdb _)
    have hfA_ne : fA ≠ 0 := by
      intro hfA0
      have h0dvd : fB ∣ fA := hfA0 ▸ dvd_zero fB
      exact hcopAB fB hfB_mem ⟨h0dvd, dvd_refl fB⟩
    let wSyz : Fin (P.rank 1) → R := -fB • Pi.single idxA 1 + fA • Pi.single idxB 1
    have hwSyz_ker : wSyz ∈ LinearMap.ker (P.diff 0) := by
      rw [LinearMap.mem_ker]
      ext j
      rw [hjBot_uniq j]
      simp only [wSyz, map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      change -fB * fA + fA * fB = 0
      ring
    have hker_gen : ∀ z ∈ LinearMap.ker (P.diff 0), ∃ t : R, z = t • wSyz := by
      intro z hz
      rw [LinearMap.mem_ker] at hz
      have hz0 := congr_fun hz jBot
      rw [hvec_expand z, map_add, LinearMap.map_smul, LinearMap.map_smul] at hz0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz0
      have hrel : fA * z idxA + fB * z idxB = 0 := by
        calc
          fA * z idxA + fB * z idxB = z idxA * fA + z idxB * fB := by ring
          _ = 0 := hz0
      rcases coprime_linear_syzygy hm_local hfB_mem hcopAB hrel with ⟨t, hza, hzb⟩
      refine ⟨t, ?_⟩
      rw [hvec_expand z, hza, hzb]
      ext j
      simp only [wSyz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hcol_gen : ∀ k : Fin (P.rank 2), ∃ α : R, P.diff 1 (Pi.single k 1) = α • wSyz :=
      fun k => hker_gen _ (P.range_le_ker 0 (LinearMap.mem_range_self (P.diff 1) _))
    let α : Fin (P.rank 2) → R := fun k => Classical.choose (hcol_gen k)
    have hα_spec : ∀ k : Fin (P.rank 2), P.diff 1 (Pi.single k 1) = α k • wSyz :=
      fun k => Classical.choose_spec (hcol_gen k)
    have hd1_eq : ∀ u : Fin (P.rank 2) → R, P.diff 1 u = (∑ k : Fin (P.rank 2), u k * α k) • wSyz := by
      intro u
      have hu : u = ∑ k : Fin (P.rank 2), u k • Pi.single (M := fun _ => R) k (1 : R) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu, map_sum]
      simp_rw [LinearMap.map_smul, hα_spec, smul_smul, ← Finset.sum_smul]
    have hw_rng : wSyz ∈ LinearMap.range (P.diff 1) := by
      rw [← hacyc 0]; exact hwSyz_ker
    rcases hw_rng with ⟨u, hu⟩
    rw [hd1_eq u] at hu
    have hsum_one : ∑ k : Fin (P.rank 2), u k * α k = 1 := by
      have hcoordB := congr_fun hu idxB
      have hsingleAB : (Pi.single idxA (1 : R) : Fin (P.rank 1) → R) idxB = 0 :=
        Pi.single_eq_of_ne hAB_ne.symm 1
      have hsingleBB : (Pi.single idxB (1 : R) : Fin (P.rank 1) → R) idxB = 1 :=
        Pi.single_eq_same idxB 1
      simp only [wSyz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsingleAB, hsingleBB,
        mul_zero, mul_one, zero_add] at hcoordB
      apply mul_right_cancel₀ hfA_ne
      simpa using hcoordB
    have hex_unit : ∃ k : Fin (P.rank 2), IsUnit (α k) := by
      by_contra hall
      simp only [not_exists] at hall
      have hmem : ∑ k : Fin (P.rank 2), u k * α k ∈ m :=
        Submodule.sum_mem m fun k _ => Ideal.mul_mem_left m (u k) (hm_local (α k) (hall k))
      rw [hsum_one] at hmem
      exact hm_proper hmem
    rcases hex_unit with ⟨kUnit, hkUnit⟩
    have hdtwo := dtwo_generator_no_common_divisor hm_proper hr_top hmin hacyc hker_top
    by_cases hb2 : 2 ≤ P.rank 2
    · have hex_other : ∃ l : Fin (P.rank 2), l ≠ kUnit := by
        by_cases hk0 : kUnit.val = 0
        · refine ⟨⟨1, by omega⟩, ?_⟩
          intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
        · refine ⟨⟨0, by omega⟩, ?_⟩
          intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
      rcases hex_other with ⟨lOther, hlOther⟩
      let invA : R := ↑(hkUnit.unit⁻¹)
      have hinvA : invA * α kUnit = 1 := hkUnit.val_inv_mul
      let sVec : Fin (P.rank 2) → R :=
        -(invA * α lOther) • Pi.single kUnit 1 + Pi.single lOther 1
      have hs_ker : sVec ∈ LinearMap.ker (P.diff 1) := by
        rw [LinearMap.mem_ker, hd1_eq sVec]
        have hsum_s : ∑ k : Fin (P.rank 2), sVec k * α k = 0 := by
          simp only [sVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib]
          have h1 : ∑ k : Fin (P.rank 2),
              (-(invA * α lOther) * (Pi.single kUnit (1 : R) : Fin (P.rank 2) → R) k) * α k =
              -(invA * α lOther) * α kUnit := by
            rw [Finset.sum_eq_single kUnit]
            · simp
            · intro b _ hb; simp [Pi.single_eq_of_ne hb]
            · intro habs; exact False.elim (habs (Finset.mem_univ kUnit))
          have h2 : ∑ k : Fin (P.rank 2),
              (Pi.single lOther (1 : R) : Fin (P.rank 2) → R) k * α k = α lOther := by
            rw [Finset.sum_eq_single lOther]
            · simp
            · intro b _ hb; simp [Pi.single_eq_of_ne hb]
            · intro habs; exact False.elim (habs (Finset.mem_univ lOther))
          rw [h1, h2]
          calc
            -(invA * α lOther) * α kUnit + α lOther =
                -(invA * α kUnit) * α lOther + α lOther := by ring
            _ = -1 * α lOther + α lOther := by rw [hinvA]
            _ = 0 := by ring
        rw [hsum_s, zero_smul]
      rw [hacyc 1] at hs_ker
      rcases hs_ker with ⟨c, hc⟩
      have hmem_one : sVec lOther ∈ m := by
        rw [← hc]
        exact hmin 2 c lOther
      have hs_one : sVec lOther = 1 := by
        have hne : (Pi.single kUnit (1 : R) : Fin (P.rank 2) → R) lOther = 0 :=
          Pi.single_eq_of_ne hlOther 1
        simp [sVec, hne]
      rw [hs_one] at hmem_one
      exact hm_proper hmem_one
    · have hr2_le1 : P.rank 2 = 0 ∨ P.rank 2 = 1 := by omega
      rcases hr2_le1 with hr20 | hr21
      · apply hdtwo.1
        ext ⟨idx, hidx⟩
        have : idx < 0 := hr20 ▸ hidx
        omega
      · let eTop : Fin (P.rank 3) → R := Pi.single ⟨0, hr_top ▸ Nat.zero_lt_one⟩ 1
        have hw2_ker : P.diff 2 eTop ∈ LinearMap.ker (P.diff 1) :=
          P.range_le_ker 1 (LinearMap.mem_range_self (P.diff 2) eTop)
        rw [LinearMap.mem_ker, hd1_eq] at hw2_ker
        have hcoordB := congr_fun hw2_ker idxB
        have hsingleAB : (Pi.single idxA (1 : R) : Fin (P.rank 1) → R) idxB = 0 :=
          Pi.single_eq_of_ne hAB_ne.symm 1
        have hsingleBB : (Pi.single idxB (1 : R) : Fin (P.rank 1) → R) idxB = 1 :=
          Pi.single_eq_same idxB 1
        simp only [wSyz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hsingleAB, hsingleBB, mul_zero, mul_one, zero_add] at hcoordB
        have hsum0 : ∑ k : Fin (P.rank 2), P.diff 2 eTop k * α k = 0 := by
          apply mul_right_cancel₀ hfA_ne
          simpa using hcoordB
        have hk_eq : ∀ k : Fin (P.rank 2), k = kUnit := by
          intro ⟨idx, hidx⟩
          have h1 : idx < 1 := hr21 ▸ hidx
          have h2 : kUnit.val < 1 := hr21 ▸ kUnit.isLt
          ext; omega
        have hsingle_sum : ∑ k : Fin (P.rank 2), P.diff 2 eTop k * α k =
            P.diff 2 eTop kUnit * α kUnit := by
          rw [Finset.sum_eq_single kUnit]
          · intro b _ hb; exact False.elim (hb (hk_eq b))
          · intro habs; exact False.elim (habs (Finset.mem_univ kUnit))
        rw [hsingle_sum] at hsum0
        have hw_zero : P.diff 2 eTop kUnit = 0 :=
          (mul_eq_zero.mp hsum0).resolve_right hkUnit.ne_zero
        apply hdtwo.1
        ext k
        rw [hk_eq k, hw_zero]
        rfl

/-- **Second Syzygy Lower Bound (`β₂ ≥ 3`) for Codimension-Three Gorenstein UFD Resolutions**:
under the same hypotheses as `codimThreeGorenstein_rank_one_ge_three`, `3 ≤ P.rank 2`. -/
theorem codimThreeGorenstein_rank_two_ge_three {m : Ideal R}
    (hm_proper : (1 : R) ∉ m)
    (hm_local : ∀ r : R, ¬ IsUnit r → r ∈ m)
    {P : BoundedFreeComplex R}
    (hr_bot : P.rank 0 = 1) (hr_top : P.rank 3 = 1)
    (hmin : P.IsMinimal m) (hacyc : P.IsAcyclicPos)
    (hker_top : LinearMap.ker (P.diff 2) = ⊥)
    (hnz : ∃ (v : Fin (P.rank 1) → R) (j : Fin (P.rank 0)), P.diff 0 v j ≠ 0)
    (hcop : ∀ a ∈ m, ¬ ∀ (v : Fin (P.rank 1) → R) (j : Fin (P.rank 0)), a ∣ P.diff 0 v j) :
    3 ≤ P.rank 2 := by
  have hb1 : 3 ≤ P.rank 1 :=
    codimThreeGorenstein_rank_one_ge_three hm_proper hm_local hr_bot hr_top hmin hacyc
      hker_top hnz hcop
  have hdtwo := dtwo_generator_no_common_divisor hm_proper hr_top hmin hacyc hker_top
  let eTop : Fin (P.rank 3) → R := Pi.single ⟨0, hr_top ▸ Nat.zero_lt_one⟩ 1
  let wTwo : Fin (P.rank 2) → R := P.diff 2 eTop
  by_contra hlt
  have hcases : P.rank 2 = 0 ∨ P.rank 2 = 1 ∨ P.rank 2 = 2 := by omega
  rcases hcases with hr20 | hr21 | hr22
  · apply hdtwo.1
    ext ⟨idx, hidx⟩
    have : idx < 0 := hr20 ▸ hidx
    omega
  · let kZero : Fin (P.rank 2) := ⟨0, by rw [hr21]; exact Nat.zero_lt_one⟩
    have hw_mem : wTwo kZero ∈ m := hmin 2 eTop kZero
    refine hdtwo.2 (wTwo kZero) hw_mem fun j => ?_
    have hj : j = kZero := by
      rcases j with ⟨idx, hidx⟩
      have : idx < 1 := hr21 ▸ hidx
      ext; dsimp [kZero]; omega
    rw [hj]
  · let kA : Fin (P.rank 2) := ⟨0, by rw [hr22]; decide⟩
    let kB : Fin (P.rank 2) := ⟨1, by rw [hr22]; decide⟩
    have hkAB_ne : kA ≠ kB := by
      intro h; have hv := congr_arg Fin.val h; dsimp [kA, kB] at hv; omega
    let gA : R := wTwo kA
    let gB : R := wTwo kB
    have hgB_mem : gB ∈ m := hmin 2 eTop kB
    have hcop_g : ∀ a ∈ m, ¬ (a ∣ gA ∧ a ∣ gB) := by
      rintro a ha ⟨hda, hdb⟩
      refine hdtwo.2 a ha fun ⟨idx, hidx⟩ => ?_
      have hlt2 : idx < 2 := hr22 ▸ hidx
      have h01 : idx = 0 ∨ idx = 1 := by omega
      rcases h01 with rfl | rfl
      · exact hda
      · exact hdb
    have hvec2 : ∀ u : Fin (P.rank 2) → R,
        u = u kA • Pi.single kA 1 + u kB • Pi.single kB 1 := by
      intro u
      ext ⟨idx, hidx⟩
      have hlt2 : idx < 2 := hr22 ▸ hidx
      have h01 : idx = 0 ∨ idx = 1 := by omega
      rcases h01 with rfl | rfl
      · change u kA = u kA * (Pi.single kA (1 : R) : Fin (P.rank 2) → R) kA +
            u kB * (Pi.single kB (1 : R) : Fin (P.rank 2) → R) kA
        simp [hkAB_ne]
      · change u kB = u kA * (Pi.single kA (1 : R) : Fin (P.rank 2) → R) kB +
            u kB * (Pi.single kB (1 : R) : Fin (P.rank 2) → R) kB
        simp [hkAB_ne.symm]
    have hrow_syz : ∀ i : Fin (P.rank 1),
        ∃ β : R, P.diff 1 (Pi.single kA 1) i = -gB * β ∧
          P.diff 1 (Pi.single kB 1) i = gA * β := by
      intro i
      have hzero := congr_fun (P.diff_apply_diff_eq_zero 1 eTop) i
      change P.diff 1 wTwo i = 0 at hzero
      rw [hvec2 wTwo, map_add, LinearMap.map_smul, LinearMap.map_smul] at hzero
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzero
      exact coprime_linear_syzygy hm_local hgB_mem hcop_g hzero
    let β : Fin (P.rank 1) → R := fun i => Classical.choose (hrow_syz i)
    have hβ_spec : ∀ i : Fin (P.rank 1),
        P.diff 1 (Pi.single kA 1) i = -gB * β i ∧
          P.diff 1 (Pi.single kB 1) i = gA * β i :=
      fun i => Classical.choose_spec (hrow_syz i)
    have hrng_sub : ∀ z ∈ LinearMap.ker (P.diff 0), ∃ t : R, z = t • β := by
      intro z hz
      rw [hacyc 0] at hz
      rcases hz with ⟨u, rfl⟩
      refine ⟨u kB * gA - u kA * gB, ?_⟩
      have hu_exp := hvec2 u
      conv_lhs => rw [hu_exp]
      rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
      ext i
      rcases hβ_spec i with ⟨ha_eq, hb_eq⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha_eq, hb_eq]
      ring
    let jBot : Fin (P.rank 0) := ⟨0, hr_bot ▸ Nat.zero_lt_one⟩
    have hjBot_uniq : ∀ j : Fin (P.rank 0), j = jBot := by
      intro ⟨idx, hidx⟩
      have : idx < 1 := hr_bot ▸ hidx
      ext; dsimp [jBot]; omega
    let f : Fin (P.rank 1) → R := fun i => P.diff 0 (Pi.single i 1) jBot
    have hex_nz_idx : ∃ i : Fin (P.rank 1), f i ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      rcases hnz with ⟨v, j, hvj⟩
      apply hvj
      rw [hjBot_uniq j]
      have hv_sum : v = ∑ i : Fin (P.rank 1), v i • Pi.single (M := fun _ => R) i (1 : R) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_sum, map_sum]
      simp [Finset.sum_apply, f, hall]
    rcases hex_nz_idx with ⟨i₀, hi₀⟩
    have hex_two_other : ∃ i₁ i₂ : Fin (P.rank 1), i₁ ≠ i₀ ∧ i₂ ≠ i₀ ∧ i₁ ≠ i₂ := by
      by_cases h0 : i₀.val = 0
      · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩
        · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
        · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
        · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
      · by_cases h1 : i₀.val = 1
        · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
        · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
          · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
    rcases hex_two_other with ⟨i₁, i₂, hi₁₀, hi₂₀, hi₁₂⟩
    let z₁ : Fin (P.rank 1) → R := -f i₁ • Pi.single i₀ 1 + f i₀ • Pi.single i₁ 1
    let z₂ : Fin (P.rank 1) → R := -f i₂ • Pi.single i₀ 1 + f i₀ • Pi.single i₂ 1
    have hz₁_ker : z₁ ∈ LinearMap.ker (P.diff 0) := by
      rw [LinearMap.mem_ker]; ext j; rw [hjBot_uniq j]
      simp only [z₁, map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      change -f i₁ * f i₀ + f i₀ * f i₁ = 0; ring
    have hz₂_ker : z₂ ∈ LinearMap.ker (P.diff 0) := by
      rw [LinearMap.mem_ker]; ext j; rw [hjBot_uniq j]
      simp only [z₂, map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      change -f i₂ * f i₀ + f i₀ * f i₂ = 0; ring
    rcases hrng_sub z₁ hz₁_ker with ⟨t₁, ht₁⟩
    rcases hrng_sub z₂ hz₂_ker with ⟨t₂, ht₂⟩
    have ht₁_ne : t₁ ≠ 0 := by
      intro h0
      have hc := congr_fun ht₁ i₁
      rw [h0] at hc
      have hne0 : (Pi.single i₀ (1 : R) : Fin (P.rank 1) → R) i₁ = 0 :=
        Pi.single_eq_of_ne hi₁₀ 1
      simp [z₁, hne0] at hc
      exact hi₀ hc
    have hβ_i₂_zero : β i₂ = 0 := by
      have hc := congr_fun ht₁ i₂
      have hne0 : (Pi.single i₀ (1 : R) : Fin (P.rank 1) → R) i₂ = 0 :=
        Pi.single_eq_of_ne hi₂₀ 1
      have hne1 : (Pi.single i₁ (1 : R) : Fin (P.rank 1) → R) i₂ = 0 :=
        Pi.single_eq_of_ne hi₁₂.symm 1
      simp only [z₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hne0, hne1,
        mul_zero, add_zero] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left ht₁_ne
    have hc2 := congr_fun ht₂ i₂
    have hne0 : (Pi.single i₀ (1 : R) : Fin (P.rank 1) → R) i₂ = 0 :=
      Pi.single_eq_of_ne hi₂₀ 1
    have hsame2 : (Pi.single i₂ (1 : R) : Fin (P.rank 1) → R) i₂ = 1 :=
      Pi.single_eq_same i₂ 1
    simp only [z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hne0, hsame2, hβ_i₂_zero,
      mul_zero, mul_one, zero_add] at hc2
    exact hi₀ hc2

/-- **Individual BEH Bounds (`βᵢ ≥ C(3, i)`) and Total Rank Lower Bound (`∑ βᵢ ≥ 8 = 2^3`)
for Codimension-Three Gorenstein UFD Resolutions**: holds over any UFD domain `(R, m)` whose
non-units lie in `m` (including mixed-characteristic `(0, 2)` localizations such as
`ℤ[x, y]_{(2, x, y)}` and `ℤ₂[[x, y]]`). -/
theorem codimThreeGorenstein_totalRank_ge_eight {m : Ideal R}
    (hm_proper : (1 : R) ∉ m)
    (hm_local : ∀ r : R, ¬ IsUnit r → r ∈ m)
    {P : BoundedFreeComplex R}
    (hr_bot : P.rank 0 = 1) (hr_top : P.rank 3 = 1)
    (hmin : P.IsMinimal m) (hacyc : P.IsAcyclicPos)
    (hker_top : LinearMap.ker (P.diff 2) = ⊥)
    (hnz : ∃ (v : Fin (P.rank 1) → R) (j : Fin (P.rank 0)), P.diff 0 v j ≠ 0)
    (hcop : ∀ a ∈ m, ¬ ∀ (v : Fin (P.rank 1) → R) (j : Fin (P.rank 0)), a ∣ P.diff 0 v j) :
    (∀ i : ℕ, i ≤ 3 → Nat.choose 3 i ≤ P.rank i) ∧ 8 ≤ P.totalRank 3 := by
  have hb1 : 3 ≤ P.rank 1 :=
    codimThreeGorenstein_rank_one_ge_three hm_proper hm_local hr_bot hr_top hmin hacyc
      hker_top hnz hcop
  have hb2 : 3 ≤ P.rank 2 :=
    codimThreeGorenstein_rank_two_ge_three hm_proper hm_local hr_bot hr_top hmin hacyc
      hker_top hnz hcop
  refine ⟨?_, ?_⟩
  · intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp [hr_bot]
    · simpa using hb1
    · simpa using hb2
    · simp [hr_top]
  · unfold totalRank
    simp [Finset.sum_range_succ, hr_bot, hr_top]
    omega

end CodimThreeGorensteinUFD

end BoundedFreeComplex

end TruthMines.BuchsbaumEisenbudHorrocks
