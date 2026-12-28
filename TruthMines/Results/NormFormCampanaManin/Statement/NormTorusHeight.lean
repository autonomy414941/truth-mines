module

public import TruthMines.Core.NumberTheory.Campana.Powerful
public import TruthMines.Core.Analysis.FiniteProductSum
public import TruthMines.Core.NumberTheory.Arith.Adele.Global
public import TruthMines.Core.NumberTheory.Arith.Place.Budget
public import TruthMines.Core.NumberTheory.Arith.Thesis.Growth
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Trace.Basic

/-!
# Core Definitions for Anisotropic Norm-Form Tori, Heights, and Weak Campana Points

Specification definitions (and their kernel-reachable finiteness/positivity lemmas) extracted from
`NormTorusHeight.lean` so `Statement.lean` declares `Claim.*` without importing proof modules.
-/

open Finset Filter Topology NumberField
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.NormFormCampanaManin

attribute [local instance] Place.Above.algebra Place.Above.finite

section NormFormAndTorus

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E] [Fintype ι]

/-- Linear isomorphism `(ι → K) ≃ₗ[K] E` evaluating coordinates in the `K`-basis `ω`. -/
def evalBasis (ω : Module.Basis ι K E) : (ι → K) ≃ₗ[K] E :=
  ω.equivFun.symm

@[simp]
lemma evalBasis_apply (ω : Module.Basis ι K E) (x : ι → K) :
    evalBasis ω x = ∑ i : ι, x i • ω i :=
  ω.equivFun_symm_apply x

/-- Homogeneous degree-`d` norm form `N_ω(x) = N_{E/K}(∑_i x_i ω_i)` on `ι → K`. -/
def normForm [FiniteDimensional K E] (ω : Module.Basis ι K E) (x : ι → K) : K :=
  Algebra.norm K (evalBasis ω x)

lemma normForm_eq_zero_iff [FiniteDimensional K E] (ω : Module.Basis ι K E) (x : ι → K) :
    normForm ω x = 0 ↔ x = 0 := by
  rw [normForm, Algebra.norm_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

/-- `K`-rational points of `ℙ^{d-1}_K` in basis coordinates `ι → K`. -/
abbrev ProjPoint (K ι : Type*) [Field K] :=
  Projectivization K (ι → K)

/-- Subgroup of `Eˣ` consisting of nonzero base-field scalars `Kˣ`. -/
def baseUnitsSubgroup (K E : Type*) [Field K] [Field E] [Algebra K E] : Subgroup Eˣ :=
  (Units.map (algebraMap K E).toMonoidHom).range

/-- `K`-rational points `T(K) = Eˣ / Kˣ` of the anisotropic norm-form torus `R_{E/K} 𝔾_m / 𝔾_m`. -/
abbrev TorusPoint (K E : Type*) [Field K] [Field E] [Algebra K E] :=
  Eˣ ⧸ baseUnitsSubgroup K E

/-- Canonical bijection `ℙ^{d-1}(K) ≃ T(K) = Eˣ / Kˣ` induced by `ω : Module.Basis ι K E`
(every `K`-rational point of `ℙ^{d-1}_K` avoids the norm-form boundary `Z(N_ω)`). -/
def projEquivTorus (ω : Module.Basis ι K E) : ProjPoint K ι ≃ TorusPoint K E where
  toFun P :=
    P.lift
      (fun v => QuotientGroup.mk
        (Units.mk0 (evalBasis ω v.1) ((LinearEquiv.map_ne_zero_iff (evalBasis ω)).mpr v.2)))
      (fun a b t h => by
        have ht : t ≠ 0 := by
          intro ht0
          exact a.2 (by simpa [ht0] using h)
        apply QuotientGroup.eq.mpr
        refine ⟨(Units.mk0 t ht)⁻¹, Units.ext ?_⟩
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map,
          RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mk0, map_inv₀]
        rw [h, LinearEquiv.map_smul, Algebra.smul_def, mul_inv_rev,
          mul_comm (evalBasis ω b.1)⁻¹, mul_assoc,
          inv_mul_cancel₀ ((LinearEquiv.map_ne_zero_iff (evalBasis ω)).mpr b.2), mul_one])
  invFun q :=
    Quotient.liftOn' q
      (fun α => Projectivization.mk K ((evalBasis ω).symm (α : E))
        ((LinearEquiv.map_ne_zero_iff (evalBasis ω).symm).mpr α.ne_zero))
      (fun α β h => by
        obtain ⟨c, hc⟩ := QuotientGroup.leftRel_apply.mp h
        have hval : (β : E) = algebraMap K E (c : K) * (α : E) := by
          have hc' : algebraMap K E (c : K) = (α : E)⁻¹ * (β : E) := by
            have := congrArg (fun u : Eˣ => (u : E)) hc
            simpa only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map,
              RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using this
          rw [hc', mul_comm, ← mul_assoc, mul_inv_cancel₀ α.ne_zero, one_mul]
        symm
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨c, ?_⟩
        change (c : K) • (evalBasis ω).symm (α : E) = (evalBasis ω).symm (β : E)
        rw [hval, ← Algebra.smul_def, LinearEquiv.map_smul])
  left_inv P := by
    induction P using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk K ((evalBasis ω).symm (evalBasis ω v)) _ =
        Projectivization.mk K v hv
      simp only [LinearEquiv.symm_apply_apply]
  right_inv q := by
    induction q using Quotient.inductionOn' with
    | h α =>
      change QuotientGroup.mk (Units.mk0 (evalBasis ω ((evalBasis ω).symm (α : E))) _) =
        QuotientGroup.mk α
      congr 1
      ext
      simp

@[simp]
lemma projEquivTorus_mk (ω : Module.Basis ι K E) {x : ι → K} (hx : x ≠ 0) :
    projEquivTorus ω (Projectivization.mk K x hx) =
      QuotientGroup.mk (Units.mk0 (evalBasis ω x)
        ((LinearEquiv.map_ne_zero_iff (evalBasis ω)).mpr hx)) := rfl




end NormFormAndTorus

section NumberFieldPart

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [Fintype ι]

/-- Multiplication structure constants `a^{ij}_k ∈ K` defined by `ω_i * ω_j = ∑_k a^{ij}_k ω_k`. -/
def mulCoeff (ω : Module.Basis ι K E) (i j k : ι) : K :=
  ω.repr (ω i * ω j) k

/-- Galois action structure constants `b^g_{ik} ∈ K` defined by `g(ω_i) = ∑_k b^g_{ik} ω_k`. -/
def galCoeff (ω : Module.Basis ι K E) (g : Gal(E/K)) (i k : ι) : K :=
  ω.repr (g (ω i)) k

/-- Unit structure constants `c_k ∈ K` defined by `1 = ∑_k c_k ω_k`. -/
def oneCoeff (ω : Module.Basis ι K E) (k : ι) : K :=
  ω.repr 1 k

omit [NumberField K] [NumberField E] in

/-- A finite place `v` of `K` is good for `ω` (`v ∉ S(ω)` in Streeter Def. 4.1) when all
multiplication, Galois-action, and identity structure constants of `ω` are `v`-integral. -/
def IsGoodBasisPlace (ω : Module.Basis ι K E) (v : FinPlace K) : Prop :=
  (∀ i j k : ι, v.abv (mulCoeff ω i j k) ≤ 1) ∧
  (∀ (g : Gal(E/K)) (i k : ι), v.abv (galCoeff ω g i k) ≤ 1) ∧
  (∀ k : ι, v.abv (oneCoeff ω k) ≤ 1)

lemma eventually_isGoodBasisPlace (ω : Module.Basis ι K E) :
    ∀ᶠ v : FinPlace K in cofinite, IsGoodBasisPlace ω v := by
  have h1 : ∀ᶠ v : FinPlace K in cofinite, ∀ i j k : ι, v.abv (mulCoeff ω i j k) ≤ 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      Place.eventually_iff_fin.mp (Place.eventually_le_one (mulCoeff ω i j k))
  have h2 : ∀ᶠ v : FinPlace K in cofinite, ∀ (g : Gal(E/K)) (i k : ι),
      v.abv (galCoeff ω g i k) ≤ 1 :=
    eventually_all.mpr fun g => eventually_all.mpr fun i => eventually_all.mpr fun k =>
      Place.eventually_iff_fin.mp (Place.eventually_le_one (galCoeff ω g i k))
  have h3 : ∀ᶠ v : FinPlace K in cofinite, ∀ k : ι, v.abv (oneCoeff ω k) ≤ 1 :=
    eventually_all.mpr fun k =>
      Place.eventually_iff_fin.mp (Place.eventually_le_one (oneCoeff ω k))
  exact h1.and (h2.and h3)

/-- Finite places in Streeter's exceptional model set `S(ω) \ S_∞` (Definition 4.1). -/
def badBasisFinPlaces (ω : Module.Basis ι K E) : Finset (FinPlace K) :=
  (show {v : FinPlace K | ¬ IsGoodBasisPlace ω v}.Finite from
    eventually_cofinite.mp (eventually_isGoodBasisPlace ω)).toFinset

/-- Streeter's minimal model set `S(ω) = S_∞ ∪ badBasisFinPlaces ω ⊂ Place K` (Def. 4.1). -/
def badBasisPlaces (ω : Module.Basis ι K E) : Set (Place K) :=
  {v : Place K | v.IsInf} ∪ Place.fin '' (badBasisFinPlaces ω : Set (FinPlace K))

/-- Forward `v.Completion`-linear evaluation `(ι → K_v) →ₗ[K_v] ∏_{w ∣ v} E_w` in basis `ω`. -/
def localEvalBasis (ω : Module.Basis ι K E) (v : Place K) :
    (ι → v.Completion) →ₗ[v.Completion] ((w : Place.Above (algebraMap K E) v) → w.1.Completion) where
  toFun x w := ∑ i : ι, Place.map (algebraMap K E) w.2 (x i) * algebraMap E w.1.Completion (ω i)
  map_add' x y := funext fun w => by
    simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' c x := funext fun w => by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
    change (∑ i : ι, (Place.map (algebraMap K E) w.2 c * Place.map (algebraMap K E) w.2 (x i)) *
      algebraMap E w.1.Completion (ω i)) =
      Place.map (algebraMap K E) w.2 c *
        ∑ i : ι, Place.map (algebraMap K E) w.2 (x i) * algebraMap E w.1.Completion (ω i)
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring

/-- Trace-dual `v.Completion`-linear inverse `(∏_{w ∣ v} E_w) →ₗ[K_v] (ι → K_v)` recovering
local basis coordinates via `ω.traceDual`. -/
def localReprBasis (ω : Module.Basis ι K E) (v : Place K) :
    ((w : Place.Above (algebraMap K E) v) → w.1.Completion) →ₗ[v.Completion] (ι → v.Completion) where
  toFun y i :=
    ∑ w : Place.Above (algebraMap K E) v,
      Algebra.trace v.Completion w.1.Completion
        (algebraMap E w.1.Completion (ω.traceDual i) * y w)
  map_add' y z := funext fun i => by
    simp only [Pi.add_apply, mul_add, map_add, sum_add_distrib]
  map_smul' c y := funext fun i => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    have hsmul : algebraMap E w.1.Completion (ω.traceDual i) * (c • y w) =
        c • (algebraMap E w.1.Completion (ω.traceDual i) * y w) :=
      mul_smul_comm c _ _
    rw [hsmul, LinearMap.map_smul, smul_eq_mul]

lemma localReprBasis_localEvalBasis (ω : Module.Basis ι K E) (v : Place K)
    (x : ι → v.Completion) :
    localReprBasis ω v (localEvalBasis ω v x) = x := by
  ext i
  change ∑ w : Place.Above (algebraMap K E) v,
    Algebra.trace v.Completion w.1.Completion
      (algebraMap E w.1.Completion (ω.traceDual i) *
        ∑ j : ι, Place.map (algebraMap K E) w.2 (x j) * algebraMap E w.1.Completion (ω j)) = x i
  have hterm (w : Place.Above (algebraMap K E) v) :
      Algebra.trace v.Completion w.1.Completion
        (algebraMap E w.1.Completion (ω.traceDual i) *
          ∑ j : ι, Place.map (algebraMap K E) w.2 (x j) * algebraMap E w.1.Completion (ω j)) =
      ∑ j : ι, x j * Algebra.trace v.Completion w.1.Completion
        (algebraMap E w.1.Completion (ω.traceDual i * ω j)) := by
    rw [mul_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    have h1 : algebraMap E w.1.Completion (ω.traceDual i) *
        (Place.map (algebraMap K E) w.2 (x j) * algebraMap E w.1.Completion (ω j)) =
        (x j) • algebraMap E w.1.Completion (ω.traceDual i * ω j) := by
      rw [map_mul]
      change algebraMap E w.1.Completion (ω.traceDual i) *
        (Place.map (algebraMap K E) w.2 (x j) * algebraMap E w.1.Completion (ω j)) =
        Place.map (algebraMap K E) w.2 (x j) *
          (algebraMap E w.1.Completion (ω.traceDual i) * algebraMap E w.1.Completion (ω j))
      ring
    rw [h1, LinearMap.map_smul, smul_eq_mul]
  simp_rw [hterm]
  rw [sum_comm]
  simp_rw [← mul_sum, Place.sum_trace, Module.Basis.trace_traceDual_mul]
  simp

/-- Local completion coordinate isomorphism `(ι → K_v) ≃ₗ[K_v] ∏_{w ∣ v} E_w` with explicit
trace-dual inverse `localReprBasis ω v`. -/
def localBasisEquiv (ω : Module.Basis ι K E) (v : Place K) :
    (ι → v.Completion) ≃ₗ[v.Completion] ((w : Place.Above (algebraMap K E) v) → w.1.Completion) := by
  have hinj : Function.Injective (localEvalBasis ω v) :=
    Function.LeftInverse.injective (localReprBasis_localEvalBasis ω v)
  have hrank : Module.finrank v.Completion (ι → v.Completion) =
      Module.finrank v.Completion ((w : Place.Above (algebraMap K E) v) → w.1.Completion) := by
    rw [Module.finrank_pi, ← Module.finrank_eq_card_basis ω, Module.finrank_pi_fintype,
      ← Place.sum_relDeg K E v]
    exact sum_congr rfl fun w _ => (Place.finrank_eq w.2).symm
  have hbij : Function.Bijective (localEvalBasis ω v) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩
  exact LinearEquiv.ofBijective (localEvalBasis ω v) hbij

@[simp]
lemma localBasisEquiv_apply (ω : Module.Basis ι K E) (v : Place K)
    (x : ι → v.Completion) (w : Place.Above (algebraMap K E) v) :
    localBasisEquiv ω v x w =
      ∑ i : ι, Place.map (algebraMap K E) w.2 (x i) * algebraMap E w.1.Completion (ω i) := rfl

lemma localBasisEquiv_algebraMap (ω : Module.Basis ι K E) (v : Place K)
    (x : ι → K) (w : Place.Above (algebraMap K E) v) :
    localBasisEquiv ω v (fun i => algebraMap K v.Completion (x i)) w =
      algebraMap E w.1.Completion (evalBasis ω x) := by
  rw [localBasisEquiv_apply, evalBasis_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Place.map_algebraMap, Algebra.smul_def, map_mul]

lemma sum_deg_above (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : Place K) :
    ∑ w : Place.Above (algebraMap K E) v, w.1.deg = Module.finrank K E * v.deg := by
  calc
    ∑ w : Place.Above (algebraMap K E) v, w.1.deg =
        ∑ w : Place.Above (algebraMap K E) v, v.deg * w.1.relDeg (algebraMap K E) :=
      sum_congr rfl fun w _ => Place.deg_eq w.2
    _ = v.deg * ∑ w : Place.Above (algebraMap K E) v, w.1.relDeg (algebraMap K E) :=
      (mul_sum ..).symm
    _ = Module.finrank K E * v.deg := by
      rw [Place.sum_relDeg K E v, mul_comm]

lemma mul_sup'_nonneg {α : Type*} {s : Finset α} (hs : s.Nonempty) {r : ℝ} (hr : 0 ≤ r)
    (f : α → ℝ) :
    r * s.sup' hs f = s.sup' hs (fun a => r * f a) := by
  obtain ⟨a₀, ha₀, hmax⟩ := s.exists_mem_eq_sup' hs f
  apply le_antisymm
  · rw [hmax]
    exact le_sup' (fun a => r * f a) ha₀
  · refine sup'_le hs _ fun a ha => ?_
    exact mul_le_mul_of_nonneg_left (le_sup' f ha) hr

/-- Local Batyrev–Tschinkel anticanonical toric height `H_v` on `∏_{w ∣ v} E_wˣ`
(Batyrev–Tschinkel, *IMRN* 1995, Theorem 2.1.6; Moerman, `arXiv:2512.07654v3`, §9.5; distinct at
archimedean and ramified places from the literal formula printed in Streeter Definitions 2.13 and
4.5). -/
def localToricHeightLocal (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : Place K)
    (tv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ) : ℝ :=
  ((univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
      ‖(tv w : w.1.Completion)‖) ^ (Module.finrank K E * v.deg)) /
    ∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (tv w)

lemma one_le_localToricHeightLocal (v : Place K)
    (tv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ) :
    1 ≤ localToricHeightLocal K E v tv := by
  unfold localToricHeightLocal
  set M := univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
    ‖(tv w : w.1.Completion)‖
  have hden_pos : 0 < ∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (tv w) :=
    prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _
  rw [one_le_div hden_pos, ← sum_deg_above K E v, ← prod_pow_eq_pow_sum]
  gcongr with w _
  · exact fun u _ => Place.moduleCharacter_nonneg u.1 (tv u)
  · rw [Place.moduleCharacter_def]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (le_sup' (fun z : Place.Above (algebraMap K E) v => ‖(tv z : z.1.Completion)‖) (mem_univ w)) _

lemma localToricHeightLocal_scale (v : Place K) (c : v.Completionˣ)
    (tv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ) :
    localToricHeightLocal K E v (fun w => Place.mapUnits w.2 c * tv w) =
      localToricHeightLocal K E v tv := by
  unfold localToricHeightLocal
  dsimp only
  have hsup :
      (univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
        ‖((Place.mapUnits w.2 c * tv w : w.1.Completionˣ) : w.1.Completion)‖) =
      ‖(c : v.Completion)‖ *
        univ.sup' univ_nonempty (fun w : Place.Above (algebraMap K E) v =>
          ‖(tv w : w.1.Completion)‖) := by
    rw [mul_sup'_nonneg univ_nonempty (norm_nonneg _)]
    refine sup'_congr univ_nonempty rfl fun w _ => ?_
    rw [Units.val_mul, norm_mul, Place.norm_mapUnits]
  have hden :
      (∏ w : Place.Above (algebraMap K E) v,
        w.1.moduleCharacter ((Place.mapUnits w.2 c * tv w : w.1.Completionˣ) : w.1.Completion)) =
      ‖(c : v.Completion)‖ ^ (Module.finrank K E * v.deg) *
        ∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (tv w) := by
    simp_rw [Units.val_mul, map_mul]
    rw [prod_mul_distrib]
    congr 1
    simp_rw [Place.moduleCharacter_def, Place.norm_mapUnits]
    rw [prod_pow_eq_pow_sum, sum_deg_above K E v]
  have hc0 : ‖(c : v.Completion)‖ ^ (Module.finrank K E * v.deg) ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr c.ne_zero)
  rw [hsup, mul_pow, hden, mul_div_mul_left _ _ hc0]

lemma localToricHeightLocal_eq_one_of_norm_eq_one (v : Place K)
    {tv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ}
    (h : ∀ w : Place.Above (algebraMap K E) v, ‖(tv w : w.1.Completion)‖ = 1) :
    localToricHeightLocal K E v tv = 1 := by
  unfold localToricHeightLocal
  simp [Place.moduleCharacter_def, h]

/-- Local Batyrev–Tschinkel height `H_v(t)` of an idele `t ∈ Idele E` at `v : Place K`. -/
def localToricHeight (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : Place K) (t : Idele E) : ℝ :=
  localToricHeightLocal K E v (fun w => t w.1)

lemma one_le_localToricHeight (v : Place K) (t : Idele E) :
    1 ≤ localToricHeight K E v t :=
  one_le_localToricHeightLocal v (fun w => t w.1)

lemma eventually_localToricHeight_eq_one (t : Idele E) :
    ∀ᶠ v : Place K in cofinite, localToricHeight K E v t = 1 := by
  filter_upwards [Place.eventually_above (algebraMap K E) t.eventually_norm_eq] with v hv
  exact localToricHeightLocal_eq_one_of_norm_eq_one v hv

lemma hasFiniteMulSupport_localToricHeight (t : Idele E) :
    Function.HasFiniteMulSupport (fun v : Place K => localToricHeight K E v t) :=
  eventually_cofinite.mp (eventually_localToricHeight_eq_one t)

/-- Global Batyrev–Tschinkel anticanonical toric height `H(t) = ∏_v H_v(t)` on `Idele E`
(Batyrev–Tschinkel, *IMRN* 1995, Theorem 2.1.6; Moerman, `arXiv:2512.07654v3`, §9.5; distinct at
archimedean and ramified places from the literal formula printed in Streeter Definitions 2.13 and
4.5). -/
def globalToricHeight (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (t : Idele E) : ℝ :=
  ∏ᶠ v : Place K, localToricHeight K E v t

lemma one_le_globalToricHeight (t : Idele E) :
    1 ≤ globalToricHeight K E t :=
  one_le_finprod fun v => one_le_localToricHeight v t

lemma globalToricHeight_map_mul (c : Idele K) (t : Idele E) :
    globalToricHeight K E (Idele.map (algebraMap K E) c * t) = globalToricHeight K E t := by
  unfold globalToricHeight
  refine finprod_congr fun v => ?_
  unfold localToricHeight
  have heq : (fun w : Place.Above (algebraMap K E) v =>
      (Idele.map (algebraMap K E) c * t) w.1) =
      (fun w : Place.Above (algebraMap K E) v => Place.mapUnits w.2 (c v) * t w.1) := by
    funext w
    change (Idele.map (algebraMap K E) c) w.1 * t w.1 = Place.mapUnits w.2 (c v) * t w.1
    rw [Idele.map_apply_of w.2]
  rw [heq, localToricHeightLocal_scale]

/-- Batyrev–Tschinkel anticanonical toric height `H(P)` on `T(K) = Eˣ / Kˣ`. -/
def toricHeight (P : TorusPoint K E) : ℝ :=
  Quotient.liftOn' P (fun α => globalToricHeight K E (Idele.diag α)) fun α β h => by
    obtain ⟨c, hc⟩ := QuotientGroup.leftRel_apply.mp h
    have hβ : β = α * Units.map (algebraMap K E).toMonoidHom c := by
      rw [hc, mul_inv_cancel_left]
    rw [hβ, mul_comm α, map_mul, ← Idele.map_diag, globalToricHeight_map_mul]

@[simp]
lemma toricHeight_mk (α : Eˣ) :
    toricHeight (QuotientGroup.mk α : TorusPoint K E) =
      globalToricHeight K E (Idele.diag α) := rfl

lemma one_le_toricHeight (P : TorusPoint K E) : 1 ≤ toricHeight P := by
  obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective P
  exact one_le_globalToricHeight (Idele.diag α)

lemma toricHeight_pos (P : TorusPoint K E) : 0 < toricHeight P :=
  zero_lt_one.trans_le (one_le_toricHeight P)

/-- Anticanonical toric height on `ℙ^{d-1}(K)` transported along `projEquivTorus ω`. -/
def projToricHeight (ω : Module.Basis ι K E) (P : ProjPoint K ι) : ℝ :=
  toricHeight (projEquivTorus ω P)



section Northcott

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E] [Fintype ι]

/-- Galois `1`-cocycle embedding `Θ : T(K) = Eˣ / Kˣ → (Gal(E/K) → E)` sending `[α]` to
`g ↦ g(α) / α`. -/
def galoisCocycle (P : TorusPoint K E) : Gal(E/K) → E :=
  Quotient.liftOn' P (fun α g => g (α : E) / (α : E)) fun α β h => by
    obtain ⟨c, hc⟩ := QuotientGroup.leftRel_apply.mp h
    have hβ : (β : E) = algebraMap K E (c : K) * (α : E) := by
      have hc' : algebraMap K E (c : K) = (α : E)⁻¹ * (β : E) := by
        have := congrArg (fun u : Eˣ => (u : E)) hc
        simpa only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map,
          RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using this
      rw [hc', mul_comm, ← mul_assoc, mul_inv_cancel₀ α.ne_zero, one_mul]
    funext g
    have hc0 : algebraMap K E (c : K) ≠ 0 := (map_ne_zero (algebraMap K E)).mpr c.ne_zero
    rw [hβ, map_mul, AlgEquiv.commutes, mul_div_mul_left _ _ hc0]

lemma galoisCocycle_injective :
    Function.Injective (galoisCocycle (K := K) (E := E)) := by
  intro P₁ P₂ h
  obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective P₁
  obtain ⟨β, rfl⟩ := QuotientGroup.mk_surjective P₂
  have hfix : ∀ g : Gal(E/K), g ((α : E)⁻¹ * (β : E)) = (α : E)⁻¹ * (β : E) := by
    intro g
    have hg : g (α : E) / (α : E) = g (β : E) / (β : E) := congrFun h g
    have hα : g (α : E) ≠ 0 := (map_ne_zero (g : E →+* E)).mpr α.ne_zero
    rw [div_eq_div_iff α.ne_zero β.ne_zero] at hg
    rw [map_mul, map_inv₀]
    apply mul_left_cancel₀ hα
    calc
      g (α : E) * ((g (α : E))⁻¹ * g (β : E)) = g (β : E) := mul_inv_cancel_left₀ hα _
      _ = g (α : E) * ((α : E)⁻¹ * (β : E)) := by
        apply mul_right_cancel₀ α.ne_zero
        calc
          g (β : E) * (α : E) = g (α : E) * (β : E) := hg.symm
          _ = g (α : E) * ((α : E)⁻¹ * (β : E)) * (α : E) := by
            have hcancel : ((α : E)⁻¹ * (β : E)) * (α : E) = (β : E) := by
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ α.ne_zero, one_mul]
            rw [mul_assoc, hcancel]
  obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ((α : E)⁻¹ * (β : E))).mpr hfix
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero] at hc
    exact mul_ne_zero (inv_ne_zero α.ne_zero) β.ne_zero hc.symm
  apply QuotientGroup.eq.mpr
  refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
  simpa only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mk0] using hc


omit [IsGalois K E] in
lemma adeleHeight_galoisCocycle_le (P : TorusPoint K E) (g : Gal(E/K)) :
    Adele.height (algebraMap E (Adele E) (galoisCocycle P g)) ≤ toricHeight P := by
  obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective P
  rw [toricHeight_mk]
  let z : E := g (α : E) / (α : E)
  let f : Place E → ℝ := fun w => max 1 (w.moduleCharacter (algebraMap E w.Completion z))
  have hf_fin : Function.HasFiniteMulSupport f := (algebraMap E (Adele E) z).finite_height
  have hf_one : ∀ w : Place E, 1 ≤ f w := fun _ => le_max_left ..
  let SK : Finset (Place K) :=
    hf_fin.toFinset.image (Place.comap (algebraMap K E)) ∪
      (hasFiniteMulSupport_localToricHeight (K := K) (Idele.diag α)).toFinset
  have hloc (v : Place K) :
      ∏ w : Place.Above (algebraMap K E) v, f w.1 ≤
        localToricHeight K E v (Idele.diag α) := by
    unfold localToricHeight localToricHeightLocal
    set M := univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
      ‖(Idele.diag α w.1 : w.1.Completion)‖
    have hden_pos :
        0 < ∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (Idele.diag α w.1) :=
      prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (Idele.diag α w.1).ne_zero) _
    rw [le_div_iff₀ hden_pos, ← prod_mul_distrib, ← sum_deg_above K E v, ← prod_pow_eq_pow_sum]
    gcongr with w _
    · exact fun u _ => mul_nonneg (zero_le_one.trans (hf_one u.1)) (Place.moduleCharacter_nonneg u.1 _)
    have hw_abv : ‖(Idele.diag α w.1 : w.1.Completion)‖ = w.1.abv (α : E) := by
      rw [Idele.diag_apply_val, Place.norm_algebraMap]
    have hgw_abv : w.1.abv (g (α : E)) = (g⁻¹ • w).1.abv (α : E) := by
      change w.1.abv (g (α : E)) = (g⁻¹ • w.1).abv (α : E)
      conv_lhs => rw [← smul_inv_smul g w.1]
      exact Place.abv_smul_apply g (g⁻¹ • w.1) (α : E)
    have h1 : w.1.abv (α : E) ≤ M := by
      rw [← hw_abv]
      exact le_sup' (fun u : Place.Above (algebraMap K E) v =>
        ‖(Idele.diag α u.1 : u.1.Completion)‖) (mem_univ w)
    have h2 : w.1.abv (g (α : E)) ≤ M := by
      rw [hgw_abv]
      have hg_eq : ‖(Idele.diag α (g⁻¹ • w).1 : (g⁻¹ • w).1.Completion)‖ =
          (g⁻¹ • w).1.abv (α : E) := by
        rw [Idele.diag_apply_val, Place.norm_algebraMap]
      rw [← hg_eq]
      exact le_sup' (fun u : Place.Above (algebraMap K E) v =>
        ‖(Idele.diag α u.1 : u.1.Completion)‖) (mem_univ (g⁻¹ • w))
    have hα_pos : 0 < w.1.abv (α : E) ^ w.1.deg := pow_pos (w.1.abv.pos α.ne_zero) _
    dsimp only [f, z]
    rw [Place.moduleCharacter_def, Place.moduleCharacter_def, Idele.diag_apply_val,
      Place.norm_algebraMap, Place.norm_algebraMap, map_div₀, div_pow, max_mul_of_nonneg _ _ hα_pos.le,
      one_mul, div_mul_cancel₀ _ hα_pos.ne']
    exact max_le (pow_le_pow_left₀ (w.1.abv.nonneg _) h1 _)
      (pow_le_pow_left₀ (w.1.abv.nonneg _) h2 _)
  let SE : Finset (Place E) :=
    SK.biUnion fun v =>
      (univ : Finset (Place.Above (algebraMap K E) v)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : Function.mulSupport f ⊆ (SE : Set (Place E)) := by
    intro w hw
    have hw_in : w ∈ hf_fin.toFinset := hf_fin.mem_toFinset.mpr hw
    have hv_in : w.comap (algebraMap K E) ∈ SK :=
      mem_union_left _ (mem_image_of_mem _ hw_in)
    exact Finset.mem_coe.mpr (mem_biUnion.mpr ⟨w.comap (algebraMap K E), hv_in,
      Finset.mem_map.mpr ⟨⟨w, rfl⟩, mem_univ _, rfl⟩⟩)
  calc
    Adele.height (algebraMap E (Adele E) (galoisCocycle (QuotientGroup.mk α) g)) =
        ∏ᶠ w : Place E, f w := rfl
    _ = ∏ w ∈ SE, f w := finprod_eq_prod_of_mulSupport_subset f hsub
    _ = ∏ v ∈ SK, ∏ w : Place.Above (algebraMap K E) v, f w.1 := by
      dsimp only [SE]
      rw [prod_biUnion]
      · refine prod_congr rfl fun v _ => ?_
        rw [prod_map]; rfl
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
        obtain ⟨w₁, -, rfl⟩ := Finset.mem_map.mp hu₁
        obtain ⟨w₂, -, heq⟩ := Finset.mem_map.mp hu₂
        have hw12 : w₂.1 = w₁.1 := heq
        exact hne (w₁.2.symm.trans (hw12 ▸ w₂.2))
    _ ≤ ∏ v ∈ SK, localToricHeight K E v (Idele.diag α) := by
      gcongr with v _
      exact hloc v
    _ = globalToricHeight K E (Idele.diag α) := by
      symm
      refine finprod_eq_prod_of_mulSupport_subset _ ?_
      intro v hv
      exact Finset.mem_coe.mpr (mem_union_right _
        ((hasFiniteMulSupport_localToricHeight (K := K) (Idele.diag α)).mem_toFinset.mpr hv))

lemma summable_pi_prod {α β : Type*} [Fintype α] {f : β → ℝ}
    (hf0 : ∀ b, 0 ≤ f b) (hf : Summable f) :
    Summable (fun x : α → β => ∏ a : α, f (x a)) := by
  have hn : Summable (fun b => ‖f b‖) :=
    hf.congr (fun b => (Real.norm_of_nonneg (hf0 b)).symm)
  exact (TruthMines.Core.Analysis.summable_norm_prod_and_tsum
    (fun _ : α => f) (fun _ => hn)).1.of_norm

/-- Polynomial inverse-height summability on `T(K)`, ensuring absolute convergence of the
anticanonical height zeta function `Z_m(s)` for `Re(s) ≥ 3 [E : K]`. -/
theorem summable_toricHeight_inv_pow :
    Summable (fun P : TorusPoint K E =>
      (toricHeight P ^ (3 * Fintype.card Gal(E/K)))⁻¹) := by
  let gfn : E → ℝ := fun x => Adele.decay (algebraMap E (Adele E) x)
  have hpi : Summable (fun φ : Gal(E/K) → E => ∏ g : Gal(E/K), gfn (φ g)) :=
    summable_pi_prod (α := Gal(E/K)) (β := E) (f := gfn)
      (fun x => Adele.decay_nonneg _) (Adele.summable_decay E)
  have hcomp := hpi.comp_injective (galoisCocycle_injective (K := K) (E := E))
  refine .of_nonneg_of_le (fun P => inv_nonneg.mpr (pow_nonneg (toricHeight_pos P).le _))
    (fun P => ?_) hcomp
  dsimp only [Function.comp_apply, gfn]
  have hlhs : (toricHeight P ^ (3 * Fintype.card Gal(E/K)))⁻¹ =
      ∏ _ : Gal(E/K), (toricHeight P ^ 3)⁻¹ := by
    rw [prod_const, card_univ, inv_pow, ← pow_mul]
  rw [hlhs]
  gcongr with g _
  · exact fun _ _ => inv_nonneg.mpr (pow_nonneg (toricHeight_pos P).le 3)
  · unfold Adele.decay
    exact inv_anti₀
      (pow_pos (algebraMap E (Adele E) (galoisCocycle P g)).height_pos 3)
      (pow_le_pow_left₀ (algebraMap E (Adele E) (galoisCocycle P g)).height_pos.le
        (adeleHeight_galoisCocycle_le P g) 3)

/-- Northcott finiteness for the Batyrev–Tschinkel anticanonical toric height on `T(K)`. -/
theorem finite_toricHeight_le (B : ℝ) :
    {P : TorusPoint K E | toricHeight P ≤ B}.Finite := by
  by_cases hB : B < 1
  · refine Set.finite_empty.subset fun P hP => ?_
    exact (not_lt_of_ge (one_le_toricHeight P) (hP.trans_lt hB)).elim
  · have hB1 : 1 ≤ B := not_lt.mp hB
    have hB_pos : 0 < B := zero_lt_one.trans_le hB1
    let N := 3 * Fintype.card Gal(E/K)
    have hc_pos : 0 < (B ^ N)⁻¹ := inv_pos.mpr (pow_pos hB_pos N)
    have hev := (summable_toricHeight_inv_pow (K := K) (E := E)).tendsto_cofinite_zero.eventually
      (gt_mem_nhds hc_pos)
    refine (show {P : TorusPoint K E | ¬ (toricHeight P ^ N)⁻¹ < (B ^ N)⁻¹}.Finite from
      eventually_cofinite.mp hev).subset ?_
    intro P hP
    change ¬ (toricHeight P ^ N)⁻¹ < (B ^ N)⁻¹
    rw [not_lt]
    exact inv_anti₀ (pow_pos (toricHeight_pos P) N)
      (pow_le_pow_left₀ (toricHeight_pos P).le hP N)

/-- Northcott finiteness for the Batyrev–Tschinkel anticanonical toric height on `ℙ^{d-1}(K)`. -/
theorem finite_projToricHeight_le (ω : Module.Basis ι K E) (B : ℝ) :
    {P : ProjPoint K ι | projToricHeight ω P ≤ B}.Finite :=
  (finite_toricHeight_le (K := K) (E := E) B).preimage (projEquivTorus ω).injective.injOn



attribute [local instance] Place.Above.algebra Place.Above.finite


end Northcott

lemma basis_univ_nonempty (ω : Module.Basis ι K E) : (univ : Finset ι).Nonempty := by
  have hpos : 0 < Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis ω]
    exact Module.finrank_pos
  have : Nonempty ι := Fintype.card_pos_iff.mp hpos
  exact Finset.univ_nonempty

/-- Local Weil coordinate height `H'_v` at a finite place `v : FinPlace K` with respect to the
`K`-basis `ω` (Streeter Definition 4.6). -/
def localWeilHeightLocal (ω : Module.Basis ι K E) (v : FinPlace K)
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) : ℝ :=
  ((univ.sup' (basis_univ_nonempty ω) fun i : ι =>
      ‖(localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion)) i‖) ^
    (Module.finrank K E * (Place.fin v).deg)) /
    ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w)

lemma localWeilHeightLocal_scale (ω : Module.Basis ι K E) (v : FinPlace K)
    (c : (Place.fin v).Completionˣ)
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    localWeilHeightLocal ω v (fun w => Place.mapUnits w.2 c * tv w) =
      localWeilHeightLocal ω v tv := by
  have hsmul : (localBasisEquiv ω (.fin v)).symm
      (fun w => ((Place.mapUnits w.2 c * tv w : w.1.Completionˣ) : w.1.Completion)) =
      (c : (Place.fin v).Completion) •
        (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion)) := by
    rw [← LinearEquiv.map_smul]
    congr 1
  unfold localWeilHeightLocal
  dsimp only
  have hsup :
      (univ.sup' (basis_univ_nonempty ω) fun i : ι =>
        ‖(localBasisEquiv ω (.fin v)).symm
          (fun w => ((Place.mapUnits w.2 c * tv w : w.1.Completionˣ) : w.1.Completion)) i‖) =
      ‖(c : (Place.fin v).Completion)‖ *
        univ.sup' (basis_univ_nonempty ω) (fun i : ι =>
          ‖(localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion)) i‖) := by
    rw [hsmul, mul_sup'_nonneg (basis_univ_nonempty ω) (norm_nonneg _)]
    refine sup'_congr (basis_univ_nonempty ω) rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  have hden :
      (∏ w : Place.Above (algebraMap K E) (.fin v),
        w.1.moduleCharacter ((Place.mapUnits w.2 c * tv w : w.1.Completionˣ) : w.1.Completion)) =
      ‖(c : (Place.fin v).Completion)‖ ^ (Module.finrank K E * (Place.fin v).deg) *
        ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w) := by
    simp_rw [Units.val_mul, map_mul]
    rw [prod_mul_distrib]
    congr 1
    simp_rw [Place.moduleCharacter_def, Place.norm_mapUnits]
    rw [prod_pow_eq_pow_sum, sum_deg_above K E (.fin v)]
  have hc0 : ‖(c : (Place.fin v).Completion)‖ ^ (Module.finrank K E * (Place.fin v).deg) ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr c.ne_zero)
  rw [hsup, mul_pow, hden, mul_div_mul_left _ _ hc0]

/-- Explicit coordinate formula for `H'_v` on rational points `x ∈ K^ι \ {0}`
(Streeter Definition 4.6 & Lemma 4.12). -/
lemma localWeilHeightLocal_diag (ω : Module.Basis ι K E) (v : FinPlace K)
    {x : ι → K} (hx : x ≠ 0) :
    let α : Eˣ := Units.mk0 (evalBasis ω x) ((LinearEquiv.map_ne_zero_iff (evalBasis ω)).mpr hx)
    localWeilHeightLocal ω v (fun w => Idele.diag α w.1) =
      ((univ.sup' (basis_univ_nonempty ω) fun i : ι => v.abv (x i)) ^
        (Module.finrank K E * v.deg)) /
        (v.abv (normForm ω x) ^ v.deg) := by
  intro α
  unfold localWeilHeightLocal
  have hval : (fun w : Place.Above (algebraMap K E) (.fin v) =>
      (Idele.diag α w.1 : w.1.Completion)) =
      localBasisEquiv ω (.fin v) (fun i => algebraMap K (Place.fin v).Completion (x i)) := by
    funext w
    rw [localBasisEquiv_algebraMap, Idele.diag_apply_val]
    rfl
  have hnum :
      (univ.sup' (basis_univ_nonempty ω) fun i : ι =>
        ‖(localBasisEquiv ω (.fin v)).symm (fun w => (Idele.diag α w.1 : w.1.Completion)) i‖) =
      univ.sup' (basis_univ_nonempty ω) fun i : ι => v.abv (x i) := by
    rw [hval, LinearEquiv.symm_apply_apply]
    refine sup'_congr (basis_univ_nonempty ω) rfl fun i _ => ?_
    rw [Place.norm_algebraMap, Place.abv_fin]
  have hden :
      (∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (Idele.diag α w.1)) =
      v.abv (normForm ω x) ^ v.deg := by
    have hprod := congrArg (fun u : (Place.fin v).Completionˣ =>
      (Place.fin v).moduleCharacter (u : (Place.fin v).Completion))
      (Place.prod_normMap (v := Place.fin v) α)
    simp only [Units.coe_prod, map_prod, Place.coe_algebraUnits, Units.coe_map,
      Place.moduleCharacter_def, Place.norm_algebraMap, Place.abv_fin, Place.deg_fin] at hprod
    rw [← show normForm ω x = Algebra.norm K (α : E) from rfl] at hprod
    rw [← hprod]
    refine prod_congr rfl fun w _ => ?_
    have hdiag : Idele.diag α w.1 = w.1.algebraUnits α := rfl
    rw [hdiag, Place.moduleCharacter_def, Place.norm_normMap, ← pow_mul, mul_comm,
      ← Place.deg_fin, ← Place.deg_eq w.2]
  rw [hnum, hden, Place.deg_fin]

/-- Weak Campana `𝒪_{K, S}`-point predicate on `T(K) = Eˣ / Kˣ` (Streeter Lemma 4.12). -/
def IsWeakCampanaTorusPoint (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (P : TorusPoint K E) : Prop :=
  Quotient.liftOn' P
    (fun α => ∀ v : FinPlace K, Place.fin v ∉ S →
      localWeilHeightLocal ω v (fun w => Idele.diag α w.1) = 1 ∨
        (v.asIdeal.absNorm : ℝ) ^ m ≤ localWeilHeightLocal ω v (fun w => Idele.diag α w.1))
    (fun α β h => by
      obtain ⟨c, hc⟩ := QuotientGroup.leftRel_apply.mp h
      have hβ : β = Units.map (algebraMap K E).toMonoidHom c * α := by
        rw [hc, mul_comm _ α, mul_inv_cancel_left]
      have hscale : ∀ v : FinPlace K,
          localWeilHeightLocal ω v (fun w => Idele.diag β w.1) =
            localWeilHeightLocal ω v (fun w => Idele.diag α w.1) := by
        intro v
        rw [hβ, map_mul, ← Idele.map_diag]
        have heq : (fun w : Place.Above (algebraMap K E) (.fin v) =>
            (Idele.map (algebraMap K E) (Idele.diag c) * Idele.diag α) w.1) =
            (fun w : Place.Above (algebraMap K E) (.fin v) =>
              Place.mapUnits w.2 (Idele.diag c (.fin v)) * Idele.diag α w.1) := by
          funext w
          change (Idele.map (algebraMap K E) (Idele.diag c)) w.1 * Idele.diag α w.1 = _
          rw [Idele.map_apply_of w.2]
        rw [heq, localWeilHeightLocal_scale]
      exact propext (forall_congr' fun v => imp_congr_right fun _ => by rw [hscale v]))

/-- Weak Campana `𝒪_{K, S}`-point predicate on `ℙ^{d-1}(K)` (Streeter Lemma 4.12). -/
def IsWeakCampanaPoint (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (P : ProjPoint K ι) : Prop :=
  IsWeakCampanaTorusPoint ω m S (projEquivTorus ω P)

/-- Counting function `N((ℙ^{d-1}_K, Δ_m^ω), H_ω, B, S)` of weak Campana `𝒪_{K, S}`-points
of Batyrev–Tschinkel anticanonical toric height `projToricHeight ω` at most `B`
(Moerman, `arXiv:2512.07654v3`, §9.5 Theorem 9.1; cf. Streeter Theorem 1.1 under the local height
formula of Definitions 2.13 and 4.5). -/
def weakCampanaCount [IsGalois K E] (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (B : ℝ) : ℕ :=
  ((finite_projToricHeight_le ω B).toFinset.filter (IsWeakCampanaPoint ω m S)).card



end NumberFieldPart

section RatPart

variable {E ι : Type*} [Field E] [NumberField E] [Fintype ι]

lemma linearIndependent_rat_of_intBasis (ωℤ : Module.Basis ι ℤ (𝓞 E)) :
    LinearIndependent ℚ (fun i : ι => ((ωℤ i : 𝓞 E) : E)) := by
  refine Fintype.linearIndependent_iff.mpr fun q hq i => ?_
  let D : ℕ := ∏ j : ι, (q j).den
  have hD_pos : 0 < D := prod_pos fun j _ => (q j).pos
  have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let n : ι → ℤ := fun j => (q j).num * ↑(D / (q j).den)
  have hn_eq (j : ι) : ((n j : ℤ) : ℚ) = (D : ℚ) * q j := by
    have hdvd : (q j).den ∣ D := dvd_prod_of_mem (fun k => (q k).den) (mem_univ j)
    have hmul : ((D / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden0 : ((q j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q j).den_nz
    dsimp only [n]
    push_cast
    calc
      ((q j).num : ℚ) * ((D / (q j).den : ℕ) : ℚ) =
          (((q j).num : ℚ) / ((q j).den : ℚ)) *
            (((D / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ)) := by
        field_simp [hden0]
      _ = (D : ℚ) * q j := by
        rw [Rat.num_div_den, hmul, mul_comm]
  have hsum_int : ∑ j : ι, n j • ωℤ j = 0 := by
    apply Subtype.ext
    change ((∑ j : ι, n j • ωℤ j : 𝓞 E) : E) = 0
    have hcoe : ((∑ j : ι, n j • ωℤ j : 𝓞 E) : E) =
        ∑ j : ι, ((n j : ℤ) : ℚ) • ((ωℤ j : 𝓞 E) : E) := by
      push_cast
      refine sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, eq_intCast, map_intCast]
    rw [hcoe]
    simp_rw [hn_eq, mul_smul, ← smul_sum, hq, smul_zero]
  have hni : n i = 0 := Fintype.linearIndependent_iff.mp ωℤ.linearIndependent n hsum_int i
  have hqi : (D : ℚ) * q i = 0 := by
    rw [← hn_eq i, hni, Int.cast_zero]
  exact (mul_eq_zero.mp hqi).resolve_left hD_q

/-- Rational `ℚ`-basis of `E` canonically induced by a `ℤ`-basis `ωℤ` of `𝓞 E`. -/
def ratBasisOfIntBasis (ωℤ : Module.Basis ι ℤ (𝓞 E)) : Module.Basis ι ℚ E :=
  have : Nonempty ι := Fintype.card_pos_iff.mp (by
    rw [← Module.finrank_eq_card_basis ωℤ, NumberField.RingOfIntegers.rank E]
    exact Module.finrank_pos)
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_rat_of_intBasis ωℤ) (by
    rw [← Module.finrank_eq_card_basis ωℤ, NumberField.RingOfIntegers.rank E])

@[simp]
lemma ratBasisOfIntBasis_apply (ωℤ : Module.Basis ι ℤ (𝓞 E)) (i : ι) :
    ratBasisOfIntBasis ωℤ i = ((ωℤ i : 𝓞 E) : E) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by
    rw [← Module.finrank_eq_card_basis ωℤ, NumberField.RingOfIntegers.rank E]
    exact Module.finrank_pos)
  rw [ratBasisOfIntBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

lemma rat_finPlace_abv_intCast_le_one (v : FinPlace ℚ) (z : ℤ) :
    v.abv (z : ℚ) ≤ 1 := by
  have heq : (z : ℚ) = ((z : 𝓞 ℚ) : ℚ) := by simp
  rw [heq]
  exact v.abv_le_one (z : 𝓞 ℚ)

/-- Homogeneous integer norm form `N_ω(x) = N_{E/ℚ}(∑_i x_i ω_i) ∈ ℤ` on `ι → ℤ`. -/
def intNormForm (ωℤ : Module.Basis ι ℤ (𝓞 E)) (x : ι → ℤ) : ℤ :=
  Algebra.norm ℤ (∑ i : ι, x i • ωℤ i)

lemma coe_intNormForm (ωℤ : Module.Basis ι ℤ (𝓞 E)) (x : ι → ℤ) :
    ((intNormForm ωℤ x : ℤ) : ℚ) =
      normForm (ratBasisOfIntBasis ωℤ) (fun i => (x i : ℚ)) := by
  unfold intNormForm normForm
  rw [Algebra.coe_norm_int]
  congr 1
  rw [evalBasis_apply]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [ratBasisOfIntBasis_apply, Algebra.smul_def, Algebra.smul_def, eq_intCast, map_intCast]

/-- Primitive integer vectors `ℤ^ι_prim = {x : ι → ℤ | gcd_i |x_i| = 1}` (Streeter Corollary 1.3). -/
def IsPrimIntVec (x : ι → ℤ) : Prop :=
  univ.gcd (fun i : ι => (x i).natAbs) = 1

lemma IsPrimIntVec.ne_zero {x : ι → ℤ} (hx : IsPrimIntVec x) : x ≠ 0 := by
  intro h0
  subst h0
  unfold IsPrimIntVec at hx
  have hd : 0 ∣ univ.gcd (fun i : ι => ((0 : ι → ℤ) i).natAbs) :=
    Finset.dvd_gcd fun _ _ => by simp
  rw [hx, zero_dvd_iff] at hd
  exact Nat.one_ne_zero hd

lemma IsPrimIntVec.ratCast_ne_zero {x : ι → ℤ} (hx : IsPrimIntVec x) :
    (fun i : ι => (x i : ℚ)) ≠ 0 := by
  intro h0
  apply hx.ne_zero
  ext i
  exact Int.cast_injective (congrFun h0 i)

/-- Projective point `[x] ∈ ℙ^{d-1}(ℚ)` of a primitive integer vector `x ∈ ℤ^ι_prim`. -/
def primToProj {x : ι → ℤ} (hx : IsPrimIntVec x) : ProjPoint ℚ ι :=
  Projectivization.mk ℚ (fun i => (x i : ℚ)) hx.ratCast_ne_zero

lemma primToProj_eq_iff {x y : ι → ℤ} (hx : IsPrimIntVec x) (hy : IsPrimIntVec y) :
    primToProj hx = primToProj hy ↔ x = y ∨ x = -y := by
  constructor
  · intro heq
    rw [primToProj, primToProj, Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨u, hu⟩ := heq
    let q : ℚ := (u : ℚ)
    have hq_rel (i : ι) : q.num * y i = (q.den : ℤ) * x i := by
      have hi : q * (y i : ℚ) = (x i : ℚ) := congrFun hu i
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      apply Int.cast_injective (α := ℚ)
      push_cast
      calc
        (q.num : ℚ) * (y i : ℚ) = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ) * (y i : ℚ)) := by
          field_simp [hden0]
        _ = (q.den : ℚ) * (x i : ℚ) := by
          rw [Rat.num_div_den, hi]
    have hnat_rel (i : ι) : q.num.natAbs * (y i).natAbs = q.den * (x i).natAbs := by
      have h1 := congrArg Int.natAbs (hq_rel i)
      rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hnum_dvd : q.num.natAbs ∣ 1 := by
      rw [← hx]
      refine Finset.dvd_gcd fun i _ => ?_
      have hdvd : q.num.natAbs ∣ q.den * (x i).natAbs :=
        ⟨(y i).natAbs, (hnat_rel i).symm⟩
      exact q.reduced.dvd_of_dvd_mul_left hdvd
    have hden_dvd : q.den ∣ 1 := by
      rw [← hy]
      refine Finset.dvd_gcd fun i _ => ?_
      have hdvd : q.den ∣ q.num.natAbs * (y i).natAbs :=
        ⟨(x i).natAbs, hnat_rel i⟩
      exact q.reduced.symm.dvd_of_dvd_mul_left hdvd
    have hnum1 : q.num.natAbs = 1 := Nat.dvd_one.mp hnum_dvd
    have hden1 : q.den = 1 := Nat.dvd_one.mp hden_dvd
    rcases Int.natAbs_eq q.num with hpos | hneg
    · left
      ext i
      have hr := hq_rel i
      rw [hpos, hnum1, hden1] at hr
      simpa using hr.symm
    · right
      ext i
      have hr := hq_rel i
      rw [hneg, hnum1, hden1] at hr
      push_cast at hr
      change x i = -y i
      omega
  · rintro (rfl | rfl)
    · rfl
    · symm
      rw [primToProj, primToProj, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (-1 : ℚ) (by norm_num), ?_⟩
      ext i
      simp

lemma exists_primIntVec_primToProj_eq (P : ProjPoint ℚ ι) :
    ∃ (x : ι → ℤ) (hx : IsPrimIntVec x), primToProj hx = P := by
  induction P using Projectivization.ind with
  | h r hr =>
    let D : ℕ := ∏ i : ι, (r i).den
    have hD_pos : 0 < D := prod_pos fun i _ => (r i).pos
    let z : ι → ℤ := fun i => (r i).num * ↑(D / (r i).den)
    have hz_eq (i : ι) : (z i : ℚ) = (D : ℚ) * r i := by
      have hdvd : (r i).den ∣ D := dvd_prod_of_mem (fun k => (r k).den) (mem_univ i)
      have hmul : ((D / (r i).den : ℕ) : ℚ) * ((r i).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden0 : ((r i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r i).den_nz
      dsimp only [z]
      push_cast
      calc
        ((r i).num : ℚ) * ((D / (r i).den : ℕ) : ℚ) =
            (((r i).num : ℚ) / ((r i).den : ℚ)) *
              (((D / (r i).den : ℕ) : ℚ) * ((r i).den : ℚ)) := by
          field_simp [hden0]
        _ = (D : ℚ) * r i := by
          rw [Rat.num_div_den, hmul, mul_comm]
    have hz_ne : z ≠ 0 := by
      intro hz0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hr
      have h0 : (z i₀ : ℚ) = 0 := by simp [congrFun hz0 i₀]
      rw [hz_eq i₀] at h0
      exact hi₀ ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
    let g : ℕ := univ.gcd (fun i : ι => (z i).natAbs)
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hz_ne
      ext i
      have hdvd : g ∣ (z i).natAbs := Finset.gcd_dvd (mem_univ i)
      rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
      exact hdvd
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
    let x : ι → ℤ := fun i => z i / (g : ℤ)
    have hgx (i : ι) : (g : ℤ) * x i = z i :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Finset.gcd_dvd (mem_univ i)))
    have hx_prim : IsPrimIntVec x := by
      unfold IsPrimIntVec
      set h := univ.gcd (fun i : ι => (x i).natAbs)
      have hhg_dvd : h * g ∣ g := by
        change h * g ∣ univ.gcd (fun i : ι => (z i).natAbs)
        refine Finset.dvd_gcd fun i _ => ?_
        have h1 : g * (x i).natAbs = (z i).natAbs := by
          have := congrArg Int.natAbs (hgx i)
          rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
        rw [← h1, mul_comm g]
        exact Nat.mul_dvd_mul_right (Finset.gcd_dvd (mem_univ i)) g
      have hle : h * g ≤ 1 * g := by
        rw [one_mul]
        exact Nat.le_of_dvd hg_pos hhg_dvd
      have hh_le : h ≤ 1 := Nat.le_of_mul_le_mul_right hle hg_pos
      have hh_ne : h ≠ 0 := by
        intro hh0
        apply hz_ne
        ext i
        have hd : h ∣ (x i).natAbs := Finset.gcd_dvd (mem_univ i)
        rw [hh0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
        rw [← hgx i, hd, mul_zero]
        rfl
      omega
    refine ⟨x, hx_prim, ?_⟩
    rw [primToProj, Projectivization.mk_eq_mk_iff]
    have hscale_ne : ((D : ℚ) / (g : ℚ)) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') (Nat.cast_ne_zero.mpr hg_ne)
    refine ⟨Units.mk0 ((D : ℚ) / (g : ℚ)) hscale_ne, ?_⟩
    ext i
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
    have hg_q : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne
    apply mul_left_cancel₀ hg_q
    calc
      (g : ℚ) * ((D : ℚ) / (g : ℚ) * r i) = (D : ℚ) * r i := by field_simp [hg_q]
      _ = (z i : ℚ) := (hz_eq i).symm
      _ = (g : ℚ) * (x i : ℚ) := by
        rw [← hgx i]
        push_cast
        rfl

lemma rat_finPlace_asIdeal_eq_span (v : FinPlace ℚ) :
    v.asIdeal = Ideal.span {(v.resPrime.val : 𝓞 ℚ)} := by
  apply Ideal.ext
  intro y
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective y
  have hsymm : Rat.ringOfIntegersEquiv.symm n = (n : 𝓞 ℚ) := by
    apply Rat.ringOfIntegersEquiv.injective
    simp
  rw [hsymm, v.intCast_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 ℚ), by push_cast; rfl⟩
  · rintro ⟨z, hz⟩
    have hz' := congrArg Rat.ringOfIntegersEquiv hz
    simp only [map_intCast, map_natCast, map_mul] at hz'
    exact ⟨Rat.ringOfIntegersEquiv z, hz'⟩

/-- Equivalence between the weak Campana `ℤ`-point condition on `[x] ∈ ℙ^{d-1}(ℚ)` and the
`m`-full norm condition `Campana.Full m |N_ω(x)|` for primitive `x ∈ ℤ^ι_prim`
(Streeter Lemma 4.12 & Corollary 1.3). -/
theorem isWeakCampanaPoint_primToProj_iff [IsGalois ℚ E] (ωℤ : Module.Basis ι ℤ (𝓞 E))
    (m : ℕ) {x : ι → ℤ} (hx : IsPrimIntVec x) :
    IsWeakCampanaPoint (ratBasisOfIntBasis ωℤ) m {v : Place ℚ | v.IsInf} (primToProj hx) ↔
      Campana.Full m (intNormForm ωℤ x).natAbs := by
  let ωℚ := ratBasisOfIntBasis ωℤ
  let xℚ : ι → ℚ := fun i => (x i : ℚ)
  let N : ℤ := intNormForm ωℤ x
  have hN_coe : (N : ℚ) = normForm ωℚ xℚ := coe_intNormForm ωℤ x
  have hN_ne_q : (N : ℚ) ≠ 0 := by
    rw [hN_coe]
    exact (normForm_eq_zero_iff ωℚ xℚ).not.mpr hx.ratCast_ne_zero
  have hweil_eq (v : FinPlace ℚ) :
      let α : Eˣ := Units.mk0 (evalBasis ωℚ xℚ)
        ((LinearEquiv.map_ne_zero_iff (evalBasis ωℚ)).mpr hx.ratCast_ne_zero)
      localWeilHeightLocal ωℚ v (fun w => Idele.diag α w.1) = (v.abv (N : ℚ))⁻¹ := by
    intro α
    have hdiag := localWeilHeightLocal_diag ωℚ v hx.ratCast_ne_zero
    have hdeg1 : v.deg = 1 := Place.rat_deg (.fin v)
    have hsup1 : (univ.sup' (basis_univ_nonempty ωℚ) fun i : ι => v.abv (xℚ i)) = 1 := by
      apply le_antisymm
      · refine sup'_le (basis_univ_nonempty ωℚ) _ fun i _ => ?_
        exact rat_finPlace_abv_intCast_le_one v (x i)
      · by_contra! hlt
        have hall_dvd : v.resPrime.val ∣ univ.gcd (fun i : ι => (x i).natAbs) := by
          refine Finset.dvd_gcd fun i _ => ?_
          have hi_lt : v.abv (((x i : 𝓞 ℚ) : ℚ)) < 1 := by
            simpa [xℚ] using
              (le_sup' (fun j : ι => v.abv (xℚ j)) (mem_univ i)).trans_lt hlt
          have hi_mem : (x i : 𝓞 ℚ) ∈ v.asIdeal := (v.abv_lt_one_iff _).mp hi_lt
          exact Int.natCast_dvd.mp ((v.intCast_mem (x i)).mp hi_mem)
        rw [hx] at hall_dvd
        exact v.resPrime.property.not_dvd_one hall_dvd
    rw [hdiag, hsup1, one_pow, hdeg1, pow_one, ← hN_coe, one_div]
  have hplace_iff (v : FinPlace ℚ) :
      ((v.abv (N : ℚ))⁻¹ = 1 ∨ (v.asIdeal.absNorm : ℝ) ^ m ≤ (v.abv (N : ℚ))⁻¹) ↔
        (v.resPrime.val ∣ N.natAbs → v.resPrime.val ^ m ∣ N.natAbs) := by
    have habv_pos : 0 < v.abv (N : ℚ) := v.abv.pos hN_ne_q
    have hdeg1 : v.deg = 1 := Place.rat_deg (.fin v)
    have hstep_eq : v.step = (v.asIdeal.absNorm : ℝ) := by
      have h := v.step_pow_deg
      rwa [hdeg1, pow_one] at h
    have heq1 : (v.abv (N : ℚ))⁻¹ = 1 ↔ ¬ (v.resPrime.val ∣ N.natAbs) := by
      rw [inv_eq_one, show (N : ℚ) = ((N : 𝓞 ℚ) : ℚ) by simp, v.abv_eq_one_iff,
        v.intCast_mem, Int.natCast_dvd]
    have hge_m : (v.asIdeal.absNorm : ℝ) ^ m ≤ (v.abv (N : ℚ))⁻¹ ↔
        v.resPrime.val ^ m ∣ N.natAbs := by
      have hq_pos : 0 < (v.asIdeal.absNorm : ℝ) ^ m :=
        pow_pos (by rw [← hstep_eq]; exact v.step_pos) m
      rw [le_inv_comm₀ hq_pos habv_pos, ← hstep_eq, ← zpow_natCast, ← zpow_neg,
        show (N : ℚ) = ((N : 𝓞 ℚ) : ℚ) by simp, ← v.mem_pow_iff,
        rat_finPlace_asIdeal_eq_span v, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨z, hz⟩
        have hz' := congrArg Rat.ringOfIntegersEquiv hz
        simp only [map_intCast, map_pow, map_natCast, map_mul] at hz'
        exact Int.natCast_dvd.mp ⟨Rat.ringOfIntegersEquiv z, by simpa using hz'⟩
      · intro hdvd
        obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr hdvd
        refine ⟨(k : 𝓞 ℚ), ?_⟩
        apply Rat.ringOfIntegersEquiv.injective
        simpa using hk
    rw [heq1, hge_m]
    tauto
  unfold IsWeakCampanaPoint IsWeakCampanaTorusPoint primToProj Campana.Full
  rw [projEquivTorus_mk]
  constructor
  · intro h p hp hdvd
    obtain ⟨w, hw⟩ := Place.base_surjective (K := ℚ) (some ⟨p, hp⟩)
    cases w with
    | inf _ => simp at hw
    | fin v =>
      have hp_eq : v.resPrime.val = p := congrArg Subtype.val (Option.some.inj hw)
      have hv_not_inf : ¬ (Place.fin v).IsInf := Place.not_isInf_fin v
      have hv_cond := h v hv_not_inf
      rw [hweil_eq v] at hv_cond
      have himp := (hplace_iff v).mp hv_cond
      rw [hp_eq] at himp
      exact himp hdvd
  · intro hfull v _
    rw [hweil_eq v, hplace_iff v]
    exact hfull v.resPrime.val v.resPrime.property

/-- Set of primitive integer vectors `x ∈ ℤ^ι_prim` of Batyrev–Tschinkel anticanonical toric height
`≤ B` whose norm `|N_ω(x)|` is `m`-full (cf. Streeter Corollary 1.3 under Streeter's local height
formula). -/
def primPowerfulNormSet [IsGalois ℚ E] (ωℤ : Module.Basis ι ℤ (𝓞 E)) (m : ℕ) (B : ℝ) :
    Set (ι → ℤ) :=
  {x : ι → ℤ | ∃ hx : IsPrimIntVec x,
    projToricHeight (ratBasisOfIntBasis ωℤ) (primToProj hx) ≤ B ∧
    Campana.Full m (intNormForm ωℤ x).natAbs}

lemma finite_primPowerfulNormSet [IsGalois ℚ E] (ωℤ : Module.Basis ι ℤ (𝓞 E))
    (m : ℕ) (B : ℝ) :
    (primPowerfulNormSet ωℤ m B).Finite := by
  classical
  let ωℚ := ratBasisOfIntBasis ωℤ
  let Sproj := (finite_projToricHeight_le ωℚ B).toFinset.filter
    (IsWeakCampanaPoint ωℚ m {v : Place ℚ | v.IsInf})
  let rep (P : ProjPoint ℚ ι) : ι → ℤ := (exists_primIntVec_primToProj_eq P).choose
  have hrep_prim (P : ProjPoint ℚ ι) : IsPrimIntVec (rep P) :=
    (exists_primIntVec_primToProj_eq P).choose_spec.choose
  have hrep_eq (P : ProjPoint ℚ ι) : primToProj (hrep_prim P) = P :=
    (exists_primIntVec_primToProj_eq P).choose_spec.choose_spec
  let cover : Finset (ι → ℤ) := Sproj.biUnion fun P => ({rep P, -rep P} : Finset (ι → ℤ))
  refine cover.finite_toSet.subset ?_
  rintro x ⟨hx, hB, hfull⟩
  let P := primToProj hx
  have hP_mem : P ∈ Sproj := by
    refine mem_filter.mpr ⟨(finite_projToricHeight_le ωℚ B).mem_toFinset.mpr hB, ?_⟩
    exact (isWeakCampanaPoint_primToProj_iff ωℤ m hx).mpr hfull
  have heq : primToProj hx = primToProj (hrep_prim P) := (hrep_eq P).symm
  rcases (primToProj_eq_iff hx (hrep_prim P)).mp heq with hxeq | hxeq
  · exact Finset.mem_coe.mpr (mem_biUnion.mpr ⟨P, hP_mem, by simp [hxeq]⟩)
  · exact Finset.mem_coe.mpr (mem_biUnion.mpr ⟨P, hP_mem, by simp [hxeq]⟩)

/-- Counting function `#{x ∈ ℤ^ι_prim : H(x) ≤ B, |N_ω(x)| is m-full}` with respect to the
Batyrev–Tschinkel anticanonical toric height `H(x)` (cf. Streeter Corollary 1.3). -/
def primPowerfulNormCount [IsGalois ℚ E] (ωℤ : Module.Basis ι ℤ (𝓞 E)) (m : ℕ) (B : ℝ) : ℕ :=
  (finite_primPowerfulNormSet ωℤ m B).toFinset.card

/-- Standard projective Weil anticanonical height `H_{Weil, -K_{ℙ^{d-1}}}([x]) = H(x)^d =
∏_v (max_{i ∈ ι} |x_i|_v)^{d · deg v}` on `ℙ^{d-1}(K)`, defined via `Height.mulHeight`. -/
def projWeilAnticanonicalHeight {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (P : ProjPoint K ι) : ℝ :=
  P.lift (fun x => Height.mulHeight x.1 ^ Fintype.card ι) fun a b t h => by
    congr 1
    have ht : t ≠ 0 := by
      intro ht0
      exact a.2 (by simpa [ht0] using h)
    rw [h, Place.mulHeight_eq (Set.finite_range (t • b.1)) (h ▸ a.2),
      Place.mulHeight_eq (Set.finite_range b.1) b.2]
    have hmax (v : Place K) : (v.abvMax (t • b.1)) ^ v.deg =
        (v.abv t ^ v.deg) * (v.abvMax b.1 ^ v.deg) := by
      have heq : v.abvMax (t • b.1) = v.abv t * v.abvMax b.1 := by
        apply le_antisymm
        · refine v.abvMax_le (mul_nonneg (v.abv.nonneg t) (v.abvMax_nonneg b.1)) fun i => ?_
          change v.abv (t * b.1 i) ≤ v.abv t * v.abvMax b.1
          rw [map_mul]
          exact mul_le_mul_of_nonneg_left (v.le_abvMax (Set.finite_range b.1) i) (v.abv.nonneg t)
        · obtain ⟨i₀, _⟩ := Function.ne_iff.mp b.2
          have : Nonempty ι := ⟨i₀⟩
          obtain ⟨i, hi⟩ := v.exists_eq_abvMax (Set.finite_range b.1)
          rw [← hi, ← map_mul]
          exact v.le_abvMax (Set.finite_range (t • b.1)) i
      rw [heq, mul_pow]
    simp_rw [hmax]
    have hfin_t : Function.HasFiniteMulSupport (fun v : Place K => v.abv t ^ v.deg) := by
      refine (Filter.eventually_cofinite.mp (Place.eventually_one ht)).subset ?_
      intro v hv (he : v.abv t = 1)
      exact hv (by simp [he])
    rw [finprod_mul_distrib hfin_t (Place.hasFiniteMulSupport_abvMax_pow (Set.finite_range b.1) b.2),
      Place.finprod_abv_pow_deg ht, one_mul]

end RatPart

end TruthMines.Results.NormFormCampanaManin
