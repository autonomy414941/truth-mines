module

public import TruthMines.Core.NumberTheory.Campana.Powerful
public import TruthMines.Core.NumberTheory.Arith.Adele.Global
public import TruthMines.Core.NumberTheory.Arith.Place.Budget
public import TruthMines.Core.NumberTheory.Arith.Thesis.Growth
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Trace.Basic

/-!
# Anisotropic Norm-Form Tori, Adelic Heights, Northcott Finiteness, and Weak Campana Points

For a Galois extension of number fields `E / K` of degree `d = [E : K]` and a `K`-basis
`ω : Module.Basis ι K E`, this module constructs:

* The homogeneous norm form `N_ω(x) = N_{E/K}(∑_i x_i ω_i)` and the canonical bijection
  `ℙ^{d-1}(K) ≃ T_ω(K) = Eˣ / Kˣ` reflecting `Z(N_ω)(K) = ∅`.
* The explicit finite set `badBasisPlaces ω` (`S(ω)` in Streeter Def. 4.1) and local completion
  coordinate isomorphisms `localBasisEquiv ω v` with explicit trace-dual inverse.
* The Batyrev–Tschinkel local and global anticanonical toric heights `H_v`, `H`
  (`Batyrev–Tschinkel, IMRN 1995, Theorem 2.1.6`; `Moerman, arXiv:2512.07654v3, §9.5`; distinct at
  archimedean and ramified places from the literal local height formula in Streeter Definitions 2.13
  and 4.5 — see normalization note below), together with Galois `1`-cocycle height
  summability, Northcott finiteness on `ℙ^{d-1}(K)`, and two-sided bounded-ratio equivalence with
  the projective Weil anticanonical height `∏_v (max_i |x_i|_v)^{d · deg v}` (`≍ (max_i |x_i|)^d`
  for primitive integer vectors over `ℚ`).
* The local Weil height `H'_v` (Streeter Def. 4.6), its open compact invariance subgroup `K_v`
  outside `S(ω)` (Streeter Lemmas 4.13–4.16), cofinite agreement `H'_v = H_v` outside a finite set
  of places (Streeter Lemma 4.8), and the adelic weak Campana indicator `φ_m` and counting function
  `N((ℙ^{d-1}_K, Δ_m^ω), H, B, S)`.
* Over `K = ℚ` for a `ℤ`-basis `ωℤ` of `𝓞 E`, the identity `badBasisFinPlaces = ∅` and the exact
  `2`-to-`1` correspondence (`±x`) between primitive integer vectors `x ∈ ℤ^d_prim` with `m`-full
  norm `|N_ω(x)|` (`Campana.Full m`) and weak Campana `ℤ`-points of bounded height.

## Place-by-Place Anticanonical Height Normalization Note

For `t_v = (t_w)_{w ∣ v} ∈ ∏_{w ∣ v} E_wˣ` and `d = [E : K]`, `localToricHeightLocal K E v t_v` is
defined uniformly across all places `v : Place K` by
`(max_{w ∣ v} ‖t_w‖)^{d · deg v} / ∏_{w ∣ v} ‖t_w‖^{deg w}`, where `deg v` is the absolute local
degree (`[K_v : ℚ_p] = e(v/p) f(v/p)` at a finite place `v ∣ p` with residue cardinality
`q_v = p^{f(v/p)}`, and `[K_v : ℝ]` at an archimedean place `v ∣ ∞`), `‖·‖` on `w.Completion`
extends `v.abv` (`Place.norm_mapUnits`, normalized to extend the usual absolute values on `ℚ`), and
`‖t_w‖^{deg w} = w.moduleCharacter t_w`:
* **Finite places (`v ∤ ∞`, `deg v = [K_v : ℚ_p]`, `deg w = deg v · e(w/v) · f(w/v)`,
  `‖t_w‖ = q_v^{-ord_w(t_w) / (e(w/v) · deg v)}`, `‖t_w‖^{deg w} = q_v^{-f(w/v) · ord_w(t_w)}`)**:
  Since `d · deg v = g_v · e(w/v) · f(w/v) · deg v`, the factors `e(w/v) · deg v` cancel in
  `(max_{w ∣ v} ‖t_w‖)^{d · deg v}`, yielding
  `H_v(t_v) = q_v^{f(w/v) ∑_{w ∣ v} (ord_w(t_w) - min_{u ∣ v} ord_u(t_u))}`
  across both unramified (`e(w/v) = 1`) and ramified (`e(w/v) ≥ 2`) finite places over arbitrary
  number fields `K`. By contrast, the literal formula printed in Streeter's Definitions 2.13 and
  4.5 includes an extra relative ramification factor `e(w/v)` (`deg_{T, E, v} = e_v deg_{T, v}`),
  producing the `e(w/v)`-th power of this anticanonical local factor when `e(w/v) ≥ 2` and
  `g_v ≥ 2`.
* **Archimedean places (`v ∣ ∞`, `deg v = [K_v : ℝ]`, `deg w = [E_w : ℝ]`, `‖t_w‖ = |t_w|_ℝ`)**:
  `H_v(t_v) = (max_{w ∣ v} |t_w|_ℝ)^{d [K_v : ℝ]} / ∏_{w ∣ v} |t_w|_ℝ^{[E_w : ℝ]}`, using the Weil
  (`-log |·|`) orientation of Batyrev–Tschinkel (*IMRN* 1995, Theorem 2.1.6; Moerman
  `arXiv:2512.07654v3`, §9.5). By contrast, the literal formula printed in Streeter's Definitions
  2.13 and 4.5 both writes `+log |χ_v(t_v)|_v` and multiplies `deg_{T, v}` by `[E_w : K_v]`
  (`deg_{T, E, v} = [E_w : K_v] deg_{T, v}`), yielding `H_v(t_v⁻¹)^{[E_w : K_v]}` in our
  normalization (for example, for a totally imaginary quartic Galois extension of `ℚ` with
  `[E_w : K_v] = [ℂ : ℝ] = 2` and archimedean component moduli `(2, 1)`, `H_v(t_v⁻¹) = 4` whereas
  Streeter's printed factor is `4^2 = 16`; moreover, the `+log |·|` orientation can have unbounded
  ratio against `-K_{ℙ^{d-1}}` on units when `#{w ∣ v} ≥ 3`).
-/

@[expose] public noncomputable section

open Finset Filter Topology NumberField
open scoped Classical BigOperators

namespace TruthMines.NormFormCampanaManin

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith

section NormFormAndTorus

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E] [Fintype ι]

/-- Linear isomorphism `(ι → K) ≃ₗ[K] E` evaluating coordinates in the `K`-basis `ω`. -/
def evalBasis (ω : Module.Basis ι K E) : (ι → K) ≃ₗ[K] E :=
  ω.equivFun.symm

@[simp]
lemma evalBasis_apply (ω : Module.Basis ι K E) (x : ι → K) :
    evalBasis ω x = ∑ i : ι, x i • ω i :=
  ω.equivFun_symm_apply x

@[simp]
lemma evalBasis_symm_apply (ω : Module.Basis ι K E) (α : E) :
    (evalBasis ω).symm α = ω.repr α := rfl

/-- Homogeneous degree-`d` norm form `N_ω(x) = N_{E/K}(∑_i x_i ω_i)` on `ι → K`. -/
def normForm [FiniteDimensional K E] (ω : Module.Basis ι K E) (x : ι → K) : K :=
  Algebra.norm K (evalBasis ω x)

lemma normForm_eq_zero_iff [FiniteDimensional K E] (ω : Module.Basis ι K E) (x : ι → K) :
    normForm ω x = 0 ↔ x = 0 := by
  rw [normForm, Algebra.norm_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

lemma normForm_smul [FiniteDimensional K E] (ω : Module.Basis ι K E) (c : K) (x : ι → K) :
    normForm ω (c • x) = c ^ Module.finrank K E * normForm ω x := by
  rw [normForm, LinearEquiv.map_smul, Algebra.smul_def, map_mul, Algebra.norm_algebraMap]
  rfl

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

section BadPlacesAndLocalCoords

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
lemma mul_eq_sum_mulCoeff (ω : Module.Basis ι K E) (i j : ι) :
    ω i * ω j = ∑ k : ι, mulCoeff ω i j k • ω k :=
  (ω.sum_repr (ω i * ω j)).symm

omit [NumberField K] [NumberField E] in
lemma gal_eq_sum_galCoeff (ω : Module.Basis ι K E) (g : Gal(E/K)) (i : ι) :
    g (ω i) = ∑ k : ι, galCoeff ω g i k • ω k :=
  (ω.sum_repr (g (ω i))).symm

omit [NumberField K] [NumberField E] in
lemma one_eq_sum_oneCoeff (ω : Module.Basis ι K E) :
    (1 : E) = ∑ k : ι, oneCoeff ω k • ω k :=
  (ω.sum_repr 1).symm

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

@[simp]
lemma mem_badBasisFinPlaces (ω : Module.Basis ι K E) (v : FinPlace K) :
    v ∈ badBasisFinPlaces ω ↔ ¬ IsGoodBasisPlace ω v := by
  simp [badBasisFinPlaces]

/-- Streeter's minimal model set `S(ω) = S_∞ ∪ badBasisFinPlaces ω ⊂ Place K` (Def. 4.1). -/
def badBasisPlaces (ω : Module.Basis ι K E) : Set (Place K) :=
  {v : Place K | v.IsInf} ∪ Place.fin '' (badBasisFinPlaces ω : Set (FinPlace K))

lemma finite_badBasisPlaces (ω : Module.Basis ι K E) : (badBasisPlaces ω).Finite :=
  Place.finite_isInf.union ((badBasisFinPlaces ω).finite_toSet.image Place.fin)

@[simp]
lemma fin_mem_badBasisPlaces_iff (ω : Module.Basis ι K E) (v : FinPlace K) :
    Place.fin v ∈ badBasisPlaces ω ↔ v ∈ badBasisFinPlaces ω := by
  simp [badBasisPlaces, Place.not_isInf_fin, Place.fin_injective.eq_iff]

section LocalBasis

attribute [local instance] Place.Above.algebra Place.Above.finite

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

lemma localBasisEquiv_symm_eq (ω : Module.Basis ι K E) (v : Place K)
    (y : (w : Place.Above (algebraMap K E) v) → w.1.Completion) :
    (localBasisEquiv ω v).symm y = localReprBasis ω v y := by
  obtain ⟨x, rfl⟩ := (localBasisEquiv ω v).surjective y
  rw [LinearEquiv.symm_apply_apply]
  exact (localReprBasis_localEvalBasis ω v x).symm

lemma localBasisEquiv_algebraMap (ω : Module.Basis ι K E) (v : Place K)
    (x : ι → K) (w : Place.Above (algebraMap K E) v) :
    localBasisEquiv ω v (fun i => algebraMap K v.Completion (x i)) w =
      algebraMap E w.1.Completion (evalBasis ω x) := by
  rw [localBasisEquiv_apply, evalBasis_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Place.map_algebraMap, Algebra.smul_def, map_mul]

lemma localBasisEquiv_symm_one (ω : Module.Basis ι K E) (v : Place K) :
    (localBasisEquiv ω v).symm 1 = fun k => algebraMap K v.Completion (oneCoeff ω k) := by
  apply (localBasisEquiv ω v).injective
  rw [LinearEquiv.apply_symm_apply]
  ext w
  rw [localBasisEquiv_algebraMap, evalBasis_apply, ← one_eq_sum_oneCoeff ω, map_one]
  rfl

lemma localBasisEquiv_symm_mul (ω : Module.Basis ι K E) (v : Place K)
    (y z : (w : Place.Above (algebraMap K E) v) → w.1.Completion) :
    (localBasisEquiv ω v).symm (fun w => y w * z w) =
      fun k => ∑ i : ι, ∑ j : ι,
        algebraMap K v.Completion (mulCoeff ω i j k) *
          (localBasisEquiv ω v).symm y i * (localBasisEquiv ω v).symm z j := by
  set x := (localBasisEquiv ω v).symm y
  set u := (localBasisEquiv ω v).symm z
  have hy : y = localBasisEquiv ω v x := (LinearEquiv.apply_symm_apply _ y).symm
  have hz : z = localBasisEquiv ω v u := (LinearEquiv.apply_symm_apply _ z).symm
  apply (localBasisEquiv ω v).injective
  rw [LinearEquiv.apply_symm_apply]
  ext w
  rw [hy, hz, localBasisEquiv_apply, localBasisEquiv_apply, localBasisEquiv_apply, sum_mul]
  have hswap :
      (∑ k : ι, Place.map (algebraMap K E) w.2
        (∑ i : ι, ∑ j : ι, algebraMap K v.Completion (mulCoeff ω i j k) * x i * u j) *
        algebraMap E w.1.Completion (ω k)) =
      ∑ i : ι, ∑ j : ι, Place.map (algebraMap K E) w.2 (x i) *
        Place.map (algebraMap K E) w.2 (u j) *
        (∑ k : ι, algebraMap E w.1.Completion (mulCoeff ω i j k • ω k)) := by
    simp_rw [map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, Place.map_algebraMap, Algebra.smul_def, map_mul]
    ring
  rw [hswap]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_sum, ← mul_eq_sum_mulCoeff ω i j, map_mul]
  ring

lemma localBasisEquiv_symm_galois (ω : Module.Basis ι K E) (v : Place K) (g : Gal(E/K))
    (y : (w : Place.Above (algebraMap K E) v) → w.1.Completion) :
    (localBasisEquiv ω v).symm
      (fun w => Place.map (g : E →+* E)
        (show w.1.comap (g : E →+* E) = (g⁻¹ • w).1 from rfl) (y (g⁻¹ • w))) =
      fun k => ∑ i : ι,
        algebraMap K v.Completion (galCoeff ω g i k) * (localBasisEquiv ω v).symm y i := by
  set x := (localBasisEquiv ω v).symm y
  have hy : y = localBasisEquiv ω v x := (LinearEquiv.apply_symm_apply _ y).symm
  apply (localBasisEquiv ω v).injective
  rw [LinearEquiv.apply_symm_apply]
  ext w
  rw [hy, localBasisEquiv_apply, localBasisEquiv_apply, map_sum]
  have hgal (i : ι) :
      Place.map (g : E →+* E) (show w.1.comap (g : E →+* E) = (g⁻¹ • w).1 from rfl)
        (Place.map (algebraMap K E) (g⁻¹ • w).2 (x i) *
          algebraMap E (g⁻¹ • w).1.Completion (ω i)) =
      Place.map (algebraMap K E) w.2 (x i) *
        ∑ k : ι, algebraMap E w.1.Completion (galCoeff ω g i k • ω k) := by
    rw [map_mul, Place.map_algebraMap, ← Place.map_comp_apply]
    have hcomp : (g : E →+* E).comp (algebraMap K E) = algebraMap K E := RingHom.ext g.commutes
    have hcongr : ∀ (f : K →+* E) (hf : w.1.comap f = v), f = algebraMap K E →
        Place.map f hf (x i) = Place.map (algebraMap K E) w.2 (x i) := by
      rintro _ _ rfl; rfl
    rw [hcongr _ _ hcomp]
    change Place.map (algebraMap K E) w.2 (x i) * algebraMap E w.1.Completion (g (ω i)) = _
    rw [gal_eq_sum_galCoeff ω g i, map_sum]
  simp_rw [hgal, mul_sum, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, Place.map_algebraMap, Algebra.smul_def, map_mul]
  ring

lemma continuous_localBasisEquiv_symm (ω : Module.Basis ι K E) (v : Place K) :
    Continuous (localBasisEquiv ω v).symm :=
  (localBasisEquiv ω v).symm.toLinearMap.continuous_of_finiteDimensional

end LocalBasis

end BadPlacesAndLocalCoords

section LocalAndGlobalToricHeight

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [Fintype ι]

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

lemma continuous_finset_sup'_real {X α : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => s.sup' hs (fun a => f a x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [sup'_singleton] using hf a (mem_singleton_self a)
  | cons a t hat hne ih =>
    simp only [sup'_cons hne]
    exact (hf a (mem_cons_self a t)).max (ih fun b hb => hf b (mem_cons_of_mem hb))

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

lemma localToricHeightLocal_mul_le (v : Place K)
    (tv uv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ) :
    localToricHeightLocal K E v (fun w => tv w * uv w) ≤
      localToricHeightLocal K E v tv * localToricHeightLocal K E v uv := by
  unfold localToricHeightLocal
  dsimp only
  set Mt := univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
    ‖(tv w : w.1.Completion)‖
  set Mu := univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
    ‖(uv w : w.1.Completion)‖
  have hMt0 : 0 ≤ Mt := by
    let w₀ : Place.Above (algebraMap K E) v := Classical.arbitrary _
    exact (norm_nonneg _).trans (le_sup' (fun w : Place.Above (algebraMap K E) v =>
      ‖(tv w : w.1.Completion)‖) (mem_univ w₀))
  have hsup :
      (univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
        ‖((tv w * uv w : w.1.Completionˣ) : w.1.Completion)‖) ≤ Mt * Mu := by
    refine sup'_le univ_nonempty _ fun w _ => ?_
    rw [Units.val_mul, norm_mul]
    exact mul_le_mul
      (le_sup' (fun z : Place.Above (algebraMap K E) v => ‖(tv z : z.1.Completion)‖) (mem_univ w))
      (le_sup' (fun z : Place.Above (algebraMap K E) v => ‖(uv z : z.1.Completion)‖) (mem_univ w))
      (norm_nonneg _) hMt0
  have hden :
      (∏ w : Place.Above (algebraMap K E) v,
        w.1.moduleCharacter ((tv w * uv w : w.1.Completionˣ) : w.1.Completion)) =
      (∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (tv w)) *
        ∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (uv w) := by
    simp_rw [Units.val_mul, map_mul]
    exact prod_mul_distrib
  have hden_pos :
      0 < (∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (tv w)) *
        ∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (uv w) :=
    mul_pos (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _)
      (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (uv w).ne_zero) _)
  rw [hden, ← mul_div_mul_comm]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  rw [← mul_pow]
  exact pow_le_pow_left₀
    (by
      let w₀ : Place.Above (algebraMap K E) v := Classical.arbitrary _
      exact (norm_nonneg _).trans (le_sup' (fun w : Place.Above (algebraMap K E) v =>
        ‖((tv w * uv w : w.1.Completionˣ) : w.1.Completion)‖) (mem_univ w₀)))
    hsup _

lemma localToricHeightLocal_eq_one_of_norm_eq_one (v : Place K)
    {tv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ}
    (h : ∀ w : Place.Above (algebraMap K E) v, ‖(tv w : w.1.Completion)‖ = 1) :
    localToricHeightLocal K E v tv = 1 := by
  unfold localToricHeightLocal
  simp [Place.moduleCharacter_def, h]

lemma localToricHeightLocal_mul_of_norm_eq_one (v : Place K)
    {tv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ}
    (h : ∀ w : Place.Above (algebraMap K E) v, ‖(tv w : w.1.Completion)‖ = 1)
    (uv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ) :
    localToricHeightLocal K E v (fun w => tv w * uv w) =
      localToricHeightLocal K E v uv := by
  apply le_antisymm
  · calc
      localToricHeightLocal K E v (fun w => tv w * uv w) ≤
          localToricHeightLocal K E v tv * localToricHeightLocal K E v uv :=
        localToricHeightLocal_mul_le v tv uv
      _ = localToricHeightLocal K E v uv := by
        rw [localToricHeightLocal_eq_one_of_norm_eq_one v h, one_mul]
  · calc
      localToricHeightLocal K E v uv =
          localToricHeightLocal K E v (fun w => (tv w)⁻¹ * (tv w * uv w)) := by
        have hfn : uv = fun w => (tv w)⁻¹ * (tv w * uv w) :=
          funext fun w => (inv_mul_cancel_left (tv w) (uv w)).symm
        exact congrArg (localToricHeightLocal K E v) hfn
      _ ≤ localToricHeightLocal K E v (fun w => (tv w)⁻¹) *
            localToricHeightLocal K E v (fun w => tv w * uv w) :=
        localToricHeightLocal_mul_le v (fun w => (tv w)⁻¹) (fun w => tv w * uv w)
      _ = localToricHeightLocal K E v (fun w => tv w * uv w) := by
        have hinv : ∀ w : Place.Above (algebraMap K E) v,
            ‖(((tv w)⁻¹ : w.1.Completionˣ) : w.1.Completion)‖ = 1 := by
          intro w
          rw [Units.val_inv_eq_inv_val, norm_inv, h w, inv_one]
        rw [localToricHeightLocal_eq_one_of_norm_eq_one v hinv, one_mul]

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

end LocalAndGlobalToricHeight

section NorthcottAndSummability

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
  refine summable_of_sum_le (c := (∑' b : β, f b) ^ Fintype.card α)
    (fun x => prod_nonneg fun a _ => hf0 (x a)) fun s => ?_
  let T : Finset β := s.biUnion fun x => univ.image x
  have hsT : s ⊆ Fintype.piFinset (fun _ : α => T) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro a
    exact mem_biUnion.mpr ⟨x, hx, mem_image_of_mem x (mem_univ a)⟩
  calc
    ∑ x ∈ s, ∏ a : α, f (x a) ≤
        ∑ x ∈ Fintype.piFinset (fun _ : α => T), ∏ a : α, f (x a) :=
      sum_le_sum_of_subset_of_nonneg hsT fun x _ _ => prod_nonneg fun a _ => hf0 (x a)
    _ = ∏ _ : α, ∑ b ∈ T, f b := (prod_univ_sum (fun _ : α => T) (fun _ b => f b)).symm
    _ ≤ ∏ _ : α, ∑' b : β, f b := by
      gcongr
      · exact fun _ _ => sum_nonneg fun b _ => hf0 b
      · exact hf.sum_le_tsum T fun b _ => hf0 b
    _ = (∑' b : β, f b) ^ Fintype.card α := by
      rw [prod_const, card_univ]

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

end NorthcottAndSummability

section WeilHeightAndCampanaPoints

attribute [local instance] Place.Above.algebra Place.Above.finite

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [Fintype ι]

lemma basis_univ_nonempty (ω : Module.Basis ι K E) : (univ : Finset ι).Nonempty := by
  have hpos : 0 < Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis ω]
    exact Module.finrank_pos
  have : Nonempty ι := Fintype.card_pos_iff.mp hpos
  exact Finset.univ_nonempty

lemma ultrametric_norm_sum_le {V α : Type*} [SeminormedAddCommGroup V] [IsUltrametricDist V]
    (s : Finset α) (f : α → V) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a ∈ s, ‖f a‖ ≤ C) :
    ‖∑ a ∈ s, f a‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a t hat ih =>
    rw [sum_insert hat]
    exact (IsUltrametricDist.norm_add_le_max (f a) (∑ b ∈ t, f b)).trans
      (max_le (hf a (mem_insert_self a t))
        (ih fun b hb => hf b (mem_insert_of_mem hb)))

/-- Local Weil coordinate height `H'_v` at a finite place `v : FinPlace K` with respect to the
`K`-basis `ω` (Streeter Definition 4.6). -/
def localWeilHeightLocal (ω : Module.Basis ι K E) (v : FinPlace K)
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) : ℝ :=
  ((univ.sup' (basis_univ_nonempty ω) fun i : ι =>
      ‖(localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion)) i‖) ^
    (Module.finrank K E * (Place.fin v).deg)) /
    ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w)

lemma localWeilHeightLocal_pos (ω : Module.Basis ι K E) (v : FinPlace K)
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    0 < localWeilHeightLocal ω v tv := by
  unfold localWeilHeightLocal
  have hval_ne : (fun w : Place.Above (algebraMap K E) (.fin v) =>
      (tv w : w.1.Completion)) ≠ 0 := by
    let w₀ : Place.Above (algebraMap K E) (.fin v) := Classical.arbitrary _
    intro h0
    exact (tv w₀).ne_zero (congrFun h0 w₀)
  have hcoord_ne : (localBasisEquiv ω (.fin v)).symm
      (fun w => (tv w : w.1.Completion)) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff (localBasisEquiv ω (.fin v)).symm).mpr hval_ne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hcoord_ne
  have hsup_pos : 0 < univ.sup' (basis_univ_nonempty ω) fun i : ι =>
      ‖(localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion)) i‖ :=
    (norm_pos_iff.mpr hi₀).trans_le
      (le_sup' (fun i : ι =>
        ‖(localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion)) i‖)
        (mem_univ i₀))
  exact div_pos (pow_pos hsup_pos _)
    (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _)

lemma continuous_localWeilHeightLocal (ω : Module.Basis ι K E) (v : FinPlace K) :
    Continuous (localWeilHeightLocal ω v) := by
  unfold localWeilHeightLocal
  have hval : Continuous (fun tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ =>
      (fun w => (tv w : w.1.Completion))) :=
    continuous_pi fun w => Units.continuous_val.comp (continuous_apply w)
  have hcoord : Continuous (fun tv :
      (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ =>
      (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion))) :=
    (continuous_localBasisEquiv_symm ω (.fin v)).comp hval
  refine Continuous.div ?_ ?_ ?_
  · exact (continuous_finset_sup'_real (basis_univ_nonempty ω) fun i _ =>
      continuous_norm.comp ((continuous_apply i).comp hcoord)).pow _
  · exact continuous_finsetProd _ fun w _ =>
      (Place.continuous_moduleCharacter w.1).comp (Units.continuous_val.comp (continuous_apply w))
  · intro tv
    exact (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _).ne'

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

/-- Submultiplicativity `H'_v(x · y) ≤ H'_v(x) H'_v(y)` outside `badBasisFinPlaces ω`
(Streeter Lemma 4.13). -/
lemma localWeilHeightLocal_mul_le (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v)
    (tv uv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    localWeilHeightLocal ω v (fun w => tv w * uv w) ≤
      localWeilHeightLocal ω v tv * localWeilHeightLocal ω v uv := by
  unfold localWeilHeightLocal
  dsimp only
  set xt := (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion))
  set xu := (localBasisEquiv ω (.fin v)).symm (fun w => (uv w : w.1.Completion))
  set Mt := univ.sup' (basis_univ_nonempty ω) fun i : ι => ‖xt i‖
  set Mu := univ.sup' (basis_univ_nonempty ω) fun i : ι => ‖xu i‖
  have hMt0 : 0 ≤ Mt := by
    obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
    exact (norm_nonneg _).trans (le_sup' (fun i : ι => ‖xt i‖) hi₀)
  have hMu0 : 0 ≤ Mu := by
    obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
    exact (norm_nonneg _).trans (le_sup' (fun i : ι => ‖xu i‖) hi₀)
  have hsup :
      (univ.sup' (basis_univ_nonempty ω) fun k : ι =>
        ‖(localBasisEquiv ω (.fin v)).symm
          (fun w => ((tv w * uv w : w.1.Completionˣ) : w.1.Completion)) k‖) ≤
      Mt * Mu := by
    refine sup'_le (basis_univ_nonempty ω) _ fun k _ => ?_
    have hmul := congrFun (localBasisEquiv_symm_mul ω (.fin v)
      (fun w => (tv w : w.1.Completion)) (fun w => (uv w : w.1.Completion))) k
    simp only [Units.val_mul]
    rw [hmul]
    refine ultrametric_norm_sum_le univ _ (mul_nonneg hMt0 hMu0) fun i _ => ?_
    refine ultrametric_norm_sum_le univ _ (mul_nonneg hMt0 hMu0) fun j _ => ?_
    rw [norm_mul, norm_mul, Place.norm_algebraMap, Place.abv_fin]
    calc
      v.abv (mulCoeff ω i j k) * ‖xt i‖ * ‖xu j‖ ≤ 1 * Mt * Mu := by
        have h1 : v.abv (mulCoeff ω i j k) * ‖xt i‖ ≤ 1 * Mt :=
          mul_le_mul (hv.1 i j k) (le_sup' (fun a : ι => ‖xt a‖) (mem_univ i))
            (norm_nonneg _) zero_le_one
        exact mul_le_mul h1 (le_sup' (fun a : ι => ‖xu a‖) (mem_univ j))
          (norm_nonneg _) (by linarith)
      _ = Mt * Mu := by ring
  have hden :
      (∏ w : Place.Above (algebraMap K E) (.fin v),
        w.1.moduleCharacter ((tv w * uv w : w.1.Completionˣ) : w.1.Completion)) =
      (∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w)) *
        ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (uv w) := by
    simp_rw [Units.val_mul, map_mul]
    exact prod_mul_distrib
  have hden_pos :
      0 < (∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w)) *
        ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (uv w) :=
    mul_pos (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _)
      (prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (uv w).ne_zero) _)
  rw [hden, ← mul_div_mul_comm]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  rw [← mul_pow]
  obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
  exact pow_le_pow_left₀
    ((norm_nonneg _).trans (le_sup' (fun k : ι =>
      ‖(localBasisEquiv ω (.fin v)).symm
        (fun w => ((tv w * uv w : w.1.Completionˣ) : w.1.Completion)) k‖) hi₀))
    hsup _

lemma localWeilHeightLocal_one (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v) :
    localWeilHeightLocal ω v 1 = 1 := by
  have hle : localWeilHeightLocal ω v 1 ≤ 1 := by
    unfold localWeilHeightLocal
    have hone : (fun w : Place.Above (algebraMap K E) (.fin v) =>
        (((1 : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) w :
          w.1.Completionˣ) : w.1.Completion)) = 1 := rfl
    rw [hone, localBasisEquiv_symm_one]
    have hden1 : (∏ w : Place.Above (algebraMap K E) (.fin v),
        w.1.moduleCharacter (((1 : (w : Place.Above (algebraMap K E) (.fin v)) →
          w.1.Completionˣ) w : w.1.Completionˣ) : w.1.Completion)) = 1 := by
      simp [Place.moduleCharacter_def]
    rw [hden1, div_one]
    refine pow_le_one₀ ?_ ?_
    · obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
      exact (norm_nonneg _).trans (le_sup' (fun i : ι =>
        ‖algebraMap K (Place.fin v).Completion (oneCoeff ω i)‖) hi₀)
    · refine sup'_le (basis_univ_nonempty ω) _ fun k _ => ?_
      rw [Place.norm_algebraMap, Place.abv_fin]
      exact hv.2.2 k
  have hpos := localWeilHeightLocal_pos ω v 1
  have hsq : localWeilHeightLocal ω v 1 ≤
      localWeilHeightLocal ω v 1 * localWeilHeightLocal ω v 1 := by
    have hmul := localWeilHeightLocal_mul_le ω v hv 1 1
    have h11 : (fun w : Place.Above (algebraMap K E) (.fin v) =>
        (1 : w.1.Completionˣ) * 1) = 1 := by ext; simp
    simpa only [Pi.one_apply, h11] using hmul
  have hge : 1 ≤ localWeilHeightLocal ω v 1 := (le_mul_iff_one_le_right hpos).mp hsq
  exact le_antisymm hle hge

lemma localWeilHeightLocal_prod_le (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v) {α : Type*} (s : Finset α)
    (f : α → (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    localWeilHeightLocal ω v (∏ a ∈ s, f a) ≤
      ∏ a ∈ s, localWeilHeightLocal ω v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localWeilHeightLocal_one ω v hv]
  | insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact (localWeilHeightLocal_mul_le ω v hv (f a) (∏ b ∈ t, f b)).trans
      (mul_le_mul_of_nonneg_left ih (localWeilHeightLocal_pos ω v (f a)).le)

/-- Local Galois action on `∏_{w ∣ v} E_wˣ`. -/
def localGaloisAct (v : Place K) (g : Gal(E/K))
    (tv : (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ) :
    (w : Place.Above (algebraMap K E) v) → w.1.Completionˣ :=
  fun w => Place.mapUnits (show w.1.comap (g : E →+* E) = (g⁻¹ • w).1 from rfl) (tv (g⁻¹ • w))

lemma localWeilHeightLocal_galois_le (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v) (g : Gal(E/K))
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    localWeilHeightLocal ω v (localGaloisAct (.fin v) g tv) ≤
      localWeilHeightLocal ω v tv := by
  unfold localWeilHeightLocal
  set xt := (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion))
  set Mt := univ.sup' (basis_univ_nonempty ω) fun i : ι => ‖xt i‖
  have hMt0 : 0 ≤ Mt := by
    obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
    exact (norm_nonneg _).trans (le_sup' (fun i : ι => ‖xt i‖) hi₀)
  have hsup :
      (univ.sup' (basis_univ_nonempty ω) fun k : ι =>
        ‖(localBasisEquiv ω (.fin v)).symm
          (fun w => (localGaloisAct (.fin v) g tv w : w.1.Completion)) k‖) ≤ Mt := by
    refine sup'_le (basis_univ_nonempty ω) _ fun k _ => ?_
    have hgal := congrFun (localBasisEquiv_symm_galois ω (.fin v) g
      (fun w => (tv w : w.1.Completion))) k
    change ‖(localBasisEquiv ω (.fin v)).symm
      (fun w => Place.map (g : E →+* E) _ ((tv (g⁻¹ • w) : (g⁻¹ • w).1.Completion))) k‖ ≤ Mt
    rw [hgal]
    refine ultrametric_norm_sum_le univ _ hMt0 fun i _ => ?_
    rw [norm_mul, Place.norm_algebraMap, Place.abv_fin]
    calc
      v.abv (galCoeff ω g i k) * ‖xt i‖ ≤ 1 * Mt :=
        mul_le_mul (hv.2.1 g i k) (le_sup' (fun a : ι => ‖xt a‖) (mem_univ i))
          (norm_nonneg _) zero_le_one
      _ = Mt := one_mul Mt
  have hden :
      (∏ w : Place.Above (algebraMap K E) (.fin v),
        w.1.moduleCharacter (localGaloisAct (.fin v) g tv w)) =
      ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w) := by
    refine Fintype.prod_equiv (MulAction.toPerm g⁻¹) _ _ fun w => ?_
    rw [Place.moduleCharacter_def, Place.moduleCharacter_def]
    have hnorm : ‖(localGaloisAct (.fin v) g tv w : w.1.Completion)‖ =
        ‖(tv (g⁻¹ • w) : (g⁻¹ • w).1.Completion)‖ :=
      Place.norm_mapUnits _ (tv (g⁻¹ • w))
    rw [hnorm]
    congr 1
    change w.1.deg = (g⁻¹ • w.1).deg
    exact (Place.deg_smul g⁻¹ w.1).symm
  have hden_pos : 0 < ∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w) :=
    prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (tv w).ne_zero) _
  rw [hden]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
  exact pow_le_pow_left₀
    ((norm_nonneg _).trans (le_sup' (fun k : ι =>
      ‖(localBasisEquiv ω (.fin v)).symm
        (fun w => (localGaloisAct (.fin v) g tv w : w.1.Completion)) k‖) hi₀))
    hsup _

/-- Lower bound `1 ≤ H'_v(tv)` for all `v ∉ badBasisFinPlaces ω` (Streeter Remark 4.7). -/
lemma one_le_localWeilHeightLocal [IsGalois K E] (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v)
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    1 ≤ localWeilHeightLocal ω v tv := by
  let Nv : (Place.fin v).Completionˣ :=
    ∏ z : Place.Above (algebraMap K E) (.fin v), Place.normMap z.2 (tv z)
  have hprod : (∏ g : Gal(E/K), localGaloisAct (.fin v) g tv) =
      fun w => Place.mapUnits w.2 Nv * 1 := by
    funext w
    rw [Finset.prod_apply, mul_one]
    exact (Place.mapUnits_prod_normMap w tv).symm
  have h1 : 1 ≤ localWeilHeightLocal ω v tv ^ Fintype.card Gal(E/K) := by
    calc
      (1 : ℝ) = localWeilHeightLocal ω v 1 := (localWeilHeightLocal_one ω v hv).symm
      _ = localWeilHeightLocal ω v (fun w => Place.mapUnits w.2 Nv * 1) :=
        (localWeilHeightLocal_scale ω v Nv 1).symm
      _ = localWeilHeightLocal ω v (∏ g : Gal(E/K), localGaloisAct (.fin v) g tv) := by
        rw [hprod]
      _ ≤ ∏ g : Gal(E/K), localWeilHeightLocal ω v (localGaloisAct (.fin v) g tv) :=
        localWeilHeightLocal_prod_le ω v hv univ _
      _ ≤ ∏ _ : Gal(E/K), localWeilHeightLocal ω v tv := by
        gcongr with g _
        · exact fun u _ => (localWeilHeightLocal_pos ω v _).le
        · exact localWeilHeightLocal_galois_le ω v hv g tv
      _ = localWeilHeightLocal ω v tv ^ Fintype.card Gal(E/K) := by
        rw [prod_const, card_univ]
  by_contra! hlt
  exact (not_lt_of_ge h1)
    (pow_lt_one₀ (localWeilHeightLocal_pos ω v tv).le hlt Fintype.card_ne_zero)

lemma localWeilHeightLocal_inv_eq_one [IsGalois K E] (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v)
    {tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ}
    (ht : localWeilHeightLocal ω v tv = 1) :
    localWeilHeightLocal ω v tv⁻¹ = 1 := by
  let Nv : (Place.fin v).Completionˣ :=
    ∏ z : Place.Above (algebraMap K E) (.fin v), Place.normMap z.2 (tv z)
  have hinv : (fun w => Place.mapUnits w.2 Nv * (tv w)⁻¹) =
      ∏ g ∈ univ.erase (1 : Gal(E/K)), localGaloisAct (.fin v) g tv := by
    funext w
    rw [Finset.prod_apply]
    apply mul_left_cancel (a := tv w)
    rw [← mul_assoc, mul_comm (tv w), mul_inv_cancel_right]
    have h1 : localGaloisAct (.fin v) (1 : Gal(E/K)) tv w = tv w := by
      have hid : ((1 : Gal(E/K)) : E →+* E) = RingHom.id E := by ext; rfl
      have hw1 : (1 : Gal(E/K))⁻¹ • w = w := by simp
      have haux : ∀ (u : Place.Above (algebraMap K E) (.fin v)) (hu : w = u)
          (f : E →+* E) (hf : RingHom.id E = f) (hc : w.1.comap f = u.1),
          Place.mapUnits hc (tv u) = tv w := by
        rintro _ rfl _ rfl hc
        exact Place.mapUnits_id w.1 (tv w)
      exact haux ((1 : Gal(E/K))⁻¹ • w) hw1.symm _ hid.symm _
    conv_rhs => rw [← h1]
    rw [mul_prod_erase univ (fun g : Gal(E/K) => localGaloisAct (.fin v) g tv w) (mem_univ 1)]
    exact Place.mapUnits_prod_normMap w tv
  apply le_antisymm _ (one_le_localWeilHeightLocal ω v hv tv⁻¹)
  calc
    localWeilHeightLocal ω v tv⁻¹ =
        localWeilHeightLocal ω v (fun w => Place.mapUnits w.2 Nv * (tv w)⁻¹) :=
      (localWeilHeightLocal_scale ω v Nv tv⁻¹).symm
    _ = localWeilHeightLocal ω v
          (∏ g ∈ univ.erase (1 : Gal(E/K)), localGaloisAct (.fin v) g tv) := by
      rw [hinv]
    _ ≤ ∏ g ∈ univ.erase (1 : Gal(E/K)),
          localWeilHeightLocal ω v (localGaloisAct (.fin v) g tv) :=
      localWeilHeightLocal_prod_le ω v hv _ _
    _ ≤ ∏ _ ∈ univ.erase (1 : Gal(E/K)), (1 : ℝ) := by
      gcongr with g _
      · exact fun u _ => (localWeilHeightLocal_pos ω v _).le
      · exact (localWeilHeightLocal_galois_le ω v hv g tv).trans ht.le
    _ = 1 := prod_const_one

/-- `H'_v` is invariant under elements of its level-`1` set `{tv | H'_v(tv) = 1}`
(Streeter Lemma 4.14 & Corollary 4.15). -/
lemma localWeilHeightLocal_mul_of_eq_one [IsGalois K E] (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v)
    {tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ}
    (ht : localWeilHeightLocal ω v tv = 1)
    (uv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    localWeilHeightLocal ω v (fun w => tv w * uv w) =
      localWeilHeightLocal ω v uv := by
  apply le_antisymm
  · calc
      localWeilHeightLocal ω v (fun w => tv w * uv w) ≤
          localWeilHeightLocal ω v tv * localWeilHeightLocal ω v uv :=
        localWeilHeightLocal_mul_le ω v hv tv uv
      _ = localWeilHeightLocal ω v uv := by rw [ht, one_mul]
  · calc
      localWeilHeightLocal ω v uv =
          localWeilHeightLocal ω v (fun w => (tv w)⁻¹ * (tv w * uv w)) := by
        have hfn : uv = fun w => (tv w)⁻¹ * (tv w * uv w) :=
          funext fun w => (inv_mul_cancel_left (tv w) (uv w)).symm
        exact congrArg (localWeilHeightLocal ω v) hfn
      _ ≤ localWeilHeightLocal ω v tv⁻¹ *
            localWeilHeightLocal ω v (fun w => tv w * uv w) :=
        localWeilHeightLocal_mul_le ω v hv tv⁻¹ (fun w => tv w * uv w)
      _ = localWeilHeightLocal ω v (fun w => tv w * uv w) := by
        rw [localWeilHeightLocal_inv_eq_one ω v hv ht, one_mul]

/-- Every value of `H'_v(tv)` is an integral power `(v.asIdeal.absNorm : ℝ) ^ n` (`n : ℤ`). -/
lemma exists_int_localWeilHeightLocal_eq_zpow (ω : Module.Basis ι K E) (v : FinPlace K)
    (tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ) :
    ∃ n : ℤ, localWeilHeightLocal ω v tv = (v.asIdeal.absNorm : ℝ) ^ n := by
  set x := (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion))
  obtain ⟨i₀, _, hmax⟩ := univ.exists_mem_eq_sup' (basis_univ_nonempty ω) (fun i : ι => ‖x i‖)
  have hx_pos : 0 < ‖x i₀‖ := by
    rw [← hmax]
    have hval_ne : (fun w : Place.Above (algebraMap K E) (.fin v) =>
        (tv w : w.1.Completion)) ≠ 0 := by
      let w₀ : Place.Above (algebraMap K E) (.fin v) := Classical.arbitrary _
      intro h0
      exact (tv w₀).ne_zero (congrFun h0 w₀)
    have hcoord_ne : x ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff (localBasisEquiv ω (.fin v)).symm).mpr hval_ne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hcoord_ne
    exact (norm_pos_iff.mpr hj).trans_le (le_sup' (fun i : ι => ‖x i‖) (mem_univ j))
  let u₀ : (Place.fin v).Completionˣ := Units.mk0 (x i₀) (norm_pos_iff.mp hx_pos)
  let Nv : (Place.fin v).Completionˣ :=
    ∏ w : Place.Above (algebraMap K E) (.fin v), Place.normMap w.2 (tv w)
  have hnum :
      (univ.sup' (basis_univ_nonempty ω) fun i : ι => ‖x i‖) ^
        (Module.finrank K E * (Place.fin v).deg) =
      (v.asIdeal.absNorm : ℝ) ^ (-(Module.finrank K E : ℤ) * v.ord u₀) := by
    rw [hmax, Place.deg_fin, mul_comm (Module.finrank K E), pow_mul]
    have hu : ‖(u₀ : (Place.fin v).Completion)‖ ^ v.deg =
        (v.asIdeal.absNorm : ℝ) ^ (-v.ord u₀) := v.norm_pow_deg u₀
    change (‖(u₀ : (Place.fin v).Completion)‖ ^ v.deg) ^ Module.finrank K E = _
    rw [hu, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  have hden :
      (∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w)) =
      (v.asIdeal.absNorm : ℝ) ^ (-v.ord Nv) := by
    have hNv : ‖(Nv : (Place.fin v).Completion)‖ ^ v.deg =
        (v.asIdeal.absNorm : ℝ) ^ (-v.ord Nv) := v.norm_pow_deg Nv
    rw [← hNv]
    dsimp only [Nv]
    rw [Units.coe_prod, norm_prod, ← prod_pow]
    refine prod_congr rfl fun w _ => ?_
    rw [Place.moduleCharacter_def, Place.norm_normMap, ← pow_mul, mul_comm,
      ← Place.deg_fin, ← Place.deg_eq w.2]
  have hq_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
    rw [← v.step_pow_deg]
    exact pow_pos v.step_pos v.deg
  refine ⟨v.ord Nv - (Module.finrank K E : ℤ) * v.ord u₀, ?_⟩
  unfold localWeilHeightLocal
  change ((univ.sup' (basis_univ_nonempty ω) fun i : ι => ‖x i‖) ^
    (Module.finrank K E * (Place.fin v).deg)) /
    (∏ w : Place.Above (algebraMap K E) (.fin v), w.1.moduleCharacter (tv w)) = _
  rw [hnum, hden, ← zpow_sub₀ hq_pos.ne']
  congr 1
  ring

lemma one_lt_absNorm_real (v : FinPlace K) : 1 < (v.asIdeal.absNorm : ℝ) := by
  rw [← v.step_pow_deg]
  exact one_lt_pow₀ v.one_lt_step v.deg_pos.ne'

/-- Openness of the local Weil level-`1` set `{tv | H'_v(tv) = 1}` for `v ∉ badBasisFinPlaces ω`
(Streeter Lemma 4.16). -/
lemma isOpen_weilLevelSet [IsGalois K E] (ω : Module.Basis ι K E) (v : FinPlace K)
    (hv : IsGoodBasisPlace ω v) :
    IsOpen {tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ |
      localWeilHeightLocal ω v tv = 1} := by
  have heq : {tv | localWeilHeightLocal ω v tv = 1} =
      {tv | localWeilHeightLocal ω v tv < (v.asIdeal.absNorm : ℝ)} := by
    ext tv
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [h]
      exact one_lt_absNorm_real v
    · intro hlt
      obtain ⟨n, hn⟩ := exists_int_localWeilHeightLocal_eq_zpow ω v tv
      have hge := one_le_localWeilHeightLocal ω v hv tv
      rw [hn] at hge hlt ⊢
      have hq1 := one_lt_absNorm_real v
      have hn0 : 0 ≤ n := by
        rw [← zpow_zero (v.asIdeal.absNorm : ℝ)] at hge
        exact (zpow_le_zpow_iff_right₀ hq1).mp hge
      have hn1 : n < 1 := by
        conv_rhs at hlt => rw [← zpow_one (v.asIdeal.absNorm : ℝ)]
        exact (zpow_lt_zpow_iff_right₀ hq1).mp hlt
      have hnz : n = 0 := by omega
      rw [hnz, zpow_zero]
  rw [heq]
  exact isOpen_Iio.preimage (continuous_localWeilHeightLocal ω v)

/-- Cofinite agreement `H'_v = H_v` outside a finite set of places (Streeter Lemma 4.8). -/
lemma eventually_localWeilHeightLocal_eq_toric [IsGalois K E] (ω : Module.Basis ι K E) :
    ∀ᶠ v : FinPlace K in cofinite,
      ∀ tv : (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ,
        localWeilHeightLocal ω v tv = localToricHeightLocal K E (.fin v) tv := by
  have hω : ∀ᶠ v : FinPlace K in cofinite,
      ∀ (i : ι) (w : Place.Above (algebraMap K E) (.fin v)), w.1.abv (ω i) ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    exact Place.eventually_iff_fin.mp
      (Place.eventually_above (algebraMap K E) (Place.eventually_le_one (ω i)))
  have hdual : ∀ᶠ v : FinPlace K in cofinite,
      ∀ (i : ι) (w : Place.Above (algebraMap K E) (.fin v)), w.1.abv (ω.traceDual i) ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    exact Place.eventually_iff_fin.mp
      (Place.eventually_above (algebraMap K E) (Place.eventually_le_one (ω.traceDual i)))
  filter_upwards [hω, hdual] with v hv1 hv2 tv
  unfold localWeilHeightLocal localToricHeightLocal
  congr 2
  set x := (localBasisEquiv ω (.fin v)).symm (fun w => (tv w : w.1.Completion))
  have hy : (fun w : Place.Above (algebraMap K E) (.fin v) => (tv w : w.1.Completion)) =
      localBasisEquiv ω (.fin v) x := (LinearEquiv.apply_symm_apply _ _).symm
  have hMx0 : 0 ≤ univ.sup' (basis_univ_nonempty ω) (fun i : ι => ‖x i‖) := by
    obtain ⟨i₀, hi₀⟩ := basis_univ_nonempty ω
    exact (norm_nonneg _).trans (le_sup' (fun i : ι => ‖x i‖) hi₀)
  have hMt0 : 0 ≤ univ.sup' univ_nonempty
      (fun w : Place.Above (algebraMap K E) (.fin v) => ‖(tv w : w.1.Completion)‖) := by
    let w₀ : Place.Above (algebraMap K E) (.fin v) := Classical.arbitrary _
    exact (norm_nonneg _).trans
      (le_sup' (fun w : Place.Above (algebraMap K E) (.fin v) => ‖(tv w : w.1.Completion)‖)
        (mem_univ w₀))
  apply le_antisymm
  · refine sup'_le (basis_univ_nonempty ω) _ fun i _ => ?_
    have hx_eq : x i = localReprBasis ω (.fin v) (fun w => (tv w : w.1.Completion)) i :=
      congrFun (localBasisEquiv_symm_eq ω (.fin v) _) i
    rw [hx_eq]
    change ‖∑ w : Place.Above (algebraMap K E) (.fin v),
      Algebra.trace (Place.fin v).Completion w.1.Completion
        (algebraMap E w.1.Completion (ω.traceDual i) * (tv w : w.1.Completion))‖ ≤ _
    refine ultrametric_norm_sum_le univ _ hMt0 fun w _ => ?_
    have hw_not_inf : ¬ w.1.IsInf := by
      rw [← Place.isInf_comap (algebraMap K E) w.1, w.2]
      exact Place.not_isInf_fin v
    have : IsUltrametricDist w.1.Completion := w.1.isUltrametricDist hw_not_inf
    have : IsGalois (Place.fin v).Completion w.1.Completion :=
      Place.mapAlgebra_isGalois w.2
    set z : w.1.Completion :=
      algebraMap E w.1.Completion (ω.traceDual i) * (tv w : w.1.Completion)
    have htr_norm :
        ‖Algebra.trace (Place.fin v).Completion w.1.Completion z‖ ≤ ‖z‖ := by
      rw [← Place.norm_map (algebraMap K E) w.2
        (Algebra.trace (Place.fin v).Completion w.1.Completion z)]
      change ‖algebraMap (Place.fin v).Completion w.1.Completion
        (Algebra.trace (Place.fin v).Completion w.1.Completion z)‖ ≤ ‖z‖
      rw [trace_eq_sum_automorphisms]
      refine ultrametric_norm_sum_le univ _ (norm_nonneg z) fun σ _ => ?_
      obtain ⟨g, rfl⟩ := (Place.stabilizerEquiv w.2).surjective σ
      change ‖Place.stabilizerEquiv w.2 g z‖ ≤ ‖z‖
      rw [Place.stabilizerEquiv_apply, Place.norm_map]
    refine htr_norm.trans ?_
    dsimp only [z]
    rw [norm_mul, Place.norm_algebraMap]
    calc
      w.1.abv (ω.traceDual i) * ‖(tv w : w.1.Completion)‖ ≤
          1 * univ.sup' univ_nonempty
            (fun u : Place.Above (algebraMap K E) (.fin v) => ‖(tv u : u.1.Completion)‖) :=
        mul_le_mul (hv2 i w)
          (le_sup' (fun u : Place.Above (algebraMap K E) (.fin v) => ‖(tv u : u.1.Completion)‖)
            (mem_univ w))
          (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · refine sup'_le univ_nonempty _ fun w _ => ?_
    have hw_not_inf : ¬ w.1.IsInf := by
      rw [← Place.isInf_comap (algebraMap K E) w.1, w.2]
      exact Place.not_isInf_fin v
    have : IsUltrametricDist w.1.Completion := w.1.isUltrametricDist hw_not_inf
    have htv_eq : (tv w : w.1.Completion) = localBasisEquiv ω (.fin v) x w :=
      congrFun hy w
    rw [htv_eq, localBasisEquiv_apply]
    refine ultrametric_norm_sum_le univ _ hMx0 fun i _ => ?_
    rw [norm_mul, Place.norm_map, Place.norm_algebraMap]
    calc
      ‖x i‖ * w.1.abv (ω i) ≤
          (univ.sup' (basis_univ_nonempty ω) fun j : ι => ‖x j‖) * 1 :=
        mul_le_mul (le_sup' (fun j : ι => ‖x j‖) (mem_univ i)) (hv1 i w)
          (w.1.abv.nonneg _) hMx0
      _ = _ := mul_one _

/-- Local weak Campana indicator `φ_{m, v}` on `Idele E` (Streeter Definition 4.10). -/
def localCampanaIndicator (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (v : Place K) (t : Idele E) : ℝ :=
  if v ∈ S then 1
  else match v with
    | .inf _ => 1
    | .fin v₀ =>
      let h := localWeilHeightLocal ω v₀ (fun w => t w.1)
      if h = 1 ∨ (v₀.asIdeal.absNorm : ℝ) ^ m ≤ h then 1 else 0

lemma eventually_localCampanaIndicator_eq_one [IsGalois K E] (ω : Module.Basis ι K E)
    (m : ℕ) (S : Set (Place K)) (t : Idele E) :
    ∀ᶠ v : Place K in cofinite, localCampanaIndicator ω m S v t = 1 := by
  have heq : ∀ᶠ v : Place K in cofinite,
      ∀ w : Place.Above (algebraMap K E) v, ‖(t w.1 : w.1.Completion)‖ = 1 :=
    Place.eventually_above (algebraMap K E) t.eventually_norm_eq
  have hwt : ∀ᶠ v : Place K in cofinite,
      ∀ v₀ : FinPlace K, v = .fin v₀ →
        localWeilHeightLocal ω v₀ (fun w => t w.1) =
          localToricHeightLocal K E (.fin v₀) (fun w => t w.1) := by
    rw [Place.eventually_iff_fin]
    filter_upwards [eventually_localWeilHeightLocal_eq_toric ω] with v₀ hv₀ v₁ hv₁
    cases Place.fin.inj hv₁
    exact hv₀ (fun w => t w.1)
  filter_upwards [heq, hwt] with v hv1 hv2
  unfold localCampanaIndicator
  split_ifs with hvS
  · rfl
  · cases v with
    | inf _ => rfl
    | fin v₀ =>
      dsimp only
      rw [hv2 v₀ rfl, localToricHeightLocal_eq_one_of_norm_eq_one (.fin v₀) hv1]
      simp

/-- Global weak Campana indicator `φ_m(t) = ∏_v φ_{m, v}(t)` on `Idele E`
(Streeter Definition 4.10). -/
def globalCampanaIndicator (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (t : Idele E) : ℝ :=
  ∏ᶠ v : Place K, localCampanaIndicator ω m S v t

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

lemma globalCampanaIndicator_diag_eq [IsGalois K E] (ω : Module.Basis ι K E)
    (m : ℕ) (S : Set (Place K)) (α : Eˣ) :
    globalCampanaIndicator ω m S (Idele.diag α) =
      if IsWeakCampanaTorusPoint ω m S (QuotientGroup.mk α) then 1 else 0 := by
  split_ifs with hcamp
  · unfold globalCampanaIndicator
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    unfold localCampanaIndicator
    split_ifs with hvS
    · rfl
    · cases v with
      | inf _ => rfl
      | fin v₀ =>
        dsimp only
        exact ite_eq_left (hcamp v₀ hvS)
  · unfold IsWeakCampanaTorusPoint at hcamp
    change ¬ (∀ v : FinPlace K, Place.fin v ∉ S → _) at hcamp
    push Not at hcamp
    obtain ⟨v₀, hv₀S, hv₀⟩ := hcamp
    unfold globalCampanaIndicator
    refine finprod_eq_zero (fun v => localCampanaIndicator ω m S v (Idele.diag α)) (.fin v₀) ?_ ?_
    · unfold localCampanaIndicator
      rw [ite_eq_right hv₀S]
      dsimp only
      exact ite_eq_right (not_or.mpr ⟨hv₀.1, not_le.mpr hv₀.2⟩)
    · exact eventually_cofinite.mp
        (eventually_localCampanaIndicator_eq_one ω m S (Idele.diag α))

/-- Counting function `N((ℙ^{d-1}_K, Δ_m^ω), H_ω, B, S)` of weak Campana `𝒪_{K, S}`-points
of Batyrev–Tschinkel anticanonical toric height `projToricHeight ω` at most `B`
(Moerman, `arXiv:2512.07654v3`, §9.5 Theorem 9.1; cf. Streeter Theorem 1.1 under the local height
formula of Definitions 2.13 and 4.5). -/
def weakCampanaCount [IsGalois K E] (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (B : ℝ) : ℕ :=
  ((finite_projToricHeight_le ω B).toFinset.filter (IsWeakCampanaPoint ω m S)).card

end WeilHeightAndCampanaPoints

section RatIntegralBasisBridge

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

lemma ratBasisOfIntBasis_repr_coe (ωℤ : Module.Basis ι ℤ (𝓞 E)) (α : 𝓞 E) (k : ι) :
    (ratBasisOfIntBasis ωℤ).repr (α : E) k = (ωℤ.repr α k : ℚ) := by
  have heval : evalBasis (ratBasisOfIntBasis ωℤ) (fun j : ι => (ωℤ.repr α j : ℚ)) = (α : E) := by
    rw [evalBasis_apply]
    simp_rw [ratBasisOfIntBasis_apply, Algebra.smul_def, map_intCast]
    have hsum := congrArg (fun β : 𝓞 E => (β : E)) (ωℤ.sum_repr α)
    push_cast at hsum
    simpa [zsmul_eq_mul] using hsum
  have hsymm := congrArg (fun β : E => (evalBasis (ratBasisOfIntBasis ωℤ)).symm β k) heval
  simpa only [LinearEquiv.symm_apply_apply, evalBasis_symm_apply] using hsymm.symm

lemma rat_finPlace_abv_intCast_le_one (v : FinPlace ℚ) (z : ℤ) :
    v.abv (z : ℚ) ≤ 1 := by
  have heq : (z : ℚ) = ((z : 𝓞 ℚ) : ℚ) := by simp
  rw [heq]
  exact v.abv_le_one (z : 𝓞 ℚ)

/-- Every `ℤ`-basis `ωℤ` of `𝓞 E` has empty finite exceptional model set `badBasisFinPlaces = ∅`
(Streeter Note 1.2 & Remark 4.4). -/
theorem badBasisFinPlaces_ratBasisOfIntBasis (ωℤ : Module.Basis ι ℤ (𝓞 E)) :
    badBasisFinPlaces (ratBasisOfIntBasis ωℤ) = ∅ := by
  ext v
  simp only [mem_badBasisFinPlaces, Finset.notMem_empty, iff_false, not_not]
  refine ⟨fun i j k => ?_, fun g i k => ?_, fun k => ?_⟩
  · unfold mulCoeff
    rw [ratBasisOfIntBasis_apply, ratBasisOfIntBasis_apply]
    have hmul : (((ωℤ i * ωℤ j : 𝓞 E) : E)) = ((ωℤ i : 𝓞 E) : E) * ((ωℤ j : 𝓞 E) : E) := rfl
    rw [← hmul, ratBasisOfIntBasis_repr_coe]
    exact rat_finPlace_abv_intCast_le_one v _
  · unfold galCoeff
    rw [ratBasisOfIntBasis_apply]
    let β : 𝓞 E := ⟨g ((ωℤ i : 𝓞 E) : E), (RingOfIntegers.isIntegral_coe (ωℤ i)).map g⟩
    have hβ : (β : E) = g ((ωℤ i : 𝓞 E) : E) := rfl
    rw [← hβ, ratBasisOfIntBasis_repr_coe]
    exact rat_finPlace_abv_intCast_le_one v _
  · unfold oneCoeff
    have h1 : (((1 : 𝓞 E) : E)) = (1 : E) := rfl
    rw [← h1, ratBasisOfIntBasis_repr_coe]
    exact rat_finPlace_abv_intCast_le_one v _

theorem badBasisPlaces_ratBasisOfIntBasis (ωℤ : Module.Basis ι ℤ (𝓞 E)) :
    badBasisPlaces (ratBasisOfIntBasis ωℤ) = {v : Place ℚ | v.IsInf} := by
  simp [badBasisPlaces, badBasisFinPlaces_ratBasisOfIntBasis]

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

@[simp]
lemma intNormForm_neg (ωℤ : Module.Basis ι ℤ (𝓞 E)) (x : ι → ℤ) :
    intNormForm ωℤ (-x) = (-1 : ℤ) ^ Module.finrank ℚ E * intNormForm ωℤ x := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [coe_intNormForm, coe_intNormForm]
  have hneg : (fun i : ι => (((-x) i : ℤ) : ℚ)) = (-1 : ℚ) • (fun i : ι => (x i : ℚ)) := by
    ext i; simp
  rw [hneg, normForm_smul]

@[simp]
lemma natAbs_intNormForm_neg (ωℤ : Module.Basis ι ℤ (𝓞 E)) (x : ι → ℤ) :
    (intNormForm ωℤ (-x)).natAbs = (intNormForm ωℤ x).natAbs := by
  rw [intNormForm_neg, Int.natAbs_mul, Int.natAbs_pow]
  simp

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

lemma IsPrimIntVec.neg {x : ι → ℤ} (hx : IsPrimIntVec x) : IsPrimIntVec (-x) := by
  unfold IsPrimIntVec at hx ⊢
  simpa using hx

lemma IsPrimIntVec.ne_neg {x : ι → ℤ} (hx : IsPrimIntVec x) : x ≠ -x := by
  intro h
  apply hx.ne_zero
  ext i
  have hi : x i = -x i := congrFun h i
  change x i = 0
  omega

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

/-- Exact `2`-to-`1` identity (`±x`) between primitive integer vectors of bounded
Batyrev–Tschinkel anticanonical toric height with `m`-full norm and weak Campana `ℤ`-points on
`(ℙ^{d-1}_ℚ, Δ_m^ω)`. -/
theorem primPowerfulNormCount_eq_two_mul_weakCampanaCount [IsGalois ℚ E]
    (ωℤ : Module.Basis ι ℤ (𝓞 E)) (m : ℕ) (B : ℝ) :
    primPowerfulNormCount ωℤ m B =
      2 * weakCampanaCount (ratBasisOfIntBasis ωℤ) m {v : Place ℚ | v.IsInf} B := by
  classical
  let ωℚ := ratBasisOfIntBasis ωℤ
  let Sproj := (finite_projToricHeight_le ωℚ B).toFinset.filter
    (IsWeakCampanaPoint ωℚ m {v : Place ℚ | v.IsInf})
  let rep (P : ProjPoint ℚ ι) : ι → ℤ := (exists_primIntVec_primToProj_eq P).choose
  have hrep_prim (P : ProjPoint ℚ ι) : IsPrimIntVec (rep P) :=
    (exists_primIntVec_primToProj_eq P).choose_spec.choose
  have hrep_eq (P : ProjPoint ℚ ι) : primToProj (hrep_prim P) = P :=
    (exists_primIntVec_primToProj_eq P).choose_spec.choose_spec
  have hfin_eq : (finite_primPowerfulNormSet ωℤ m B).toFinset =
      Sproj.biUnion (fun P => ({rep P, -rep P} : Finset (ι → ℤ))) := by
    ext x
    rw [Set.Finite.mem_toFinset, mem_biUnion]
    constructor
    · rintro ⟨hx, hB, hfull⟩
      let P := primToProj hx
      have hP_mem : P ∈ Sproj :=
        mem_filter.mpr ⟨(finite_projToricHeight_le ωℚ B).mem_toFinset.mpr hB,
          (isWeakCampanaPoint_primToProj_iff ωℤ m hx).mpr hfull⟩
      rcases (primToProj_eq_iff hx (hrep_prim P)).mp (hrep_eq P).symm with hxeq | hxeq
      · exact ⟨P, hP_mem, by simp [hxeq]⟩
      · exact ⟨P, hP_mem, by simp [hxeq]⟩
    · rintro ⟨P, hP_mem, hx_pair⟩
      obtain ⟨hPB, hPcamp⟩ := mem_filter.mp hP_mem
      have hB : projToricHeight ωℚ P ≤ B :=
        (finite_projToricHeight_le ωℚ B).mem_toFinset.mp hPB
      have hfull_rep : Campana.Full m (intNormForm ωℤ (rep P)).natAbs := by
        have hc : IsWeakCampanaPoint ωℚ m {v : Place ℚ | v.IsInf} (primToProj (hrep_prim P)) := by
          rwa [hrep_eq P]
        exact (isWeakCampanaPoint_primToProj_iff ωℤ m (hrep_prim P)).mp hc
      simp only [mem_insert, mem_singleton] at hx_pair
      rcases hx_pair with rfl | rfl
      · exact ⟨hrep_prim P, by rwa [hrep_eq P], hfull_rep⟩
      · refine ⟨(hrep_prim P).neg, ?_, ?_⟩
        · have heq_neg : primToProj (hrep_prim P).neg = P :=
            ((primToProj_eq_iff (hrep_prim P).neg (hrep_prim P)).mpr (.inr rfl)).trans (hrep_eq P)
          rwa [heq_neg]
        · rwa [natAbs_intNormForm_neg]
  unfold primPowerfulNormCount weakCampanaCount
  change (finite_primPowerfulNormSet ωℤ m B).toFinset.card = 2 * Sproj.card
  rw [hfin_eq, card_biUnion]
  · have hpair (P : ProjPoint ℚ ι) : ({rep P, -rep P} : Finset (ι → ℤ)).card = 2 :=
      card_pair (hrep_prim P).ne_neg
    simp_rw [hpair, sum_const, smul_eq_mul, mul_comm]
  · intro P₁ _ P₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    have h1 : primToProj (hrep_prim P₁) = P₁ := hrep_eq P₁
    have h2 : primToProj (hrep_prim P₂) = P₂ := hrep_eq P₂
    simp only [mem_insert, mem_singleton] at hx₁ hx₂
    have hrel : rep P₁ = rep P₂ ∨ rep P₁ = -rep P₂ := by
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · exact .inl h
      · exact .inr h
      · exact .inr (by ext i; have hi := congrFun h i; dsimp at hi ⊢; omega)
      · exact .inl (neg_injective h)
    rw [← h1, ← h2]
    exact (primToProj_eq_iff (hrep_prim P₁) (hrep_prim P₂)).mpr hrel

end RatIntegralBasisBridge

section AnticanonicalWeilHeightComparison

attribute [local instance] Place.Above.algebra Place.Above.finite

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

private lemma abvMax_eq_sup' {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (hi : (univ : Finset ι).Nonempty) (v : Place K) (x : ι → K) :
    v.abvMax x = univ.sup' hi (fun i : ι => v.abv (x i)) := by
  apply le_antisymm
  · refine v.abvMax_le ?_ fun i => le_sup' (fun j : ι => v.abv (x j)) (mem_univ i)
    obtain ⟨i₀, hi₀⟩ := hi
    exact (v.abv.nonneg _).trans (le_sup' (fun j : ι => v.abv (x j)) hi₀)
  · exact sup'_le hi _ fun i _ => v.le_abvMax (Set.finite_range x) i

/-- Two-sided bounded-ratio equivalence on `ℙ^{d-1}(K)` between `projToricHeight ω` and the
projective Weil anticanonical height `projWeilAnticanonicalHeight`, certifying that
`projToricHeight ω` is an anticanonical height associated to `-K_{ℙ^{d-1}}`. -/
theorem exists_projToricHeight_asymp_projWeilAnticanonicalHeight
    {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] [Fintype ι] (ω : Module.Basis ι K E) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ P : ProjPoint K ι,
        C₁ * projWeilAnticanonicalHeight P ≤ projToricHeight ω P ∧
        projToricHeight ω P ≤ C₂ * projWeilAnticanonicalHeight P := by
  classical
  have hi_ne : (univ : Finset ι).Nonempty := basis_univ_nonempty ω
  have hd_eq : Module.finrank K E = Fintype.card ι := Module.finrank_eq_card_basis ω
  let S_fin_bad : Finset (FinPlace K) :=
    (Filter.eventually_cofinite.mp (eventually_localWeilHeightLocal_eq_toric ω)).toFinset
  let S_bad : Finset (Place K) :=
    Place.finite_isInf.toFinset ∪ S_fin_bad.image Place.fin
  let b_up (v : Place K) : ℝ :=
    max 1 (univ.sup' univ_nonempty fun w : Place.Above (algebraMap K E) v =>
      ∑ i : ι, w.1.abv (ω i)) ^ (Module.finrank K E * v.deg)
  let b_dn (v : Place K) : ℝ :=
    max 1 (univ.sup' hi_ne fun i : ι =>
      ∑ w : Place.Above (algebraMap K E) v,
        (Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) *
          w.1.abv (ω.traceDual i)) ^ (Module.finrank K E * v.deg)
  have hb_up_one (v : Place K) : 1 ≤ b_up v := one_le_pow₀ (le_max_left ..)
  have hb_dn_one (v : Place K) : 1 ≤ b_dn v := one_le_pow₀ (le_max_left ..)
  let C₂ : ℝ := ∏ v ∈ S_bad, b_up v
  let C₁ : ℝ := (∏ v ∈ S_bad, b_dn v)⁻¹
  have hC₂_pos : 0 < C₂ := prod_pos fun v _ => zero_lt_one.trans_le (hb_up_one v)
  have hC₁_pos : 0 < C₁ :=
    inv_pos.mpr (prod_pos fun v _ => zero_lt_one.trans_le (hb_dn_one v))
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun P => ?_⟩
  induction P using Projectivization.ind with
  | h x hx =>
    let α : Eˣ := Units.mk0 (evalBasis ω x) ((LinearEquiv.map_ne_zero_iff (evalBasis ω)).mpr hx)
    let t : Idele E := Idele.diag α
    have hP_toric : projToricHeight ω (Projectivization.mk K x hx) = globalToricHeight K E t := rfl
    have hP_weil : projWeilAnticanonicalHeight (Projectivization.mk K x hx) =
        Height.mulHeight x ^ Fintype.card ι := rfl
    let D_loc (v : Place K) : ℝ :=
      ∏ w : Place.Above (algebraMap K E) v, w.1.moduleCharacter (t w.1)
    have hD_pos (v : Place K) : 0 < D_loc v :=
      prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (t w.1).ne_zero) _
    let f_weil (v : Place K) : ℝ := (v.abvMax x ^ (Module.finrank K E * v.deg)) / D_loc v
    let f_tor (v : Place K) : ℝ := localToricHeight K E v t
    have hf_weil_nonneg (v : Place K) : 0 ≤ f_weil v :=
      div_nonneg (pow_nonneg (v.abvMax_nonneg x) _) (hD_pos v).le
    have hf_tor_nonneg (v : Place K) : 0 ≤ f_tor v :=
      zero_le_one.trans (one_le_localToricHeight v t)
    have hx_symm (v : Place K) :
        (localBasisEquiv ω v).symm (fun w => (t w.1 : w.1.Completion)) =
          fun i => algebraMap K v.Completion (x i) := by
      apply (localBasisEquiv ω v).injective
      rw [LinearEquiv.apply_symm_apply]
      ext w
      change (Idele.diag α w.1 : w.1.Completion) = _
      rw [Idele.diag_apply_val, localBasisEquiv_algebraMap]
      rfl
    have hf_eq_out (v : Place K) (hv : v ∉ S_bad) : f_tor v = f_weil v := by
      cases v with
      | inf v₀ =>
        exfalso
        apply hv
        exact mem_union_left _ (Place.finite_isInf.mem_toFinset.mpr (Place.isInf_inf v₀))
      | fin v₀ =>
        have hv₀_not : v₀ ∉ S_fin_bad := fun hmem =>
          hv (mem_union_right _ (mem_image_of_mem Place.fin hmem))
        have heq_fn :
            localWeilHeightLocal ω v₀ (fun w => t w.1) =
              localToricHeightLocal K E (.fin v₀) (fun w => t w.1) := by
          by_contra hne
          exact hv₀_not ((Filter.eventually_cofinite.mp
            (eventually_localWeilHeightLocal_eq_toric ω)).mem_toFinset.mpr
            (fun hall => hne (hall (fun w => t w.1))))
        unfold f_tor localToricHeight
        rw [← heq_fn]
        unfold localWeilHeightLocal f_weil
        rw [hx_symm (.fin v₀), abvMax_eq_sup' hi_ne (.fin v₀) x]
        congr 2
        refine sup'_congr hi_ne rfl fun i _ => ?_
        exact Place.norm_algebraMap (.fin v₀) (x i)
    have hloc_up (v : Place K) : f_tor v ≤ b_up v * f_weil v := by
      unfold f_tor localToricHeight localToricHeightLocal f_weil b_up
      change _ / D_loc v ≤ _ * (_ / D_loc v)
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (hD_pos v).le
      rw [← mul_pow]
      refine pow_le_pow_left₀
        (by
          let w₀ : Place.Above (algebraMap K E) v := Classical.arbitrary _
          exact (norm_nonneg _).trans
            (le_sup' (fun w : Place.Above (algebraMap K E) v => ‖(t w.1 : w.1.Completion)‖)
              (mem_univ w₀))) ?_ _
      refine sup'_le univ_nonempty _ fun w _ => ?_
      have htw : (t w.1 : w.1.Completion) =
          localBasisEquiv ω v (fun i => algebraMap K v.Completion (x i)) w := by
        rw [localBasisEquiv_algebraMap]
        rfl
      rw [htw, localBasisEquiv_apply]
      calc
        ‖∑ i : ι, Place.map (algebraMap K E) w.2 (algebraMap K v.Completion (x i)) *
            algebraMap E w.1.Completion (ω i)‖
          ≤ ∑ i : ι, ‖Place.map (algebraMap K E) w.2 (algebraMap K v.Completion (x i)) *
              algebraMap E w.1.Completion (ω i)‖ := norm_sum_le _ _
        _ = ∑ i : ι, v.abv (x i) * w.1.abv (ω i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [norm_mul, Place.norm_map, Place.norm_algebraMap, Place.norm_algebraMap]
        _ ≤ ∑ i : ι, v.abvMax x * w.1.abv (ω i) := by
          gcongr with i _
          exact v.le_abvMax (Set.finite_range x) i
        _ = (∑ i : ι, w.1.abv (ω i)) * v.abvMax x := by
          rw [← mul_sum, mul_comm]
        _ ≤ max 1 (univ.sup' univ_nonempty fun u : Place.Above (algebraMap K E) v =>
              ∑ i : ι, u.1.abv (ω i)) * v.abvMax x := by
          refine mul_le_mul_of_nonneg_right ?_ (v.abvMax_nonneg x)
          exact (le_sup' (fun u : Place.Above (algebraMap K E) v => ∑ i : ι, u.1.abv (ω i))
            (mem_univ w)).trans (le_max_right ..)
    have hloc_dn (v : Place K) : f_weil v ≤ b_dn v * f_tor v := by
      unfold f_tor localToricHeight localToricHeightLocal f_weil b_dn
      change _ / D_loc v ≤ _ * (_ / D_loc v)
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (hD_pos v).le
      rw [← mul_pow]
      set Mt : ℝ := univ.sup' univ_nonempty
        fun w : Place.Above (algebraMap K E) v => ‖(t w.1 : w.1.Completion)‖
      have hMt0 : 0 ≤ Mt := by
        let w₀ : Place.Above (algebraMap K E) v := Classical.arbitrary _
        exact (norm_nonneg _).trans
          (le_sup' (fun w : Place.Above (algebraMap K E) v => ‖(t w.1 : w.1.Completion)‖)
            (mem_univ w₀))
      refine pow_le_pow_left₀ (v.abvMax_nonneg x) ?_ _
      rw [abvMax_eq_sup' hi_ne v x]
      refine sup'_le hi_ne _ fun i _ => ?_
      have hxi : algebraMap K v.Completion (x i) =
          localReprBasis ω v (fun w => (t w.1 : w.1.Completion)) i := by
        rw [← localBasisEquiv_symm_eq, hx_symm]
      rw [← Place.norm_algebraMap v (x i), hxi]
      change ‖∑ w : Place.Above (algebraMap K E) v,
        Algebra.trace v.Completion w.1.Completion
          (algebraMap E w.1.Completion (ω.traceDual i) * (t w.1 : w.1.Completion))‖ ≤ _
      calc
        ‖∑ w : Place.Above (algebraMap K E) v,
            Algebra.trace v.Completion w.1.Completion
              (algebraMap E w.1.Completion (ω.traceDual i) * (t w.1 : w.1.Completion))‖
          ≤ ∑ w : Place.Above (algebraMap K E) v,
              ‖Algebra.trace v.Completion w.1.Completion
                (algebraMap E w.1.Completion (ω.traceDual i) * (t w.1 : w.1.Completion))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ w : Place.Above (algebraMap K E) v,
              ((Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) *
                w.1.abv (ω.traceDual i)) * Mt := by
          gcongr with w _
          have : IsGalois v.Completion w.1.Completion := Place.mapAlgebra_isGalois w.2
          set z : w.1.Completion :=
            algebraMap E w.1.Completion (ω.traceDual i) * (t w.1 : w.1.Completion)
          have htr : ‖Algebra.trace v.Completion w.1.Completion z‖ ≤
              (Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) * ‖z‖ := by
            rw [← Place.norm_map (algebraMap K E) w.2
              (Algebra.trace v.Completion w.1.Completion z)]
            change ‖algebraMap v.Completion w.1.Completion
              (Algebra.trace v.Completion w.1.Completion z)‖ ≤ _
            rw [trace_eq_sum_automorphisms]
            refine (norm_sum_le _ _).trans ?_
            have hσ_eq (σ : w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ‖σ z‖ = ‖z‖ := by
              obtain ⟨g, rfl⟩ := (Place.stabilizerEquiv w.2).surjective σ
              change ‖Place.stabilizerEquiv w.2 g z‖ = ‖z‖
              rw [Place.stabilizerEquiv_apply, Place.norm_map]
            simp_rw [hσ_eq]
            simp [nsmul_eq_mul]
          refine htr.trans ?_
          dsimp only [z]
          rw [norm_mul, Place.norm_algebraMap, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (le_sup' (fun u : Place.Above (algebraMap K E) v => ‖(t u.1 : u.1.Completion)‖)
                (mem_univ w))
              (w.1.abv.nonneg _))
            (Nat.cast_nonneg _)
        _ = (∑ w : Place.Above (algebraMap K E) v,
              (Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) *
                w.1.abv (ω.traceDual i)) * Mt := by
          rw [← sum_mul]
        _ ≤ max 1 (univ.sup' hi_ne fun j : ι =>
              ∑ w : Place.Above (algebraMap K E) v,
                (Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) *
                  w.1.abv (ω.traceDual j)) * Mt := by
          refine mul_le_mul_of_nonneg_right ?_ hMt0
          exact (le_sup' (fun j : ι =>
            ∑ w : Place.Above (algebraMap K E) v,
              (Fintype.card (w.1.Completion ≃ₐ[v.Completion] w.1.Completion) : ℝ) *
                w.1.abv (ω.traceDual j)) (mem_univ i)).trans (le_max_right ..)
    let SK : Finset (Place K) :=
      S_bad ∪
        (hasFiniteMulSupport_localToricHeight (K := K) t).toFinset ∪
        (Place.hasFiniteMulSupport_abvMax_pow (Set.finite_range x) hx).toFinset ∪
        t.finite_moduleCharacter.toFinset.image (Place.comap (algebraMap K E))
    have hS_sub : S_bad ⊆ SK :=
      subset_union_left.trans (subset_union_left.trans subset_union_left)
    have htor_prod : globalToricHeight K E t = ∏ v ∈ SK, f_tor v := by
      unfold globalToricHeight f_tor
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
      have hmem : v ∈ (hasFiniteMulSupport_localToricHeight (K := K) t).toFinset :=
        (hasFiniteMulSupport_localToricHeight (K := K) t).mem_toFinset.mpr hv
      exact Finset.mem_coe.mpr
        (mem_union_left _ (mem_union_left _ (mem_union_right _ hmem)))
    have hD_prod : ∏ v ∈ SK, D_loc v = 1 := by
      let SE : Finset (Place E) :=
        SK.biUnion fun v =>
          univ.map ⟨fun w : Place.Above (algebraMap K E) v => w.1, fun a b h => Subtype.ext h⟩
      have hsub_mc : Function.mulSupport (fun u : Place E => u.moduleCharacter (t u)) ⊆
          (SE : Set (Place E)) := by
        intro u hu
        have hu_in : u ∈ t.finite_moduleCharacter.toFinset :=
          t.finite_moduleCharacter.mem_toFinset.mpr hu
        have hv_in : u.comap (algebraMap K E) ∈ SK :=
          mem_union_right _ (mem_image_of_mem _ hu_in)
        exact Finset.mem_coe.mpr (mem_biUnion.mpr ⟨u.comap (algebraMap K E), hv_in,
          Finset.mem_map.mpr ⟨⟨u, rfl⟩, mem_univ _, rfl⟩⟩)
      have h1 : ∏ u ∈ SE, u.moduleCharacter (t u) = 1 := by
        rw [← finprod_eq_prod_of_mulSupport_subset _ hsub_mc]
        exact Idele.moduleCharacter_diag α
      rw [← h1]
      dsimp only [SE, D_loc]
      rw [prod_biUnion]
      · refine prod_congr rfl fun v _ => ?_
        rw [prod_map]; rfl
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
        obtain ⟨w₁, -, rfl⟩ := Finset.mem_map.mp hu₁
        obtain ⟨w₂, -, heq⟩ := Finset.mem_map.mp hu₂
        have hw12 : w₂.1 = w₁.1 := heq
        exact hne (w₁.2.symm.trans (hw12 ▸ w₂.2))
    have hweil_prod : Height.mulHeight x ^ Fintype.card ι = ∏ v ∈ SK, f_weil v := by
      rw [Place.mulHeight_eq (Set.finite_range x) hx]
      have hpow_prod : (∏ᶠ v : Place K, v.abvMax x ^ v.deg) =
          ∏ v ∈ SK, v.abvMax x ^ v.deg := by
        refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
        have hmem := (Place.hasFiniteMulSupport_abvMax_pow (Set.finite_range x) hx).mem_toFinset.mpr hv
        exact Finset.mem_coe.mpr (mem_union_left _ (mem_union_right _ hmem))
      rw [hpow_prod, ← prod_pow]
      dsimp only [f_weil]
      rw [prod_div_distrib, hD_prod, div_one]
      refine prod_congr rfl fun v _ => ?_
      rw [← pow_mul, mul_comm v.deg, hd_eq]
    rw [hP_toric, hP_weil, htor_prod, hweil_prod]
    have hsplit_tor : ∏ v ∈ SK, f_tor v =
        (∏ v ∈ S_bad, f_tor v) * (∏ v ∈ SK \ S_bad, f_tor v) :=
      (prod_sdiff hS_sub).symm |>.trans (mul_comm _ _)
    have hsplit_weil : ∏ v ∈ SK, f_weil v =
        (∏ v ∈ S_bad, f_weil v) * (∏ v ∈ SK \ S_bad, f_weil v) :=
      (prod_sdiff hS_sub).symm |>.trans (mul_comm _ _)
    have hout_eq : (∏ v ∈ SK \ S_bad, f_tor v) = ∏ v ∈ SK \ S_bad, f_weil v :=
      prod_congr rfl fun v hv => hf_eq_out v (mem_sdiff.mp hv).2
    rw [hsplit_tor, hsplit_weil, hout_eq]
    constructor
    · have hbd : ∏ v ∈ S_bad, f_weil v ≤ (∏ v ∈ S_bad, b_dn v) * ∏ v ∈ S_bad, f_tor v := by
        rw [← prod_mul_distrib]
        gcongr with v _
        · exact fun u _ => hf_weil_nonneg u
        · exact hloc_dn v
      have hbd_pos : 0 < ∏ v ∈ S_bad, b_dn v :=
        prod_pos fun v _ => zero_lt_one.trans_le (hb_dn_one v)
      dsimp only [C₁]
      rw [inv_mul_le_iff₀ hbd_pos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbd (prod_nonneg fun v _ => hf_weil_nonneg v)
    · have hbu : ∏ v ∈ S_bad, f_tor v ≤ C₂ * ∏ v ∈ S_bad, f_weil v := by
        dsimp only [C₂]
        rw [← prod_mul_distrib]
        gcongr with v _
        · exact fun u _ => hf_tor_nonneg u
        · exact hloc_up v
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbu (prod_nonneg fun v _ => hf_weil_nonneg v)

private lemma projWeilAnticanonicalHeight_primToProj {ι : Type*} [Fintype ι]
    (hi : (univ : Finset ι).Nonempty) {x : ι → ℤ} (hx : IsPrimIntVec x) :
    projWeilAnticanonicalHeight (primToProj hx) =
      (univ.sup' hi fun i : ι => ((x i).natAbs : ℝ)) ^ Fintype.card ι := by
  let xℚ : ι → ℚ := fun i => (x i : ℚ)
  change Height.mulHeight xℚ ^ Fintype.card ι = _
  congr 1
  rw [Place.mulHeight_eq (Set.finite_range xℚ) hx.ratCast_ne_zero]
  simp_rw [Place.rat_deg, pow_one]
  let v_inf : InfinitePlace ℚ := Classical.ofNonempty
  rw [finprod_eq_single _ (.inf v_inf)]
  · rw [abvMax_eq_sup' hi (.inf v_inf) xℚ]
    refine sup'_congr hi rfl fun i _ => ?_
    have he : (Place.inf v_inf).abv (x i : ℚ) = ‖((x i : ℚ) : ℝ)‖ := by
      have h := v_inf.map_ratCast (x i : ℚ)
      rw [Rat.cast_id] at h
      exact h
    rw [he, Real.norm_eq_abs]
    change |(x i : ℝ)| = ((x i).natAbs : ℝ)
    rcases Int.natAbs_eq (x i) with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  · rintro (w₀ | v₀) hne
    · exact (hne (Place.rat_base_injective rfl)).elim
    · rw [abvMax_eq_sup' hi (.fin v₀) xℚ]
      apply le_antisymm
      · exact sup'_le hi _ fun i _ => rat_finPlace_abv_intCast_le_one v₀ (x i)
      · by_contra hlt
        push Not at hlt
        have hall_dvd : v₀.resPrime.val ∣ univ.gcd (fun i : ι => (x i).natAbs) := by
          refine Finset.dvd_gcd fun i _ => ?_
          have hi_lt : v₀.abv (xℚ i) < 1 :=
            (le_sup' (fun j : ι => v₀.abv (xℚ j)) (mem_univ i)).trans_lt hlt
          have hi_mem : (x i : 𝓞 ℚ) ∈ v₀.asIdeal := (v₀.abv_lt_one_iff _).mp hi_lt
          exact Int.natCast_dvd.mp ((v₀.intCast_mem (x i)).mp hi_mem)
        rw [hx] at hall_dvd
        exact v₀.resPrime.property.not_dvd_one hall_dvd

/-- Over `ℚ`, for every `ℤ`-basis `ωℤ` of `𝓞 E`, `projToricHeight (ratBasisOfIntBasis ωℤ)` on
primitive integer vectors `x ∈ ℤ^ι_prim` is within positive constant factors of the naive
anticanonical coordinate height `(max_{i ∈ ι} |x_i|)^{|ι|}`. -/
theorem exists_projToricHeight_primToProj_asymp_sup_pow
    {E ι : Type*} [Field E] [NumberField E] [IsGalois ℚ E] [Fintype ι]
    (ωℤ : Module.Basis ι ℤ (𝓞 E)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {x : ι → ℤ} (hx : IsPrimIntVec x),
        C₁ * ((univ.sup' (basis_univ_nonempty (ratBasisOfIntBasis ωℤ))
            fun i : ι => ((x i).natAbs : ℝ)) ^ Fintype.card ι) ≤
          projToricHeight (ratBasisOfIntBasis ωℤ) (primToProj hx) ∧
        projToricHeight (ratBasisOfIntBasis ωℤ) (primToProj hx) ≤
          C₂ * ((univ.sup' (basis_univ_nonempty (ratBasisOfIntBasis ωℤ))
            fun i : ι => ((x i).natAbs : ℝ)) ^ Fintype.card ι) := by
  let ωℚ := ratBasisOfIntBasis ωℤ
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    exists_projToricHeight_asymp_projWeilAnticanonicalHeight ωℚ
  refine ⟨C₁, C₂, hC₁, hC₂, fun {x} hx => ?_⟩
  simpa only [projWeilAnticanonicalHeight_primToProj (basis_univ_nonempty ωℚ) hx] using
    hbound (primToProj hx)

end AnticanonicalWeilHeightComparison

end TruthMines.NormFormCampanaManin
