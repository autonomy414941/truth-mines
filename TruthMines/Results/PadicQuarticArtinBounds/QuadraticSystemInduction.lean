module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Inductive Dimension Bounds for Systems of Quadratic and Linear Forms

This module establishes the characteristic-free linear-algebraic and subspace-induction engine
underlying our upper bound on the dyadic quartic Artin invariant `v₄(2)`:

1. **Common-kernel dimension lower bound** (`finrank_le_commonKer_add`): intersecting any finite
   list of linear functionals reduces `Module.finrank` by at most the number of functionals.
2. **Polarized homogeneous quadratic forms** (`PolarizedQuadForm`).
3. **Isotropic subspace extension** (`exists_totally_isotropic_subspace`): proving
   `v₂(r, m) ≤ (r + 1)(m - 1) + v₂(r)` over any field `K`.
4. **Leep–Martin inductive step and closed-form bounds** (`quadraticSystemBound_add`,
   `quadraticSystemBound_of_single`, `quadraticSystemBound_martin_even`,
   `quadraticSystemBound_martin_odd`).
-/

@[expose] public section

namespace TruthMines.Results.PadicQuarticArtinBounds

open Module

section CommonKernel

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The intersection of the kernels of a finite list of `K`-linear functionals on `V`. -/
def commonKer : List (V →ₗ[K] K) → Submodule K V
  | [] => ⊤
  | φ :: L => (LinearMap.ker (φ.domRestrict (commonKer L))).map (commonKer L).subtype

lemma mem_commonKer {L : List (V →ₗ[K] K)} {x : V} :
    x ∈ commonKer L ↔ ∀ φ ∈ L, φ x = 0 := by
  induction L with
  | nil => simp [commonKer]
  | cons φ L ih =>
    simp only [commonKer, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, List.mem_cons]
    constructor
    · rintro ⟨⟨y, hy⟩, hφy, rfl⟩ ψ (rfl | hψ)
      · exact hφy
      · exact ih.mp hy ψ hψ
    · intro h
      exact ⟨⟨x, ih.mpr fun ψ hψ => h ψ (Or.inr hψ)⟩, h φ (Or.inl rfl), rfl⟩

lemma finrank_le_commonKer_add [FiniteDimensional K V] (L : List (V →ₗ[K] K)) :
    finrank K V ≤ finrank K (commonKer L) + L.length := by
  induction L with
  | nil =>
    change finrank K V ≤ finrank K ↥(⊤ : Submodule K V) + 0
    simp
  | cons φ L ih =>
    have hker : finrank K (commonKer (φ :: L)) =
        finrank K (LinearMap.ker (φ.domRestrict (commonKer L))) := by
      change finrank K ↥((LinearMap.ker (φ.domRestrict (commonKer L))).map (commonKer L).subtype) = _
      exact LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective (commonKer L).subtype Subtype.val_injective
          (LinearMap.ker (φ.domRestrict (commonKer L)))).symm
    have hrk := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict (commonKer L))
    have hrange : finrank K (LinearMap.range (φ.domRestrict (commonKer L))) ≤ 1 := by
      calc finrank K (LinearMap.range (φ.domRestrict (commonKer L)))
          ≤ finrank K K := Submodule.finrank_le _
        _ = 1 := Module.finrank_self K
    simp only [List.length_cons]
    omega

end CommonKernel

section QuadraticSystems

/-- A homogeneous degree-2 form `Q : V → K` equipped with its bilinear polar form
`B(x, y) = Q(x + y) - Q(x) - Q(y)` (valid over any commutative ring `K`). -/
structure PolarizedQuadForm (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] where
  toFun : V → K
  polar : V →ₗ[K] (V →ₗ[K] K)
  map_smul_sq : ∀ (a : K) (x : V), toFun (a • x) = a ^ 2 * toFun x
  map_add_polar : ∀ (x y : V), toFun (x + y) = toFun x + toFun y + polar x y

attribute [coe] PolarizedQuadForm.toFun
instance {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] :
    CoeFun (PolarizedQuadForm K V) (fun _ => V → K) := ⟨PolarizedQuadForm.toFun⟩

namespace PolarizedQuadForm

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

@[simp]
lemma map_zero (Q : PolarizedQuadForm K V) : Q 0 = 0 := by
  have h := Q.map_smul_sq 0 0
  simpa using h

/-- Pullback of a polarized quadratic form along a `K`-linear map. -/
def comp (Q : PolarizedQuadForm K V) (f : W →ₗ[K] V) : PolarizedQuadForm K W where
  toFun w := Q (f w)
  polar :=
    { toFun := fun x => (Q.polar (f x)).comp f
      map_add' := fun x y => by ext z; simp
      map_smul' := fun c x => by ext z; simp }
  map_smul_sq a w := by simp [Q.map_smul_sq]
  map_add_polar x y := by simp [Q.map_add_polar]

@[simp]
lemma comp_apply (Q : PolarizedQuadForm K V) (f : W →ₗ[K] V) (w : W) :
    (Q.comp f) w = Q (f w) := rfl

end PolarizedQuadForm

/-- `QuadraticSystemBound K r B` means that every family of `r` polarized quadratic forms on
`Fin n → K` with `n > B` admits a common nontrivial zero in `(Fin n → K) \ {0}`. -/
def QuadraticSystemBound (K : Type*) [Field K] (r B : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄, B < n → ∀ (Q : Fin r → PolarizedQuadForm K (Fin n → K)),
    ∃ x : Fin n → K, x ≠ 0 ∧ ∀ j : Fin r, Q j x = 0

lemma quadraticSystemBound_zero (K : Type*) [Field K] : QuadraticSystemBound K 0 0 := by
  intro n hn Q
  refine ⟨Pi.single ⟨0, hn⟩ 1, ?_, fun j => Fin.elim0 j⟩
  intro h
  have h1 : (1 : K) = 0 := by simpa using congr_fun h ⟨0, hn⟩
  exact one_ne_zero h1

lemma quadraticSystemBound_mono {K : Type*} [Field K] {r B₁ B₂ : ℕ}
    (h : QuadraticSystemBound K r B₁) (hle : B₁ ≤ B₂) :
    QuadraticSystemBound K r B₂ :=
  fun _ hn Q => h (lt_of_le_of_lt hle hn) Q

/-- Transporting `QuadraticSystemBound K r B` to any finite-dimensional `K`-vector space `V`
with `B < finrank K V`. -/
lemma QuadraticSystemBound.exists_ne_zero_of_lt_finrank {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {r B : ℕ} (hB : QuadraticSystemBound K r B) (hdim : B < finrank K V)
    (Q : Fin r → PolarizedQuadForm K V) :
    ∃ v : V, v ≠ 0 ∧ ∀ j : Fin r, Q j v = 0 := by
  let b := Module.finBasis K V
  let e : (Fin (finrank K V) → K) ≃ₗ[K] V := b.equivFun.symm
  obtain ⟨x, hx0, hxQ⟩ := hB hdim (fun j => (Q j).comp e.toLinearMap)
  refine ⟨e x, ?_, fun j => by simpa using hxQ j⟩
  intro he
  apply hx0
  exact e.injective (by simpa using he)

/-- **Quadratic-Linear System Lemma**: adding `L.length` homogeneous linear equations increases
the variable threshold of `r` quadratic forms by at most `L.length`. -/
theorem quadratic_linear_system_exists_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {r B : ℕ} (hB : QuadraticSystemBound K r B)
    (Q : Fin r → PolarizedQuadForm K V) (L : List (V →ₗ[K] K))
    (hdim : B + L.length < finrank K V) :
    ∃ v : V, v ≠ 0 ∧ (∀ j : Fin r, Q j v = 0) ∧ (∀ φ ∈ L, φ v = 0) := by
  have hW : B < finrank K (commonKer L) := by
    have h1 := finrank_le_commonKer_add L
    omega
  obtain ⟨w, hw0, hwQ⟩ :=
    hB.exists_ne_zero_of_lt_finrank hW (fun j => (Q j).comp (commonKer L).subtype)
  refine ⟨w.1, ?_, fun j => by simpa using hwQ j, mem_commonKer.mp w.2⟩
  intro hval
  exact hw0 (Subtype.ext hval)

/-- **Isotropic Subspace Extension (`v₂(r, m) ≤ (r + 1)(m - 1) + v₂(r)`)**:
if `QuadraticSystemBound K r B` holds, then for every `m ≥ 1` and every `K`-vector space `V` with
`(r + 1) * (m - 1) + B < finrank K V`, any `r` polarized quadratic forms vanish identically on an
`m`-dimensional subspace `W ≤ V`. -/
theorem exists_totally_isotropic_subspace {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {r B : ℕ} (hB : QuadraticSystemBound K r B) :
    ∀ {m : ℕ}, 1 ≤ m → (r + 1) * (m - 1) + B < finrank K V →
      ∀ (Q : Fin r → PolarizedQuadForm K V),
        ∃ f : (Fin m → K) →ₗ[K] V, Function.Injective f ∧
          ∀ (j : Fin r) (x : Fin m → K), Q j (f x) = 0
  | 0, hm, _, _ => absurd hm (Nat.not_succ_le_zero 0)
  | 1, _, hdim, Q => by
    simp only [Nat.sub_self, mul_zero, zero_add] at hdim
    obtain ⟨v, hv0, hvQ⟩ := hB.exists_ne_zero_of_lt_finrank hdim Q
    let f : (Fin 1 → K) →ₗ[K] V :=
      (LinearMap.proj (R := K) (φ := fun _ : Fin 1 => K) 0).smulRight v
    refine ⟨f, ?_, ?_⟩
    · intro x y hxy
      ext i
      fin_cases i
      have hsub : (x 0 - y 0) • v = 0 := by
        have hx : f x = x 0 • v := rfl
        have hy : f y = y 0 • v := rfl
        rw [sub_smul, ← hx, ← hy, hxy, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | hvf
      · exact sub_eq_zero.mp h0
      · exact (hv0 hvf).elim
    · intro j x
      change Q j (x 0 • v) = 0
      rw [(Q j).map_smul_sq, hvQ j, mul_zero]
  | m + 2, _, hdim, Q => by
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hm2_sub : m + 2 - 1 = m + 1 := rfl
    have hm1_sub : m + 1 - 1 = m := rfl
    have hdim_prev : (r + 1) * ((m + 1) - 1) + B < finrank K V := by
      rw [hm2_sub] at hdim
      rw [hm1_sub]
      nlinarith
    obtain ⟨f₀, hf₀_inj, hf₀_Q⟩ := exists_totally_isotropic_subspace hB hm1 hdim_prev Q
    let W : Submodule K V := LinearMap.range f₀
    have hW_dim : finrank K W = m + 1 := by
      have heq := LinearEquiv.finrank_eq (LinearEquiv.ofInjective f₀ hf₀_inj)
      simpa [W, Module.finrank_fin_fun] using heq.symm
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
    have hU_dim : finrank K W + finrank K U = finrank K V :=
      Submodule.finrank_add_eq_of_isCompl hWU
    let basisVec : Fin (m + 1) → V := fun i => f₀ (Pi.single i 1)
    let polarList : List (U →ₗ[K] K) :=
      (List.finRange r).flatMap fun j =>
        (List.finRange (m + 1)).map fun i => ((Q j).polar (basisVec i)).comp U.subtype
    have hlen : polarList.length = r * (m + 1) := by
      simp [polarList, List.length_flatMap]
    have hU_gt : B + polarList.length < finrank K U := by
      rw [hlen]
      have hdim' : (r + 1) * (m + 1) + B < finrank K V := by simpa using hdim
      nlinarith
    obtain ⟨u, hu0, huQ, huPol⟩ :=
      quadratic_linear_system_exists_zero hB (fun j => (Q j).comp U.subtype) polarList hU_gt
    have hu_not_W : (u : V) ∉ W := by
      intro huW
      have hbot : (u : V) ∈ W ⊓ U := ⟨huW, u.2⟩
      rw [hWU.inf_eq_bot, Submodule.mem_bot] at hbot
      exact hu0 (Subtype.ext hbot)
    have hPol_basis : ∀ (j : Fin r) (i : Fin (m + 1)), (Q j).polar (basisVec i) u.1 = 0 := by
      intro j i
      apply huPol (((Q j).polar (basisVec i)).comp U.subtype)
      simp only [polarList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨j, i, rfl⟩
    have hPol_all : ∀ (j : Fin r) (y : Fin (m + 1) → K), (Q j).polar (f₀ y) u.1 = 0 := by
      intro j y
      have hy : y = ∑ i : Fin (m + 1), y i • Pi.single i (1 : K) := by
        ext i; simp [Pi.single_apply]
      rw [hy, map_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hPol_basis j i, mul_zero]
    let f : (Fin (m + 2) → K) →ₗ[K] V :=
      f₀.comp (LinearMap.funLeft K K Fin.castSucc) +
        (LinearMap.proj (R := K) (φ := fun _ : Fin (m + 2) => K) (Fin.last (m + 1))).smulRight u.1
    refine ⟨f, ?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hsplit : f₀ (x ∘ Fin.castSucc) + x (Fin.last (m + 1)) • u.1 = 0 := hx
      have hlast : x (Fin.last (m + 1)) = 0 := by
        by_contra hne
        have hinW : u.1 ∈ W := by
          have : u.1 = (-(x (Fin.last (m + 1)))⁻¹) • f₀ (x ∘ Fin.castSucc) := by
            have h1 : x (Fin.last (m + 1)) • u.1 = -f₀ (x ∘ Fin.castSucc) :=
              eq_neg_of_add_eq_zero_right hsplit
            calc u.1 = (x (Fin.last (m + 1)))⁻¹ • (x (Fin.last (m + 1)) • u.1) := by
                  rw [inv_smul_smul₀ hne]
              _ = (-(x (Fin.last (m + 1)))⁻¹) • f₀ (x ∘ Fin.castSucc) := by
                  rw [h1, neg_smul, smul_neg]
          rw [this, ← map_smul]
          exact ⟨_, rfl⟩
        exact hu_not_W hinW
      have hf0_zero : f₀ (x ∘ Fin.castSucc) = 0 := by
        simpa [hlast] using hsplit
      have hinit : x ∘ Fin.castSucc = 0 := hf₀_inj (by simpa using hf0_zero)
      ext i
      refine Fin.lastCases hlast (fun k => ?_) i
      exact congr_fun hinit k
    · intro j x
      change Q j (f₀ (x ∘ Fin.castSucc) + x (Fin.last (m + 1)) • u.1) = 0
      have huQj : Q j u.1 = 0 := by simpa using huQ j
      rw [(Q j).map_add_polar, hf₀_Q j (x ∘ Fin.castSucc), (Q j).map_smul_sq, huQj,
        mul_zero, add_zero, zero_add, map_smul, smul_eq_mul, hPol_all j (x ∘ Fin.castSucc),
        mul_zero]

/-- **Leep–Martin Subspace Induction Step (`v₂(r + k) ≤ (r + 1) · v₂(k) + v₂(r)`)** over any
field `K`. -/
theorem quadraticSystemBound_add {K : Type*} [Field K] {r k B_r B_k : ℕ}
    (hr : QuadraticSystemBound K r B_r) (hk : QuadraticSystemBound K k B_k) :
    QuadraticSystemBound K (r + k) ((r + 1) * B_k + B_r) := by
  intro n hn Q
  have hm : 1 ≤ B_k + 1 := Nat.succ_le_succ (Nat.zero_le B_k)
  have hdim : (r + 1) * ((B_k + 1) - 1) + B_r < finrank K (Fin n → K) := by
    simpa [Module.finrank_fin_fun] using hn
  obtain ⟨f, hf_inj, hf_Q⟩ :=
    exists_totally_isotropic_subspace hr hm hdim (fun j : Fin r => Q (Fin.castAdd k j))
  obtain ⟨y, hy0, hyQ⟩ :=
    hk (Nat.lt_succ_self B_k) (fun l : Fin k => (Q (Fin.natAdd r l)).comp f)
  refine ⟨f y, ?_, ?_⟩
  · intro hfy
    exact hy0 (hf_inj (by simpa using hfy))
  · intro idx
    refine Fin.addCases (fun j => hf_Q j y) (fun l => by simpa using hyQ l) idx

/-- Closed-form quadratic-system bound `v₂(r) ≤ 2r(r + 1)` derived purely from `v₂(1) ≤ 4`
(the five-variable single-quadratic-form threshold). -/
theorem quadraticSystemBound_of_single {K : Type*} [Field K]
    (h1 : QuadraticSystemBound K 1 4) :
    ∀ r : ℕ, QuadraticSystemBound K r (2 * r * (r + 1))
  | 0 => quadraticSystemBound_zero K
  | r + 1 => by
    have ih := quadraticSystemBound_of_single h1 r
    have hstep := quadraticSystemBound_add ih h1
    refine quadraticSystemBound_mono hstep ?_
    linarith

end QuadraticSystems

end TruthMines.Results.PadicQuarticArtinBounds
