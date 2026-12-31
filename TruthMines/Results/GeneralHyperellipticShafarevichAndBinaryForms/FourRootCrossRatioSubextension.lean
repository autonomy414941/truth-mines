module

public import TruthMines.Results.GeneralHyperellipticShafarevichAndBinaryForms.Statement
public import Mathlib.FieldTheory.Galois.Basic
public import TruthMines.Results.HyperellipticEffectiveShafarevich.EffectiveHyperellipticShafarevich
public import TruthMines.Results.GeneralHyperellipticShafarevichAndBinaryForms.BinaryFormsAndGeneralHyperellipticCurves
public import TruthMines.Core.Algebra.Polynomial.RootDiscriminant
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits.AbcRadical

/-!
# Four-Root Cross-Ratio Klein-Four (`V₄`) Subextensions and Polynomial Height Bounds

This module proves the field-theoretic and arithmetic core that breaks both the `n!` splitting-field
discriminant explosion and the `3`-root ordered-triple exponent `n(n - 1)(n - 2)` for general
degree-`n` binary forms (`n ≥ 4`) and general hyperelliptic curves (`n = 2g + 2`, `g ≥ 1`):

1. **Four-Root Projective Cross-Ratio & Klein-Four (`V₄`) Galois Orbit Degree Bound `≤ r_n`
   (`finrank_adjoin_fourRootCrossRatio_le`)**:
   For any four distinct roots `θ₁, θ₂, θ₃, θ₄` of a separable degree-`n` polynomial `F ∈ K[X]`
   (`n ≥ 4`) in a Galois splitting extension `G / K`, the projective cross-ratio
   `λ = ((θ₁ - θ₃)(θ₂ - θ₄)) / ((θ₁ - θ₄)(θ₂ - θ₃))` is invariant under every `GL₂(K)` Möbius
   transformation and fixed by the Klein four-group
   `V₄ = {id, (12)(34), (13)(24), (14)(23)} ≤ S₄`, so its `Gal(G / K)`-invariant orbit polynomial
   descends to `K[X]` of degree at most
   `r_n := n(n - 1)(n - 2)(n - 3) / 4 = 6 * C(n, 4)` (`r_4 = 6`, `r_6 = 90`,
   `r_{2g+2} = g(g + 1)(2g - 1)(2g + 1)`), giving `[K(λ) : K] ≤ r_n`.
2. **Local `GL₂` Monicization Outside `sUnitSupport (n!)` via Ultrametric Lagrange Interpolation
   (`exists_ringOfIntegers_monic_moebius_lift_at_place`)**:
   Whenever `v : FinitePlace K` satisfies `v (n! : K) = 1` (i.e., `char(k_v) > n`, so
   `|ℙ¹(k_v)| = N(v) + 1 > n + 1`) and `F` admits a local `GL₂(K)`-equivalent `v`-integral model
   `F_v = C c_v * binaryFormAct n A_v F` with `v (binaryFormDiscr n F_v) = 1`, ultrametric Lagrange
   interpolation over `{0, 1, ..., n}` and the first row of `binaryFormSylvester n F_v` produce an
   integer shift `!![1, m; 0, 1] ∈ SL₂(ℤ)` (`0 ≤ m ≤ n`) with `v`-adic unit top coefficient, which
   lifts via `exists_global_ringOfIntegers_monic_lift_at_place` to a monic global `P_Z ∈ (𝓞 K)[X]`
   with `D_int = P_Z.discr ∉ 𝔭_v`.
3. **Four-Step Root-Tower Unramifiedness & Polynomial Cross-Ratio Height Theorem
   (`four_root_cross_ratio_height_bound`)**:
   Adjoining the four `v`-adic Möbius-transformed roots `η₁, η₂, η₃, η₄` in a 4-step tower
   `K ⊆ M₁ ⊆ M₂ ⊆ M₃ ⊆ L_v` containing `E = K(λ)`, tower multiplicativity of `differentIdeal`
   proves `E / K` is unramified outside `S ∪ sUnitSupport (n!)`. Combining Serre's discriminant
   bound `natAbs_discr_le_of_unramified_outside` with `∏_{v ∣ n!} N(v) ≤ (n!)^{d_max}` and the
   linear-discriminant subexponential uniform `abc` theorem yields
   `h_G(λ) ≤ C_cr(n, d_max, ε) * |discr K|^{r_n + ε} * N_S^{r_n - 1 + ε}`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial Matrix
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich
open TruthMines.HyperellipticEffectiveShafarevich

open TruthMines.Core.Algebra.Polynomial (prod_root_diffs_eq_sign_mul_discr)

open TruthMines.Core.NumberTheory (logarithmicRadical logarithmicRadical_le_siegelLogConductor)

namespace TruthMines.GeneralHyperellipticShafarevichAndBinaryForms

universe u

/-! ## Section 1: Four-Root Cross-Ratio, Möbius Invariance & `V₄` Galois Orbit Degree `≤ r_n` -/

/-- Projective cross-ratio `((a - c)(b - d)) / ((a - d)(b - c))` of four elements in a field. -/
def fourRootCrossRatio {F : Type*} [Field F] (a b c d : F) : F :=
  ((a - c) * (b - d)) / ((a - d) * (b - c))

lemma crossRatioOrbitBound_ge_six {n : ℕ} (hn4 : 4 ≤ n) :
    6 ≤ crossRatioOrbitBound n := by
  unfold crossRatioOrbitBound
  have hprod : 24 ≤ n * (n - 1) * (n - 2) * (n - 3) := by
    calc
      24 = 4 * 3 * 2 * 1 := rfl
      _ ≤ n * (n - 1) * (n - 2) * (n - 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hn4 (by omega)) (by omega)) (by omega)
  omega

/-- Exact identity `crossRatioOrbitBound (2g + 2) = g(g + 1)(2g - 1)(2g + 1)` for every `g ≥ 1`
(`r_g = 6` for `g = 1`, `r_g = 90` for `g = 2`, `r_g = 420` for `g = 3`). -/
lemma crossRatioOrbitBound_even_genus {g : ℕ} (hg : 1 ≤ g) :
    crossRatioOrbitBound (2 * g + 2) = g * (g + 1) * (2 * g - 1) * (2 * g + 1) := by
  unfold crossRatioOrbitBound
  have h1 : 2 * g + 2 - 1 = 2 * g + 1 := by omega
  have h2 : 2 * g + 2 - 2 = 2 * g := by omega
  have h3 : 2 * g + 2 - 3 = 2 * g - 1 := by omega
  rw [h1, h2, h3]
  have hmul :
      (2 * g + 2) * (2 * g + 1) * (2 * g) * (2 * g - 1) =
        4 * (g * (g + 1) * (2 * g - 1) * (2 * g + 1)) := by
    set m := 2 * g - 1
    ring
  rw [hmul, Nat.mul_div_right _ (by norm_num : 0 < 4)]

lemma fourRootCrossRatio_ne_zero {F : Type*} [Field F] {a b c d : F}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    fourRootCrossRatio a b c d ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hbd))
    (mul_ne_zero (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbc))

lemma one_sub_fourRootCrossRatio {F : Type*} [Field F] {a b c d : F}
    (had : a ≠ d) (hbc : b ≠ c) :
    1 - fourRootCrossRatio a b c d = ((a - b) * (c - d)) / ((a - d) * (c - b)) := by
  unfold fourRootCrossRatio
  have had' : a - d ≠ 0 := sub_ne_zero.mpr had
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hcb' : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  rw [one_sub_div (mul_ne_zero had' hbc'), div_eq_div_iff (mul_ne_zero had' hbc') (mul_ne_zero had' hcb')]
  ring

lemma fourRootCrossRatio_ne_one {F : Type*} [Field F] {a b c d : F}
    (hab : a ≠ b) (had : a ≠ d) (hbc : b ≠ c) (hcd : c ≠ d) :
    fourRootCrossRatio a b c d ≠ 1 := by
  intro h1
  have h0 : 1 - fourRootCrossRatio a b c d = 0 := by rw [h1, sub_self]
  rw [one_sub_fourRootCrossRatio had hbc] at h0
  exact div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd))
    (mul_ne_zero (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbc.symm))
    h0

lemma fourRootCrossRatio_map {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂)
    (a b c d : F₁) :
    φ (fourRootCrossRatio a b c d) = fourRootCrossRatio (φ a) (φ b) (φ c) (φ d) := by
  unfold fourRootCrossRatio
  simp [map_div₀, map_mul, map_sub]

/-- Klein four-group (`V₄`) symmetries of `fourRootCrossRatio`. -/
lemma fourRootCrossRatio_klein_four {F : Type*} [Field F] (a b c d : F) :
    fourRootCrossRatio b a d c = fourRootCrossRatio a b c d ∧
      fourRootCrossRatio c d a b = fourRootCrossRatio a b c d ∧
      fourRootCrossRatio d c b a = fourRootCrossRatio a b c d := by
  unfold fourRootCrossRatio
  refine ⟨?_, ?_, ?_⟩
  · congr 1 <;> ring
  · congr 1 <;> ring
  · congr 1 <;> ring

/-- Exact `GL₂` Möbius invariance of `fourRootCrossRatio`. -/
lemma fourRootCrossRatio_moebius_inv {F : Type*} [Field F]
    (B : Matrix (Fin 2) (Fin 2) F) (hdet : B.det ≠ 0) {a b c d : F}
    (ha : B 0 0 - a * B 0 1 ≠ 0) (hb : B 0 0 - b * B 0 1 ≠ 0)
    (hc : B 0 0 - c * B 0 1 ≠ 0) (hd : B 0 0 - d * B 0 1 ≠ 0) :
    let g : F → F := fun x => -(B 1 0 - x * B 1 1) / (B 0 0 - x * B 0 1)
    fourRootCrossRatio (g a) (g b) (g c) (g d) = fourRootCrossRatio a b c d := by
  intro g
  have hdiff :
      ∀ {x y : F}, B 0 0 - x * B 0 1 ≠ 0 → B 0 0 - y * B 0 1 ≠ 0 →
        g x - g y = B.det * (x - y) * (B 0 0 - x * B 0 1)⁻¹ * (B 0 0 - y * B 0 1)⁻¹ := by
    intro x y hx hy
    dsimp only [g]
    rw [div_sub_div _ _ hx hy, Matrix.det_fin_two, div_eq_mul_inv, mul_inv]
    ring
  unfold fourRootCrossRatio
  rw [hdiff ha hc, hdiff hb hd, hdiff ha hd, hdiff hb hc]
  set ua := (B 0 0 - a * B 0 1)⁻¹
  set ub := (B 0 0 - b * B 0 1)⁻¹
  set uc := (B 0 0 - c * B 0 1)⁻¹
  set ud := (B 0 0 - d * B 0 1)⁻¹
  have hscale_ne : (B.det * B.det * ua * ub * uc * ud) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hdet hdet) (inv_ne_zero ha)) (inv_ne_zero hb))
        (inv_ne_zero hc))
      (inv_ne_zero hd)
  have hnum :
      (B.det * (a - c) * ua * uc) * (B.det * (b - d) * ub * ud) =
        (B.det * B.det * ua * ub * uc * ud) * ((a - c) * (b - d)) := by ring
  have hden :
      (B.det * (a - d) * ua * ud) * (B.det * (b - c) * ub * uc) =
        (B.det * B.det * ua * ub * uc * ud) * ((a - d) * (b - c)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hscale_ne]

/-- **Klein-Four (`V₄`) Galois Orbit Degree Bound**:
For any separable polynomial `F : K[X]` of degree `n ≥ 4` splitting over a finite Galois extension
`G / K` (`[CharZero K]`) and any four pairwise distinct roots `θ₁, θ₂, θ₃, θ₄` of `F` in `G`,
`Module.finrank K (IntermediateField.adjoin K {fourRootCrossRatio θ₁ θ₂ θ₃ θ₄}) ≤ crossRatioOrbitBound n`. -/
theorem finrank_adjoin_fourRootCrossRatio_le
    {K G : Type*} [Field K] [CharZero K] [Field G] [Algebra K G]
    [FiniteDimensional K G] [IsGalois K G]
    {n : ℕ} (hn4 : 4 ≤ n) {F : K[X]} (hdeg : F.natDegree = n) (hsep : F.Separable)
    (hsp : (F.map (algebraMap K G)).Splits)
    {θ₁ θ₂ θ₃ θ₄ : G}
    (hθ₁ : θ₁ ∈ (F.map (algebraMap K G)).roots.toFinset)
    (hθ₂ : θ₂ ∈ (F.map (algebraMap K G)).roots.toFinset)
    (hθ₃ : θ₃ ∈ (F.map (algebraMap K G)).roots.toFinset)
    (hθ₄ : θ₄ ∈ (F.map (algebraMap K G)).roots.toFinset)
    (h12 : θ₁ ≠ θ₂) (h13 : θ₁ ≠ θ₃) (h14 : θ₁ ≠ θ₄)
    (h23 : θ₂ ≠ θ₃) (h24 : θ₂ ≠ θ₄) (h34 : θ₃ ≠ θ₄) :
    Module.finrank K
        (IntermediateField.adjoin K ({fourRootCrossRatio θ₁ θ₂ θ₃ θ₄} : Set G)) ≤
      crossRatioOrbitBound n := by
  let φ := algebraMap K G
  have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hFG0 : F.map φ ≠ 0 := Polynomial.map_ne_zero hF0
  let R : Finset G := (F.map φ).roots.toFinset
  have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hdeg_G : (F.map φ).natDegree = n :=
    (F.natDegree_map_eq_of_injective φ.injective).trans hdeg
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_G]
  -- Build the set `Quads` of ordered 4-tuples of pairwise distinct roots in `R`
  let Quads : Finset (G × G × G × G) :=
    R.biUnion fun a =>
      (R.erase a).biUnion fun b =>
        ((R.erase a).erase b).biUnion fun c =>
          (((R.erase a).erase b).erase c).image fun d => (a, b, c, d)
  have hmem_Quads_iff :
      ∀ q : G × G × G × G,
        q ∈ Quads ↔
          q.1 ∈ R ∧ q.2.1 ∈ R ∧ q.2.2.1 ∈ R ∧ q.2.2.2 ∈ R ∧
          q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
          q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    rintro ⟨a, b, c, d⟩
    simp only [Quads, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', b', ⟨hba', hb'⟩, c', ⟨hcb', hca', hc'⟩, d', ⟨hdc', hdb', hda', hd'⟩,
        rfl, rfl, rfl, rfl⟩
      exact ⟨ha', hb', hc', hd', Ne.symm hba', Ne.symm hca', Ne.symm hda',
        Ne.symm hcb', Ne.symm hdb', Ne.symm hdc'⟩
    · rintro ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩
      exact ⟨a, ha, b, ⟨hab.symm, hb⟩, c, ⟨hbc.symm, hac.symm, hc⟩,
        d, ⟨hcd.symm, hbd.symm, had.symm, hd⟩, rfl, rfl, rfl, rfl⟩
  have hcard_Quads : Quads.card ≤ n * (n - 1) * (n - 2) * (n - 3) := by
    dsimp only [Quads]
    refine Finset.card_biUnion_le.trans ?_
    have hstep1 :
        ∀ a ∈ R,
          ((R.erase a).biUnion fun b =>
            ((R.erase a).erase b).biUnion fun c =>
              (((R.erase a).erase b).erase c).image fun d => (a, b, c, d)).card ≤
            (n - 1) * (n - 2) * (n - 3) := by
      intro a ha
      have hca : (R.erase a).card = n - 1 := by rw [Finset.card_erase_of_mem ha, hcard_R]
      refine Finset.card_biUnion_le.trans ?_
      have hstep2 :
          ∀ b ∈ R.erase a,
            (((R.erase a).erase b).biUnion fun c =>
              (((R.erase a).erase b).erase c).image fun d => (a, b, c, d)).card ≤
              (n - 2) * (n - 3) := by
        intro b hb
        have hcb : ((R.erase a).erase b).card = n - 2 := by
          rw [Finset.card_erase_of_mem hb, hca]; omega
        refine Finset.card_biUnion_le.trans ?_
        have hstep3 :
            ∀ c ∈ (R.erase a).erase b,
              ((((R.erase a).erase b).erase c).image fun d => (a, b, c, d)).card ≤ n - 3 := by
          intro c hc
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_erase_of_mem hc, hcb]; omega
        calc
          (∑ c ∈ (R.erase a).erase b,
              ((((R.erase a).erase b).erase c).image fun d => (a, b, c, d)).card)
            ≤ ∑ _c ∈ (R.erase a).erase b, (n - 3) := Finset.sum_le_sum hstep3
          _ = (n - 2) * (n - 3) := by rw [Finset.sum_const, hcb, smul_eq_mul]
      calc
        (∑ b ∈ R.erase a,
            (((R.erase a).erase b).biUnion fun c =>
              (((R.erase a).erase b).erase c).image fun d => (a, b, c, d)).card)
          ≤ ∑ _b ∈ R.erase a, (n - 2) * (n - 3) := Finset.sum_le_sum hstep2
        _ = (n - 1) * ((n - 2) * (n - 3)) := by rw [Finset.sum_const, hca, smul_eq_mul]
        _ = (n - 1) * (n - 2) * (n - 3) := (Nat.mul_assoc _ _ _).symm
    calc
      (∑ a ∈ R,
          ((R.erase a).biUnion fun b =>
            ((R.erase a).erase b).biUnion fun c =>
              (((R.erase a).erase b).erase c).image fun d => (a, b, c, d)).card)
        ≤ ∑ _a ∈ R, (n - 1) * (n - 2) * (n - 3) := Finset.sum_le_sum hstep1
      _ = n * ((n - 1) * (n - 2) * (n - 3)) := by rw [Finset.sum_const, hcard_R, smul_eq_mul]
      _ = n * (n - 1) * (n - 2) * (n - 3) := by ring
  -- Image `S_cr` of `Quads` under `cr` has cardinality `≤ crossRatioOrbitBound n` via `V₄` fibers
  let cr : G × G × G × G → G := fun q => fourRootCrossRatio q.1 q.2.1 q.2.2.1 q.2.2.2
  let S_cr : Finset G := Quads.image cr
  have hfiber_ge4 : ∀ z ∈ S_cr, 4 ≤ (Quads.filter fun q => cr q = z).card := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b, c, d⟩, hq_mem, rfl⟩
    obtain ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ := (hmem_Quads_iff (a, b, c, d)).mp hq_mem
    obtain ⟨hk1, hk2, hk3⟩ := fourRootCrossRatio_klein_four a b c d
    let V : Finset (G × G × G × G) :=
      {(a, b, c, d), (b, a, d, c), (c, d, a, b), (d, c, b, a)}
    have hV_sub : V ⊆ Quads.filter fun q => cr q = cr (a, b, c, d) := by
      intro x hx
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hq_mem, rfl⟩
      · exact ⟨(hmem_Quads_iff _).mpr
          ⟨hb, ha, hd, hc, hab.symm, hbd, hbc, had, hac, hcd.symm⟩, hk1⟩
      · exact ⟨(hmem_Quads_iff _).mpr
          ⟨hc, hd, ha, hb, hcd, hac.symm, hbc.symm, had.symm, hbd.symm, hab⟩, hk2⟩
      · exact ⟨(hmem_Quads_iff _).mpr
          ⟨hd, hc, hb, ha, hcd.symm, hbd.symm, had.symm, hbc.symm, hac.symm, hab.symm⟩, hk3⟩
    have hV_card : V.card = 4 := by
      have hnot1 : (a, b, c, d) ∉ ({(b, a, d, c), (c, d, a, b), (d, c, b, a)} : Finset _) := by
        simp [hab, hac, had]
      have hnot2 : (b, a, d, c) ∉ ({(c, d, a, b), (d, c, b, a)} : Finset _) := by
        simp [hbc, hbd]
      have hnot3 : (c, d, a, b) ∉ ({(d, c, b, a)} : Finset _) := by
        simp [hcd]
      dsimp only [V]
      rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_insert_of_notMem hnot3, Finset.card_singleton]
    rw [← hV_card]
    exact Finset.card_le_card hV_sub
  have hcard_Scr : S_cr.card ≤ crossRatioOrbitBound n := by
    unfold crossRatioOrbitBound
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    have hsum_eq : (∑ z ∈ S_cr, (Quads.filter fun q => cr q = z).card) = Quads.card :=
      Finset.sum_card_fiberwise_eq_card_filter Quads S_cr cr
        |>.trans (by
          have hfilt : (Quads.filter fun q => cr q ∈ S_cr) = Quads :=
            Finset.filter_true_of_mem fun q hq => Finset.mem_image_of_mem cr hq
          rw [hfilt])
    calc
      S_cr.card * 4 = ∑ _z ∈ S_cr, 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ S_cr, (Quads.filter fun q => cr q = z).card := Finset.sum_le_sum hfiber_ge4
      _ = Quads.card := hsum_eq
      _ ≤ n * (n - 1) * (n - 2) * (n - 3) := hcard_Quads
  -- Every `σ : G ≃ₐ[K] G` stabilizes `R` and hence `S_cr`, fixing `Φ_G = ∏ z ∈ S_cr, (X - C z)`
  have hσ_R : ∀ (σ : G ≃ₐ[K] G) {x : G}, x ∈ R → σ x ∈ R := by
    intro σ x hx
    dsimp only [R] at hx ⊢
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hFG0, Polynomial.IsRoot] at hx ⊢
    have hmap_σ : (F.map φ).map (σ : G →+* G) = F.map φ := by
      rw [Polynomial.map_map]
      have hcomp : (σ : G →+* G).comp φ = φ := by
        ext c; exact σ.commutes c
      rw [hcomp]
    have hev : (σ : G →+* G) ((F.map φ).eval₂ (RingHom.id G) x) = 0 := by
      simpa using congrArg (σ : G →+* G) hx
    rw [Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, hmap_σ] at hev
    exact hev
  have hσ_Scr : ∀ σ : G ≃ₐ[K] G, S_cr.image σ = S_cr := by
    intro σ
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨⟨a, b, c, d⟩, hq, rfl⟩
      obtain ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
        (hmem_Quads_iff (a, b, c, d)).mp hq
      have hσq : (σ a, σ b, σ c, σ d) ∈ Quads :=
        (hmem_Quads_iff _).mpr
          ⟨hσ_R σ ha, hσ_R σ hb, hσ_R σ hc, hσ_R σ hd,
            σ.injective.ne hab, σ.injective.ne hac, σ.injective.ne had,
            σ.injective.ne hbc, σ.injective.ne hbd, σ.injective.ne hcd⟩
      dsimp only [S_cr, cr]
      change (σ : G →+* G) (fourRootCrossRatio a b c d) ∈ _
      rw [fourRootCrossRatio_map (σ : G →+* G)]
      exact Finset.mem_image_of_mem cr hσq
    · rw [Finset.card_image_of_injective _ σ.injective]
  let Φ_G : G[X] := ∏ z ∈ S_cr, (X - C z)
  have hΦG_mon : Φ_G.Monic := Polynomial.monic_prod_of_monic _ _ fun z _ => Polynomial.monic_X_sub_C z
  have hΦG_deg : Φ_G.natDegree = S_cr.card := by
    dsimp only [Φ_G]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun z _ => Polynomial.monic_X_sub_C z]
    simp
  have hΦG_fixed : ∀ (i : ℕ) (σ : G ≃ₐ[K] G), σ (Φ_G.coeff i) = Φ_G.coeff i := by
    intro i σ
    have hpoly : Φ_G.map (σ : G →+* G) = Φ_G := by
      dsimp only [Φ_G]
      rw [Polynomial.map_prod]
      have h1 :
          (∏ z ∈ S_cr, (X - C z : G[X]).map (σ : G →+* G)) =
            ∏ z ∈ S_cr, (X - C (σ z) : G[X]) :=
        Finset.prod_congr rfl fun z _ => by simp
      rw [h1, ← Finset.prod_image (f := fun w => (X - C w : G[X]))
        (fun x _ y _ h => σ.injective h), hσ_Scr σ]
    have hc := congrArg (fun p : G[X] => p.coeff i) hpoly
    rwa [Polynomial.coeff_map] at hc
  have hcoeff_in_K : ∀ i : ℕ, ∃ c : K, φ c = Φ_G.coeff i := by
    intro i
    exact (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := G) (Φ_G.coeff i)).mpr
      (hΦG_fixed i)
  let c_K : ℕ → K := fun i => Classical.choose (hcoeff_in_K i)
  have hc_K_spec : ∀ i : ℕ, φ (c_K i) = Φ_G.coeff i :=
    fun i => Classical.choose_spec (hcoeff_in_K i)
  let Φ_K : K[X] := ∑ i ∈ Finset.range (S_cr.card + 1), C (c_K i) * X ^ i
  have hΦK_map : Φ_K.map φ = Φ_G := by
    ext i
    rw [Polynomial.coeff_map]
    dsimp only [Φ_K]
    rw [Polynomial.finsetSum_coeff]
    by_cases hi : i ≤ S_cr.card
    · rw [Finset.sum_eq_single i]
      · simp [hc_K_spec i]
      · intro j _ hji
        rw [Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h => (hji.symm h).elim
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim
    · push Not at hi
      have hsum0 :
          (∑ j ∈ Finset.range (S_cr.card + 1), (C (c_K j) * X ^ j).coeff i) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := ne_of_lt ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hi)
        rw [Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h => (hji.symm h).elim
      rw [hsum0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (hΦG_deg.le.trans_lt hi)]
  have hΦK_ne : Φ_K ≠ 0 := by
    intro h0
    have hm := hΦG_mon.ne_zero
    rw [← hΦK_map, h0, Polynomial.map_zero] at hm
    exact hm rfl
  have hΦK_deg : Φ_K.natDegree = S_cr.card := by
    rw [← Φ_K.natDegree_map_eq_of_injective φ.injective, hΦK_map, hΦG_deg]
  let lam : G := fourRootCrossRatio θ₁ θ₂ θ₃ θ₄
  have hlam_Scr : lam ∈ S_cr :=
    Finset.mem_image_of_mem cr
      ((hmem_Quads_iff (θ₁, θ₂, θ₃, θ₄)).mpr
        ⟨hθ₁, hθ₂, hθ₃, hθ₄, h12, h13, h14, h23, h24, h34⟩)
  have hΦK_aeval : Polynomial.aeval lam Φ_K = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hΦK_map]
    dsimp only [Φ_G]
    change Polynomial.evalRingHom lam (∏ z ∈ S_cr, (X - C z : G[X])) = 0
    rw [map_prod, Finset.prod_eq_zero_iff]
    exact ⟨lam, hlam_Scr, by change (X - C lam : G[X]).eval lam = 0; simp⟩
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral lam)]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K lam hΦK_aeval) hΦK_ne).trans
    (hΦK_deg.le.trans hcard_Scr)

/-! ## Section 2: Local `GL₂` Monicization Outside `sUnitSupport (n!)` via Lagrange Interpolation -/

/-- Whenever `v ((n! : ℕ) : K) = 1`, every distinct pair `m ≠ k` in `Finset.range (n + 1)` has
`v ((m : K) - (k : K)) = 1`. -/
lemma finitePlace_nat_sub_eq_one_of_factorial_unit {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {v : FinitePlace K} (hv_fact : v ((n.factorial : ℕ) : K) = 1)
    {m k : ℕ} (hm : m ∈ Finset.range (n + 1)) (hk : k ∈ Finset.range (n + 1)) (hmk : m ≠ k) :
    v ((m : K) - (k : K)) = 1 := by
  have hunit_le_n : ∀ {d : ℕ}, 1 ≤ d → d ≤ n → v (d : K) = 1 := by
    intro d hd1 hdn
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (by omega) hdn
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact Nat.factorial_ne_zero n hq
    have hvd : v (d : K) ≤ 1 := IsSIntegral.natCast ∅ d v (Finset.notMem_empty v)
    have hvq : v (q : K) ≤ 1 := IsSIntegral.natCast ∅ q v (Finset.notMem_empty v)
    have hvq_pos : 0 < v (q : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hq_ne)
    have hmul : v (d : K) * v (q : K) = 1 := by
      rw [← map_mul, ← Nat.cast_mul, ← hq]
      exact hv_fact
    nlinarith
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · have hsub : (m : K) - (k : K) = -(((k - m : ℕ) : K)) := by
      rw [Nat.cast_sub hlt.le]; ring
    rw [hsub, map_neg_eq_map]
    exact hunit_le_n (by omega) (by omega)
  · have hsub : (m : K) - (k : K) = ((m - k : ℕ) : K) := (Nat.cast_sub hgt.le).symm
    rw [hsub]
    exact hunit_le_n (by omega) (by omega)

private lemma finitePlace_poly_prod_coeff_le_one {K ι : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (s : Finset ι) (F : ι → K[X])
    (hF : ∀ a ∈ s, ∀ j : ℕ, v ((F a).coeff j) ≤ 1) :
    ∀ j : ℕ, v ((∏ a ∈ s, F a).coeff j) ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty =>
    intro j
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a t _ ih =>
    intro j
    rw [Finset.prod_cons, Polynomial.coeff_mul]
    have hrec : ∀ u : Finset (ℕ × ℕ),
        (∀ x ∈ u, v ((F a).coeff x.1 * (∏ b ∈ t, F b).coeff x.2) ≤ 1) →
        v (∑ x ∈ u, (F a).coeff x.1 * (∏ b ∈ t, F b).coeff x.2) ≤ 1 := by
      intro u
      induction u using Finset.cons_induction with
      | empty => intro _; simp
      | cons x w _ ihu =>
        intro hw
        rw [Finset.sum_cons]
        exact (FinitePlace.add_le v _ _).trans
          (max_le (hw x (Finset.mem_cons_self x w))
            (ihu fun y hy => hw y (Finset.mem_cons_of_mem hy)))
    refine hrec (Finset.antidiagonal j) fun xy _ => ?_
    rw [map_mul]
    have h1 := hF a (Finset.mem_cons_self a t) xy.1
    have h2 := ih (fun b hb => hF b (Finset.mem_cons_of_mem hb)) xy.2
    have h2_nn : 0 ≤ v ((∏ b ∈ t, F b).coeff xy.2) := apply_nonneg v _
    nlinarith

/-- If `2 ≤ n`, `v (n! : K) = 1`, `F_v : K[X]` has `F_v.natDegree ≤ n`, `∀ j, v (F_v.coeff j) ≤ 1`,
and `v (binaryFormDiscr n F_v) = 1`, then there exists an integer shift `m ∈ Finset.range (n + 1)`
(`!![1, (m : K); 0, 1] ∈ SL₂(ℤ)`) such that `v ((binaryFormAct n !![1, (m : K); 0, 1] F_v).coeff n) = 1`. -/
lemma exists_shift_unit_top_coeff_of_unit_binaryFormDiscr {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn2 : 2 ≤ n) {v : FinitePlace K} (hv_fact : v ((n.factorial : ℕ) : K) = 1)
    {F_v : K[X]} (hFv_deg : F_v.natDegree ≤ n)
    (hFv_int : ∀ j : ℕ, v (F_v.coeff j) ≤ 1)
    (hFv_discr : v (binaryFormDiscr n F_v) = 1) :
    ∃ m ∈ Finset.range (n + 1),
      v ((binaryFormAct n !![1, (m : K); 0, 1] F_v).coeff n) = 1 := by
  let S_nodes : Finset ℕ := Finset.range (n + 1)
  have hS_ne : S_nodes.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let val_at : ℕ → ℝ := fun m => v ((binaryFormAct n !![1, (m : K); 0, 1] F_v).coeff n)
  let M_eval : ℝ := S_nodes.sup' hS_ne val_at
  have hM_nn : 0 ≤ M_eval :=
    (apply_nonneg v _).trans (Finset.le_sup' val_at (Finset.mem_range.mpr (Nat.succ_pos n)))
  have hM_le1 : M_eval ≤ 1 := by
    refine Finset.sup'_le hS_ne val_at fun m _ => ?_
    have hMm_int : ∀ r s : Fin 2, v ((!![1, (m : K); 0, 1] : Matrix (Fin 2) (Fin 2) K) r s) ≤ 1 := by
      intro r s
      fin_cases r <;> fin_cases s
      · simp
      · dsimp; exact IsSIntegral.natCast ∅ m v (Finset.notMem_empty v)
      · simp
      · simp
    exact GeneralHyperellipticCurve.finitePlace_binaryFormAct_coeff_le_one hMm_int hFv_int n
  -- Reversed polynomial `P_rev(X) = ∑_{r=0}^n F_v.coeff (n - r) * X^r`
  let P_rev : K[X] := ∑ r ∈ Finset.range (n + 1), C (F_v.coeff (n - r)) * X ^ r
  have hPrev_deg : P_rev.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (F_v.coeff (n - r)) r).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have hPrev_coeff : ∀ j ≤ n, F_v.coeff j = P_rev.coeff (n - j) := by
    intro j hj
    dsimp only [P_rev]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (n - j)]
    · simp [Nat.sub_sub_self hj]
    · intro r _ hr
      rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h => (hr.symm h).elim
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n j)))).elim
  have hPrev_eval : ∀ m ∈ S_nodes, P_rev.eval (m : K) =
      (binaryFormAct n !![1, (m : K); 0, 1] F_v).coeff n := by
    intro m _
    rw [coeff_top_binaryFormAct_upper_shift]
    dsimp only [P_rev]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_bij (fun r _ => n - r) ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n r))
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
      have h2 : r₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
      omega
    · intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ⟨n - j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n j)),
        Nat.sub_sub_self hj'⟩
    · intro r hr
      have hr' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp [Nat.sub_sub_self hr']
  -- Lagrange basis polynomials `L_node m` on `S_nodes = Finset.range (n + 1)`
  let L_node : ℕ → K[X] := fun m =>
    ∏ k ∈ S_nodes.erase m, (C (((m : K) - (k : K))⁻¹) * (X - C (k : K)))
  have hL_deg : ∀ m ∈ S_nodes, (L_node m).natDegree ≤ n := by
    intro m hm
    have hcard_er : (S_nodes.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm, Finset.card_range]; omega
    rw [← hcard_er]
    dsimp only [L_node]
    have hrec :
        ∀ u : Finset ℕ,
          (∏ k ∈ u, (C (((m : K) - (k : K))⁻¹) * (X - C (k : K)))).natDegree ≤ u.card := by
      intro u
      induction u using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih =>
        rw [Finset.prod_cons, Finset.card_cons]
        have hlin : (C (((m : K) - (a : K))⁻¹) * (X - C (a : K))).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by
            rw [Polynomial.natDegree_X_sub_C])
        exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hlin ih).trans (by omega))
    exact hrec (S_nodes.erase m)
  have hL_eval_self : ∀ m ∈ S_nodes, (L_node m).eval (m : K) = 1 := by
    intro m hm
    dsimp only [L_node]
    change Polynomial.evalRingHom (m : K) _ = 1
    rw [map_prod]
    refine Finset.prod_eq_one fun k hk => ?_
    have hmk : m ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hne : (m : K) - (k : K) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmk)
    change (C (((m : K) - (k : K))⁻¹) * (X - C (k : K))).eval (m : K) = 1
    simp [inv_mul_cancel₀ hne]
  have hL_eval_ne : ∀ {m r : ℕ}, m ∈ S_nodes → r ∈ S_nodes → r ≠ m → (L_node m).eval (r : K) = 0 := by
    intro m r _ hr hrm
    dsimp only [L_node]
    change Polynomial.evalRingHom (r : K) _ = 0
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrm, hr⟩) ?_
    change (C (((m : K) - (r : K))⁻¹) * (X - C (r : K))).eval (r : K) = 0
    simp
  have hL_int : ∀ m ∈ S_nodes, ∀ j : ℕ, v ((L_node m).coeff j) ≤ 1 := by
    intro m hm j
    dsimp only [L_node]
    refine finitePlace_poly_prod_coeff_le_one v (S_nodes.erase m) _ (fun k hk i => ?_) j
    have hmk : m ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hv_diff : v ((m : K) - (k : K)) = 1 :=
      finitePlace_nat_sub_eq_one_of_factorial_unit hv_fact hm (Finset.mem_of_mem_erase hk) hmk
    rw [Polynomial.coeff_C_mul, map_mul, map_inv₀, hv_diff, inv_one, one_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    have hvk : v (k : K) ≤ 1 := IsSIntegral.natCast ∅ k v (Finset.notMem_empty v)
    by_cases hi1 : i = 1
    · subst hi1; simp
    · by_cases hi0 : i = 0
      · subst hi0; simpa using hvk
      · have h1 : (if 1 = i then (1 : K) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => (hi1 h.symm).elim
        have h2 : (if i = 0 then (k : K) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => (hi0 h).elim
        rw [h1, h2, sub_zero, map_zero]; exact zero_le_one
  have hPrev_lagrange :
      P_rev = ∑ m ∈ S_nodes, C (P_rev.eval (m : K)) * L_node m := by
    let Q : K[X] := P_rev - ∑ m ∈ S_nodes, C (P_rev.eval (m : K)) * L_node m
    suffices hQ0 : Q = 0 from sub_eq_zero.mp hQ0
    by_contra hQ_ne
    have hQ_deg : Q.natDegree ≤ n := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le hPrev_deg ?_)
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hL_deg m hm)
    have hQ_eval : ∀ r ∈ S_nodes, Q.eval (r : K) = 0 := by
      intro r hr
      have hev_sum :
          (∑ m ∈ S_nodes, C (P_rev.eval (m : K)) * L_node m).eval (r : K) =
            P_rev.eval (r : K) := by
        rw [Polynomial.eval_finsetSum, Finset.sum_eq_single r]
        · rw [Polynomial.eval_mul, Polynomial.eval_C, hL_eval_self r hr, mul_one]
        · intro m hm hmr
          rw [Polynomial.eval_mul, Polynomial.eval_C, hL_eval_ne hm hr hmr.symm, mul_zero]
        · intro hnot; exact (hnot hr).elim
      dsimp only [Q]
      rw [Polynomial.eval_sub, hev_sum, sub_self]
    let T_K : Finset K := S_nodes.image (Nat.cast : ℕ → K)
    have hTK_card : T_K.card = n + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hTK_sub : T_K ⊆ Q.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      exact hQ_eval r hr
    have hle : n + 1 ≤ n := by
      calc
        n + 1 = T_K.card := hTK_card.symm
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card hTK_sub
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ n := hQ_deg
    omega
  have hFv_le_M : ∀ j : ℕ, v (F_v.coeff j) ≤ M_eval := by
    intro j
    by_cases hj : j ≤ n
    · rw [hPrev_coeff j hj, hPrev_lagrange, Polynomial.finsetSum_coeff]
      have hsum_le :
          ∀ u : Finset ℕ, u ⊆ S_nodes →
            v (∑ m ∈ u, (C (P_rev.eval (m : K)) * L_node m).coeff (n - j)) ≤ M_eval := by
        intro u
        induction u using Finset.cons_induction with
        | empty => intro _; rw [Finset.sum_empty, map_zero]; exact hM_nn
        | cons a t _ ih =>
          intro hsub
          have haS : a ∈ S_nodes := hsub (Finset.mem_cons_self a t)
          rw [Finset.sum_cons]
          refine (FinitePlace.add_le v _ _).trans (max_le ?_ (ih fun b hb =>
            hsub (Finset.mem_cons_of_mem hb)))
          rw [Polynomial.coeff_C_mul, map_mul, hPrev_eval a haS]
          have h1 : val_at a ≤ M_eval := Finset.le_sup' val_at haS
          have h2 : v ((L_node a).coeff (n - j)) ≤ 1 := hL_int a haS (n - j)
          calc
            val_at a * v ((L_node a).coeff (n - j))
              ≤ M_eval * 1 := mul_le_mul h1 h2 (apply_nonneg v _) hM_nn
            _ = M_eval := mul_one _
      exact hsum_le S_nodes (Finset.Subset.refl S_nodes)
    · push Not at hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hFv_deg.trans_lt hj), map_zero]
      exact hM_nn
  -- Bound `1 = v (binaryFormDiscr n F_v) = v (binaryFormSylvester n F_v).det ≤ M_eval`
  have h1_le_M : 1 ≤ M_eval := by
    let B_mat := binaryFormSylvester n F_v
    have hn0 : n ≠ 0 := by omega
    let i0 : Fin (n - 1 + n) := ⟨0, by omega⟩
    let i_last : Fin (n - 1 + n) := ⟨2 * n - 2, by omega⟩
    have hi0_ne : i0 ≠ i_last := by
      intro h; have := congrArg Fin.val h; dsimp [i0, i_last] at this; omega
    have hderiv_le_M : ∀ k : ℕ, v (F_v.derivative.coeff k) ≤ M_eval := by
      intro k
      rw [Polynomial.coeff_derivative, map_mul]
      have hc : v ((k : K) + 1) ≤ 1 := by
        rw [← Nat.cast_add_one]
        exact IsSIntegral.natCast ∅ (k + 1) v (Finset.notMem_empty v)
      calc
        v (F_v.coeff (k + 1)) * v ((k : K) + 1)
          ≤ M_eval * 1 := mul_le_mul (hFv_le_M (k + 1)) hc (apply_nonneg v _) hM_nn
        _ = M_eval := mul_one _
    have hsylv_le_M :
        ∀ (i j : Fin (n - 1 + n)),
          v ((F_v.derivative.sylvester F_v (n - 1) n) i j) ≤ M_eval := by
      intro i j
      unfold Polynomial.sylvester
      simp only [Matrix.of_apply]
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Fin.addCases_left]
        split_ifs
        · exact hFv_le_M _
        · rw [map_zero]; exact hM_nn
      | right j₂ =>
        simp only [Fin.addCases_right]
        split_ifs
        · exact hderiv_le_M _
        · rw [map_zero]; exact hM_nn
    have hrow0_le_M : ∀ j : Fin (n - 1 + n), v (B_mat i0 j) ≤ M_eval := by
      intro j
      dsimp only [B_mat]
      unfold binaryFormSylvester
      simp only [hn0, ↓reduceDIte]
      rw [Matrix.updateRow_ne hi0_ne]
      exact hsylv_le_M i0 j
    have hall_le1 : ∀ i j : Fin (n - 1 + n), v (B_mat i j) ≤ 1 := by
      intro i j
      dsimp only [B_mat]
      unfold binaryFormSylvester
      simp only [hn0, ↓reduceDIte]
      by_cases hi : i = i_last
      · subst hi
        rw [Matrix.updateRow_self]
        split_ifs
        · simp
        · exact IsSIntegral.natCast ∅ n v (Finset.notMem_empty v)
        · simp
      · rw [Matrix.updateRow_ne hi]
        exact (hsylv_le_M i j).trans hM_le1
    have hdet_le_M : v B_mat.det ≤ M_eval := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      have hrec :
          ∀ u : Finset (Equiv.Perm (Fin (n - 1 + n))),
            v (∑ σ ∈ u, Equiv.Perm.sign σ • ∏ i : Fin (n - 1 + n), B_mat i (σ i)) ≤ M_eval := by
        intro u
        induction u using Finset.cons_induction with
        | empty => rw [Finset.sum_empty, map_zero]; exact hM_nn
        | cons σ t _ ih =>
          rw [Finset.sum_cons]
          refine (FinitePlace.add_le v _ _).trans (max_le ?_ ih)
          have hsign :
              v (Equiv.Perm.sign σ • ∏ i : Fin (n - 1 + n), B_mat i (σ i)) =
                v (∏ i : Fin (n - 1 + n), B_mat i (σ i)) := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs1 | hsm1
            · rw [hs1, one_smul]
            · rw [hsm1, Units.neg_smul, one_smul, map_neg_eq_map]
          rw [hsign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), map_mul, map_prod]
          have her_le1 : (∏ i ∈ Finset.univ.erase i0, v (B_mat i (σ i))) ≤ 1 := by
            have hp : ∀ w : Finset (Fin (n - 1 + n)),
                (∏ i ∈ w, v (B_mat i (σ i))) ≤ 1 := by
              intro w
              induction w using Finset.cons_induction with
              | empty => simp
              | cons b w' _ ihw =>
                rw [Finset.prod_cons]
                calc
                  v (B_mat b (σ b)) * (∏ i ∈ w', v (B_mat i (σ i)))
                    ≤ 1 * 1 := mul_le_mul (hall_le1 b (σ b)) ihw
                        (Finset.prod_nonneg fun _ _ => apply_nonneg v _) zero_le_one
                  _ = 1 := one_mul 1
            exact hp (Finset.univ.erase i0)
          calc
            v (B_mat i0 (σ i0)) * (∏ i ∈ Finset.univ.erase i0, v (B_mat i (σ i)))
              ≤ M_eval * 1 := mul_le_mul (hrow0_le_M (σ i0)) her_le1
                  (Finset.prod_nonneg fun _ _ => apply_nonneg v _) hM_nn
            _ = M_eval := mul_one _
      exact hrec Finset.univ
    have hv_discr : v B_mat.det = 1 := by
      have h1 := hFv_discr
      unfold binaryFormDiscr at h1
      rw [map_mul, map_pow, map_neg_eq_map, map_one, one_pow, mul_one] at h1
      exact h1
    rwa [hv_discr] at hdet_le_M
  have hM_eq1 : M_eval = 1 := le_antisymm hM_le1 h1_le_M
  obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup' hS_ne val_at
  exact ⟨m, hm, hm_eq.symm.trans hM_eq1⟩

private lemma affineScalePoly_zero_eq_binaryFormAct {K : Type*} [Field K]
    {n : ℕ} {g : K[X]} (hg_deg : g.natDegree = n) {s : K} :
    TruthMines.HyperellipticEffectiveShafarevich.affineScalePoly g s⁻¹ 0 =
      C (s ^ n) * binaryFormAct n !![s⁻¹, 0; 0, 1] g := by
  unfold TruthMines.HyperellipticEffectiveShafarevich.affineScalePoly binaryFormAct
  rw [hg_deg, Polynomial.C_0, add_zero, inv_inv]
  congr 1
  have hg_sum : g = ∑ j ∈ Finset.range (n + 1), C (g.coeff j) * X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range' g (n + 1) (by rw [hg_deg]; exact Nat.lt_succ_self n)]
    refine Finset.sum_congr rfl fun j _ => Polynomial.C_mul_X_pow_eq_monomial.symm
  conv_lhs => rw [hg_sum]
  have hsum_comp :
      ∀ u : Finset ℕ,
        (∑ j ∈ u, C (g.coeff j) * (X : K[X]) ^ j).comp (C s⁻¹ * X) =
          ∑ j ∈ u, (C (g.coeff j) * (X : K[X]) ^ j).comp (C s⁻¹ * X) := by
    intro u
    induction u using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih => rw [Finset.sum_cons, Polynomial.add_comp, ih, Finset.sum_cons]
  rw [hsum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h00 : (!![s⁻¹, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) 0 0 = s⁻¹ := rfl
  have h10 : (!![s⁻¹, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := rfl
  have h01 : (!![s⁻¹, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := rfl
  have h11 : (!![s⁻¹, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := rfl
  rw [h00, h10, h01, h11]
  simp [Polynomial.mul_comp, Polynomial.pow_comp]

/-- Given `F : K[X]` (`F.natDegree = n ≥ 2`, `binaryFormDiscr n F ≠ 0`) admitting a local
`GL₂(K)`-equivalent `v`-integral model `C c_v * binaryFormAct n A_v F` with `v`-adic unit
discriminant at a place `v` where `v (n! : K) = 1`, constructs a global monic `P_Z ∈ (𝓞 K)[X]`
of degree `n` whose discriminant `D_int ∈ 𝓞 K` satisfies `D_int ∉ v.maximalIdeal.asIdeal` and whose
image in `K[X]` has the form `C c''_v * binaryFormAct n B_v F` (`B_v.det ≠ 0`, `c''_v ≠ 0`). -/
lemma exists_ringOfIntegers_monic_moebius_lift_at_place {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn2 : 2 ≤ n) {v : FinitePlace K} (hv_fact : v ((n.factorial : ℕ) : K) = 1)
    {F : K[X]} (hF_deg : F.natDegree = n)
    {c_v : K} {A_v : Matrix (Fin 2) (Fin 2) K}
    (hc_v : c_v ≠ 0) (hA_v : A_v.det ≠ 0)
    (hFv_int : ∀ j : ℕ, v ((C c_v * binaryFormAct n A_v F).coeff j) ≤ 1)
    (hFv_discr : v (binaryFormDiscr n (C c_v * binaryFormAct n A_v F)) = 1) :
    ∃ (B_v : Matrix (Fin 2) (Fin 2) K) (c''_v : K) (P_Z : (𝓞 K)[X]) (D_int : 𝓞 K),
      B_v.det ≠ 0 ∧
      c''_v ≠ 0 ∧
      P_Z.Monic ∧
      P_Z.natDegree = n ∧
      D_int ∉ v.maximalIdeal.asIdeal ∧
      P_Z.map (algebraMap (𝓞 K) K) = C c''_v * binaryFormAct n B_v F ∧
      (P_Z.map (algebraMap (𝓞 K) K)).discr = algebraMap (𝓞 K) K D_int := by
  let F_v : K[X] := C c_v * binaryFormAct n A_v F
  have hFv_deg : F_v.natDegree ≤ n :=
    (Polynomial.natDegree_C_mul_le _ _).trans (binaryFormAct_natDegree_le n A_v F)
  obtain ⟨m, _, hm_unit⟩ :=
    exists_shift_unit_top_coeff_of_unit_binaryFormDiscr hn2 hv_fact hFv_deg hFv_int hFv_discr
  let M_m : Matrix (Fin 2) (Fin 2) K := !![1, (m : K); 0, 1]
  have hMm_det : M_m.det = 1 := by simp [M_m]
  let F_vm : K[X] := binaryFormAct n M_m F_v
  have hFvm_deg_le : F_vm.natDegree ≤ n := binaryFormAct_natDegree_le n M_m F_v
  let b_n : K := F_vm.coeff n
  have hbn_unit : v b_n = 1 := hm_unit
  have hbn_ne : b_n ≠ 0 := by
    intro h0; rw [h0, map_zero] at hbn_unit; norm_num at hbn_unit
  have hFvm_deg : F_vm.natDegree = n :=
    le_antisymm hFvm_deg_le (Polynomial.le_natDegree_of_ne_zero hbn_ne)
  have hMm_int : ∀ r s : Fin 2, v (M_m r s) ≤ 1 := by
    intro r s
    fin_cases r <;> fin_cases s
    · simp [M_m]
    · dsimp [M_m]; exact IsSIntegral.natCast ∅ m v (Finset.notMem_empty v)
    · simp [M_m]
    · simp [M_m]
  have hFvm_int : ∀ j : ℕ, v (F_vm.coeff j) ≤ 1 :=
    GeneralHyperellipticCurve.finitePlace_binaryFormAct_coeff_le_one hMm_int hFv_int
  have hFvm_discr : v (binaryFormDiscr n F_vm) = 1 := by
    dsimp only [F_vm]
    rw [binaryFormDiscr_act hn2 M_m hFv_deg, hMm_det, one_pow, one_mul, hFv_discr]
  let g_v : K[X] := C (b_n⁻¹) * F_vm
  have hgv_deg : g_v.natDegree = n := by
    dsimp only [g_v]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hbn_ne), hFvm_deg]
  have hgv_mon : g_v.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hgv_deg]
    dsimp only [g_v]
    rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hbn_ne]
  have hgv_int : ∀ j : ℕ, v (g_v.coeff j) ≤ 1 := by
    intro j
    dsimp only [g_v]
    rw [Polynomial.coeff_C_mul, map_mul, map_inv₀, hbn_unit, inv_one, one_mul]
    exact hFvm_int j
  have hgv_discr_unit : v g_v.discr = 1 := by
    rw [← binaryFormDiscr_eq_discr hgv_deg]
    dsimp only [g_v]
    rw [binaryFormDiscr_C_mul (by omega), map_mul, map_pow, map_inv₀, hbn_unit, inv_one,
      one_pow, one_mul, hFvm_discr]
  have hgv_discr_ne : binaryFormDiscr n g_v ≠ 0 := by
    rw [binaryFormDiscr_eq_discr hgv_deg]
    intro h0; rw [h0, map_zero] at hgv_discr_unit; norm_num at hgv_discr_unit
  have hgv_sep : g_v.Separable := separable_of_binaryFormDiscr_ne_zero hn2 hgv_deg hgv_discr_ne
  obtain ⟨s, P_Z, D_int, _, hs_ne, hPZ_mon, hPZ_deg, hD_notMem, hPZ_map, hD_map⟩ :=
    exists_global_ringOfIntegers_monic_lift_at_place v hgv_mon hgv_sep
      (by rw [hgv_deg]; omega) hgv_int hgv_discr_unit
  let s_K : K := algebraMap (𝓞 K) K s
  let S_mat : Matrix (Fin 2) (Fin 2) K := !![s_K⁻¹, 0; 0, 1]
  have hS_det : S_mat.det = s_K⁻¹ := by simp [S_mat]
  let B_v : Matrix (Fin 2) (Fin 2) K := S_mat * (M_m * A_v)
  let c''_v : K := s_K ^ n * (b_n⁻¹ * c_v)
  have hBv_det : B_v.det ≠ 0 := by
    dsimp only [B_v]
    rw [Matrix.det_mul, Matrix.det_mul, hS_det, hMm_det, one_mul]
    exact mul_ne_zero (inv_ne_zero hs_ne) hA_v
  have hc''_ne : c''_v ≠ 0 :=
    mul_ne_zero (pow_ne_zero n hs_ne) (mul_ne_zero (inv_ne_zero hbn_ne) hc_v)
  have hPZ_act : P_Z.map (algebraMap (𝓞 K) K) = C c''_v * binaryFormAct n B_v F := by
    rw [hPZ_map, affineScalePoly_zero_eq_binaryFormAct hgv_deg]
    dsimp only [g_v, F_vm, F_v, B_v, c''_v, S_mat, s_K]
    rw [binaryFormAct_C_mul, binaryFormAct_C_mul, binaryFormAct_C_mul,
      ← binaryFormAct_mul M_m A_v hF_deg.le,
      ← binaryFormAct_mul !![(algebraMap (𝓞 K) K s)⁻¹, 0; 0, 1] (M_m * A_v) hF_deg.le]
    simp only [← mul_assoc, ← Polynomial.C_mul]
  exact ⟨B_v, c''_v, P_Z, D_int, hBv_det, hc''_ne, hPZ_mon, hPZ_deg.trans hgv_deg, hD_notMem,
    hPZ_act, hD_map.symm⟩

/-! ## Section 3: Four-Step Root-Tower Unramifiedness & Polynomial Cross-Ratio Height Bound -/

/-- The norm product of finite places in `sUnitSupport (m : K)` (`m ≠ 0`) is bounded by `m ^ d_max`
whenever `Module.finrank ℚ K ≤ d_max`. -/
lemma prod_absNorm_sUnitSupport_natCast_le {K : Type*} [Field K] [NumberField K]
    {d_max m : ℕ} (hdeg_K : Module.finrank ℚ K ≤ d_max) (hm : m ≠ 0) :
    (∏ v ∈ sUnitSupport (m : K) (Nat.cast_ne_zero.mpr hm),
      (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ (m : ℝ) ^ d_max := by
  let hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let S_m : Finset (FinitePlace K) := sUnitSupport (m : K) hm_ne
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  have hd_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
  have hv_pos : ∀ v : FinitePlace K, (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => by
      exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm)
  have hcond := siegelLogConductor_sUnitSupport_natCast_le (K := K) hm
  unfold siegelLogConductor at hcond
  have hsum_le :
      (∑ v ∈ S_m, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        (d_max : ℝ) * Real.log (m : ℝ) := by
    have h1 :
        (∑ v ∈ S_m, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          Real.log (m : ℝ) * (Module.finrank ℚ K : ℝ) :=
      (div_le_iff₀ hd_pos).mp hcond
    calc
      (∑ v ∈ S_m, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        ≤ Real.log (m : ℝ) * (Module.finrank ℚ K : ℝ) := h1
      _ ≤ Real.log (m : ℝ) * (d_max : ℝ) :=
          mul_le_mul_of_nonneg_left hd_le (Real.log_nonneg hm_ge1)
      _ = (d_max : ℝ) * Real.log (m : ℝ) := mul_comm _ _
  have hprod_pos : (0 : ℝ) < ∏ v ∈ S_m, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Finset.prod_pos fun v _ => hv_pos v
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ d_max := pow_pos (zero_lt_one.trans_le hm_ge1) d_max
  rw [← Real.log_le_log_iff hprod_pos hpow_pos,
    Real.log_prod (fun v _ => (hv_pos v).ne'), Real.log_pow]
  exact hsum_le

private lemma isIntegral_of_injective_map {F G : Type*} [Field F] [Field G] [Algebra F G]
    {z : F} (hz : IsIntegral ℤ (algebraMap F G z)) :
    IsIntegral ℤ z := by
  rcases hz with ⟨p, hp_mon, hp_ev⟩
  refine ⟨p, hp_mon, (algebraMap F G).injective ?_⟩
  rw [map_zero, Polynomial.eval₂_eq_eval_map, ← Polynomial.eval_map_apply, Polynomial.map_map,
    show (algebraMap F G).comp (algebraMap ℤ F) = algebraMap ℤ G from RingHom.ext_int _ _,
    ← Polynomial.eval₂_eq_eval_map]
  exact hp_ev

private lemma isIntegral_prod_finset {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (T : Finset ι) (g : ι → A) (hg : ∀ i ∈ T, IsIntegral R (g i)) :
    IsIntegral R (∏ i ∈ T, g i) := by
  induction T using Finset.cons_induction with
  | empty => rw [Finset.prod_empty]; exact isIntegral_one
  | cons a U _ ih =>
    rw [Finset.prod_cons]
    exact (hg a (Finset.mem_cons_self a U)).mul
      (ih fun b hb => hg b (Finset.mem_cons_of_mem hb))

private lemma adjoin_simple_gen_eq_top
    {K G : Type*} [Field K] [Field G] [Algebra K G] [FiniteDimensional K G] (z : G) :
    let F₁ : IntermediateField K G := IntermediateField.adjoin K ({z} : Set G)
    let z₁ : F₁ := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
    Algebra.adjoin K ({z₁} : Set F₁) = ⊤ := by
  intro F₁ z₁
  have hsub : Algebra.adjoin K ({z} : Set G) ≤
      (Algebra.adjoin K ({z₁} : Set F₁)).map F₁.val := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨z₁, Algebra.subset_adjoin (Set.mem_singleton z₁), rfl⟩
  have hF₁_alg : F₁.toSubalgebra = Algebra.adjoin K ({z} : Set G) :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic z)
  rw [eq_top_iff]
  intro w _
  have hw_mem : (w : G) ∈ Algebra.adjoin K ({z} : Set G) := by
    rw [← hF₁_alg]; exact w.2
  rcases hsub hw_mem with ⟨y, hy, hyw⟩
  have hy_eq : y = w := Subtype.ext hyw
  rwa [← hy_eq]

set_option linter.style.haveILetI false in
private lemma adjoin_insert_gen_eq_top
    {K G : Type*} [Field K] [Field G] [Algebra K G] [FiniteDimensional K G]
    (S₀ : Set G) (z : G) :
    let F₀ : IntermediateField K G := IntermediateField.adjoin K S₀
    let F₁ : IntermediateField K G := IntermediateField.adjoin K (insert z S₀)
    have hle : F₀ ≤ F₁ := IntermediateField.adjoin_le_iff.mpr fun _ hx =>
      IntermediateField.subset_adjoin K (insert z S₀) (Set.mem_insert_of_mem z hx)
    letI : Algebra F₀ F₁ := (IntermediateField.inclusion hle).toAlgebra
    let z₁ : F₁ := ⟨z, IntermediateField.subset_adjoin K (insert z S₀) (Set.mem_insert z S₀)⟩
    Algebra.adjoin F₀ ({z₁} : Set F₁) = ⊤ := by
  intro F₀ F₁ hle z₁
  letI : Algebra F₀ F₁ := (IntermediateField.inclusion hle).toAlgebra
  letI : IsScalarTower K F₀ F₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower F₀ F₁ G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional F₀ F₁ := FiniteDimensional.left F₀ F₁ G
  have htop : IntermediateField.adjoin F₀ ({z₁} : Set F₁) = ⊤ := by
    let M : IntermediateField F₀ F₁ := IntermediateField.adjoin F₀ ({z₁} : Set F₁)
    let M_G : IntermediateField K G := (M.restrictScalars K).map F₁.val
    have hF₁_le : F₁ ≤ M_G := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxS
      · exact ⟨z₁, IntermediateField.mem_adjoin_simple_self F₀ z₁, rfl⟩
      · let x₀ : F₀ := ⟨x, IntermediateField.subset_adjoin K S₀ hxS⟩
        exact ⟨algebraMap F₀ F₁ x₀, M.algebraMap_mem x₀, rfl⟩
    rw [eq_top_iff]
    intro y _
    rcases hF₁_le y.2 with ⟨w, hw, hwy⟩
    have hwy' : w = y := Subtype.ext hwy
    rwa [← hwy']
  have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := F₀) z₁)
  rw [htop] at h1
  exact h1.symm

private lemma aeval_derivative_mem_differentIdeal_of_monic
    (F₀ F₁ : Type*) [Field F₀] [NumberField F₀] [Field F₁] [NumberField F₁] [Algebra F₀ F₁]
    (τ : 𝓞 F₁) (hadj : Algebra.adjoin F₀ ({algebraMap (𝓞 F₁) F₁ τ} : Set F₁) = ⊤)
    (P : (𝓞 F₀)[X]) (hP_monic : P.Monic) (hP_eval : Polynomial.aeval τ P = 0) :
    Polynomial.aeval τ (Polynomial.derivative P) ∈ differentIdeal (𝓞 F₀) (𝓞 F₁) := by
  let _ : Algebra (𝓞 F₀) F₁ := ((algebraMap F₀ F₁).comp (algebraMap (𝓞 F₀) F₀)).toAlgebra
  have _ : IsScalarTower (𝓞 F₀) F₀ F₁ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (𝓞 F₀) (𝓞 F₁) F₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsSeparable F₀ F₁ := Algebra.IsSeparable.of_integral F₀ F₁
  have hτ_int : IsIntegral (𝓞 F₀) τ := ⟨P, hP_monic, by simpa [Polynomial.aeval_def] using hP_eval⟩
  obtain ⟨G_div, hPG⟩ := minpoly.isIntegrallyClosed_dvd hτ_int hP_eval
  have hderiv :
      Polynomial.derivative P =
        Polynomial.derivative (minpoly (𝓞 F₀) τ) * G_div +
          minpoly (𝓞 F₀) τ * Polynomial.derivative G_div := by
    rw [hPG, Polynomial.derivative_mul]
  have heval_d :
      Polynomial.aeval τ (Polynomial.derivative P) =
        Polynomial.aeval τ (Polynomial.derivative (minpoly (𝓞 F₀) τ)) *
          Polynomial.aeval τ G_div := by
    rw [hderiv, map_add, map_mul, map_mul, minpoly.aeval (𝓞 F₀) τ, zero_mul, add_zero]
  rw [heval_d]
  exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 F₀) F₀ F₁ τ hadj)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
private lemma differentIdeal_tower_mul
    (F₀ F₁ F₂ : Type*) [Field F₀] [NumberField F₀]
    [Field F₁] [NumberField F₁] [Field F₂] [NumberField F₂]
    [Algebra F₀ F₁] [Algebra F₁ F₂] [Algebra F₀ F₂] [IsScalarTower F₀ F₁ F₂]
    [IsScalarTower (𝓞 F₀) (𝓞 F₁) (𝓞 F₂)] :
    differentIdeal (𝓞 F₀) (𝓞 F₂) =
      differentIdeal (𝓞 F₁) (𝓞 F₂) *
        (differentIdeal (𝓞 F₀) (𝓞 F₁)).map (algebraMap (𝓞 F₁) (𝓞 F₂)) :=
  differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 F₀) (𝓞 F₁) (𝓞 F₂)

/-- Single step of monic root factorization over `𝓞 F₀ ⊆ 𝓞 F₁` inside an ambient field `G`. -/
private lemma monic_root_step
    {F₀ F₁ G : Type*} [Field F₀] [NumberField F₀] [Field F₁] [NumberField F₁]
    [Field G] [NumberField G] [Algebra F₀ F₁] [Algebra F₀ G] [Algebra F₁ G]
    [IsScalarTower F₀ F₁ G]
    {P : (𝓞 F₀)[X]} (hP_mon : P.Monic)
    {η_F₁ : F₁} (hη_int : IsIntegral ℤ (algebraMap F₁ G η_F₁))
    (hadj : Algebra.adjoin F₀ ({η_F₁} : Set F₁) = ⊤)
    (hev : (P.map ((algebraMap F₀ G).comp (algebraMap (𝓞 F₀) F₀))).eval (algebraMap F₁ G η_F₁) = 0) :
    ∃ (Q : (𝓞 F₁)[X]) (d : 𝓞 F₁),
      Q.Monic ∧
      P.map ((algebraMap F₀ G).comp (algebraMap (𝓞 F₀) F₀)) =
        (X - C (algebraMap F₁ G η_F₁)) *
          Q.map ((algebraMap F₁ G).comp (algebraMap (𝓞 F₁) F₁)) ∧
      d ∈ differentIdeal (𝓞 F₀) (𝓞 F₁) ∧
      algebraMap F₁ G (algebraMap (𝓞 F₁) F₁ d) =
        (P.map ((algebraMap F₀ G).comp (algebraMap (𝓞 F₀) F₀))).derivative.eval
          (algebraMap F₁ G η_F₁) := by
  let ψ₀ : 𝓞 F₀ →+* G := (algebraMap F₀ G).comp (algebraMap (𝓞 F₀) F₀)
  let ψ₁ : 𝓞 F₁ →+* G := (algebraMap F₁ G).comp (algebraMap (𝓞 F₁) F₁)
  have hψ₁_inj : Function.Injective ψ₁ :=
    (algebraMap F₁ G).injective.comp (IsFractionRing.injective (𝓞 F₁) F₁)
  have hψ_comp : ψ₁.comp (algebraMap (𝓞 F₀) (𝓞 F₁)) = ψ₀ := by
    ext x
    exact (IsScalarTower.algebraMap_apply F₀ F₁ G (algebraMap (𝓞 F₀) F₀ x)).symm
  let τ : 𝓞 F₁ := ⟨η_F₁, isIntegral_of_injective_map hη_int⟩
  have hτ_coe : algebraMap (𝓞 F₁) F₁ τ = η_F₁ := rfl
  have hψ₁_τ : ψ₁ τ = algebraMap F₁ G η_F₁ := rfl
  have hψ₁_aeval : ∀ R_poly : (𝓞 F₀)[X],
      ψ₁ (Polynomial.aeval τ R_poly) = (R_poly.map ψ₀).eval (algebraMap F₁ G η_F₁) := by
    intro R_poly
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hψ_comp, hψ₁_τ, Polynomial.eval_map]
  have hτ_eval : Polynomial.aeval τ P = 0 := by
    apply hψ₁_inj
    rw [map_zero, hψ₁_aeval]
    exact hev
  let d : 𝓞 F₁ := Polynomial.aeval τ P.derivative
  have hd_mem : d ∈ differentIdeal (𝓞 F₀) (𝓞 F₁) :=
    aeval_derivative_mem_differentIdeal_of_monic F₀ F₁ τ (by rwa [hτ_coe]) P hP_mon hτ_eval
  have hd_val : ψ₁ d = (P.map ψ₀).derivative.eval (algebraMap F₁ G η_F₁) := by
    dsimp only [d]
    rw [hψ₁_aeval, Polynomial.derivative_map]
  let P_OF₁ : (𝓞 F₁)[X] := P.map (algebraMap (𝓞 F₀) (𝓞 F₁))
  have hP_OF₁_mon : P_OF₁.Monic := hP_mon.map _
  have hP_OF₁_root : P_OF₁.IsRoot τ := by
    change P_OF₁.eval τ = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hτ_eval
  obtain ⟨Q, hQ_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hP_OF₁_root
  have hQ_mon : Q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hQ_eq
    rw [hP_OF₁_mon.leadingCoeff, Polynomial.leadingCoeff_mul,
      (Polynomial.monic_X_sub_C τ).leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hfact_G :
      P.map ψ₀ = (X - C (algebraMap F₁ G η_F₁)) * Q.map ψ₁ := by
    have hmap : P_OF₁.map ψ₁ = P.map ψ₀ := by
      dsimp only [P_OF₁]
      rw [Polynomial.map_map, hψ_comp]
    rw [← hmap, hQ_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, hψ₁_τ]
  exact ⟨Q, d, hQ_mon, hfact_G, hd_mem, hd_val⟩

/-- Properties of the Möbius-transformed roots `g_v(α)` (`α ∈ R`) of a monic lift
`P_Z ∈ (𝓞 K)[X]` satisfying `P_Z.map (algebraMap (𝓞 K) K) = C c''_v * binaryFormAct n B_v F`. -/
private lemma moebius_monic_roots_factorization
    {K G : Type*} [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G]
    {n : ℕ} (hn2 : 2 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n) (hF_sep : F.Separable)
    (hsp : (F.map (algebraMap K G)).Splits)
    {B_v : Matrix (Fin 2) (Fin 2) K} (hBv_det : B_v.det ≠ 0)
    {c''_v : K} (_hc''_ne : c''_v ≠ 0)
    {P_Z : (𝓞 K)[X]} (hPZ_mon : P_Z.Monic) (hPZ_deg : P_Z.natDegree = n)
    {D_int : 𝓞 K}
    (hPZ_act : P_Z.map (algebraMap (𝓞 K) K) = C c''_v * binaryFormAct n B_v F)
    (hD_map : (P_Z.map (algebraMap (𝓞 K) K)).discr = algebraMap (𝓞 K) K D_int) :
    let φ := algebraMap K G
    let ψ₀ := φ.comp (algebraMap (𝓞 K) K)
    let R := (F.map φ).roots.toFinset
    let u_v : G → G := fun α => φ (B_v 0 0) - α * φ (B_v 0 1)
    let g_v : G → G := fun α => -(φ (B_v 1 0) - α * φ (B_v 1 1)) / u_v α
    (∀ α ∈ R, u_v α ≠ 0) ∧
    Set.InjOn g_v R ∧
    P_Z.map ψ₀ = ∏ α ∈ R, (X - C (g_v α)) ∧
    (∀ α ∈ R, IsIntegral ℤ (g_v α)) ∧
    (∀ {α β : G}, α ∈ R → β ∈ R → α ≠ β →
      ∃ Q_rem : 𝓞 G,
        (g_v α - g_v β) * algebraMap (𝓞 G) G Q_rem =
          (-1 : G) ^ (n * (n - 1) / 2) * ψ₀ D_int) ∧
    (∀ α ∈ R,
      ∃ w_α : G, IsIntegral ℤ w_α ∧
        ((P_Z.map ψ₀).derivative.eval (g_v α)) * w_α = ψ₀ D_int) := by
  intro φ ψ₀ R u_v g_v
  have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have han : F.coeff n ≠ 0 := by rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
  have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hF_sep.map
  have hdeg_G : (F.map φ).natDegree = n :=
    (F.natDegree_map_eq_of_injective φ.injective).trans hF_deg
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_G]
  -- Factor `F.map φ` into linear factors over `R`
  have hFG_fact : F.map φ = C (φ (F.coeff n)) * ∏ α ∈ R, (C 1 * X + C (-α)) := by
    let F_mon : K[X] := C ((F.coeff n)⁻¹) * F
    have hmon_G : (F_mon.map φ).Monic := by
      have hm : F_mon.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          Polynomial.natDegree_C_mul (inv_ne_zero han), hF_deg]
        dsimp only [F_mon]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ han]
      exact hm.map φ
    have hsp_mon : (F_mon.map φ).Splits := by
      dsimp only [F_mon]; rw [Polynomial.map_mul, Polynomial.map_C]
      exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
    have hnd_mon : (F_mon.map φ).roots.Nodup := by
      dsimp only [F_mon]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero han))]
      exact hnodup
    have hr_mon : (F_mon.map φ).roots.toFinset = R := by
      dsimp only [F_mon, R]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero han))]
    have h1 := hsp_mon.eq_prod_roots_of_monic hmon_G
    have h2 : ((F_mon.map φ).roots.map fun a => X - C a).prod = ∏ α ∈ R, (X - C α) := by
      rw [← hr_mon]
      have hrec : ∀ (s : Multiset G), s.Nodup →
          (s.map fun a => (X - C a : G[X])).prod = ∏ α ∈ s.toFinset, (X - C α) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          obtain ⟨ha_not, ht_nd⟩ := Multiset.nodup_cons.mp hs
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
            Finset.prod_insert (Multiset.mem_toFinset.not.mpr ha_not), ih ht_nd]
      exact hrec _ hnd_mon
    rw [h2] at h1
    have hFeq : F = C (F.coeff n) * F_mon := by
      dsimp only [F_mon]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ han, Polynomial.C_1, one_mul]
    have hmap_eq := congrArg (Polynomial.map φ) hFeq
    rw [hmap_eq, Polynomial.map_mul, Polynomial.map_C, h1]
    congr 1
    refine Finset.prod_congr rfl fun α _ => by simp [sub_eq_add_neg]
  let w_v : G → G := fun α => φ (B_v 1 0) - α * φ (B_v 1 1)
  have hPZG_map : P_Z.map ψ₀ = (P_Z.map (algebraMap (𝓞 K) K)).map φ := by
    dsimp only [ψ₀]; rw [Polynomial.map_map]
  have hPZG_lin :
      P_Z.map ψ₀ = C (φ c''_v * φ (F.coeff n)) * ∏ α ∈ R, (C (u_v α) * X + C (w_v α)) := by
    rw [hPZG_map, hPZ_act, Polynomial.map_mul, Polynomial.map_C, binaryFormAct_map, hFG_fact,
      binaryFormAct_C_mul, ← mul_assoc, ← Polynomial.C_mul, ← hcard_R,
      binaryFormAct_finset_prod_linear]
    congr 1
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [binaryFormAct_linear]
    simp [u_v, w_v, sub_eq_add_neg]
  have hprod_coeff :
      ∀ (s : Finset G),
        (∏ α ∈ s, (C (u_v α) * X + C (w_v α) : G[X])).coeff s.card = ∏ α ∈ s, u_v α ∧
          (∏ α ∈ s, (C (u_v α) * X + C (w_v α) : G[X])).natDegree ≤ s.card := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih =>
      rw [Finset.prod_cons, Finset.card_cons, Finset.prod_cons]
      have hlin_deg : (C (u_v a) * X + C (w_v a) : G[X]).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        · simp
      have hdeg_p :
          ((C (u_v a) * X + C (w_v a)) * ∏ α ∈ t, (C (u_v α) * X + C (w_v α))).natDegree ≤
            t.card + 1 :=
        Polynomial.natDegree_mul_le.trans
          ((Nat.add_le_add hlin_deg ih.2).trans (by omega))
      refine ⟨?_, hdeg_p⟩
      have hX_t :
          (C (u_v a) * X * ∏ α ∈ t, (C (u_v α) * X + C (w_v α))).coeff (t.card + 1) =
            u_v a * ∏ α ∈ t, u_v α := by
        have hrw :
            C (u_v a) * X * ∏ α ∈ t, (C (u_v α) * X + C (w_v α)) =
              (C (u_v a) * ∏ α ∈ t, (C (u_v α) * X + C (w_v α))) * X := by ring
        rw [hrw, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, ih.1]
      have hvan :
          (C (w_v a) * ∏ α ∈ t, (C (u_v α) * X + C (w_v α))).coeff (t.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (((Polynomial.natDegree_C_mul_le _ _).trans ih.2).trans_lt (Nat.lt_succ_self _))
      rw [add_mul, Polynomial.coeff_add, hX_t, hvan, add_zero]
  have hlc_one : (φ c''_v * φ (F.coeff n)) * ∏ α ∈ R, u_v α = 1 := by
    have hc := congrArg (fun p : G[X] => p.coeff n) hPZG_lin
    have hPZ_lc : (P_Z.map ψ₀).coeff n = 1 := by
      have hm : (P_Z.map ψ₀).Monic := hPZ_mon.map ψ₀
      have hd : (P_Z.map ψ₀).natDegree = n := by rw [hPZ_mon.natDegree_map ψ₀, hPZ_deg]
      rw [← hd]; exact hm.leadingCoeff
    rw [hPZ_lc, Polynomial.coeff_C_mul] at hc
    have hp1 := (hprod_coeff R).1
    rw [hcard_R] at hp1
    rw [hp1] at hc
    exact hc.symm
  have hprod_u_ne : ∏ α ∈ R, u_v α ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hlc_one; exact zero_ne_one hlc_one
  have hu_ne : ∀ α ∈ R, u_v α ≠ 0 := fun α hα h0 => hprod_u_ne (Finset.prod_eq_zero hα h0)
  have hg_diff :
      ∀ {α β : G}, α ∈ R → β ∈ R →
        g_v α - g_v β = (φ B_v.det * (α - β)) / (u_v α * u_v β) := by
    intro α β hα hβ
    dsimp only [g_v]
    rw [div_sub_div _ _ (hu_ne α hα) (hu_ne β hβ)]
    congr 1
    dsimp only [u_v, w_v]
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul]
    ring
  have hg_inj : Set.InjOn g_v R := by
    intro α hα β hβ hgab
    by_contra hne
    have hd := hg_diff hα hβ
    rw [hgab, sub_self] at hd
    exact div_ne_zero
      (mul_ne_zero ((map_ne_zero φ).mpr hBv_det) (sub_ne_zero.mpr hne))
      (mul_ne_zero (hu_ne α hα) (hu_ne β hβ))
      hd.symm
  have hPZG_prod : P_Z.map ψ₀ = ∏ α ∈ R, (X - C (g_v α)) := by
    rw [hPZG_lin]
    have hterm : ∀ α ∈ R, C (u_v α) * X + C (w_v α) = C (u_v α) * (X - C (g_v α)) := by
      intro α hα
      dsimp only [g_v, w_v]
      rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ (hu_ne α hα), Polynomial.C_neg]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← mul_assoc]
    have hC_prod : (∏ α ∈ R, C (u_v α)) = C (∏ α ∈ R, u_v α) := by
      induction R using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih => rw [Finset.prod_cons, Finset.prod_cons, Polynomial.C_mul, ih]
    rw [hC_prod, ← Polynomial.C_mul, hlc_one, Polynomial.C_1, one_mul]
  have hg_int_Z : ∀ α ∈ R, IsIntegral ℤ (g_v α) := by
    intro α hα
    let _ : Algebra (𝓞 K) G := ψ₀.toAlgebra
    have _ : IsScalarTower ℤ (𝓞 K) G := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
    have hev : (P_Z.map (algebraMap (𝓞 K) G)).eval (g_v α) = 0 := by
      change (P_Z.map ψ₀).eval (g_v α) = 0
      rw [hPZG_prod]
      change Polynomial.evalRingHom (g_v α) (∏ x ∈ R, (X - C (g_v x) : G[X])) = 0
      rw [map_prod, Finset.prod_eq_zero_iff]
      exact ⟨α, hα, by change (X - C (g_v α) : G[X]).eval (g_v α) = 0; simp⟩
    exact isIntegral_trans (R := ℤ) (A := 𝓞 K) (g_v α)
      ⟨P_Z, hPZ_mon, by rwa [← Polynomial.eval_map]⟩
  -- Identify roots and discriminant of `P_Z.map (algebraMap (𝓞 K) K)` over `G`
  let P_K : K[X] := P_Z.map (algebraMap (𝓞 K) K)
  have hPK_mon : P_K.Monic := hPZ_mon.map _
  have hPK_deg : P_K.natDegree = n := by rw [hPZ_mon.natDegree_map, hPZ_deg]
  have hPKG_eq : P_K.map φ = ∏ β ∈ R.image g_v, (X - C β) := by
    rw [← hPZG_map, hPZG_prod, Finset.prod_image fun x hx y hy h => hg_inj hx hy h]
  have hPKG_sp : (P_K.map φ).Splits := by
    rw [hPKG_eq]
    have hrec : ∀ s : Finset G, (∏ β ∈ s, (X - C β : G[X])).Splits := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t _ ih =>
        rw [Finset.prod_cons]; exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C a) ih
    exact hrec (R.image g_v)
  have hPK_sep : P_K.Separable := by
    rw [← Polynomial.separable_map φ, hPKG_eq]
    exact Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h
  have hPKG_roots : (P_K.map φ).roots.toFinset = R.image g_v := by
    ext β
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hPK_mon.map φ).ne_zero,
      Polynomial.IsRoot, hPKG_eq]
    have hev : (∏ x ∈ R.image g_v, (X - C x : G[X])).eval β = ∏ x ∈ R.image g_v, (β - x) := by
      change Polynomial.evalRingHom β _ = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun x _ => by change (X - C x : G[X]).eval β = β - x; simp
    rw [hev, Finset.prod_eq_zero_iff]
    simp only [sub_eq_zero]
    exact ⟨fun ⟨γ, hγ, hβγ⟩ => hβγ ▸ hγ, fun hβ => ⟨β, hβ, rfl⟩⟩
  have hprod_D := prod_root_diffs_eq_sign_mul_discr hPK_mon hPK_sep
    (by rw [hPK_deg]; omega) hPKG_sp
  dsimp only at hprod_D
  rw [hPK_deg, hPKG_roots, hD_map] at hprod_D
  have hψ₀_D : φ (algebraMap (𝓞 K) K D_int) = ψ₀ D_int := rfl
  rw [hψ₀_D] at hprod_D
  have hmem_im_int : ∀ β ∈ R.image g_v, IsIntegral ℤ β := by
    intro β hβ
    rcases Finset.mem_image.mp hβ with ⟨z, hz, rfl⟩
    exact hg_int_Z z hz
  refine ⟨hu_ne, hg_inj, hPZG_prod, hg_int_Z, ?_, ?_⟩
  · intro α β hα hβ hne
    have hα_im : g_v α ∈ R.image g_v := Finset.mem_image_of_mem _ hα
    have hβ_er : g_v β ∈ (R.image g_v).erase (g_v α) :=
      Finset.mem_erase.mpr ⟨fun h => hne (hg_inj hα hβ h.symm), Finset.mem_image_of_mem _ hβ⟩
    let rem_val : G :=
      (∏ γ ∈ ((R.image g_v).erase (g_v α)).erase (g_v β), (g_v α - γ)) *
        ∏ γ₁ ∈ (R.image g_v).erase (g_v α),
          ∏ γ₂ ∈ (R.image g_v).erase γ₁, (γ₁ - γ₂)
    have hint_rem : IsIntegral ℤ rem_val := by
      refine IsIntegral.mul ?_ ?_
      · exact isIntegral_prod_finset _ _ fun γ hγ =>
          (hg_int_Z α hα).sub
            (hmem_im_int γ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hγ)))
      · exact isIntegral_prod_finset _ _ fun γ₁ hγ₁ =>
          isIntegral_prod_finset _ _ fun γ₂ hγ₂ =>
            (hmem_im_int γ₁ (Finset.mem_of_mem_erase hγ₁)).sub
              (hmem_im_int γ₂ (Finset.mem_of_mem_erase hγ₂))
    refine ⟨⟨rem_val, hint_rem⟩, ?_⟩
    change (g_v α - g_v β) * rem_val = (-1 : G) ^ (n * (n - 1) / 2) * ψ₀ D_int
    rw [← hprod_D]
    conv_rhs => rw [← Finset.mul_prod_erase (R.image g_v) _ hα_im]
    conv_rhs =>
      arg 1
      rw [← Finset.mul_prod_erase ((R.image g_v).erase (g_v α)) _ hβ_er]
    dsimp only [rem_val]
    ring
  · intro α hα
    have hnodup_PK : (P_K.map φ).roots.Nodup := Polynomial.nodup_roots hPK_sep.map
    have hmem_roots : g_v α ∈ (P_K.map φ).roots := by
      rw [← Multiset.mem_toFinset, hPKG_roots]
      exact Finset.mem_image_of_mem _ hα
    have hderiv_eq :
        (P_Z.map ψ₀).derivative.eval (g_v α) =
          ∏ β ∈ (R.image g_v).erase (g_v α), (g_v α - β) := by
      rw [hPZG_map, hPKG_sp.eval_root_derivative (hPK_mon.map φ) hmem_roots]
      have her_eq : ((P_K.map φ).roots.erase (g_v α)).toFinset = (R.image g_v).erase (g_v α) := by
        ext x
        rw [Multiset.mem_toFinset, hnodup_PK.mem_erase_iff, ← Multiset.mem_toFinset, hPKG_roots,
          Finset.mem_erase]
      rw [← her_eq]
      have hrec : ∀ (s : Multiset G), s.Nodup →
          (s.map fun a => g_v α - a).prod = ∏ x ∈ s.toFinset, (g_v α - x) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          obtain ⟨ha_not, ht_nd⟩ := Multiset.nodup_cons.mp hs
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
            Finset.prod_insert (Multiset.mem_toFinset.not.mpr ha_not), ih ht_nd]
      exact hrec _ (hnodup_PK.erase _)
    let w_α : G :=
      (-1 : G) ^ (n * (n - 1) / 2) *
        ∏ γ₁ ∈ (R.image g_v).erase (g_v α),
          ∏ γ₂ ∈ (R.image g_v).erase γ₁, (γ₁ - γ₂)
    have hw_int : IsIntegral ℤ w_α := by
      refine IsIntegral.mul
        (NumberField.RingOfIntegers.isIntegral_coe ((-1 : 𝓞 G) ^ (n * (n - 1) / 2))) ?_
      exact isIntegral_prod_finset _ _ fun γ₁ hγ₁ =>
        isIntegral_prod_finset _ _ fun γ₂ hγ₂ =>
          (hmem_im_int γ₁ (Finset.mem_of_mem_erase hγ₁)).sub
            (hmem_im_int γ₂ (Finset.mem_of_mem_erase hγ₂))
    refine ⟨w_α, hw_int, ?_⟩
    rw [hderiv_eq]
    dsimp only [w_α]
    have hmul_er := Finset.mul_prod_erase (R.image g_v)
      (fun γ₁ => ∏ γ₂ ∈ (R.image g_v).erase γ₁, (γ₁ - γ₂))
      (Finset.mem_image_of_mem _ hα)
    have hsign_sq :
        (-1 : G) ^ (n * (n - 1) / 2) * (-1 : G) ^ (n * (n - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (∏ β ∈ (R.image g_v).erase (g_v α), (g_v α - β)) *
          ((-1 : G) ^ (n * (n - 1) / 2) *
            ∏ γ₁ ∈ (R.image g_v).erase (g_v α),
              ∏ γ₂ ∈ (R.image g_v).erase γ₁, (γ₁ - γ₂))
        = (-1 : G) ^ (n * (n - 1) / 2) *
            ((∏ β ∈ (R.image g_v).erase (g_v α), (g_v α - β)) *
              ∏ γ₁ ∈ (R.image g_v).erase (g_v α),
                ∏ γ₂ ∈ (R.image g_v).erase γ₁, (γ₁ - γ₂)) := by ring
      _ = (-1 : G) ^ (n * (n - 1) / 2) *
            ((-1 : G) ^ (n * (n - 1) / 2) * ψ₀ D_int) := by rw [hmul_er, hprod_D]
      _ = ψ₀ D_int := by rw [← mul_assoc, hsign_sq, one_mul]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Polynomial Four-Root Cross-Ratio Height Theorem (`[K(λ) : K] ≤ r_n`)**:
For every degree `n ≥ 4`, degree bound `d_max : ℕ`, and `ε > 0`, with
`r_n := crossRatioOrbitBound n = n(n - 1)(n - 2)(n - 3) / 4`, there exists an explicit constant
`C_cr > 0` (depending only on `n, d_max, ε`) such that for every number field `K`
(`Module.finrank ℚ K ≤ d_max`), every finite set `S : Finset (FinitePlace K)`, every polynomial
`F : K[X]` (`F.natDegree = n`, `binaryFormDiscr n F ≠ 0`) admitting local `GL₂(K)`-equivalent
`v`-integral unit-discriminant models at all places `v ∉ S` with `v (n! : K) = 1`, every Galois
splitting extension `G / K` (`[Field G] [NumberField G] [Algebra K G] [IsGalois K G]`,
`(F.map (algebraMap K G)).Splits`), and every quadruple of pairwise distinct roots
`θ₁, θ₂, θ₃, θ₄ ∈ (F.map (algebraMap K G)).roots.toFinset`:
`absoluteLogHeight (fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤ C_cr * |discr K|^{r_n + ε} * (∏ v ∈ S, N(v))^{r_n - 1 + ε}`. -/
theorem four_root_cross_ratio_height_bound
    (n : ℕ) (hn4 : 4 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let r_n : ℕ := crossRatioOrbitBound n
    ∃ C_cr : ℝ, 0 < C_cr ∧
      ∀ {K G : Type u} [Field K] [NumberField K] [Field G] [NumberField G]
        [Algebra K G] [IsGalois K G],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (F : K[X]),
          F.natDegree = n →
          binaryFormDiscr n F ≠ 0 →
          (F.map (algebraMap K G)).Splits →
          (∀ v : FinitePlace K,
            v ∉ S → v ((n.factorial : ℕ) : K) = 1 →
              ∃ (c_v : K) (A_v : Matrix (Fin 2) (Fin 2) K),
                c_v ≠ 0 ∧ A_v.det ≠ 0 ∧
                (∀ j : ℕ, v ((C c_v * binaryFormAct n A_v F).coeff j) ≤ 1) ∧
                v (binaryFormDiscr n (C c_v * binaryFormAct n A_v F)) = 1) →
          ∀ {θ₁ θ₂ θ₃ θ₄ : G},
            θ₁ ∈ (F.map (algebraMap K G)).roots.toFinset →
            θ₂ ∈ (F.map (algebraMap K G)).roots.toFinset →
            θ₃ ∈ (F.map (algebraMap K G)).roots.toFinset →
            θ₄ ∈ (F.map (algebraMap K G)).roots.toFinset →
            θ₁ ≠ θ₂ → θ₁ ≠ θ₃ → θ₁ ≠ θ₄ → θ₂ ≠ θ₃ → θ₂ ≠ θ₄ → θ₃ ≠ θ₄ →
            absoluteLogHeight (fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤
              C_cr * |(NumberField.discr K : ℝ)| ^ ((r_n : ℝ) + ε) *
                (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                  (((r_n - 1 : ℕ) : ℝ) + ε) := by
  intro r_n
  have hr_ge6 : 6 ≤ r_n := crossRatioOrbitBound_ge_six hn4
  have hr_rpos : (0 : ℝ) < (r_n : ℝ) := by exact_mod_cast (show 0 < r_n by omega)
  let ε₁ : ℝ := ε / (2 * (r_n : ℝ))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨C_abc, hC_abc_pos, habc⟩ :=
    linear_discriminant_uniform_abc_eps_subexponential.{u} (r_n * d_max) hε₁ hε₁
  let C_cr : ℝ :=
    2 * C_abc *
      (((r_n : ℝ) ^ (r_n * (r_n * d_max) ^ 2)) ^ (1 + ε₁)) *
      (((n.factorial : ℝ) ^ d_max) ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁))) *
      Real.exp (ε₁ * (d_max : ℝ) * Real.log (n.factorial : ℝ))
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hC_cr_pos : 0 < C_cr := by
    dsimp only [C_cr]
    exact mul_pos
      (mul_pos
        (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
        (Real.rpow_pos_of_pos (pow_pos hfact_pos d_max) _))
      (Real.exp_pos _)
  refine ⟨C_cr, hC_cr_pos, ?_⟩
  intro K G _ _ _ _ _ _ hdeg_K S F hF_deg hF_discr hsp hlocal
    θ₁ θ₂ θ₃ θ₄ hθ₁ hθ₂ hθ₃ hθ₄ h12 h13 h14 h23 h24 h34
  have hn2 : 2 ≤ n := by omega
  have hF_sep : F.Separable := separable_of_binaryFormDiscr_ne_zero hn2 hF_deg hF_discr
  letI : IsScalarTower ℚ K G := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional K G := FiniteDimensional.right ℚ K G
  let φ := algebraMap K G
  let ψ₀ : 𝓞 K →+* G := φ.comp (algebraMap (𝓞 K) K)
  let lam : G := fourRootCrossRatio θ₁ θ₂ θ₃ θ₄
  let E : IntermediateField K G := IntermediateField.adjoin K ({lam} : Set G)
  letI : NumberField E := NumberField.of_intermediateField E
  letI : FiniteDimensional K E := FiniteDimensional.left K E G
  letI : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hm_ge1 : 1 ≤ Module.finrank K E := Module.finrank_pos
  have hm_le_rn : Module.finrank K E ≤ r_n :=
    finrank_adjoin_fourRootCrossRatio_le hn4 hF_deg hF_sep hsp
      hθ₁ hθ₂ hθ₃ hθ₄ h12 h13 h14 h23 h24 h34
  have hdeg_E_rat : Module.finrank ℚ E ≤ r_n * d_max := by
    rw [← Module.finrank_mul_finrank ℚ K E, mul_comm]
    exact Nat.mul_le_mul hm_le_rn hdeg_K
  let u_E : E := ⟨lam, IntermediateField.mem_adjoin_simple_self K lam⟩
  have huE_G : algebraMap E G u_E = lam := rfl
  have hlam_ne0 : lam ≠ 0 := fourRootCrossRatio_ne_zero h13 h14 h23 h24
  have hlam_ne1 : lam ≠ 1 := fourRootCrossRatio_ne_one h12 h14 h23 h34
  have huE_0 : u_E ≠ 0 := fun h0 => hlam_ne0 (by rw [← huE_G, h0, map_zero])
  have huE_1 : u_E ≠ 1 := fun h1 => hlam_ne1 (by rw [← huE_G, h1, map_one])
  -- Enlarged place set `S_n = S ∪ sUnitSupport (n! : K)`
  have hnfact_ne : ((n.factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let S_fact : Finset (FinitePlace K) := sUnitSupport ((n.factorial : ℕ) : K) hnfact_ne
  let S_n : Finset (FinitePlace K) := S ∪ S_fact
  -- 1. Bound `logarithmicRadical u_E ≤ [K : ℚ] * siegelLogConductor S_n`
  have hrad_uE :
      logarithmicRadical u_E ≤ (Module.finrank ℚ K : ℝ) * siegelLogConductor S_n := by
    let S_E : Finset (FinitePlace E) := liftFinitePlaceSet E S_n
    have hunit_outside :
        ∀ v_E : FinitePlace E, v_E ∉ S_E → v_E u_E = 1 ∧ v_E (1 - u_E) = 1 := by
      intro v_E hvE
      let v : FinitePlace K := restrictFinitePlace K v_E
      have hv_notSn : v ∉ S_n := fun h => hvE ((mem_liftFinitePlaceSet_iff S_n v_E).mpr h)
      have hv_notS : v ∉ S := fun h => hv_notSn (Finset.mem_union_left _ h)
      have hv_notF : v ∉ S_fact := fun h => hv_notSn (Finset.mem_union_right _ h)
      have hv_fact : v ((n.factorial : ℕ) : K) = 1 :=
        by_contra fun hne => hv_notF ((mem_sUnitSupport_iff hnfact_ne v).mpr hne)
      obtain ⟨c_v, A_v, hc_v, hA_v, hFv_int, hFv_discr⟩ := hlocal v hv_notS hv_fact
      obtain ⟨B_v, c''_v, P_Z, D_int, hBv_det, hc''_ne, hPZ_mon, hPZ_deg, hD_notMem,
        hPZ_act, hD_map⟩ :=
        exists_ringOfIntegers_monic_moebius_lift_at_place hn2 hv_fact hF_deg
          hc_v hA_v hFv_int hFv_discr
      obtain ⟨hu_ne, _, _, hg_int_Z, hdiff_dvd, _⟩ :=
        moebius_monic_roots_factorization (G := G) hn2 hF_deg hF_sep hsp
          hBv_det hc''_ne hPZ_mon hPZ_deg hPZ_act hD_map
      let g_v : G → G :=
        fun α => -(φ (B_v 1 0) - α * φ (B_v 1 1)) / (φ (B_v 0 0) - α * φ (B_v 0 1))
      obtain ⟨u_G, hrest_EG⟩ := exists_finitePlace_restrict_eq (K := E) (G := G) v_E
      have hrest_KG : restrictFinitePlace K u_G = v := by
        dsimp only [v]
        rw [← hrest_EG]
        unfold restrictFinitePlace
        congr 1
        ext1
        dsimp only
        have hcomp : algebraMap (𝓞 K) (𝓞 G) =
            (algebraMap (𝓞 E) (𝓞 G)).comp (algebraMap (𝓞 K) (𝓞 E)) := by
          ext x
          exact IsScalarTower.algebraMap_apply K E G ((x : 𝓞 K) : K)
        have hu_as :
            (FinitePlace.equivHeightOneSpectrum.symm
              ⟨u_G.maximalIdeal.asIdeal.under (𝓞 E),
                Ideal.comap_isPrime (algebraMap (𝓞 E) (𝓞 G)) u_G.maximalIdeal.asIdeal,
                Ideal.under_ne_bot (𝓞 E) u_G.maximalIdeal.ne_bot⟩).maximalIdeal.asIdeal =
              u_G.maximalIdeal.asIdeal.under (𝓞 E) :=
          congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
            (FinitePlace.equivHeightOneSpectrum.apply_symm_apply _)
        rw [hu_as]
        ext z
        simp only [Ideal.under_def, Ideal.mem_comap, hcomp, RingHom.comp_apply]
      have hv_D1 : v (algebraMap (𝓞 K) K D_int) = 1 := by
        rw [← FinitePlace.norm_embedding_eq]
        exact (FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal D_int).mpr hD_notMem
      have huG_D1 : u_G (ψ₀ D_int) = 1 := by
        change u_G (algebraMap K G (algebraMap (𝓞 K) K D_int)) = 1
        rw [finitePlace_algebraMap_eq_one_iff, hrest_KG]
        exact hv_D1
      have huG_diff :
          ∀ {α β : G},
            α ∈ (F.map φ).roots.toFinset →
            β ∈ (F.map φ).roots.toFinset →
            α ≠ β → u_G (g_v α - g_v β) = 1 := by
        intro α β hα hβ hne
        obtain ⟨Q_rem, hQ_rem⟩ := hdiff_dvd hα hβ hne
        let δ_OG : 𝓞 G := ⟨g_v α - g_v β, (hg_int_Z α hα).sub (hg_int_Z β hβ)⟩
        have hle1 : u_G (g_v α - g_v β) ≤ 1 := by
          have hc : g_v α - g_v β = algebraMap (𝓞 G) G δ_OG := rfl
          rw [hc, ← FinitePlace.norm_embedding_eq]
          exact FinitePlace.norm_le_one G u_G.maximalIdeal δ_OG
        have hle2 : u_G (algebraMap (𝓞 G) G Q_rem) ≤ 1 := by
          rw [← FinitePlace.norm_embedding_eq]
          exact FinitePlace.norm_le_one G u_G.maximalIdeal Q_rem
        have hprod1 : u_G (g_v α - g_v β) * u_G (algebraMap (𝓞 G) G Q_rem) = 1 := by
          rw [← map_mul, hQ_rem, map_mul, map_pow, map_neg_eq_map, map_one, one_pow, one_mul,
            huG_D1]
        have hpos2 : 0 < u_G (algebraMap (𝓞 G) G Q_rem) := FinitePlace.pos_iff.mpr fun h0 => by
          rw [h0, map_zero, mul_zero] at hprod1; norm_num at hprod1
        nlinarith
      have hmoeb :
          fourRootCrossRatio (g_v θ₁) (g_v θ₂) (g_v θ₃) (g_v θ₄) = lam := by
        have hdet_G : (B_v.map φ).det ≠ 0 := by
          have hd : (B_v.map φ).det = φ B_v.det := by simp [Matrix.det_fin_two]
          rw [hd]; exact (map_ne_zero φ).mpr hBv_det
        simpa [g_v, lam] using
          fourRootCrossRatio_moebius_inv (B_v.map φ) hdet_G
            (hu_ne θ₁ hθ₁) (hu_ne θ₂ hθ₂) (hu_ne θ₃ hθ₃) (hu_ne θ₄ hθ₄)
      have h14_gv : g_v θ₁ ≠ g_v θ₄ := by
        intro h; have := huG_diff hθ₁ hθ₄ h14; rw [h, sub_self, map_zero] at this; norm_num at this
      have h23_gv : g_v θ₂ ≠ g_v θ₃ := by
        intro h; have := huG_diff hθ₂ hθ₃ h23; rw [h, sub_self, map_zero] at this; norm_num at this
      have huG_lam : u_G lam = 1 := by
        rw [← hmoeb]
        unfold fourRootCrossRatio
        rw [map_div₀, map_mul, map_mul,
          huG_diff hθ₁ hθ₃ h13, huG_diff hθ₂ hθ₄ h24,
          huG_diff hθ₁ hθ₄ h14, huG_diff hθ₂ hθ₃ h23]
        norm_num
      have huG_1_sub : u_G (1 - lam) = 1 := by
        rw [← hmoeb, one_sub_fourRootCrossRatio h14_gv h23_gv, map_div₀, map_mul, map_mul,
          huG_diff hθ₁ hθ₂ h12, huG_diff hθ₃ hθ₄ h34,
          huG_diff hθ₁ hθ₄ h14, huG_diff hθ₃ hθ₂ h23.symm]
        norm_num
      refine ⟨?_, ?_⟩
      · rw [← hrest_EG, ← finitePlace_algebraMap_eq_one_iff]; exact huG_lam
      · rw [← hrest_EG, ← finitePlace_algebraMap_eq_one_iff, map_sub, map_one]; exact huG_1_sub
    have hux : IsSUnit S_E u_E := ⟨huE_0, fun v_E hv_E => (hunit_outside v_E hv_E).1⟩
    have hu1x : IsSUnit S_E (1 - u_E) :=
      ⟨sub_ne_zero.mpr huE_1.symm, fun v_E hv_E => (hunit_outside v_E hv_E).2⟩
    exact (logarithmicRadical_le_siegelLogConductor huE_0 huE_1 hux hu1x).trans
      (siegelLogConductor_liftFinitePlaceSet_le E S_n)
  -- 2. Prove unramifiedness of `E / K` outside `S_n` via the 4-root Möbius tower `L_v`
  let S_spec : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
    S_n.image FinitePlace.equivHeightOneSpectrum
  have hunram :
      ∀ 𝔓_E : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
        𝔓_E.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 E) →
        Module.finrank K E < TruthMines.Core.NumberTheory.heightOneCharPrime 𝔓_E →
        ∃ v_sp ∈ S_spec,
          v_sp.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 E)) 𝔓_E.asIdeal := by
    intro 𝔓_E hdvd _
    let v_sp : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨Ideal.comap (algebraMap (𝓞 K) (𝓞 E)) 𝔓_E.asIdeal,
        Ideal.comap_isPrime (algebraMap (𝓞 K) (𝓞 E)) 𝔓_E.asIdeal,
        Ideal.under_ne_bot (𝓞 K) 𝔓_E.ne_bot⟩
    let v : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v_sp
    have hv_sp_eq : FinitePlace.equivHeightOneSpectrum v = v_sp :=
      FinitePlace.equivHeightOneSpectrum.apply_symm_apply v_sp
    refine ⟨v_sp, ?_, rfl⟩
    rw [← hv_sp_eq]
    refine Finset.mem_image_of_mem _ ?_
    by_contra hv_notSn
    have hv_notS : v ∉ S := fun h => hv_notSn (Finset.mem_union_left _ h)
    have hv_notF : v ∉ S_fact := fun h => hv_notSn (Finset.mem_union_right _ h)
    have hv_fact : v ((n.factorial : ℕ) : K) = 1 :=
      by_contra fun hne => hv_notF ((mem_sUnitSupport_iff hnfact_ne v).mpr hne)
    obtain ⟨c_v, A_v, hc_v, hA_v, hFv_int, hFv_discr⟩ := hlocal v hv_notS hv_fact
    obtain ⟨B_v, c''_v, P_Z, D_int, hBv_det, hc''_ne, hPZ_mon, hPZ_deg, hD_notMem_v,
      hPZ_act, hD_map⟩ :=
      exists_ringOfIntegers_monic_moebius_lift_at_place hn2 hv_fact hF_deg
        hc_v hA_v hFv_int hFv_discr
    have hD_notMem : D_int ∉ v_sp.asIdeal := by
      have hvm : v.maximalIdeal = v_sp := hv_sp_eq
      rwa [← hvm]
    obtain ⟨hu_ne, hg_inj, hPZG_prod, hg_int_Z, _, hderiv_dvd⟩ :=
      moebius_monic_roots_factorization (G := G) hn2 hF_deg hF_sep hsp
        hBv_det hc''_ne hPZ_mon hPZ_deg hPZ_act hD_map
    let g_v : G → G :=
      fun α => -(φ (B_v 1 0) - α * φ (B_v 1 1)) / (φ (B_v 0 0) - α * φ (B_v 0 1))
    let η₁ : G := g_v θ₁
    let η₂ : G := g_v θ₂
    let η₃ : G := g_v θ₃
    let η₄ : G := g_v θ₄
    have hη12 : η₁ ≠ η₂ := fun h => h12 (hg_inj hθ₁ hθ₂ h)
    have hη13 : η₁ ≠ η₃ := fun h => h13 (hg_inj hθ₁ hθ₃ h)
    have hη14 : η₁ ≠ η₄ := fun h => h14 (hg_inj hθ₁ hθ₄ h)
    have hη23 : η₂ ≠ η₃ := fun h => h23 (hg_inj hθ₂ hθ₃ h)
    have hη24 : η₂ ≠ η₄ := fun h => h24 (hg_inj hθ₂ hθ₄ h)
    have hη34 : η₃ ≠ η₄ := fun h => h34 (hg_inj hθ₃ hθ₄ h)
    have hPZ_ev : ∀ α ∈ (F.map φ).roots.toFinset, (P_Z.map ψ₀).eval (g_v α) = 0 := by
      intro α hα
      rw [hPZG_prod]
      change Polynomial.evalRingHom (g_v α) _ = 0
      rw [map_prod, Finset.prod_eq_zero_iff]
      exact ⟨α, hα, by change (X - C (g_v α) : G[X]).eval (g_v α) = 0; simp⟩
    -- Build the 4-step intermediate field tower `K ⊆ M₁ ⊆ M₂ ⊆ M₃ ⊆ L_v`
    let T₁ : Set G := ({η₁} : Set G)
    let T₂ : Set G := insert η₂ T₁
    let T₃ : Set G := insert η₃ T₂
    let T₄ : Set G := insert η₄ T₃
    let M₁ : IntermediateField K G := IntermediateField.adjoin K T₁
    let M₂ : IntermediateField K G := IntermediateField.adjoin K T₂
    let M₃ : IntermediateField K G := IntermediateField.adjoin K T₃
    let L_v : IntermediateField K G := IntermediateField.adjoin K T₄
    letI : NumberField M₁ := NumberField.of_intermediateField M₁
    letI : NumberField M₂ := NumberField.of_intermediateField M₂
    letI : NumberField M₃ := NumberField.of_intermediateField M₃
    letI : NumberField L_v := NumberField.of_intermediateField L_v
    have hle12 : M₁ ≤ M₂ := IntermediateField.adjoin_le_iff.mpr fun _ hx =>
      IntermediateField.subset_adjoin K T₂ (Set.mem_insert_of_mem η₂ hx)
    have hle23 : M₂ ≤ M₃ := IntermediateField.adjoin_le_iff.mpr fun _ hx =>
      IntermediateField.subset_adjoin K T₃ (Set.mem_insert_of_mem η₃ hx)
    have hle34 : M₃ ≤ L_v := IntermediateField.adjoin_le_iff.mpr fun _ hx =>
      IntermediateField.subset_adjoin K T₄ (Set.mem_insert_of_mem η₄ hx)
    have hle13 : M₁ ≤ M₃ := hle12.trans hle23
    have hle14 : M₁ ≤ L_v := hle13.trans hle34
    have hle24 : M₂ ≤ L_v := hle23.trans hle34
    letI : Algebra M₁ M₂ := (IntermediateField.inclusion hle12).toAlgebra
    letI : Algebra M₂ M₃ := (IntermediateField.inclusion hle23).toAlgebra
    letI : Algebra M₃ L_v := (IntermediateField.inclusion hle34).toAlgebra
    letI : Algebra M₁ M₃ := (IntermediateField.inclusion hle13).toAlgebra
    letI : Algebra M₁ L_v := (IntermediateField.inclusion hle14).toAlgebra
    letI : Algebra M₂ L_v := (IntermediateField.inclusion hle24).toAlgebra
    letI : IsScalarTower K M₁ G := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower M₁ M₂ G := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower M₂ M₃ G := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower M₃ L_v G := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower K M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower K M₂ M₃ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower K M₃ L_v := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower M₁ M₂ M₃ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower M₂ M₃ L_v := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let η₁_M₁ : M₁ := ⟨η₁, IntermediateField.mem_adjoin_simple_self K η₁⟩
    let η₂_M₂ : M₂ := ⟨η₂, IntermediateField.subset_adjoin K T₂ (Set.mem_insert η₂ T₁)⟩
    let η₃_M₃ : M₃ := ⟨η₃, IntermediateField.subset_adjoin K T₃ (Set.mem_insert η₃ T₂)⟩
    let η₄_Lv : L_v := ⟨η₄, IntermediateField.subset_adjoin K T₄ (Set.mem_insert η₄ T₃)⟩
    obtain ⟨Q₁, d₁, hQ₁_mon, hQ₁_fact, hd₁_mem, hd₁_val⟩ :=
      monic_root_step (F₀ := K) (F₁ := M₁) (G := G) hPZ_mon (hg_int_Z θ₁ hθ₁)
        (adjoin_simple_gen_eq_top (K := K) η₁) (hPZ_ev θ₁ hθ₁)
    have hQ₁_ev₂ : (Q₁.map ((algebraMap M₁ G).comp (algebraMap (𝓞 M₁) M₁))).eval η₂ = 0 := by
      have hev := hPZ_ev θ₂ hθ₂
      rw [hQ₁_fact, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hev
      exact hev.resolve_left hη12.symm
    obtain ⟨Q₂, d₂, hQ₂_mon, hQ₂_fact, hd₂_mem, hd₂_val⟩ :=
      monic_root_step (F₀ := M₁) (F₁ := M₂) (G := G) hQ₁_mon (hg_int_Z θ₂ hθ₂)
        (adjoin_insert_gen_eq_top (K := K) T₁ η₂) hQ₁_ev₂
    have hQ₂_ev₃ : (Q₂.map ((algebraMap M₂ G).comp (algebraMap (𝓞 M₂) M₂))).eval η₃ = 0 := by
      have hev := hPZ_ev θ₃ hθ₃
      rw [hQ₁_fact, hQ₂_fact, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hev
      rcases hev with h | h | h
      · exact (hη13 h.symm).elim
      · exact (hη23 h.symm).elim
      · exact h
    obtain ⟨Q₃, d₃, hQ₃_mon, hQ₃_fact, hd₃_mem, hd₃_val⟩ :=
      monic_root_step (F₀ := M₂) (F₁ := M₃) (G := G) hQ₂_mon (hg_int_Z θ₃ hθ₃)
        (adjoin_insert_gen_eq_top (K := K) T₂ η₃) hQ₂_ev₃
    have hQ₃_ev₄ : (Q₃.map ((algebraMap M₃ G).comp (algebraMap (𝓞 M₃) M₃))).eval η₄ = 0 := by
      have hev := hPZ_ev θ₄ hθ₄
      rw [hQ₁_fact, hQ₂_fact, hQ₃_fact,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, mul_eq_zero, mul_eq_zero,
        sub_eq_zero, sub_eq_zero, sub_eq_zero] at hev
      rcases hev with h | h | h | h
      · exact (hη14 h.symm).elim
      · exact (hη24 h.symm).elim
      · exact (hη34 h.symm).elim
      · exact h
    obtain ⟨_, d₄, _, _, hd₄_mem, hd₄_val⟩ :=
      monic_root_step (F₀ := M₃) (F₁ := L_v) (G := G) hQ₃_mon (hg_int_Z θ₄ hθ₄)
        (adjoin_insert_gen_eq_top (K := K) T₃ η₄) hQ₃_ev₄
    -- Combine `d₁, d₂, d₃, d₄` inside `differentIdeal (𝓞 K) (𝓞 L_v)`
    let d₂₁ : 𝓞 M₂ := d₂ * algebraMap (𝓞 M₁) (𝓞 M₂) d₁
    have hd₂₁_mem : d₂₁ ∈ differentIdeal (𝓞 K) (𝓞 M₂) := by
      rw [differentIdeal_tower_mul K M₁ M₂]
      exact Ideal.mul_mem_mul hd₂_mem (Ideal.mem_map_of_mem _ hd₁_mem)
    let d₃₂₁ : 𝓞 M₃ := d₃ * algebraMap (𝓞 M₂) (𝓞 M₃) d₂₁
    have hd₃₂₁_mem : d₃₂₁ ∈ differentIdeal (𝓞 K) (𝓞 M₃) := by
      rw [differentIdeal_tower_mul K M₂ M₃]
      exact Ideal.mul_mem_mul hd₃_mem (Ideal.mem_map_of_mem _ hd₂₁_mem)
    let d_tot : 𝓞 L_v := d₄ * algebraMap (𝓞 M₃) (𝓞 L_v) d₃₂₁
    have hd_tot_mem : d_tot ∈ differentIdeal (𝓞 K) (𝓞 L_v) := by
      rw [differentIdeal_tower_mul K M₃ L_v]
      exact Ideal.mul_mem_mul hd₄_mem (Ideal.mem_map_of_mem _ hd₃₂₁_mem)
    -- Show `(algebraMap (𝓞 K) (𝓞 L_v) D_int) ^ 4 ∈ differentIdeal (𝓞 K) (𝓞 L_v)`
    let ψ₄ : 𝓞 L_v →+* G := (algebraMap L_v G).comp (algebraMap (𝓞 L_v) L_v)
    have hψ₄_dtot :
        ψ₄ d_tot =
          algebraMap L_v G (algebraMap (𝓞 L_v) L_v d₄) *
            (algebraMap M₃ G (algebraMap (𝓞 M₃) M₃ d₃) *
              (algebraMap M₂ G (algebraMap (𝓞 M₂) M₂ d₂) *
                algebraMap M₁ G (algebraMap (𝓞 M₁) M₁ d₁))) := by
      dsimp only [d_tot, d₃₂₁, d₂₁, ψ₄]
      simp only [RingHom.comp_apply, map_mul]
      have h3 : algebraMap L_v G (algebraMap (𝓞 L_v) L_v (algebraMap (𝓞 M₃) (𝓞 L_v) d₃)) =
          algebraMap M₃ G (algebraMap (𝓞 M₃) M₃ d₃) :=
        IsScalarTower.algebraMap_apply M₃ L_v G ((d₃ : 𝓞 M₃) : M₃)
      have h2 :
          algebraMap L_v G
              (algebraMap (𝓞 L_v) L_v
                (algebraMap (𝓞 M₃) (𝓞 L_v) (algebraMap (𝓞 M₂) (𝓞 M₃) d₂))) =
            algebraMap M₂ G (algebraMap (𝓞 M₂) M₂ d₂) := by
        have hM₃ :
            algebraMap M₃ G (algebraMap (𝓞 M₃) M₃ (algebraMap (𝓞 M₂) (𝓞 M₃) d₂)) =
              algebraMap M₂ G (algebraMap (𝓞 M₂) M₂ d₂) :=
          IsScalarTower.algebraMap_apply M₂ M₃ G ((d₂ : 𝓞 M₂) : M₂)
        exact (IsScalarTower.algebraMap_apply M₃ L_v G _).trans hM₃
      have h1 :
          algebraMap L_v G
              (algebraMap (𝓞 L_v) L_v
                (algebraMap (𝓞 M₃) (𝓞 L_v)
                  (algebraMap (𝓞 M₂) (𝓞 M₃) (algebraMap (𝓞 M₁) (𝓞 M₂) d₁)))) =
            algebraMap M₁ G (algebraMap (𝓞 M₁) M₁ d₁) := by
        have hM₂ :
            algebraMap M₂ G (algebraMap (𝓞 M₂) M₂ (algebraMap (𝓞 M₁) (𝓞 M₂) d₁)) =
              algebraMap M₁ G (algebraMap (𝓞 M₁) M₁ d₁) :=
          IsScalarTower.algebraMap_apply M₁ M₂ G ((d₁ : 𝓞 M₁) : M₁)
        have hM₃ :
            algebraMap M₃ G
                (algebraMap (𝓞 M₃) M₃
                  (algebraMap (𝓞 M₂) (𝓞 M₃) (algebraMap (𝓞 M₁) (𝓞 M₂) d₁))) =
              algebraMap M₁ G (algebraMap (𝓞 M₁) M₁ d₁) :=
          (IsScalarTower.algebraMap_apply M₂ M₃ G _).trans hM₂
        exact (IsScalarTower.algebraMap_apply M₃ L_v G _).trans hM₃
      rw [h3, h2, h1]
    have hcoe_sub : ∀ {L : IntermediateField K G} (z : L), algebraMap L G z = (z : G) :=
      fun _ => rfl
    have hrel₁ : (P_Z.map ψ₀).derivative.eval η₁ =
        algebraMap M₁ G (algebraMap (𝓞 M₁) M₁ d₁) := hd₁_val.symm
    have hrel₂ : (P_Z.map ψ₀).derivative.eval η₂ =
        (η₂ - η₁) * algebraMap M₂ G (algebraMap (𝓞 M₂) M₂ d₂) := by
      rw [hd₂_val, hQ₁_fact]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, hcoe_sub, hQ₁_ev₂]
      ring
    have hrel₃ : (P_Z.map ψ₀).derivative.eval η₃ =
        (η₃ - η₁) * ((η₃ - η₂) * algebraMap M₃ G (algebraMap (𝓞 M₃) M₃ d₃)) := by
      rw [hd₃_val, hQ₁_fact, hQ₂_fact]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, hcoe_sub, hQ₂_ev₃]
      ring
    have hrel₄ : (P_Z.map ψ₀).derivative.eval η₄ =
        (η₄ - η₁) * ((η₄ - η₂) * ((η₄ - η₃) *
          algebraMap L_v G (algebraMap (𝓞 L_v) L_v d₄))) := by
      rw [hd₄_val, hQ₁_fact, hQ₂_fact, hQ₃_fact]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, hcoe_sub, hQ₃_ev₄]
      ring
    obtain ⟨w₁, hw₁_int, hw₁_eq⟩ := hderiv_dvd θ₁ hθ₁
    obtain ⟨w₂, hw₂_int, hw₂_eq⟩ := hderiv_dvd θ₂ hθ₂
    obtain ⟨w₃, hw₃_int, hw₃_eq⟩ := hderiv_dvd θ₃ hθ₃
    obtain ⟨w₄, hw₄_int, hw₄_eq⟩ := hderiv_dvd θ₄ hθ₄
    change ((P_Z.map ψ₀).derivative.eval η₁) * w₁ = ψ₀ D_int at hw₁_eq
    change ((P_Z.map ψ₀).derivative.eval η₂) * w₂ = ψ₀ D_int at hw₂_eq
    change ((P_Z.map ψ₀).derivative.eval η₃) * w₃ = ψ₀ D_int at hw₃_eq
    change ((P_Z.map ψ₀).derivative.eval η₄) * w₄ = ψ₀ D_int at hw₄_eq
    rw [hrel₁] at hw₁_eq
    rw [hrel₂] at hw₂_eq
    rw [hrel₃] at hw₃_eq
    rw [hrel₄] at hw₄_eq
    let W_tot : G :=
      w₁ * ((η₂ - η₁) * w₂) *
        ((η₃ - η₁) * (η₃ - η₂) * w₃) *
        ((η₄ - η₁) * (η₄ - η₂) * (η₄ - η₃) * w₄)
    have hη1_int : IsIntegral ℤ η₁ := hg_int_Z θ₁ hθ₁
    have hη2_int : IsIntegral ℤ η₂ := hg_int_Z θ₂ hθ₂
    have hη3_int : IsIntegral ℤ η₃ := hg_int_Z θ₃ hθ₃
    have hη4_int : IsIntegral ℤ η₄ := hg_int_Z θ₄ hθ₄
    have hW_tot_int : IsIntegral ℤ W_tot := by
      dsimp only [W_tot]
      exact IsIntegral.mul
        (IsIntegral.mul
          (IsIntegral.mul hw₁_int (IsIntegral.mul (hη2_int.sub hη1_int) hw₂_int))
          (IsIntegral.mul (IsIntegral.mul (hη3_int.sub hη1_int) (hη3_int.sub hη2_int)) hw₃_int))
        (IsIntegral.mul
          (IsIntegral.mul (IsIntegral.mul (hη4_int.sub hη1_int) (hη4_int.sub hη2_int))
            (hη4_int.sub hη3_int))
          hw₄_int)
    have hprod_D4_G : ψ₄ d_tot * W_tot = (ψ₀ D_int) ^ 4 := by
      rw [hψ₄_dtot]
      dsimp only [W_tot]
      set a₁ := algebraMap M₁ G (algebraMap (𝓞 M₁) M₁ d₁)
      set a₂ := algebraMap M₂ G (algebraMap (𝓞 M₂) M₂ d₂)
      set a₃ := algebraMap M₃ G (algebraMap (𝓞 M₃) M₃ d₃)
      set a₄ := algebraMap L_v G (algebraMap (𝓞 L_v) L_v d₄)
      calc
        (a₄ * (a₃ * (a₂ * a₁))) *
            (w₁ * ((η₂ - η₁) * w₂) * ((η₃ - η₁) * (η₃ - η₂) * w₃) *
              ((η₄ - η₁) * (η₄ - η₂) * (η₄ - η₃) * w₄))
          = (a₁ * w₁) * (((η₂ - η₁) * a₂) * w₂) *
              (((η₃ - η₁) * ((η₃ - η₂) * a₃)) * w₃) *
              (((η₄ - η₁) * ((η₄ - η₂) * ((η₄ - η₃) * a₄))) * w₄) := by ring
        _ = (ψ₀ D_int) ^ 4 := by rw [hw₁_eq, hw₂_eq, hw₃_eq, hw₄_eq]; ring
    have hD_G_ne : ψ₀ D_int ≠ 0 := by
      intro h0
      apply hD_notMem
      have hD0 : D_int = 0 :=
        (IsFractionRing.injective (𝓞 K) K) (φ.injective (by simpa [ψ₀] using h0))
      rw [hD0]; exact v_sp.asIdeal.zero_mem
    have hdtot_Lv_ne : algebraMap (𝓞 L_v) L_v d_tot ≠ 0 := by
      intro h0
      have hψ0 : ψ₄ d_tot = 0 := by
        change algebraMap L_v G (algebraMap (𝓞 L_v) L_v d_tot) = 0
        rw [h0, map_zero]
      rw [hψ0, zero_mul] at hprod_D4_G
      exact pow_ne_zero 4 hD_G_ne hprod_D4_G.symm
    let y_Lv : L_v :=
      ((algebraMap (𝓞 L_v) L_v (algebraMap (𝓞 K) (𝓞 L_v) D_int)) ^ 4) /
        (algebraMap (𝓞 L_v) L_v d_tot)
    have hyLv_G : algebraMap L_v G y_Lv = W_tot := by
      dsimp only [y_Lv]
      rw [map_div₀, map_pow]
      have h1 :
          algebraMap L_v G (algebraMap (𝓞 L_v) L_v (algebraMap (𝓞 K) (𝓞 L_v) D_int)) =
            ψ₀ D_int :=
        IsScalarTower.algebraMap_apply K L_v G ((D_int : 𝓞 K) : K)
      have h2 : algebraMap L_v G (algebraMap (𝓞 L_v) L_v d_tot) = ψ₄ d_tot := rfl
      rw [h1, h2]
      have hψ_ne : ψ₄ d_tot ≠ 0 := (map_ne_zero (algebraMap L_v G)).mpr hdtot_Lv_ne
      rw [div_eq_iff hψ_ne, mul_comm]
      exact hprod_D4_G.symm
    let Y_OLv : 𝓞 L_v := ⟨y_Lv, isIntegral_of_injective_map (hyLv_G.symm ▸ hW_tot_int)⟩
    have hD4_OLv :
        (algebraMap (𝓞 K) (𝓞 L_v) D_int) ^ 4 = d_tot * Y_OLv := by
      apply IsFractionRing.injective (𝓞 L_v) L_v
      rw [map_pow, map_mul]
      change (algebraMap (𝓞 L_v) L_v (algebraMap (𝓞 K) (𝓞 L_v) D_int)) ^ 4 =
        algebraMap (𝓞 L_v) L_v d_tot * y_Lv
      dsimp only [y_Lv]
      exact (mul_div_cancel₀ _ hdtot_Lv_ne).symm
    have hD4_mem_diff : (algebraMap (𝓞 K) (𝓞 L_v) D_int) ^ 4 ∈ differentIdeal (𝓞 K) (𝓞 L_v) := by
      rw [hD4_OLv]
      exact Ideal.mul_mem_right _ _ hd_tot_mem
    -- Embed `E ≤ L_v` via `lam = fourRootCrossRatio η₁ η₂ η₃ η₄ ∈ L_v`
    have hmoeb : fourRootCrossRatio η₁ η₂ η₃ η₄ = lam := by
      have hdet_G : (B_v.map φ).det ≠ 0 := by
        have hd : (B_v.map φ).det = φ B_v.det := by simp [Matrix.det_fin_two]
        rw [hd]; exact (map_ne_zero φ).mpr hBv_det
      simpa [η₁, η₂, η₃, η₄, g_v, lam] using
        fourRootCrossRatio_moebius_inv (B_v.map φ) hdet_G
          (hu_ne θ₁ hθ₁) (hu_ne θ₂ hθ₂) (hu_ne θ₃ hθ₃) (hu_ne θ₄ hθ₄)
    have hE_le_Lv : E ≤ L_v := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, ← hmoeb]
      have h1_in : η₁ ∈ L_v :=
        IntermediateField.subset_adjoin K T₄
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_singleton η₁))))
      have h2_in : η₂ ∈ L_v :=
        IntermediateField.subset_adjoin K T₄
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert η₂ T₁)))
      have h3_in : η₃ ∈ L_v :=
        IntermediateField.subset_adjoin K T₄ (Set.mem_insert_of_mem _ (Set.mem_insert η₃ T₂))
      have h4_in : η₄ ∈ L_v :=
        IntermediateField.subset_adjoin K T₄ (Set.mem_insert η₄ T₃)
      unfold fourRootCrossRatio
      exact L_v.div_mem
        (L_v.mul_mem (L_v.sub_mem h1_in h3_in) (L_v.sub_mem h2_in h4_in))
        (L_v.mul_mem (L_v.sub_mem h1_in h4_in) (L_v.sub_mem h2_in h3_in))
    letI : Algebra E L_v := (IntermediateField.inclusion hE_le_Lv).toAlgebra
    letI : IsScalarTower K E L_v := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨u_Lv, hrest_ELv⟩ := exists_finitePlace_restrict_eq (K := E) (G := L_v)
      (FinitePlace.equivHeightOneSpectrum.symm 𝔓_E)
    let 𝔓_Lv := u_Lv.maximalIdeal
    have h𝔓_under_E : 𝔓_Lv.asIdeal.under (𝓞 E) = 𝔓_E.asIdeal := by
      have h1 := congrArg FinitePlace.equivHeightOneSpectrum hrest_ELv
      rw [FinitePlace.equivHeightOneSpectrum.apply_symm_apply] at h1
      unfold restrictFinitePlace at h1
      rw [FinitePlace.equivHeightOneSpectrum.apply_symm_apply] at h1
      exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h1
    have hdiff_sub_𝔓Lv : differentIdeal (𝓞 K) (𝓞 L_v) ≤ 𝔓_Lv.asIdeal := by
      rw [differentIdeal_tower_mul K E L_v]
      refine Ideal.mul_le_right.trans ?_
      rw [Ideal.map_le_iff_le_comap]
      exact (Ideal.dvd_iff_le.mp hdvd).trans (by rw [← h𝔓_under_E])
    have hD_in_𝔓Lv : algebraMap (𝓞 K) (𝓞 L_v) D_int ∈ 𝔓_Lv.asIdeal :=
      𝔓_Lv.isPrime.mem_of_pow_mem 4 (hdiff_sub_𝔓Lv hD4_mem_diff)
    have hD_in_𝔓E : algebraMap (𝓞 K) (𝓞 E) D_int ∈ 𝔓_E.asIdeal := by
      rw [← h𝔓_under_E, Ideal.under_def, Ideal.mem_comap,
        ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) (𝓞 L_v)]
      exact hD_in_𝔓Lv
    exact hD_notMem hD_in_𝔓E
  -- 3. Combine Serre's `natAbs_discr_le_of_unramified_outside` on `E / K` with `habc` on `u_E`
  have hserre := TruthMines.Core.NumberTheory.natAbs_discr_le_of_unramified_outside S_spec hunram
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  have hv_ge1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  let N_Sn : ℝ := ∏ v ∈ S_n, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : (1 : ℝ) ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hc : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hc
  have hNSn_ge1 : (1 : ℝ) ≤ N_Sn := by
    have hnat : 1 ≤ ∏ v ∈ S_n, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hc : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S_n, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_Sn, Nat.cast_prod] using hc
  have hNSn_le : N_Sn ≤ N_S * (n.factorial : ℝ) ^ d_max := by
    have hunion_eq : S_n = S ∪ (S_fact \ S) := by
      dsimp only [S_n]; exact (Finset.union_sdiff_self_eq_union).symm
    have hdisj : Disjoint S (S_fact \ S) := Finset.disjoint_sdiff
    have hprod_split :
        N_Sn =
          N_S * ∏ v ∈ S_fact \ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      dsimp only [N_Sn, N_S]
      conv_lhs => rw [hunion_eq, Finset.prod_union hdisj]
    have hsdiff_le :
        (∏ v ∈ S_fact \ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          ∏ v ∈ S_fact, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      have hsplit2 : S_fact = (S_fact \ S) ∪ (S_fact ∩ S) :=
        (Finset.sdiff_union_inter S_fact S).symm
      have hdisj2 : Disjoint (S_fact \ S) (S_fact ∩ S) :=
        Finset.disjoint_sdiff_inter S_fact S
      conv_rhs => rw [hsplit2, Finset.prod_union hdisj2]
      have hge1_inter :
          (1 : ℝ) ≤ ∏ v ∈ S_fact ∩ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        have hnat : 1 ≤ ∏ v ∈ S_fact ∩ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
          Finset.one_le_prod fun v _ =>
            (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
        have hc :
            ((1 : ℕ) : ℝ) ≤
              ((∏ v ∈ S_fact ∩ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [Nat.cast_prod] using hc
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun v _ => zero_le_one.trans (hv_ge1 v)) hge1_inter
    rw [hprod_split]
    exact mul_le_mul_of_nonneg_left
      (hsdiff_le.trans (prod_absNorm_sUnitSupport_natCast_le hdeg_K (Nat.factorial_ne_zero n)))
      (zero_le_one.trans hNS_ge1)
  have hdiscrE_le :
      |(NumberField.discr E : ℝ)| ≤
        (r_n : ℝ) ^ (r_n * (r_n * d_max) ^ 2) *
          D_K ^ r_n *
          (N_S * (n.factorial : ℝ) ^ d_max) ^ (r_n - 1) := by
    have hcast :
        ((NumberField.discr E).natAbs : ℝ) ≤
          (Module.finrank K E : ℝ) ^ (Module.finrank K E * (Module.finrank ℚ E) ^ 2) *
            ((NumberField.discr K).natAbs : ℝ) ^ (Module.finrank K E) *
            (∏ v_sp ∈ S_spec, (Ideal.absNorm v_sp.asIdeal : ℝ)) ^ (Module.finrank K E - 1) := by
      dsimp only at hserre; exact hserre
    have habs_eq : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hprod_spec :
        (∏ v_sp ∈ S_spec, (Ideal.absNorm v_sp.asIdeal : ℝ)) = N_Sn := by
      dsimp only [S_spec, N_Sn]
      rw [Finset.prod_image fun x _ y _ h => FinitePlace.equivHeightOneSpectrum.injective h]
      rfl
    rw [habs_eq, habs_eq, hprod_spec] at hcast
    have h1 :
        (Module.finrank K E : ℝ) ^ (Module.finrank K E * (Module.finrank ℚ E) ^ 2) ≤
          (r_n : ℝ) ^ (r_n * (r_n * d_max) ^ 2) := by
      have hbase : (Module.finrank K E : ℝ) ≤ (r_n : ℝ) := by exact_mod_cast hm_le_rn
      have hexp : Module.finrank K E * (Module.finrank ℚ E) ^ 2 ≤ r_n * (r_n * d_max) ^ 2 :=
        Nat.mul_le_mul hm_le_rn (Nat.pow_le_pow_left hdeg_E_rat 2)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _).trans
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ r_n by omega)) hexp)
    have h2 : D_K ^ (Module.finrank K E) ≤ D_K ^ r_n := pow_le_pow_right₀ hDK_ge1 hm_le_rn
    have h3 : N_Sn ^ (Module.finrank K E - 1) ≤ (N_S * (n.factorial : ℝ) ^ d_max) ^ (r_n - 1) :=
      (pow_le_pow_right₀ hNSn_ge1 (Nat.sub_le_sub_right hm_le_rn 1)).trans
        (pow_le_pow_left₀ (zero_le_one.trans hNSn_ge1) hNSn_le _)
    exact hcast.trans
      (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
        (by positivity))
  have hrpow_discr :
      |(NumberField.discr E : ℝ)| ^ (1 + ε₁) ≤
        (((r_n : ℝ) ^ (r_n * (r_n * d_max) ^ 2)) ^ (1 + ε₁)) *
          (((n.factorial : ℝ) ^ d_max) ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁))) *
          D_K ^ ((r_n : ℝ) * (1 + ε₁)) *
          N_S ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁)) := by
    have hDK_nn : 0 ≤ D_K := zero_le_one.trans hDK_ge1
    have hNS_nn : 0 ≤ N_S := zero_le_one.trans hNS_ge1
    have hF_nn : 0 ≤ (n.factorial : ℝ) ^ d_max := (pow_pos hfact_pos d_max).le
    have hr := Real.rpow_le_rpow (abs_nonneg _) hdiscrE_le (by linarith : 0 ≤ 1 + ε₁)
    rw [mul_pow N_S ((n.factorial : ℝ) ^ d_max) (r_n - 1),
      Real.mul_rpow (mul_nonneg (by positivity) (pow_nonneg hDK_nn _))
        (mul_nonneg (pow_nonneg hNS_nn _) (pow_nonneg hF_nn _)),
      Real.mul_rpow (by positivity) (pow_nonneg hDK_nn _),
      Real.mul_rpow (pow_nonneg hNS_nn _) (pow_nonneg hF_nn _),
      ← Real.rpow_natCast D_K r_n,
      ← Real.rpow_natCast N_S (r_n - 1),
      ← Real.rpow_natCast ((n.factorial : ℝ) ^ d_max) (r_n - 1),
      ← Real.rpow_mul hDK_nn, ← Real.rpow_mul hNS_nn, ← Real.rpow_mul hF_nn] at hr
    calc
      |(NumberField.discr E : ℝ)| ^ (1 + ε₁)
        ≤ ((r_n : ℝ) ^ (r_n * (r_n * d_max) ^ 2)) ^ (1 + ε₁) *
            D_K ^ ((r_n : ℝ) * (1 + ε₁)) *
            (N_S ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁)) *
              ((n.factorial : ℝ) ^ d_max) ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁))) := hr
      _ = (((r_n : ℝ) ^ (r_n * (r_n * d_max) ^ 2)) ^ (1 + ε₁)) *
            (((n.factorial : ℝ) ^ d_max) ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁))) *
            D_K ^ ((r_n : ℝ) * (1 + ε₁)) *
            N_S ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁)) := by ring
  have hexp_rad :
      Real.exp (ε₁ * logarithmicRadical u_E) ≤
        Real.exp (ε₁ * (d_max : ℝ) * Real.log (n.factorial : ℝ)) * N_S ^ ε₁ := by
    have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
    have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
    have hcond_Sn :
        siegelLogConductor S_n ≤ siegelLogConductor S + Real.log (n.factorial : ℝ) :=
      (siegelLogConductor_union_le S S_fact).trans
        ((add_le_add_iff_left (siegelLogConductor S)).mpr
          (siegelLogConductor_sUnitSupport_natCast_le (Nat.factorial_ne_zero n)))
    have hS_eq : (Module.finrank ℚ K : ℝ) * siegelLogConductor S = Real.log N_S := by
      unfold siegelLogConductor
      rw [mul_div_cancel₀ _ hnK_pos.ne']
      dsimp only [N_S]
      exact (Real.log_prod fun v _ => (zero_lt_one.trans_le (hv_ge1 v)).ne').symm
    have hlog_fact_nn : 0 ≤ Real.log (n.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    have hrad_le :
        ε₁ * logarithmicRadical u_E ≤
          ε₁ * (d_max : ℝ) * Real.log (n.factorial : ℝ) + ε₁ * Real.log N_S := by
      have h1 :
          (Module.finrank ℚ K : ℝ) * siegelLogConductor S_n ≤
            Real.log N_S + (d_max : ℝ) * Real.log (n.factorial : ℝ) := by
        calc
          (Module.finrank ℚ K : ℝ) * siegelLogConductor S_n
            ≤ (Module.finrank ℚ K : ℝ) * (siegelLogConductor S + Real.log (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hcond_Sn hnK_pos.le
          _ = Real.log N_S + (Module.finrank ℚ K : ℝ) * Real.log (n.factorial : ℝ) := by
              rw [mul_add, hS_eq]
          _ ≤ Real.log N_S + (d_max : ℝ) * Real.log (n.factorial : ℝ) :=
              add_le_add_right (mul_le_mul_of_nonneg_right hnK_le hlog_fact_nn) _
      have h2 := mul_le_mul_of_nonneg_left (hrad_uE.trans h1) hε₁.le
      linarith
    calc
      Real.exp (ε₁ * logarithmicRadical u_E)
        ≤ Real.exp (ε₁ * (d_max : ℝ) * Real.log (n.factorial : ℝ) + ε₁ * Real.log N_S) :=
          Real.exp_le_exp.mpr hrad_le
      _ = Real.exp (ε₁ * (d_max : ℝ) * Real.log (n.factorial : ℝ)) *
            Real.exp (Real.log N_S * ε₁) := by rw [Real.exp_add, mul_comm ε₁ (Real.log N_S)]
      _ = Real.exp (ε₁ * (d_max : ℝ) * Real.log (n.factorial : ℝ)) * N_S ^ ε₁ := by
          rw [← Real.rpow_def_of_pos (zero_lt_one.trans_le hNS_ge1)]
  have habc_uE := habc E hdeg_E_rat u_E huE_0 huE_1
  have hup_G :
      absoluteLogHeight lam ≤ 2 * ((Module.finrank ℚ E : ℝ) * absoluteLogHeight u_E) := by
    rw [← huE_G]
    have h := absoluteLogHeight_baseChange_le (L := G) u_E
    linarith
  have hDK_exp_le : D_K ^ ((r_n : ℝ) * (1 + ε₁)) ≤ D_K ^ ((r_n : ℝ) + ε) := by
    refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
    have heq : (r_n : ℝ) * (1 + ε₁) = (r_n : ℝ) + ε / 2 := by
      dsimp only [ε₁]; field_simp [hr_rpos.ne']
    linarith
  have hNS_exp_le :
      N_S ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁)) * N_S ^ ε₁ ≤
        N_S ^ (((r_n - 1 : ℕ) : ℝ) + ε) := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hNS_ge1)]
    refine Real.rpow_le_rpow_of_exponent_le hNS_ge1 ?_
    have hr1 : ((r_n - 1 : ℕ) : ℝ) + 1 = (r_n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r_n)]; norm_num
    have heq : ((r_n - 1 : ℕ) : ℝ) * (1 + ε₁) + ε₁ = ((r_n - 1 : ℕ) : ℝ) + ε / 2 := by
      have hlin :
          ((r_n - 1 : ℕ) : ℝ) * (1 + ε₁) + ε₁ =
            ((r_n - 1 : ℕ) : ℝ) + (((r_n - 1 : ℕ) : ℝ) + 1) * ε₁ := by ring
      rw [hlin, hr1]
      dsimp only [ε₁]
      field_simp [hr_rpos.ne']
    linarith
  calc
    absoluteLogHeight lam
      ≤ 2 * ((Module.finrank ℚ E : ℝ) * absoluteLogHeight u_E) := hup_G
    _ ≤ 2 * (C_abc * |(NumberField.discr E : ℝ)| ^ (1 + ε₁) *
          Real.exp (ε₁ * logarithmicRadical u_E)) :=
        mul_le_mul_of_nonneg_left habc_uE zero_le_two
    _ ≤ 2 * (C_abc *
          ((((r_n : ℝ) ^ (r_n * (r_n * d_max) ^ 2)) ^ (1 + ε₁)) *
            (((n.factorial : ℝ) ^ d_max) ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁))) *
            D_K ^ ((r_n : ℝ) * (1 + ε₁)) *
            N_S ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁))) *
          (Real.exp (ε₁ * (d_max : ℝ) * Real.log (n.factorial : ℝ)) * N_S ^ ε₁)) := by
        have h1 := mul_le_mul
          (mul_le_mul_of_nonneg_left hrpow_discr hC_abc_pos.le)
          hexp_rad (Real.exp_pos _).le
          (mul_nonneg hC_abc_pos.le (by positivity))
        exact mul_le_mul_of_nonneg_left h1 zero_le_two
    _ = C_cr * D_K ^ ((r_n : ℝ) * (1 + ε₁)) *
          (N_S ^ (((r_n - 1 : ℕ) : ℝ) * (1 + ε₁)) * N_S ^ ε₁) := by
        dsimp only [C_cr]; ring
    _ ≤ C_cr * D_K ^ ((r_n : ℝ) + ε) * N_S ^ (((r_n - 1 : ℕ) : ℝ) + ε) := by
        have h1 := mul_le_mul_of_nonneg_left hDK_exp_le hC_cr_pos.le
        exact mul_le_mul h1 hNS_exp_le (by positivity)
          (mul_nonneg hC_cr_pos.le (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _))

end TruthMines.GeneralHyperellipticShafarevichAndBinaryForms
