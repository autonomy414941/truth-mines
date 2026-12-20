/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TruthMines.SquarefreeSmallConductorConverse.NewformTrace
public import TruthMines.SquarefreeSmallConductorConverse.Level15Witness

/-!
# Small-Conductor Converse Characterizations of Atkin–Lehner Eigenforms and Newforms for Squarefree Levels `N`

This module assembles the headline theorems of `TruthMines.SquarefreeSmallConductorConverse` across
**all squarefree levels `N ≥ 1`** and even weights `k = 2 m_k ≥ 2`:

1. **`squarefree_character_sum_converse` & `squarefree_atkinLehner_cuspForm_iff`**:
   Without assuming an Euler product, paired character-sum twist functional equations
   (`HasTwistFEPair N m_k A η₀ q χ`) for all moduli `1 ≤ q ≤ ⌊√N⌋` at the reduced conductor
   `M_q = (N / gcd(N, q)) q² = lcm(N, q²)` hold if and only if `F(τ) = ∑_{n ≥ 1} A_n e^{2π i n τ}`
   defines a holomorphic cusp form `F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` satisfying
   all `2^{ω(N)}` canonical Atkin–Lehner involution equations `F ∣[2 * m_k] w_d^{(N)} = η₀(d) • F`
   (`d ∣ N`); moreover, the `1 ≤ q ≤ ⌊√N⌋` functional equations automatically imply `HasTwistFEPair`
   for **every** modulus `q ≥ 1`.
2. **`squarefree_primitive_twist_converse`, `primitive_twist_fe_of_atkinLehner_cuspForm`, &
   `squarefree_primitive_twist_newform_iff`**:
   For normalized Hecke-multiplicative sequences (`IsHeckeMultiplicative N m_k A`) of polynomial
   growth with Atkin–Lehner prime signs `η₀(p) ∈ {±1}` (`p ∣ N`), `F` is a `Γ₀(N)`-cusp form of
   Atkin–Lehner sign `η₀` lying in the Atkin–Lehner **newspace** (vanishing prime degeneracy trace
   `CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0` for every prime `p ∣ N`) if and only if
   `A_p = -η₀(p) p^{m_k - 1}` for every prime `p ∣ N` ([Atkin–Lehner 1970, Theorem 3(ii)]) and
   every primitive Dirichlet character `ψ` of conductor `1 ≤ q* ≤ ⌊√N⌋` satisfies the exact
   reduced-conductor (`M_{q*} = (N / gcd(N, q*)) (q*)²`) Weil–Atkin–Lehner–Li functional equation
   `Λ(2 m_k - s, A × ψ) = (i^{2 m_k} η₀(N₁) ψ(N₁) τ(ψ)² / q*) Λ(s, A × ψ⁻¹)` with
   `N₁ = N / gcd(N, q*)` ([Atkin–Li 1978, Theorem 2.2 & Corollary 2.3]).
3. **`level15_composite_newform_witness` & `discriminant_nonvacuity_witness`**:
   Unconditional non-vacuity witnesses at composite squarefree level `N = 15 = 3 · 5`, weight `2`
   (`F₁₅(z) = η(z) η(3z) η(5z) η(15z)`, exercising composite `N`, both prime degeneracy traces to
   `Γ₀(5)` and `Γ₀(3)`, and the non-coprime primitive quadratic character `quadCharMod3` of
   conductor `q* = 3 ≤ ⌊√15⌋` with `gcd(15, 3) = 3 > 1` and reduced conductor `M₃ = 45 < 135`) and
   at level `N = 1`, weight `12` (Ramanujan's `Δ`).

## Literature Comparison and Hypothesis Distinctions

* **Prime-level `q < √p` converse theorem ([Booker–Lee–Zubrilina 2026])**:
  A. R. Booker, M. Lee, and N. Zubrilina, *Towards a twistless converse theorem*
  (`arXiv:2611.07921`, Nov 2026) prove finiteness of `#E_σ(N, k)` (Theorem 1.1) and, when
  `rad(N) > √N`, finiteness and the asymptotic count
  `#E(N, k) = dim M_k^∘(Γ₀(N)) + O_N(k / log log 2k)` of normalized degree-2 Euler-product
  candidate sequences satisfying the untwisted functional equation (Theorem 1.2). In p. 3, Remarks
  (6th bullet), they state: *"For prime `N`, [BLZ26] proves a version of Weil's converse theorem
  using twists of modulus `q < √N`. By [Ste19, Theorem 1.1], this is sharp up to a constant
  factor."* In that supplementary companion note (`arbooker/twistless_converse`,
  `pdf/small_conductor_twists.pdf`, *Prime-Level Converse Theorem with Twists of Modulus Below the
  Square Root*, Theorem 1 & Corollary 5, Remark 4), primality of `N = p` ensures that every
  `1 ≤ q ≤ ⌊√p⌋` is automatically coprime to `p` (`N₁ = p`, `M_q = p q²`) and `Γ₀(p)` has only two
  cusps (`0` and `∞`). Composite squarefree levels `N`—where non-coprime moduli `gcd(q, N) > 1`
  occur below `√N`, `2^{ω(N)}` Atkin–Lehner cosets multiply via symmetric difference
  `symmDiv d₁ d₂`, and `Γ₀(N)` has `2^{ω(N)}` cusps—are not covered there.
* **Note on `q < √N` vs. `q ≤ ⌊√N⌋` (`Nat.sqrt N`)**:
  No squarefree integer `N > 1` is a perfect square, so for every squarefree `N > 1` the integer
  ranges `1 ≤ q < √N` and `1 ≤ q ≤ ⌊√N⌋` coincide. Using `q ≤ Nat.sqrt N` additionally includes the
  untwisted `q = 1` Hecke functional equation at `N = 1`.
* **Comparison with classical Euler-product-free converse theorems ([Weil 1967], [Razar 1977],
  [Khoai 1992], [Steiner 2019])**:
  - A. Weil (*Math. Ann.* **168** (1967), 149–156) tests twists by primitive characters of
    infinitely many prime conductors **coprime to `N`** without prescribed Atkin–Lehner signs,
    characterizing arbitrary forms in `M_k(Γ₀(N))` / `S_k(Γ₀(N))`.
  - M. J. Razar (*Trans. Amer. Math. Soc.* **231** (1977), no. 2, 489–495, unnumbered Theorem and
    subsequent Remarks, pp. 494–495) tests Dirichlet characters modulo `N c` for `1 ≤ c ≤ N`—moduli
    up to `N²` that are **multiples of `N`** (hence non-coprime to `N` whenever `N > 1`)—without
    prescribed Atkin–Lehner signs, again characterizing full `Γ₀(N)` modular forms.
  - Ha Huy Khoai (*Bull. Soc. Math. France* **120** (1992), no. 1, 1–13, Théorème 1.1, p. 2)
    assumes an untwisted functional equation with a single global Fricke sign `C = ±1` together
    with twists of **coprime** conductors `m < N²` (`gcd(m, N) = 1`), characterizing `Γ₀(N)` forms
    in that global Fricke `±1`-eigenspace.
  - R. S. Steiner (*J. Théor. Nombres Bordeaux* **31** (2019), 313–321, Theorem 1.1) proves that
    without assuming an Euler product, any converse theorem using twists up to modulus `Q` requires
    `Q ≫ √N` (so `q ≤ ⌊√N⌋` is sharp up to a constant factor in the Euler-product-free setting of
    `squarefree_character_sum_converse` and `squarefree_atkinLehner_cuspForm_iff`).
  - Scope comparison: unlike Weil and Razar (which characterize the entire space `M_k(Γ₀(N))`) or
    Ha Huy Khoai (which characterizes one global Fricke eigenspace using coprime twists `m < N²`),
    `squarefree_atkinLehner_cuspForm_iff` characterizes **simultaneous Atkin–Lehner eigenforms**
    with prescribed prime signs `η₀(p) ∈ {±1}` (`p ∣ N`) without an Euler product, testing all
    moduli `1 ≤ q ≤ ⌊√N⌋` (both coprime and non-coprime to `N`) at the reduced conductor
    `M_q = (N / gcd(N, q)) q²` with root-number sign `η₀(N / gcd(N, q))`. Through Mellin inversion
    and character orthogonality modulo `q`, these reduced-conductor twist equations are equivalent
    to the slash relations `F ∣[k] p_{q,a,b} = η₀(N₁) F` on the Atkin–Lehner coset `Γ₀(N) w_{N₁}`
    (`N₁ = N / gcd(N, q)`), generalizing how the `q = 1` untwisted equation encodes the Fricke
    relation `F ∣[k] w_N = η₀(N) F`; genuine Atkin–Lehner eigenforms and newforms satisfy them
    automatically by Atkin–Li (1978), as machine-checked in
    `primitive_twist_fe_of_atkinLehner_cuspForm`.
* **Comparison with single-modulus and restricted-twist criteria assuming an Euler product or
  Ramanujan-sum equations ([DPZ 2002], [Bettin et al. 2018], [BCOZ 2020])**:
  - A. Diaconu, A. Perelli, and A. Zaharescu (*C. R. Math. Acad. Sci. Paris* **334** (2002),
    no. 8, 621–624, unnumbered Theorem, pp. 621–622) prove a holomorphic converse theorem for
    arbitrary level `N ≥ 1` **assuming a full degree-2 Euler product**, the untwisted functional
    equation, and twists by all primitive characters modulo **one suitable prime `r ≡ a (mod N c)`**
    coprime to `N` in an arithmetic progression determined by a generating set of `Γ₁(N)`.
  - S. Bettin *et al.* (*Ramanujan J.* **47** (2018), 659–684, Theorem 2.5) show for arbitrary
    level `N` that **assuming all nonlinear Ramanujan-sum functional equations of their Conjecture
    1.1** (periodic coprime twists for trivial characters modulo all `q` coprime to `N`), there is a
    density-`1` set `Q` of primes such that primitive twists modulo a single prime `q ∈ Q` suffice
    for modularity.
  - B. Bedert, G. Cooper, T. Oliver, and P. Zhang (*J. Number Theory* **217** (2020), 142–162;
    `arXiv:2003.02557`) establish a Weil-type Maass converse theorem with infinite prime twists
    (Theorem 2.1), a **single-prime** Maass converse theorem **assuming a full degree-2 Euler
    product** for a prime `q` satisfying the Diaconu–Perelli–Zaharescu congruence conditions
    (Theorem 2.2, p. 4), and twistless Euler-product results at small levels `N ≤ 24`
    (Theorems 2.3–2.4; see also Conrey–Farmer 1995, Conrey–Farmer–Odgers–Snaith 2007, Bettin *et
    al.* 2018 Theorem 2.1, Zhang `arXiv:2611.00850`, and B. Lee 2026 for `N ≤ 36`).
  - Over number fields `F ≠ ℚ` and not imaginary quadratic, infinite unit groups supply unramified
    Hecke twists (P. Zhang, *Q. J. Math.* **76** (2025), 1283–1313; S. Li and P. Zhang,
    `arXiv:2612.25674`, Dec 2026; cf. Piatetski-Shapiro 1971 `p^r`-twist criterion,
    Cogdell–Piatetski-Shapiro 1994, and Booker–Krishnamurthy 2016 for `GL_n`, `n ≥ 3`).
  - By contrast with [DPZ 2002], [Bettin *et al.* 2018, Theorem 2.5], and [BCOZ 2020, Theorem 2.2]:
    (i) `squarefree_character_sum_converse` and `squarefree_atkinLehner_cuspForm_iff` assume **no**
    Euler product and **no** Ramanujan-sum Conjecture 1.1 equations; (ii) both our
    Euler-product-free theorem and our newform theorem (`squarefree_primitive_twist_newform_iff`,
    under `IsHeckeMultiplicative`) enforce the **explicit uniform conductor bound
    `1 ≤ q ≤ ⌊√N⌋`** strictly below `N` (for `N > 1`), whereas the single prime
    `r ≡ a (mod N c)` in [DPZ 2002] and [BCOZ 2020, Theorem 2.2] lies in a progression modulo a
    multiple of `N` depending on generators of `Γ₁(N)` (so `r` exceeds `√N`, and typically `r > N`);
    and (iii) at composite squarefree `N`, testing `1 ≤ q ≤ ⌊√N⌋` directly incorporates
    **non-coprime (ramified) conductors `gcd(q*, N) > 1`** at reduced conductor
    `M_{q*} = (N / gcd(N, q*)) (q*)²` and characterizes simultaneous Atkin–Lehner eigenforms and
    newforms via [Atkin–Lehner 1970, Lemma 17 & Theorem 3(ii)–(iii)] and [Atkin–Li 1978,
    Proposition 1.1, Theorems 2.1–2.2, & Corollary 2.3], generalizing the imprimitive reduction of
    [Bettin *et al.* 2018, Lemma 4.12] from `gcd(q, N) = 1` to arbitrary `q` on squarefree `N`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Complex Real Finset Filter Function UpperHalfPlane ModularForm Matrix Matrix.SpecialLinearGroup
  CongruenceSubgroup
open scoped ModularForm MatrixGroups Topology

namespace TruthMines.SquarefreeSmallConductorConverse

/-- Period `1` belongs to the strict periods of `(Gamma0 N).map (mapGL ℝ)` for every `N : ℕ`. -/
lemma one_mem_strictPeriods_Gamma0 (N : ℕ) :
    (1 : ℝ) ∈ ((Gamma0 N).map (mapGL ℝ)).strictPeriods := by
  change (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

/-- `-1 ∈ GL(2, ℝ)` belongs to `(Gamma0 N).map (mapGL ℝ)` for every `N : ℕ`. -/
lemma neg_one_mem_gamma0_map (N : ℕ) :
    (-1 : GL (Fin 2) ℝ) ∈ (Gamma0 N).map (mapGL ℝ) := by
  refine ⟨(-1 : SL(2, ℤ)), ?_, ?_⟩
  · show (-1 : SL(2, ℤ)) ∈ Gamma0 N
    rw [Gamma0_mem]
    simp
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Unit translation `transGL 1` belongs to `(Gamma0 N).map (mapGL ℝ)` for every `N : ℕ`. -/
lemma transGL_one_mem_gamma0_map (N : ℕ) :
    transGL 1 ∈ (Gamma0 N).map (mapGL ℝ) := by
  refine ⟨ModularGroup.T, ?_, ?_⟩
  · show ModularGroup.T ∈ Gamma0 N
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  · apply Units.ext
    ext i j
    have hmap : ((mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
        (ModularGroup.T.1 i j : ℝ) := rfl
    rw [hmap]
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, transGL]

/-- Full `atkinLehnerGroup N hN` equivariance of `fourierCuspSeries A` from character-sum twist
functional equations (`HasTwistFEPair`) for moduli `1 ≤ q ≤ ⌊√N⌋`. -/
theorem atkinLehner_equivariance_of_hasTwistFEPair
    {N m_k : ℕ} (hN : 0 < N) (hsf : Squarefree N)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (hFE : ∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt N →
      letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair N m_k A η₀ q χ) :
    ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] g =
        ((atkinLehnerSignHom N hN hsf η₀ hη ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A := by
  set k : ℤ := ((2 * m_k : ℕ) : ℤ)
  set ρ := atkinLehnerSignHom N hN hsf η₀ hη
  let H : Subgroup (GL (Fin 2) ℝ) :=
    { carrier := {g : GL (Fin 2) ℝ | ∃ hg : g ∈ atkinLehnerGroup N hN,
        fourierCuspSeries A ∣[k] g = ((ρ ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A}
      one_mem' := by
        refine ⟨Subgroup.one_mem _, ?_⟩
        rw [SlashAction.slash_one]
        have h1 : (⟨1, Subgroup.one_mem _⟩ : atkinLehnerGroup N hN) = 1 := rfl
        rw [h1, map_one, Units.val_one, one_smul]
      mul_mem' := by
        rintro g₁ g₂ ⟨hg₁, h₁⟩ ⟨hg₂, h₂⟩
        refine ⟨Subgroup.mul_mem _ hg₁ hg₂, ?_⟩
        have hdet₂ : 0 < g₂.det.val := by
          rw [atkinLehnerGroup_det_eq_one hg₂]; exact zero_lt_one
        rw [SlashAction.slash_mul, h₁, smul_slash_of_det_pos hdet₂, h₂, smul_smul]
        have hmul : (⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂⟩ : atkinLehnerGroup N hN) =
            ⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩ := rfl
        rw [hmul, map_mul, Units.val_mul]
      inv_mem' := by
        rintro g ⟨hg, h⟩
        have hg_inv : g⁻¹ ∈ atkinLehnerGroup N hN := Subgroup.inv_mem _ hg
        refine ⟨hg_inv, ?_⟩
        have hdet_inv : 0 < g⁻¹.det.val := by
          rw [atkinLehnerGroup_det_eq_one hg_inv]; exact zero_lt_one
        have hstep := congr_arg (fun f : ℍ → ℂ => f ∣[k] g⁻¹) h
        rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
          smul_slash_of_det_pos hdet_inv] at hstep
        have h_inv_elem : (⟨g⁻¹, hg_inv⟩ : atkinLehnerGroup N hN) = (⟨g, hg⟩)⁻¹ := rfl
        have hcancel : ((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) * ((ρ ⟨g, hg⟩ : ℂˣ) : ℂ) = 1 := by
          rw [h_inv_elem, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
        calc fourierCuspSeries A ∣[k] g⁻¹
          _ = (1 : ℂ) • (fourierCuspSeries A ∣[k] g⁻¹) := (one_smul ℂ _).symm
          _ = (((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) * ((ρ ⟨g, hg⟩ : ℂˣ) : ℂ)) •
                (fourierCuspSeries A ∣[k] g⁻¹) := by rw [hcancel]
          _ = ((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) •
                (((ρ ⟨g, hg⟩ : ℂˣ) : ℂ) • (fourierCuspSeries A ∣[k] g⁻¹)) := (smul_smul _ _ _).symm
          _ = ((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) • fourierCuspSeries A := by rw [← hstep] }
  have hH_eq : H = atkinLehnerGroup N hN := by
    refine atkinLehnerGroup_eq_of_small_denominators N hN hsf
      (fun g hgH => hgH.1) ?_ ?_ ?_
    · -- `-1 ∈ H`
      have h_g0 : (-1 : GL (Fin 2) ℝ) ∈ (Gamma0 N).map (mapGL ℝ) := neg_one_mem_gamma0_map N
      have h_al : (-1 : GL (Fin 2) ℝ) ∈ atkinLehnerGroup N hN :=
        gamma0_le_atkinLehnerGroup N hN h_g0
      refine ⟨h_al, ?_⟩
      have hk_even : Even k := ⟨(m_k : ℤ), by dsimp [k]; omega⟩
      rw [fourierCuspSeries_slash_neg_one A hk_even]
      have hcd : cosetDivisor ⟨-1, h_al⟩ = 1 :=
        cosetDivisor_eq_of_mem _ ((isAtkinLehnerCoset_one_iff N _).mpr h_g0)
      have hρ : ((ρ ⟨-1, h_al⟩ : ℂˣ) : ℂ) = 1 := by
        change extendSign η₀ (cosetDivisor ⟨-1, h_al⟩) = 1
        rw [hcd, extendSign_one]
      rw [hρ, one_smul]
    · -- `transGL 1 ∈ H`
      have h_g0 : transGL 1 ∈ (Gamma0 N).map (mapGL ℝ) := transGL_one_mem_gamma0_map N
      have h_al : transGL 1 ∈ atkinLehnerGroup N hN :=
        gamma0_le_atkinLehnerGroup N hN h_g0
      refine ⟨h_al, ?_⟩
      have hslashT : fourierCuspSeries A ∣[k] transGL 1 = fourierCuspSeries A := by
        simpa using fourierCuspSeries_slash_transGL A k 1
      rw [hslashT]
      have hcd : cosetDivisor ⟨transGL 1, h_al⟩ = 1 :=
        cosetDivisor_eq_of_mem _ ((isAtkinLehnerCoset_one_iff N _).mpr h_g0)
      have hρ : ((ρ ⟨transGL 1, h_al⟩ : ℂˣ) : ℂ) = 1 := by
        change extendSign η₀ (cosetDivisor ⟨transGL 1, h_al⟩) = 1
        rw [hcd, extendSign_one]
      rw [hρ, one_smul]
    · -- `smallDenomElem N hN q hq1 a b ∈ H` for `1 ≤ q ≤ Nat.sqrt N`
      intro q hq1 hqQ a b _ha _hb hcong
      let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      set N₁ : ℕ := N / Nat.gcd N q
      have hN₁_dvd : N₁ ∣ N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N q)
      have hcoset : IsAtkinLehnerCoset N N₁ (smallDenomElem N hN q hq1 a b) :=
        smallDenomElem_mem_coset N hN q hq1 a b hcong
      have h_al : smallDenomElem N hN q hq1 a b ∈ atkinLehnerGroup N hN :=
        mem_atkinLehnerGroup_iff.mpr ⟨N₁, hN₁_dvd, hcoset⟩
      refine ⟨h_al, ?_⟩
      have hcd : cosetDivisor ⟨smallDenomElem N hN q hq1 a b, h_al⟩ = N₁ :=
        cosetDivisor_eq_of_mem _ hcoset
      have hρ : ((ρ ⟨smallDenomElem N hN q hq1 a b, h_al⟩ : ℂˣ) : ℂ) = extendSign η₀ N₁ := by
        change extendSign η₀ (cosetDivisor ⟨smallDenomElem N hN q hq1 a b, h_al⟩) = extendSign η₀ N₁
        rw [hcd]
      rw [hρ]
      refine smallDenomElem_slash_of_charTwist_fricke hN hA hq1 ?_ a b hcong
      dsimp only
      intro χ
      obtain ⟨Λ, Λ_inv, hΛ, hΛ_inv, hfeq⟩ := hFE q hq1 hqQ χ
      have hN₁_pos : 0 < N₁ :=
        Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N q)) (Nat.gcd_pos_of_pos_left q hN)
      have hM_pos : 0 < N₁ * (q * q) := Nat.mul_pos hN₁_pos (Nat.mul_pos hq1 hq1)
      have hfricke := hecke_paired_fricke_slash hM_pos
        (hA.charTwist q χ) (hA.charTwist q χ⁻¹) hΛ hΛ_inv hfeq
      have hI_cancel :
          Complex.I ^ (-k) * (Complex.I ^ k * extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q))) =
            extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)) := by
        have hI1 : Complex.I ^ (-k) * Complex.I ^ k = 1 := by
          rw [← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero]
        calc Complex.I ^ (-k) * (Complex.I ^ k * extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)))
          _ = (Complex.I ^ (-k) * Complex.I ^ k) * (extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q))) := by
              ring
          _ = extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)) := by rw [hI1, one_mul]
      dsimp [k] at hfricke hI_cancel ⊢
      rwa [hI_cancel] at hfricke
  intro g hg
  have hgH : g ∈ H := by rwa [hH_eq]
  rcases hgH with ⟨_, h⟩
  exact h

/-- Conversely, any `CuspForm ((Gamma0 N).map (mapGL ℝ)) k` satisfying the `2^{ω(N)}` canonical
Atkin–Lehner involution equations transforms under the entire `atkinLehnerGroup N hN` via
`atkinLehnerSignHom`. -/
lemma atkinLehner_equivariance_of_canonical_cuspForm
    {N : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) {k : ℤ}
    {η₀ : ℕ → ℂ} (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (hAL : ∀ (d : ℕ) (hd : d ∣ N),
      (F : ℍ → ℂ) ∣[k] canonicalAtkinLehner N hN hsf d hd = extendSign η₀ d • (F : ℍ → ℂ)) :
    ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      (F : ℍ → ℂ) ∣[k] g =
        ((atkinLehnerSignHom N hN hsf η₀ hη ⟨g, hg⟩ : ℂˣ) : ℂ) • (F : ℍ → ℂ) := by
  intro g hg
  set d : ℕ := cosetDivisor ⟨g, hg⟩
  have hd : d ∣ N := cosetDivisor_dvd ⟨g, hg⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  set w_d : GL (Fin 2) ℝ := canonicalAtkinLehner N hN hsf d hd
  have hg_coset : IsAtkinLehnerCoset N d g := cosetDivisor_spec ⟨g, hg⟩
  have hw_coset : IsAtkinLehnerCoset N d w_d := canonicalAtkinLehner_mem_coset N hN hsf d hd
  have hsymm_self : symmDiv d d = 1 := by
    dsimp [symmDiv]
    rw [Nat.gcd_self, Nat.div_self hd_pos, mul_one]
  have hγ_coset : IsAtkinLehnerCoset N 1 (g * w_d⁻¹) := by
    rw [← hsymm_self]
    exact isAtkinLehnerCoset_mul hg_coset (isAtkinLehnerCoset_inv hw_coset)
  have hγ_mem : g * w_d⁻¹ ∈ (Gamma0 N).map (mapGL ℝ) :=
    (isAtkinLehnerCoset_one_iff N _).mp hγ_coset
  have hg_fac : g = (g * w_d⁻¹) * w_d := (inv_mul_cancel_right g w_d).symm
  have hslash_γ : (F : ℍ → ℂ) ∣[k] (g * w_d⁻¹) = (F : ℍ → ℂ) := F.slash_action_eq' _ hγ_mem
  conv_lhs => rw [hg_fac]
  rw [SlashAction.slash_mul, hslash_γ, hAL d hd]
  rfl

/-- Necessity direction: equivariance of `fourierCuspSeries A` under `atkinLehnerGroup N hN` implies
`HasTwistFEPair N m_k A η₀ q χ` for **every** modulus `q ≥ 1` and **every** `χ : DirichletCharacter ℂ q`. -/
theorem hasTwistFEPair_of_atkinLehner_equivariance
    {N m_k : ℕ} (hN : 0 < N) (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (hslash : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] g =
        ((atkinLehnerSignHom N hN hsf η₀ hη ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A)
    (q : ℕ) (hq1 : 1 ≤ q) [NeZero q] (χ : DirichletCharacter ℂ q) :
    HasTwistFEPair N m_k A η₀ q χ := by
  set k : ℤ := ((2 * m_k : ℕ) : ℤ)
  have hk_pos : 0 < k := by dsimp [k]; omega
  set N₁ : ℕ := N / Nat.gcd N q
  have hN₁_dvd : N₁ ∣ N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N q)
  have hN₁_pos : 0 < N₁ :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N q)) (Nat.gcd_pos_of_pos_left q hN)
  have hM_pos : 0 < N₁ * (q * q) := Nat.mul_pos hN₁_pos (Nat.mul_pos hq1 hq1)
  have hsmall : ∀ a b : ℤ,
      (q : ℤ) ∣ (-1 - (N₁ : ℤ) * a * b) →
      fourierCuspSeries A ∣[k] smallDenomElem N hN q hq1 a b =
        extendSign η₀ N₁ • fourierCuspSeries A := by
    intro a b hcong
    have hcoset : IsAtkinLehnerCoset N N₁ (smallDenomElem N hN q hq1 a b) :=
      smallDenomElem_mem_coset N hN q hq1 a b hcong
    have h_al : smallDenomElem N hN q hq1 a b ∈ atkinLehnerGroup N hN :=
      mem_atkinLehnerGroup_iff.mpr ⟨N₁, hN₁_dvd, hcoset⟩
    rw [hslash _ h_al]
    have hcd : cosetDivisor ⟨smallDenomElem N hN q hq1 a b, h_al⟩ = N₁ :=
      cosetDivisor_eq_of_mem _ hcoset
    congr 1
    change extendSign η₀ (cosetDivisor ⟨smallDenomElem N hN q hq1 a b, h_al⟩) = extendSign η₀ N₁
    rw [hcd]
  have hfricke := charTwist_fricke_of_smallDenomElem_slash hN hsf hA hq1 hsmall χ
  dsimp only [N₁] at hfricke
  set ε : ℂ := Complex.I ^ k * extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q))
  have hε_ne : ε ≠ 0 := by
    have hI_ne : Complex.I ^ k ≠ 0 := zpow_ne_zero k Complex.I_ne_zero
    have hη_ne : extendSign η₀ N₁ ≠ 0 := extendSign_ne_zero hη hN₁_dvd hN
    have hcop : Nat.Coprime N₁ q := coprime_div_gcd_of_squarefree hsf q
    have hu_neg : IsUnit (-(N₁ : ZMod q)) := ((ZMod.isUnit_iff_coprime N₁ q).mpr hcop).neg
    have hχ_ne : χ⁻¹ (-(N₁ : ZMod q)) ≠ 0 := by
      rcases hu_neg with ⟨u, hu⟩
      rw [← hu]
      intro h0
      have h1 : χ⁻¹ (u : ZMod q) * χ⁻¹ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_ne_zero (mul_ne_zero hI_ne hη_ne) hχ_ne
  have hI_mul : Complex.I ^ (-k) * ε = extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)) := by
    dsimp [ε]
    have hI1 : Complex.I ^ (-k) * Complex.I ^ k = 1 := by
      rw [← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero]
    calc Complex.I ^ (-k) * (Complex.I ^ k * extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)))
      _ = (Complex.I ^ (-k) * Complex.I ^ k) * (extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q))) := by ring
      _ = extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)) := by rw [hI1, one_mul]
  rw [← hI_mul] at hfricke
  obtain ⟨hΛ, hΛ_inv, hfeq⟩ := completedLSeries_of_fricke_slash hM_pos hk_pos
    (hA.charTwist q χ) (hA.charTwist q χ⁻¹) hε_ne hfricke
  refine ⟨_, _, hΛ, hΛ_inv, fun s => ?_⟩
  simpa [k, ε] using hfeq s

/-- **Squarefree Small-Conductor Character-Sum Converse Theorem (Without Euler Product)**:
for any squarefree level `N ≥ 1`, even weight `k = 2 m_k ≥ 2`, polynomial-growth sequence
`A : ℕ → ℂ` (`A 0 = 0`), and Atkin–Lehner prime signs `η₀ : ℕ → ℂ` (`η₀(p) ∈ {±1}` for prime `p ∣ N`),
if the paired character-sum completed Dirichlet series at reduced conductor
`M_q = (N / gcd(N, q)) q² = lcm(N, q²)` satisfy `HasTwistFEPair N m_k A η₀ q χ` for every modulus
`1 ≤ q ≤ ⌊√N⌋` and every Dirichlet character `χ` mod `q`, then:
1. `F(τ) = ∑_{n ≥ 1} A_n e^{2π i n τ}` defines a genuine holomorphic cusp form
   `F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` vanishing at every cusp of `Γ₀(N)`;
2. `F` satisfies all `2^{ω(N)}` canonical Atkin–Lehner involution equations
   `F ∣[2 * m_k] w_d^{(N)} = η₀(d) • F` (`d ∣ N`); and
3. `HasTwistFEPair N m_k A η₀ q χ` automatically holds for **every** modulus `q ≥ 1` and **every**
   Dirichlet character `χ` mod `q`. -/
theorem squarefree_character_sum_converse
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (hFE : ∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt N →
      letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair N m_k A η₀ q χ) :
    ∃ F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ),
      (F : ℍ → ℂ) = fourierCuspSeries A ∧
      (∀ (d : ℕ) (hd : d ∣ N),
        (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf d hd =
          extendSign η₀ d • (F : ℍ → ℂ)) ∧
      (∀ (q : ℕ) (hq1 : 1 ≤ q),
        letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
        ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair N m_k A η₀ q χ) := by
  have hslash := atkinLehner_equivariance_of_hasTwistFEPair hN hsf hA hη hFE
  refine ⟨mkAtkinLehnerCuspForm N hN hsf ((2 * m_k : ℕ) : ℤ) hA η₀ hη hslash,
    mkAtkinLehnerCuspForm_coe N hN hsf ((2 * m_k : ℕ) : ℤ) hA η₀ hη hslash,
    mkAtkinLehnerCuspForm_slash_canonical N hN hsf ((2 * m_k : ℕ) : ℤ) hA η₀ hη hslash,
    fun q hq1 => ?_⟩
  let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
  intro χ
  exact hasTwistFEPair_of_atkinLehner_equivariance hN hsf hm_k hA hη hslash q hq1 χ

/-- **Exact Bidirectional Characterization of Squarefree Atkin–Lehner Cusp Forms via `q ≤ ⌊√N⌋`
Twists**: for any squarefree level `N ≥ 1`, even weight `k = 2 m_k ≥ 2`, polynomial-growth sequence
`A : ℕ → ℂ`, and prime signs `η₀ : ℕ → ℂ` (`η₀(p) ∈ {±1}` for prime `p ∣ N`), `fourierCuspSeries A`
is a `Γ₀(N)`-cusp form of Atkin–Lehner sign `η₀` if and only if `HasTwistFEPair N m_k A η₀ q χ`
holds for all moduli `1 ≤ q ≤ ⌊√N⌋` and all Dirichlet characters `χ` mod `q`. -/
theorem squarefree_atkinLehner_cuspForm_iff
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1) :
    (∃ F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ),
      (F : ℍ → ℂ) = fourierCuspSeries A ∧
      ∀ (d : ℕ) (hd : d ∣ N),
        (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf d hd =
          extendSign η₀ d • (F : ℍ → ℂ)) ↔
    (∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt N →
      letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair N m_k A η₀ q χ) := by
  constructor
  · rintro ⟨F, hF_coe, hAL⟩ q hq1 _hqQ
    let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
    intro χ
    have hslash_F := atkinLehner_equivariance_of_canonical_cuspForm hN hsf hη F hAL
    have hslash_A : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
        fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] g =
          ((atkinLehnerSignHom N hN hsf η₀ hη ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A := by
      intro g hg
      simpa only [hF_coe] using hslash_F g hg
    exact hasTwistFEPair_of_atkinLehner_equivariance hN hsf hm_k hA hη hslash_A q hq1 χ
  · intro hFE
    obtain ⟨F, hF_coe, hAL, _⟩ := squarefree_character_sum_converse hN hsf hm_k hA hη hFE
    exact ⟨F, hF_coe, hAL⟩

/-- **Squarefree Small-Conductor Primitive-Twist Converse Theorem (With Euler Product → Newform)**:
for any squarefree level `N ≥ 1`, even weight `k = 2 m_k ≥ 2`, polynomial-growth sequence
`A : ℕ → ℂ` satisfying `IsDegreeTwoEulerProduct N m_k A η₀` with prime signs `η₀(p) ∈ {±1}` (`p ∣ N`),
if for every conductor `1 ≤ q* ≤ ⌊√N⌋` and every **primitive** Dirichlet character `ψ` mod `q*`
the completed standard character twists at reduced conductor
`M_{q*} = (N / gcd(N, q*)) (q*)² = lcm(N, (q*)²)` are entire of finite order in vertical strips
and satisfy the classical Weil–Atkin–Lehner–Li functional equation
`Λ(2 m_k - s, A × ψ) = (i^{2 m_k} η₀(N₁) ψ(N₁) τ(ψ)² / q*) Λ(s, A × ψ⁻¹)` (`N₁ = N / gcd(N, q*)`),
then `F(τ) = ∑_{n ≥ 1} A_n e^{2π i n τ}` defines a genuine holomorphic cusp form
`F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` satisfying all `2^{ω(N)}` Atkin–Lehner
involution equations **and** lying in the Atkin–Lehner **newspace** (every prime degeneracy trace
`CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F` vanishes identically). -/
theorem squarefree_primitive_twist_converse
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (hEP : IsDegreeTwoEulerProduct N m_k A η₀)
    (hprim : ∀ (q_star : ℕ) (hq1 : 1 ≤ q_star), q_star ≤ Nat.sqrt N →
      letI : NeZero q_star := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ ψ : DirichletCharacter ℂ q_star, ψ.IsPrimitive →
        let N₁ := N / Nat.gcd N q_star
        let M_q := N₁ * (q_star * q_star)
        ∃ Λ_ψ Λ_ψinv : ℂ → ℂ,
          CompletedLSeries M_q (fun n => ψ (n : ZMod q_star) * A n) Λ_ψ ∧
          CompletedLSeries M_q (fun n => ψ⁻¹ (n : ZMod q_star) * A n) Λ_ψinv ∧
          ∀ s : ℂ, Λ_ψ (((2 * m_k : ℕ) : ℂ) - s) =
            (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η₀ N₁ * ψ (N₁ : ZMod q_star) *
              (gaussSum ψ ZMod.stdAddChar) ^ 2 / (q_star : ℂ)) * Λ_ψinv s) :
    ∃ F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ),
      (F : ℍ → ℂ) = fourierCuspSeries A ∧
      (∀ (d : ℕ) (hd : d ∣ N),
        (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf d hd =
          extendSign η₀ d • (F : ℍ → ℂ)) ∧
      (∀ (p : ℕ) (hp : p.Prime) (hpN : p ∣ N),
        letI : NeZero (N / p) :=
          ⟨(Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos).ne'⟩
        letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
          isFiniteRelIndex_of_isArithmetic _ _
        CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0) := by
  have hprim_pair : ∀ (q_star : ℕ) (hq1 : 1 ≤ q_star), q_star ≤ Nat.sqrt N →
      letI : NeZero q_star := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ_star : DirichletCharacter ℂ q_star, χ_star.IsPrimitive →
        HasTwistFEPair N m_k A η₀ q_star χ_star := by
    intro q_star hq1 hqQ
    let _ : NeZero q_star := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
    intro χ_star hχ_star
    have hψ_prim : (χ_star⁻¹).IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive] at hχ_star ⊢
      exact χ_star.conductor_inv.trans hχ_star
    exact hasTwistFEPair_of_primitive_std hq1 hχ_star (hprim q_star hq1 hqQ χ_star⁻¹ hψ_prim)
  have hFE_all : ∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt N →
      letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair N m_k A η₀ q χ := by
    intro q hq1 hqQ
    let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
    intro χ
    exact eulerProduct_hasTwistFEPair_all hN hsf hm_k hη hEP (Nat.sqrt N)
      hprim_pair q hq1 hqQ χ
  obtain ⟨F, hF_coe, hAL, _⟩ := squarefree_character_sum_converse hN hsf hm_k hA hη hFE_all
  refine ⟨F, hF_coe, hAL, fun p hp hpN => ?_⟩
  let _ : NeZero (N / p) := ⟨(Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos).ne'⟩
  have hAp : ∀ m : ℕ, A (p * m) = (-η₀ p * (p : ℂ) ^ (m_k - 1)) * A m := by
    intro m
    have h1 := hEP.ramified_pow_mul hp hpN 1 m
    rw [pow_one, pow_one, (hEP.ramified_prime hp hpN).1] at h1
    exact h1
  exact newform_trace_eq_zero hN hsf hm_k hp hpN hA (hη p hp hpN) hAp F hF_coe
    (by simpa only [extendSign_prime hp] using hAL p hpN)

/-- **Necessity of the Ramified & Unramified Primitive-Twist Functional Equation
([Atkin–Li 1978, Theorem 2.2 & Corollary 2.3])**:
for any squarefree level `N ≥ 1`, even weight `k = 2 m_k ≥ 2`, polynomial-growth sequence
`A : ℕ → ℂ`, prime signs `η₀(p) ∈ {±1}` (`p ∣ N`), and cusp form
`F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` with `(F : ℍ → ℂ) = fourierCuspSeries A`
satisfying all canonical Atkin–Lehner involution equations `F ∣[2 * m_k] w_d^{(N)} = η₀(d) • F`
(`d ∣ N`), **every** modulus `q* ≥ 1` (including non-coprime `gcd(q*, N) > 1`) and **every**
primitive Dirichlet character `ψ` mod `q*` necessarily satisfy the exact reduced-conductor
(`M_{q*} = (N / gcd(N, q*)) (q*)²`) functional equation with root number
`i^{2 m_k} η₀(N₁) ψ(N₁) τ(ψ)² / q*` (`N₁ = N / gcd(N, q*)`). -/
theorem primitive_twist_fe_of_atkinLehner_cuspForm
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ))
    (hF_coe : (F : ℍ → ℂ) = fourierCuspSeries A)
    (hAL : ∀ (d : ℕ) (hd : d ∣ N),
      (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf d hd =
        extendSign η₀ d • (F : ℍ → ℂ))
    (q_star : ℕ) (hq1 : 1 ≤ q_star) [NeZero q_star]
    (ψ : DirichletCharacter ℂ q_star) (hψ : ψ.IsPrimitive) :
    let N₁ := N / Nat.gcd N q_star
    let M_q := N₁ * (q_star * q_star)
    ∃ Λ_ψ Λ_ψinv : ℂ → ℂ,
      CompletedLSeries M_q (fun n => ψ (n : ZMod q_star) * A n) Λ_ψ ∧
      CompletedLSeries M_q (fun n => ψ⁻¹ (n : ZMod q_star) * A n) Λ_ψinv ∧
      ∀ s : ℂ, Λ_ψ (((2 * m_k : ℕ) : ℂ) - s) =
        (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η₀ N₁ * ψ (N₁ : ZMod q_star) *
          (gaussSum ψ ZMod.stdAddChar) ^ 2 / (q_star : ℂ)) * Λ_ψinv s := by
  have hslash_F := atkinLehner_equivariance_of_canonical_cuspForm hN hsf hη F hAL
  have hslash_A : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] g =
        ((atkinLehnerSignHom N hN hsf η₀ hη ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A :=
    fun g hg => by simpa only [hF_coe] using hslash_F g hg
  have hpair : HasTwistFEPair N m_k A η₀ q_star ψ⁻¹ :=
    hasTwistFEPair_of_atkinLehner_equivariance hN hsf hm_k hA hη hslash_A q_star hq1 ψ⁻¹
  exact primitive_std_of_hasTwistFEPair hq1 hψ hpair

/-- Uniqueness of Fourier/`q`-expansion coefficients of any `CuspForm ((Gamma0 N).map (mapGL ℝ)) k`
represented by `fourierCuspSeries c`. -/
lemma coeff_eq_of_fourierCuspSeries_eq_cuspForm
    {N : ℕ} {k : ℤ} {c : ℕ → ℂ} (hc : HasPolyGrowth c)
    {F : CuspForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hF : (F : ℍ → ℂ) = fourierCuspSeries c) (m : ℕ) :
    c m = (qExpansion 1 F).coeff m := by
  refine ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_Gamma0 N)
    (f := F) (fun τ => ?_) m
  have hsum := (fourierCuspTerm_summable hc τ.2).hasSum
  rw [congr_fun hF τ]
  refine hsum.congr_fun (fun n => ?_)
  dsimp [fourierCuspTerm]
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 2; ring

/-- Any `CuspForm` equal to `fourierCuspSeries c` with `c 1 ≠ 0` is non-zero. -/
lemma cuspForm_ne_zero_of_fourierCuspSeries_coeff_one_ne_zero
    {N : ℕ} {k : ℤ} {c : ℕ → ℂ} (hc : HasPolyGrowth c) (hc1 : c 1 ≠ 0)
    {F : CuspForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hF : (F : ℍ → ℂ) = fourierCuspSeries c) :
    F ≠ 0 := by
  intro h0
  have hcoeff1 := coeff_eq_of_fourierCuspSeries_eq_cuspForm hc hF 1
  have hzero_smul : (0 : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) = (0 : ℂ) • F :=
    (zero_smul ℂ F).symm
  rw [h0, hzero_smul] at hcoeff1
  have hcoe_smul : (((0 : ℂ) • F : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) : ℍ → ℂ) =
      (0 : ℂ) • (F : ℍ → ℂ) := rfl
  change c 1 = (qExpansion 1 (((0 : ℂ) • F : CuspForm _ k) : ℍ → ℂ)).coeff 1 at hcoeff1
  rw [hcoe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0 N) (0 : ℂ) F,
    PowerSeries.coeff_smul, smul_eq_mul, zero_mul] at hcoeff1
  exact hc1 hcoeff1

/-- **Exact Bidirectional Characterization of Squarefree Normalized Hecke Newforms via `q* ≤ ⌊√N⌋`
Primitive Twists ([Atkin–Lehner 1970, Theorem 3(ii)] + [Atkin–Li 1978, Theorem 2.2] + Converse)**:
for any squarefree level `N ≥ 1`, even weight `k = 2 m_k ≥ 2`, polynomial-growth normalized
Hecke-multiplicative sequence `A : ℕ → ℂ` (`IsHeckeMultiplicative N m_k A`, without a priori
pinning the ramified prime values `A_p` for `p ∣ N`), and Atkin–Lehner prime signs
`η₀ : ℕ → ℂ` (`η₀(p) ∈ {±1}` for prime `p ∣ N`), `fourierCuspSeries A` is a `Γ₀(N)`-cusp form of
Atkin–Lehner sign `η₀` with vanishing prime degeneracy traces to `Γ₀(N / p)` (`p ∣ N`) if and only
if:
1. `A p = -η₀ p * p^(m_k - 1)` for every prime `p ∣ N`, and
2. every primitive Dirichlet character `ψ` of conductor `1 ≤ q* ≤ ⌊√N⌋` satisfies the reduced-level
   (`M_{q*} = (N / gcd(N, q*)) (q*)²`) Weil–Atkin–Lehner–Li functional equation. -/
theorem squarefree_primitive_twist_newform_iff
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (hMul : IsHeckeMultiplicative N m_k A) :
    (∃ F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ),
      (F : ℍ → ℂ) = fourierCuspSeries A ∧
      (∀ (d : ℕ) (hd : d ∣ N),
        (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf d hd =
          extendSign η₀ d • (F : ℍ → ℂ)) ∧
      (∀ (p : ℕ) (hp : p.Prime) (hpN : p ∣ N),
        letI : NeZero (N / p) :=
          ⟨(Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos).ne'⟩
        letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
          isFiniteRelIndex_of_isArithmetic _ _
        CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0)) ↔
    ((∀ p : ℕ, p.Prime → p ∣ N → A p = -η₀ p * (p : ℂ) ^ (m_k - 1)) ∧
      ∀ (q_star : ℕ) (hq1 : 1 ≤ q_star), q_star ≤ Nat.sqrt N →
        letI : NeZero q_star := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
        ∀ ψ : DirichletCharacter ℂ q_star, ψ.IsPrimitive →
          let N₁ := N / Nat.gcd N q_star
          let M_q := N₁ * (q_star * q_star)
          ∃ Λ_ψ Λ_ψinv : ℂ → ℂ,
            CompletedLSeries M_q (fun n => ψ (n : ZMod q_star) * A n) Λ_ψ ∧
            CompletedLSeries M_q (fun n => ψ⁻¹ (n : ZMod q_star) * A n) Λ_ψinv ∧
            ∀ s : ℂ, Λ_ψ (((2 * m_k : ℕ) : ℂ) - s) =
              (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η₀ N₁ * ψ (N₁ : ZMod q_star) *
                (gaussSum ψ ZMod.stdAddChar) ^ 2 / (q_star : ℂ)) * Λ_ψinv s) := by
  constructor
  · rintro ⟨F, hF_coe, hAL, htrace⟩
    have hF_ne : F ≠ 0 :=
      cuspForm_ne_zero_of_fourierCuspSeries_coeff_one_ne_zero hA
        (by rw [hMul.one]; exact one_ne_zero) hF_coe
    refine ⟨fun p hp hpN => ?_, fun q_star hq1 _hqQ => ?_⟩
    · let _ : NeZero (N / p) := ⟨(Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos).ne'⟩
      exact ramified_coeff_of_newform_trace_eq_zero hN hsf hm_k hp hpN hA (hη p hp hpN)
        (hMul.ramified_mul hp hpN) F hF_ne hF_coe
        (by simpa only [extendSign_prime hp] using hAL p hpN) (htrace p hp hpN)
    · let _ : NeZero q_star := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      intro ψ hψ
      exact primitive_twist_fe_of_atkinLehner_cuspForm hN hsf hm_k hA hη F hF_coe hAL
        q_star hq1 ψ hψ
  · rintro ⟨hram, hprim⟩
    exact squarefree_primitive_twist_converse hN hsf hm_k hA hη
      (hMul.toIsDegreeTwoEulerProduct hram) hprim

/-- **Unconditional Composite-Level Newform & Non-Coprime Primitive-Twist Witness (`N = 15 = 3 · 5`,
`k = 2`)**: instantiates `squarefree_primitive_twist_converse` and
`squarefree_primitive_twist_newform_iff` unconditionally on the composite-level weight-`2` newform
`F₁₅(z) = η(z) η(3z) η(5z) η(15z)` (`eta15CuspForm`, corresponding to elliptic curve `15a1`),
certifying simultaneously:
1. `15` is squarefree and genuinely composite (`Squarefree 15 ∧ ¬ Nat.Prime 15`);
2. `A₁₅` satisfies `HasPolyGrowth A₁₅` and `IsDegreeTwoEulerProduct 15 1 A₁₅ η₁₅` with
   `A₁₅ 1 = 1`, `A₁₅ 3 = -1`, `A₁₅ 5 = 1`;
3. `squarefree_primitive_twist_converse` applies to `A₁₅` from primitive twists of conductor
   `1 ≤ q* ≤ ⌊√15⌋ = 3` and recovers the non-vanishing newform `F = eta15CuspForm ≠ 0` with
   vanishing prime degeneracy traces to both `Γ₀(5)` and `Γ₀(3)`; and
4. at the non-coprime modulus `q* = 3 ≤ ⌊√15⌋` (`gcd(15, 3) = 3 > 1`) and primitive quadratic
   Dirichlet character `quadCharMod3` mod `3`, the reduced-conductor (`M₃ = 45 < 15 · 3² = 135`)
   Atkin–Li twisted completed `L`-function is genuinely non-vanishing (`∃ s₀ : ℂ, Λ_ψ s₀ ≠ 0`). -/
theorem level15_composite_newform_witness :
    (Squarefree 15 ∧ ¬ Nat.Prime 15) ∧
    (A₁₅ 1 = 1 ∧ A₁₅ 3 = -1 ∧ A₁₅ 5 = 1) ∧
    HasPolyGrowth A₁₅ ∧
    IsDegreeTwoEulerProduct 15 1 A₁₅ η₁₅ ∧
    (∃ F : CuspForm ((Gamma0 15).map (mapGL ℝ)) ((2 * 1 : ℕ) : ℤ),
      (F : ℍ → ℂ) = fourierCuspSeries A₁₅ ∧
      (F : ℍ → ℂ) = eta15 ∧
      F ≠ 0 ∧
      (∀ (d : ℕ) (hd : d ∣ 15),
        (F : ℍ → ℂ) ∣[((2 * 1 : ℕ) : ℤ)]
          canonicalAtkinLehner 15 (by decide) squarefree_15 d hd =
            extendSign η₁₅ d • (F : ℍ → ℂ)) ∧
      (∀ (p : ℕ) (hp : p.Prime) (hp15 : p ∣ 15),
        letI : NeZero (15 / p) :=
          ⟨(Nat.div_pos (Nat.le_of_dvd (by decide) hp15) hp.pos).ne'⟩
        letI : ((Gamma0 15).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (15 / p)).map (mapGL ℝ)) :=
          isFiniteRelIndex_of_isArithmetic _ _
        CuspForm.trace ((Gamma0 (15 / p)).map (mapGL ℝ)) F = 0)) ∧
    (quadCharMod3.IsPrimitive ∧
      1 ≤ 3 ∧ 3 ≤ Nat.sqrt 15 ∧ 1 < Nat.gcd 15 3 ∧
      let N₁ := 15 / Nat.gcd 15 3
      let M₃ := N₁ * (3 * 3)
      M₃ = 45 ∧
      ∃ Λ_ψ Λ_ψinv : ℂ → ℂ,
        CompletedLSeries M₃ (fun n => quadCharMod3 (n : ZMod 3) * A₁₅ n) Λ_ψ ∧
        CompletedLSeries M₃ (fun n => quadCharMod3⁻¹ (n : ZMod 3) * A₁₅ n) Λ_ψinv ∧
        (∃ s₀ : ℂ, Λ_ψ s₀ ≠ 0) ∧
        ∀ s : ℂ, Λ_ψ (((2 * 1 : ℕ) : ℂ) - s) =
          (Complex.I ^ ((2 * 1 : ℕ) : ℤ) * extendSign η₁₅ N₁ * quadCharMod3 (N₁ : ZMod 3) *
            (gaussSum quadCharMod3 ZMod.stdAddChar) ^ 2 / (3 : ℂ)) * Λ_ψinv s) := by
  have h15_pos : 0 < 15 := by decide
  have h15_not_prime : ¬ Nat.Prime 15 := by decide
  have hAL15 : ∀ (d : ℕ) (hd : d ∣ 15),
      (eta15CuspForm : ℍ → ℂ) ∣[((2 * 1 : ℕ) : ℤ)]
        canonicalAtkinLehner 15 h15_pos squarefree_15 d hd =
          extendSign η₁₅ d • (eta15CuspForm : ℍ → ℂ) :=
    fun d hd => eta15CuspForm_slash_canonical d hd
  have hprim15 : ∀ (q_star : ℕ) (hq1 : 1 ≤ q_star), q_star ≤ Nat.sqrt 15 →
      letI : NeZero q_star := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ ψ : DirichletCharacter ℂ q_star, ψ.IsPrimitive →
        let N₁ := 15 / Nat.gcd 15 q_star
        let M_q := N₁ * (q_star * q_star)
        ∃ Λ_ψ Λ_ψinv : ℂ → ℂ,
          CompletedLSeries M_q (fun n => ψ (n : ZMod q_star) * A₁₅ n) Λ_ψ ∧
          CompletedLSeries M_q (fun n => ψ⁻¹ (n : ZMod q_star) * A₁₅ n) Λ_ψinv ∧
          ∀ s : ℂ, Λ_ψ (((2 * 1 : ℕ) : ℂ) - s) =
            (Complex.I ^ ((2 * 1 : ℕ) : ℤ) * extendSign η₁₅ N₁ * ψ (N₁ : ZMod q_star) *
              (gaussSum ψ ZMod.stdAddChar) ^ 2 / (q_star : ℂ)) * Λ_ψinv s :=
    ((squarefree_primitive_twist_newform_iff h15_pos squarefree_15 le_rfl A₁₅_hasPolyGrowth
      η₁₅_signs isDegreeTwoEulerProduct_A15.toIsHeckeMultiplicative).mp
      ⟨eta15CuspForm, fourierCuspSeries_A₁₅.symm, hAL15,
        fun p hp hp15 => eta15CuspForm_trace_eq_zero hp hp15⟩).2
  obtain ⟨F, hF_coe, hF_AL, hF_tr⟩ :=
    squarefree_primitive_twist_converse h15_pos squarefree_15 le_rfl A₁₅_hasPolyGrowth
      η₁₅_signs isDegreeTwoEulerProduct_A15 hprim15
  have hF_eta : (F : ℍ → ℂ) = eta15 := hF_coe.trans fourierCuspSeries_A₁₅
  have hF_ne : F ≠ 0 :=
    cuspForm_ne_zero_of_fourierCuspSeries_coeff_one_ne_zero A₁₅_hasPolyGrowth
      (by rw [A₁₅_one]; exact one_ne_zero) hF_coe
  have h3_le : 3 ≤ Nat.sqrt 15 := Nat.le_sqrt.mpr (by decide)
  obtain ⟨Λ_ψ, Λ_ψinv, hΛ_ψ, hΛ_ψinv, hfe3⟩ :=
    hprim15 3 (by decide) h3_le quadCharMod3 quadCharMod3_isPrimitive
  have hΛ_ne_zero : ∃ s₀ : ℂ, Λ_ψ s₀ ≠ 0 := by
    by_contra h_all_zero
    have hΛ0 : ∀ s : ℂ, Λ_ψ s = 0 := fun s => Classical.not_not.mp (fun hne => h_all_zero ⟨s, hne⟩)
    set B_ψ : ℕ → ℂ := fun n => quadCharMod3 (n : ZMod 3) * A₁₅ n
    set B_ψinv : ℕ → ℂ := fun n => quadCharMod3⁻¹ (n : ZMod 3) * A₁₅ n
    have hB_ψ : HasPolyGrowth B_ψ := by
      rcases A₁₅_hasPolyGrowth with ⟨h0, C, B, hC, hb⟩
      refine ⟨by simp [B_ψ, h0], C, B, hC, fun n hn => ?_⟩
      have hchar_le : ‖quadCharMod3 (n : ZMod 3)‖ ≤ 1 := by
        rcases eq_or_ne (quadCharMod3 (n : ZMod 3)) 0 with hzero | hne
        · simp [hzero]
        · have hsq : quadCharMod3 ((n : ZMod 3) * (n : ZMod 3)) = 1 := by
            have x_cases : ∀ x : ZMod 3, quadCharMod3 x = 0 ∨ quadCharMod3 (x * x) = 1 := by
              intro x; fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inr rfl]
            exact (x_cases _).resolve_left hne
          rw [map_mul] at hsq
          have hnorm_sq : ‖quadCharMod3 (n : ZMod 3)‖ * ‖quadCharMod3 (n : ZMod 3)‖ = 1 := by
            rw [← norm_mul, hsq, norm_one]
          nlinarith [norm_nonneg (quadCharMod3 (n : ZMod 3))]
      calc ‖B_ψ n‖ = ‖quadCharMod3 (n : ZMod 3)‖ * ‖A₁₅ n‖ := norm_mul _ _
        _ ≤ 1 * (C * (n : ℝ) ^ B) :=
            mul_le_mul hchar_le (hb n hn) (norm_nonneg _) zero_le_one
        _ = C * (n : ℝ) ^ B := one_mul _
    have hself : quadCharMod3⁻¹ = quadCharMod3 := by
      ext u
      have hsq1 : quadCharMod3 (u : ZMod 3) * quadCharMod3 (u : ZMod 3) = 1 := by
        have hcases : ∀ y : ZMod 3, IsUnit y → quadCharMod3 y * quadCharMod3 y = 1 := by
          intro y hy
          fin_cases y
          · exfalso; exact not_isUnit_zero hy
          · change (1 : ℂ) * 1 = 1; norm_num
          · change (-1 : ℂ) * (-1) = 1; norm_num
        exact hcases (u : ZMod 3) u.isUnit
      have hinv_u : quadCharMod3⁻¹ (u : ZMod 3) * quadCharMod3 (u : ZMod 3) = 1 := by
        change ((quadCharMod3⁻¹ * quadCharMod3) : DirichletCharacter ℂ 3) (u : ZMod 3) = 1
        rw [inv_mul_cancel, MulChar.one_apply u.isUnit]
      exact mul_right_cancel₀
        (fun h0 => by rw [h0, zero_mul] at hsq1; exact zero_ne_one hsq1)
        (hinv_u.trans hsq1.symm)
    have hB_eq : B_ψinv = B_ψ := by
      ext n; dsimp [B_ψinv, B_ψ]; rw [hself]
    have hB_ψinv : HasPolyGrowth B_ψinv := hB_eq ▸ hB_ψ
    have hfe_triv1 : ∀ s : ℂ, Λ_ψ (((2 : ℤ) : ℂ) - s) = (1 : ℂ) * Λ_ψinv s := by
      intro s
      have hs0 := hfe3 s
      rw [hΛ0 (((2 * 1 : ℕ) : ℂ) - s)] at hs0
      have hc_ne :
          Complex.I ^ ((2 * 1 : ℕ) : ℤ) * extendSign η₁₅ (15 / Nat.gcd 15 3) *
            quadCharMod3 ((15 / Nat.gcd 15 3 : ℕ) : ZMod 3) *
            (gaussSum quadCharMod3 ZMod.stdAddChar) ^ 2 / (3 : ℂ) ≠ 0 := by
        have hI : Complex.I ^ ((2 * 1 : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ Complex.I_ne_zero
        have hη : extendSign η₁₅ (15 / Nat.gcd 15 3) ≠ 0 :=
          extendSign_ne_zero η₁₅_signs (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left 15 3)) h15_pos
        have hq5 : quadCharMod3 ((15 / Nat.gcd 15 3 : ℕ) : ZMod 3) ≠ 0 := by
          have h5 : ((15 / Nat.gcd 15 3 : ℕ) : ZMod 3) = (2 : ZMod 3) := by decide
          rw [h5]
          change (-1 : ℂ) ≠ 0
          norm_num
        have hgauss_prod :=
          gaussSum_inv_mul_gaussSum_eq (by decide : 0 < 3) quadCharMod3_isPrimitive
        have hgauss_ne : gaussSum quadCharMod3 ZMod.stdAddChar ≠ 0 := by
          intro hg0
          rw [hg0, mul_zero] at hgauss_prod
          have hq_m1 : quadCharMod3 (-1 : ZMod 3) = -1 := rfl
          rw [hq_m1] at hgauss_prod
          norm_num at hgauss_prod
        exact div_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hI hη) hq5) (pow_ne_zero 2 hgauss_ne))
          (by norm_num)
      have hΛinv0 : Λ_ψinv s = 0 :=
        (mul_eq_zero.mp hs0.symm).resolve_left hc_ne
      simp [hΛ0, hΛinv0]
    have hfe_triv2 : ∀ s : ℂ, Λ_ψ (((2 : ℤ) : ℂ) - s) = (2 : ℂ) * Λ_ψinv s := by
      intro s
      have h1 := hfe_triv1 s
      rw [hΛ0 (((2 : ℤ) : ℂ) - s)] at h1 ⊢
      have hinv0 : Λ_ψinv s = 0 := by simpa using h1.symm
      simp [hinv0]
    have h45_pos : 0 < (15 / Nat.gcd 15 3) * (3 * 3) := by decide
    have hfr1 := hecke_paired_fricke_slash h45_pos hB_ψ hB_ψinv hΛ_ψ hΛ_ψinv hfe_triv1
    have hfr2 := hecke_paired_fricke_slash h45_pos hB_ψ hB_ψinv hΛ_ψ hΛ_ψinv hfe_triv2
    have hI_inv : Complex.I ^ (-(2 : ℤ)) = (-1 : ℂ) := by norm_num
    rw [hI_inv] at hfr1 hfr2
    have hzero_series : fourierCuspSeries B_ψinv =
        ((0 : CuspForm ((Gamma0 1).map (mapGL ℝ)) 2) : ℍ → ℂ) := by
      ext τ
      have h1 := congr_fun hfr1 τ
      have h2 := congr_fun hfr2 τ
      simp only [Pi.smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply] at h1 h2 ⊢
      linear_combination h2 - h1
    have hB1_ne : B_ψinv 1 ≠ 0 := by
      dsimp [B_ψinv]
      rw [hself, A₁₅_one, mul_one, Nat.cast_one, MulChar.map_one]
      exact one_ne_zero
    exact cuspForm_ne_zero_of_fourierCuspSeries_coeff_one_ne_zero hB_ψinv hB1_ne
      hzero_series.symm rfl
  exact ⟨⟨squarefree_15, h15_not_prime⟩, ⟨A₁₅_one, A₁₅_three, A₁₅_five⟩,
    A₁₅_hasPolyGrowth, isDegreeTwoEulerProduct_A15,
    ⟨F, hF_coe, hF_eta, hF_ne, hF_AL, hF_tr⟩,
    ⟨quadCharMod3_isPrimitive, by decide, h3_le, by decide, rfl,
      Λ_ψ, Λ_ψinv, hΛ_ψ, hΛ_ψinv, hΛ_ne_zero, hfe3⟩⟩

/-- **Unconditional Non-Vacuity Witness (Ramanujan's Modular Discriminant `Δ`, `N = 1`, `k = 12`)**:
certifies unconditionally that the analytic hypotheses (`HasPolyGrowth`, `CompletedLSeries`,
`HasTwistFEPair`) of `squarefree_character_sum_converse` and `squarefree_atkinLehner_cuspForm_iff`
are inhabited by the `q`-expansion coefficients of Ramanujan's modular discriminant `Δ` (`A_Δ 1 = 1`)
and recover a genuinely non-vanishing cusp form `F : CuspForm ((Gamma0 1).map (mapGL ℝ)) 12`. -/
theorem discriminant_nonvacuity_witness :
    ∃ (A_Δ : ℕ → ℂ),
      A_Δ 1 = 1 ∧
      HasPolyGrowth A_Δ ∧
      (∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt 1 →
        letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
        ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair 1 6 A_Δ (fun _ => 1) q χ) ∧
      ∃ F : CuspForm ((Gamma0 1).map (mapGL ℝ)) ((2 * 6 : ℕ) : ℤ),
        (F : ℍ → ℂ) = fourierCuspSeries A_Δ ∧
        (F : ℍ → ℂ) = ModularForm.discriminant ∧
        F ≠ 0 := by
  let Δ_G0 : CuspForm ((Gamma0 1).map (mapGL ℝ)) ((2 * 6 : ℕ) : ℤ) :=
    { toFun := ModularForm.discriminant
      slash_action_eq' := fun g hg => by
        rcases hg with ⟨γ, _, rfl⟩
        exact CuspForm.discriminant.slash_action_eq' (mapGL ℝ γ) ⟨γ, rfl⟩
      holo' := CuspForm.discriminant.holo'
      zero_at_cusps' := fun {c} hc => by
        have hc_SL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma0 1).map (mapGL ℝ))).mp hc
        exact CuspForm.discriminant.zero_at_cusps' hc_SL }
  let A_Δ : ℕ → ℂ := fun n => (qExpansion 1 Δ_G0).coeff n
  have hA_Δ1 : A_Δ 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
  obtain ⟨hpoly, hfourier⟩ :=
    cuspForm_hasPolyGrowth_and_eq_fourierCuspSeries
      (by norm_num : (0 : ℤ) < ((2 * 6 : ℕ) : ℤ))
      (one_mem_strictPeriods_Gamma0 1) Δ_G0
  have hΔ_coe : (Δ_G0 : ℍ → ℂ) = ModularForm.discriminant := rfl
  have hη1 : ∀ p : ℕ, p.Prime → p ∣ 1 → (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 :=
    fun _ _ _ => Or.inl rfl
  have hAL_Δ : ∀ (d : ℕ) (hd : d ∣ 1),
      (Δ_G0 : ℍ → ℂ) ∣[((2 * 6 : ℕ) : ℤ)] canonicalAtkinLehner 1 Nat.one_pos squarefree_one d hd =
        extendSign (fun _ => 1) d • (Δ_G0 : ℍ → ℂ) := by
    intro d hd
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one hd
    subst hd1
    have hcoset := canonicalAtkinLehner_mem_coset 1 Nat.one_pos squarefree_one 1 (dvd_refl 1)
    have hmem : canonicalAtkinLehner 1 Nat.one_pos squarefree_one 1 (dvd_refl 1) ∈
        (Gamma0 1).map (mapGL ℝ) :=
      (isAtkinLehnerCoset_one_iff 1 _).mp hcoset
    have hslash1 : (Δ_G0 : ℍ → ℂ) ∣[((2 * 6 : ℕ) : ℤ)]
        canonicalAtkinLehner 1 Nat.one_pos squarefree_one 1 (dvd_refl 1) = (Δ_G0 : ℍ → ℂ) :=
      Δ_G0.slash_action_eq' _ hmem
    rw [hslash1, extendSign_one, one_smul]
  have hFE_Δ : ∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt 1 →
      letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair 1 6 A_Δ (fun _ => 1) q χ :=
    (squarefree_atkinLehner_cuspForm_iff Nat.one_pos squarefree_one (by norm_num : 1 ≤ 6)
      hpoly hη1).mp ⟨Δ_G0, hfourier.symm, hAL_Δ⟩
  obtain ⟨F, hF_coe, _, _⟩ :=
    squarefree_character_sum_converse Nat.one_pos squarefree_one (by norm_num : 1 ≤ 6)
      hpoly hη1 hFE_Δ
  have hF_eq_Δ : (F : ℍ → ℂ) = ModularForm.discriminant := by
    rw [hF_coe, hfourier, hΔ_coe]
  have hF_ne : F ≠ 0 := by
    intro h0
    have hI : (F : ℍ → ℂ) UpperHalfPlane.I = 0 := by
      rw [h0]; rfl
    rw [hF_eq_Δ] at hI
    exact ModularForm.discriminant_ne_zero UpperHalfPlane.I hI
  exact ⟨A_Δ, hA_Δ1, hpoly, hFE_Δ, F, hF_coe, hF_eq_Δ, hF_ne⟩

end TruthMines.SquarefreeSmallConductorConverse
end
