import TruthMines.Frontier
import TruthMines.EffectiveDynamicalShafarevich.PetscheCubicCriticalDiscriminant

/-!
# Named Questions, Non-Vacuity Witnesses, and Frontier for Effective Dynamical Shafarevich and Minimal Resultant / Critical Discriminant Bounds

This module registers the settled theorems of `TruthMines.EffectiveDynamicalShafarevich`, provides
complete pure-kernel non-vacuity witnesses over $\mathbb{Q}$ instantiating both Petsche's
**(F3)**-compliant cubic standard-form family $\mathcal{F}_{3,\lambda}(\mathbb{Q})$ and a genuinely
non-forward-invariant Juul–Krieger–Looper–Mavraki triple $(F, X, Y)$ ($F(Y) \subseteq X$ with
$F(X) \not\subseteq X$), and records Petsche's open linear-exponent minimal critical discriminant
conjecture.

## Settled Questions

* `HigherDimEffectiveDynamicalShafarevich`:
  Effective, class-number-free and regulator-free polynomial Dynamical Shafarevich height bound
  $C_{\mathrm{dyn}} \cdot |\mathrm{discr}(K)|^{n! + \varepsilon} \cdot (\prod_{v \in S} N(v))^{n! - 1 + \varepsilon}$
  over $K$ for basepoint-free degree-$d$ morphisms of $\mathbb{P}^N_K$ ($N \ge 1$, $d \ge 2$)
  admitting a Juul–Krieger–Looper–Mavraki triple $(F, X, Y)$ ($F(Y) \subseteq X$, $Y$ not contained
  in any degree-$2d$ hypersurface, $X$ with linear good reduction outside $S$) under the Brauer
  coprimality condition $\gcd(d - 1, N + 1) = 1$ or an $(N + 1)$-coprime Galois-stable orbit
  (Juul–Krieger–Looper–Mavraki, *Proc. Amer. Math. Soc.* **153**(8), May 2025, Definition 1.8 &
  Theorem 1.9).
* `UnconditionalGaloisFieldJKLMDynamicalShafarevich`:
  Unconditional, parity-free and coprimality-free polynomial Dynamical Shafarevich height bound
  for all $N \ge 1, d \ge 2$ over the canonical Galois field of definition $L = K(X)$
  ($[L : K] \le n!$, unramified outside $S$) for general JKLM triples $(F, X, Y)$.
* `PortraitAndDifferentialEffectiveShafarevichAndMinimalResultant`:
  Effective, class-number-free and regulator-free polynomial $\mathrm{PGL}_2(K)$-model height and
  Silverman minimal dynamical resultant bound (`dynamicalLogMinResultant`) on $\mathbb{P}^1_K$
  ($d \ge 2$) under portrait or ramified critical+branch good reduction outside $S$
  ($\sum_a e_a \ge 2d + 1$), making Silverman (*Pacific J. Math.* **295**(1), 2018, Theorem 1(a)),
  Szpiro–West (*J. Number Theory* **170**, 2017, Theorem 1.8), and Szpiro–Tucker (*Pure Appl. Math.
  Q.* **4**(3), 2008, §6.1 & §6.4) effective in the coprime/odd-orbit regime.
* `PetscheCubicEffectiveShafarevichAndMinimalCritDiscr`:
  Unconditional, class-number-free and regulator-free polynomial height and minimal critical
  discriminant bound (`petscheLogMinCritDiscr`) on Clayton Petsche's exact standard-form cubic
  family $\mathcal{F}_{3,\lambda}(K)$ ($\lambda \in K^\times$, conditions **(F1)–(F4)**) modulo
  $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$ under critically separable good reduction (critical points
  **only**, with no critical-value assumptions), making Petsche (*Compos. Math.* **148**(6), 2012,
  Theorem 1) effective for $d = 3$ and establishing an unconditional polynomial bound in
  $\phi$'s own radical norm $\mathfrak{N}_{K/\mathbb{Q}}(\mathfrak{R}(\Delta(\phi)))^{23 + \varepsilon}$
  toward Petsche (*Compos. Math.* **148**(6), 2012, Conjecture 1).

## Open Next Questions in the Vein

* `PetscheCubicLinearCriticalDiscriminantConjecture`:
  Petsche's uniform linear-exponent minimal critical discriminant conjecture for
  `petscheLogMinCritDiscr` on $\mathcal{F}_{3,\lambda}(K)$ (Petsche 2012, Conjecture 1, p. 19).
-/

set_option autoImplicit false

namespace TruthMines.EffectiveDynamicalShafarevich

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

open scoped Classical BigOperators Matrix NumberField Polynomial
open NumberField MvPolynomial Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

/-! ## Settled questions -/

/-- **Higher-Dimensional Effective Dynamical Shafarevich Theorem for JKLM Triples (Coprime Case)**:
For every $N \ge 1$, $d \ge 2$, $n \ge N + 2$, $d_{\max} \in \mathbb{N}$, and $\varepsilon > 0$,
there exists $C_{\mathrm{dyn}} > 0$ (independent of class number $h_K$, unit regulator $R_K$, and
$|S|$) such that every basepoint-free degree-$d$ morphism $F$ of $\mathbb{P}^N_K$
($[K : \mathbb{Q}] \le d_{\max}$) admitting a JKLM triple $(F, X, Y)$ ($X$ in general linear
position with linear good reduction outside $S$, $F(Y) \subseteq X$, $Y$ not contained in any
degree-$2d$ hypersurface) and satisfying $\gcd(d - 1, N + 1) = 1$ or possessing an
$(N + 1)$-coprime Galois-stable sub-configuration is $\mathrm{PGL}_{N+1}(K)$-conjugate to a global
$\mathcal{O}_K$-integral model $F_{\mathrm{int}}$ of polynomial Weil height in $|\mathrm{discr}(K)|$
and $\prod_{v \in S} N(v)$. -/
@[open_question, search_keys "dynamical Shafarevich" "projective space" "Juul Krieger Looper Mavraki 2025" "good reduction" "rational maps"]
def HigherDimEffectiveDynamicalShafarevich : Prop :=
  ∀ {N d n : ℕ} (hN : 1 ≤ N), 2 ≤ d → ∀ (hn : N + 2 ≤ n),
    ∀ (d_max : ℕ) {ε : ℝ}, 0 < ε →
      ∃ C_dyn : ℝ, 0 < C_dyn ∧
        ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
          [Algebra K E] [IsGalois K E],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S : Finset (FinitePlace K)) (F : HomogEndo K N d),
            (F.map (algebraMap K E)).HasNoBasepointsOver (AlgebraicClosure E) →
            ∀ (Q : Fin n → Fin (N + 1) → E)
              {m : ℕ} (src tgt : Fin m → Fin n)
              (hQ_glp : FamilyInGeneralLinearPosition Q)
              (hQ_gal : IsGaloisInvariantProjectiveFamily K Q),
              HasLinearGoodReductionOutside K S Q →
              (∀ r : Fin m,
                ProjEquiv ((F.map (algebraMap K E)).eval (Q (src r))) (Q (tgt r))) →
              NotContainedInDegreeHypersurface (2 * d) (fun r => Q (src r)) →
              (Nat.Coprime (d - 1) (N + 1) ∨
                ∃ O : Finset (Fin n),
                  (∀ σ_E : Gal(E/K), ∀ r ∈ O,
                    galPermHom hN (Nat.le_of_succ_le hn) hQ_glp hQ_gal σ_E r ∈ O) ∧
                  Nat.Coprime O.card (N + 1)) →
              ∃ (A_K : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (hAK : IsUnit A_K.det)
                (F_int : HomogEndo K N d),
                F_int.coeffVec ≠ 0 ∧
                HomogEndo.ProjEquiv (F.conj A_K hAK) F_int ∧
                (∀ p : Fin (N + 1) × MonomIdx N d, ∀ v : FinitePlace K,
                  v (F_int.coeffVec p) ≤ 1) ∧
                (∀ p : Fin (N + 1) × MonomIdx N d,
                  absoluteLogHeight (F_int.coeffVec p) ≤
                    C_dyn * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                      (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                        (((n.factorial - 1 : ℕ) : ℝ) + ε))

/-- Proof of `HigherDimEffectiveDynamicalShafarevich` from
`jklm_higher_dim_effective_dynamical_shafarevich_coprime`. -/
theorem higherDimEffectiveDynamicalShafarevich_proved :
    HigherDimEffectiveDynamicalShafarevich := by
  intro N d n hN hd hn d_max ε hε
  obtain ⟨C_dyn, hC, hthm⟩ :=
    jklm_higher_dim_effective_dynamical_shafarevich_coprime.{0, 0} hN hd hn d_max hε
  exact ⟨C_dyn, hC, fun K E _ _ _ _ _ _ => hthm (K := K) (E := E)⟩

/-- **Unconditional Galois-Field Effective Dynamical Shafarevich Theorem for JKLM Triples**:
Parity-free and coprimality-free polynomial Weil height bound over the canonical Galois field of
definition $L = E^{\ker \mathrm{galPermHom}}$ ($[L : K] \le n!$) for all $N \ge 1, d \ge 2$ and all
JKLM triples $(F, X, Y)$. -/
@[open_question, search_keys "unconditional dynamical Shafarevich" "Juul Krieger Looper Mavraki" "Galois field of definition" "degree 2d hypersurface"]
def UnconditionalGaloisFieldJKLMDynamicalShafarevich : Prop :=
  ∀ {N d n : ℕ} (hN : 1 ≤ N), 2 ≤ d → ∀ (hn : N + 2 ≤ n),
    ∀ (d_max : ℕ) {ε : ℝ}, 0 < ε →
      ∃ C_gal : ℝ, 0 < C_gal ∧
        ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
          [Algebra K E] [IsGalois K E],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S : Finset (FinitePlace K)) (F : HomogEndo K N d),
            (F.map (algebraMap K E)).HasNoBasepointsOver (AlgebraicClosure E) →
            ∀ (Q : Fin n → Fin (N + 1) → E)
              {m : ℕ} (src tgt : Fin m → Fin n)
              (hQ_glp : FamilyInGeneralLinearPosition Q)
              (hQ_gal : IsGaloisInvariantProjectiveFamily K Q),
              HasLinearGoodReductionOutside K S Q →
              (∀ r : Fin m,
                ProjEquiv ((F.map (algebraMap K E)).eval (Q (src r))) (Q (tgt r))) →
              NotContainedInDegreeHypersurface (2 * d) (fun r => Q (src r)) →
              let L := IntermediateField.fixedField
                (galPermHom hN (Nat.le_of_succ_le hn) hQ_glp hQ_gal).ker
              Module.finrank K L ≤ n.factorial ∧
              ∃ (Ψ : Matrix (Fin (N + 1)) (Fin (N + 1)) L) (hΨ : IsUnit Ψ.det)
                (G_int : HomogEndo L N d),
                G_int.coeffVec ≠ 0 ∧
                HomogEndo.ProjEquiv ((F.map (algebraMap K L)).conj Ψ hΨ) G_int ∧
                (∀ p : Fin (N + 1) × MonomIdx N d, ∀ v : FinitePlace L,
                  v (G_int.coeffVec p) ≤ 1) ∧
                (∀ p : Fin (N + 1) × MonomIdx N d,
                  absoluteLogHeight (G_int.coeffVec p) ≤
                    C_gal * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                      (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                        (((n.factorial - 1 : ℕ) : ℝ) + ε))

/-- Proof of `UnconditionalGaloisFieldJKLMDynamicalShafarevich` from
`unconditional_galois_field_jklm_dynamical_shafarevich`. -/
theorem unconditionalGaloisFieldJKLMDynamicalShafarevich_proved :
    UnconditionalGaloisFieldJKLMDynamicalShafarevich := by
  intro N d n hN hd hn d_max ε hε
  obtain ⟨C_gal, hC, hthm⟩ :=
    unconditional_galois_field_jklm_dynamical_shafarevich.{0, 0} hN hd hn d_max hε
  exact ⟨C_gal, hC, fun K E _ _ _ _ _ _ => hthm (K := K) (E := E)⟩

/-- **Effective Portrait & Differential Good Reduction Shafarevich and Minimal Dynamical Resultant Theorem**:
For every $d \ge 2$, $n \ge 3$, $d_{\max} \in \mathbb{N}$, and $\varepsilon > 0$, there exists
$C_{\mathrm{res}} > 0$ (class-number-free and regulator-free) bounding both the global
$\mathcal{O}_K$-integral $\mathrm{PGL}_2(K)$-model height and Silverman's
`dynamicalLogMinResultant F` polynomially in $|\mathrm{discr}(K)|$ and $\prod_{v \in S} N(v)$
whenever $F$ has portrait or critical+branch good reduction outside $S$ ($\sum_a e_a \ge 2d + 1$)
and $\gcd(d - 1, 2) = 1$ or an odd Galois-stable orbit exists. -/
@[open_question, search_keys "minimal dynamical resultant" "Silverman 2018" "Szpiro West 2017" "Szpiro Tucker 2008" "portrait good reduction"]
def PortraitAndDifferentialEffectiveShafarevichAndMinimalResultant : Prop :=
  ∀ {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n),
    ∀ (d_max : ℕ) {ε : ℝ}, 0 < ε →
      ∃ C_res : ℝ, 0 < C_res ∧
        ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
          [Algebra K E] [IsGalois K E],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S : Finset (FinitePlace K)) (F : HomogEndo K 1 d)
            (hF_res : homogResultant F ≠ 0)
            (Q : Fin n → Fin 2 → E)
            (hQ_glp : FamilyInGeneralLinearPosition Q)
            (hQ_gal : IsGaloisInvariantProjectiveFamily K Q),
            HasLinearGoodReductionOutside K S Q →
            ∀ {m : ℕ} (src : Fin m ↪ Fin n) (tgt : Fin m → Fin n) (mult : Fin m → ℕ),
              2 * d + 1 ≤ ∑ a : Fin m, mult a →
              (∀ a : Fin m,
                HasLocalMultiplicityAt (F.map (algebraMap K E)) (Q (src a)) (Q (tgt a)) (mult a)) →
              (Nat.Coprime (d - 1) 2 ∨
                ∃ O : Finset (Fin n),
                  (∀ σ_E : Gal(E/K), ∀ r ∈ O,
                    galPermHom le_rfl (le_trans (by decide : 1 + 1 ≤ 3) hn) hQ_glp hQ_gal σ_E r ∈ O) ∧
                  Nat.Coprime O.card 2) →
              ∃ (A_K : Matrix (Fin 2) (Fin 2) K) (hAK : IsUnit A_K.det)
                (F_int : HomogEndo K 1 d),
                homogResultant F_int ≠ 0 ∧
                HomogEndo.ProjEquiv (F.conj A_K hAK) F_int ∧
                (∀ p : Fin 2 × MonomIdx 1 d, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) ∧
                (∀ p : Fin 2 × MonomIdx 1 d,
                  absoluteLogHeight (F_int.coeffVec p) ≤
                    C_res * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                      (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                        (((n.factorial - 1 : ℕ) : ℝ) + ε)) ∧
                dynamicalLogMinResultant (le_trans (by decide : 1 ≤ 2) hd) F hF_res ≤
                  C_res * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                    (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                      (((n.factorial - 1 : ℕ) : ℝ) + ε)

/-- Proof of `PortraitAndDifferentialEffectiveShafarevichAndMinimalResultant` from
`portrait_and_differential_good_reduction_effective_shafarevich_and_minimal_resultant`. -/
theorem portraitAndDifferentialEffectiveShafarevichAndMinimalResultant_proved :
    PortraitAndDifferentialEffectiveShafarevichAndMinimalResultant := by
  intro d n hd hn d_max ε hε
  obtain ⟨C_res, hC, hthm⟩ :=
    portrait_and_differential_good_reduction_effective_shafarevich_and_minimal_resultant.{0, 0}
      hd hn d_max hε
  exact ⟨C_res, hC, fun K E _ _ _ _ _ _ => hthm (K := K) (E := E)⟩

/-- **Effective Petsche Cubic Shafarevich and Intrinsic Logarithmic Minimal Critical Discriminant Bound**:
Unconditional, class-number-free and regulator-free polynomial $\mathrm{Aut}^\infty(\mathbb{P}^1_K)$-model
height bound under critically separable good reduction outside $S$ (critical points **only**, with
no critical-value hypotheses) and unconditional polynomial bound on the degree-normalized
**logarithmic** minimal critical discriminant `petscheLogMinCritDiscr φ` in terms of $\phi$'s own
intrinsic radical norm $\prod_{v \in \mathrm{petscheCritSepBadPlaces}(\phi)} N(v)$ on Petsche's
standard-form family $\mathcal{F}_{3,\lambda}(K)$ (Petsche, *Compos. Math.* **148**(6), 2012,
Theorem 1; compare Conjecture 1, which asks for a linear-in-log bound on `petscheLogMinCritDiscr φ`). -/
@[open_question, search_keys "Petsche 2012" "critically separable good reduction" "minimal critical discriminant" "cubic rational maps" "dynamical Shafarevich"]
def PetscheCubicEffectiveShafarevichAndMinimalCritDiscr : Prop :=
  ∀ (d_max : ℕ) {ε : ℝ}, 0 < ε →
    ∃ C_pet : ℝ, 0 < C_pet ∧
      (∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) {lam : K} (φ : PetscheCubicMap K lam),
          φ.HasCriticallySeparableGoodReductionOutside S →
          ∃ φ_std : PetscheCubicMap K lam,
            PetscheCubicMap.AutInfIsom φ φ_std ∧
            φ_std.a₂ = 0 ∧
            φ_std.b₁ = 0 ∧
            (∀ v : FinitePlace K,
              v φ_std.a₁ ≤ 1 ∧ v φ_std.a₀ ≤ 1 ∧ v (lam⁻¹ * φ_std.b₀) ≤ 1) ∧
            (∀ v : FinitePlace K, v lam ≤ 1 → φ_std.IsIntegralAtPlace v) ∧
            max (max (absoluteLogHeight φ_std.a₁) (absoluteLogHeight φ_std.a₀))
              (max (absoluteLogHeight φ_std.b₀) (absoluteLogHeight (lam⁻¹ * φ_std.b₀))) ≤
              C_pet * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
                Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
                (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) ∧
            φ.petscheLogMinCritDiscr ≤
              C_pet * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
                Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
                (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε)) ∧
      (∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ {lam : K} (φ : PetscheCubicMap K lam),
          φ.petscheLogMinCritDiscr ≤
            C_pet * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
              Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
              (∏ v ∈ φ.petscheCritSepBadPlaces,
                (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε))

/-- Proof of `PetscheCubicEffectiveShafarevichAndMinimalCritDiscr` from
`petsche_cubic_effective_shafarevich` and `petsche_cubic_logMinCritDiscr_bound`. -/
theorem petscheCubicEffectiveShafarevichAndMinimalCritDiscr_proved :
    PetscheCubicEffectiveShafarevichAndMinimalCritDiscr := by
  intro d_max ε hε
  obtain ⟨C₁, hC₁, hthm₁⟩ := petsche_cubic_effective_shafarevich.{0} d_max hε
  obtain ⟨C₂, _, hthm₂⟩ := petsche_cubic_logMinCritDiscr_bound.{0} d_max hε
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_, ?_⟩
  · intro K _ _ hdeg S lam φ hgood
    obtain ⟨φ_std, hiso, ha2, hb1, hglob, hnp, hht, hcrit⟩ := hthm₁ hdeg S φ hgood
    have hM_nn :
        0 ≤ |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
            Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
            (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) :=
      mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)
        (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _)
    have hle :
        C₁ * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
            Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
            (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) ≤
          max C₁ C₂ * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
            Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
            (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) := by
      have hm := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hM_nn
      linarith
    exact ⟨φ_std, hiso, ha2, hb1, hglob, hnp, hht.trans hle, hcrit.trans hle⟩
  · intro K _ _ hdeg lam φ
    have hcrit := hthm₂ hdeg φ
    have hM_nn :
        0 ≤ |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
            Real.exp ((46 + 2 * ε) * (d_max : ℝ) * absoluteLogHeight lam) *
            (∏ v ∈ φ.petscheCritSepBadPlaces,
              (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) :=
      mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)
        (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _)
    have hm := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hM_nn
    linarith
/-! ## Concrete Machine-Checked Non-Vacuity Witnesses Over $\mathbb{Q}$ -/

private lemma petscheWitnessWronskian_eq :
    (Polynomial.C (2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (0 : ℚ) * Polynomial.X +
          Polynomial.C (1 : ℚ)) *
        (Polynomial.X ^ 3 + Polynomial.C (0 : ℚ) * Polynomial.X ^ 2 +
          Polynomial.C (-3 : ℚ) * Polynomial.X + Polynomial.C (0 : ℚ)).derivative -
      (Polynomial.X ^ 3 + Polynomial.C (0 : ℚ) * Polynomial.X ^ 2 +
          Polynomial.C (-3 : ℚ) * Polynomial.X + Polynomial.C (0 : ℚ)) *
        (Polynomial.C (2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (0 : ℚ) * Polynomial.X +
          Polynomial.C (1 : ℚ)).derivative =
      Polynomial.C (2 : ℚ) * Polynomial.X ^ 4 + Polynomial.C (9 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C (-3 : ℚ) := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_C, Nat.cast_ofNat,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero]
  ring

private lemma petscheWitnessWronskian_separable :
    (Polynomial.C (2 : ℚ) * Polynomial.X ^ 4 + Polynomial.C (9 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (-3 : ℚ)).Separable := by
  refine ⟨Polynomial.C (-4 / 35 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (-1 / 3 : ℚ),
    Polynomial.C (1 / 35 : ℚ) * Polynomial.X ^ 3 + Polynomial.C (31 / 210 : ℚ) * Polynomial.X, ?_⟩
  apply Polynomial.funext
  intro x
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_C, Nat.cast_ofNat,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero]
  ring

private lemma petscheWitnessWronskian_natDegree :
    (Polynomial.C (2 : ℚ) * Polynomial.X ^ 4 + Polynomial.C (9 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (-3 : ℚ)).natDegree = 4 := by
  compute_degree!

/-- Concrete **(F3)**-compliant cubic rational map
$\phi_{\mathrm{wit}}(X) = \frac{X^3 - 3X}{2X^2 + 1} \in \mathcal{F}_{3, 2}(\mathbb{Q})$
($\lambda = 2$, $a_2 = b_1 = 0$, $2 \cdot 2 \cdot 0 = (3 - 2) \cdot 0$,
$W_{A,B}(X) = 2X^4 + 9X^2 - 3$, $\Delta_{A,B} \ne 0$, $\gcd(A, B) = 1$). -/
noncomputable def petscheCubicWitness : PetscheCubicMap ℚ 2 where
  hlam := by norm_num
  a₂ := 0
  a₁ := -3
  a₀ := 0
  b₁ := 0
  b₀ := 1
  coprime :=
    isCoprime_of_wronskian_separable
      (petscheWitnessWronskian_eq.symm ▸ petscheWitnessWronskian_separable)
  f3_cond := by norm_num
  critDiscr_ne_zero := by
    rw [petscheWitnessWronskian_eq]
    exact (quartic_discr_ne_zero_iff_separable petscheWitnessWronskian_natDegree).mpr
      petscheWitnessWronskian_separable

private lemma finitePlace_intCast_le_one_rat (v : FinitePlace ℚ) (z : ℤ) :
    v (z : ℚ) ≤ 1 := by
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · exact_mod_cast (show v (m : ℚ) ≤ 1 by
      induction m with
      | zero => simp
      | succ m ih =>
          push_cast
          exact (FinitePlace.add_le v (m : ℚ) 1).trans (max_le ih (by simp)))
  · rw [Int.cast_neg, map_neg_eq_map]
    exact_mod_cast (show v (m : ℚ) ≤ 1 by
      induction m with
      | zero => simp
      | succ m ih =>
          push_cast
          exact (FinitePlace.add_le v (m : ℚ) 1).trans (max_le ih (by simp)))

/-- **Machine-Checked Non-Vacuity of Petsche's $\mathcal{F}_{3,\lambda}(\mathbb{Q})$ Shafarevich Theorem**:
Verifies that `petscheCubicWitness` ($\lambda = 2$, $A(X) = X^3 - 3X$, $B(X) = 2X^2 + 1$) satisfies
Petsche's conditions **(F1)–(F4)** and `HasCriticallySeparableGoodReductionOutside S` over $\mathbb{Q}$,
and instantiates `petsche_cubic_effective_shafarevich` to produce an
$\mathrm{Aut}^\infty(\mathbb{P}^1_\mathbb{Q})$-conjugate centered integral standard-form model. -/
theorem petscheCubicWitness_nonvacuous :
    ∃ S : Finset (FinitePlace ℚ),
      2 * (2 : ℚ) * petscheCubicWitness.a₂ = (3 - (2 : ℚ)) * petscheCubicWitness.b₁ ∧
      petscheCubicWitness.HasCriticallySeparableGoodReductionOutside S ∧
      ∃ φ_std : PetscheCubicMap ℚ 2,
        PetscheCubicMap.AutInfIsom petscheCubicWitness φ_std ∧
        φ_std.a₂ = 0 ∧
        φ_std.b₁ = 0 ∧
        (∀ v : FinitePlace ℚ, φ_std.IsIntegralAtPlace v) := by
  let S : Finset (FinitePlace ℚ) :=
    sUnitSupport petscheCubicWitness.critDiscr petscheCubicWitness.critDiscr_ne_zero
  have hint_all : ∀ v : FinitePlace ℚ, petscheCubicWitness.IsIntegralAtPlace v := by
    intro v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using finitePlace_intCast_le_one_rat v 2
    · simp [petscheCubicWitness]
    · simpa [petscheCubicWitness] using finitePlace_intCast_le_one_rat v (-3)
    · simp [petscheCubicWitness]
    · simp [petscheCubicWitness]
    · simp [petscheCubicWitness]
  have hgood : petscheCubicWitness.HasCriticallySeparableGoodReductionOutside S := by
    intro v hv_not
    refine ⟨1, ?_, ?_⟩
    · rw [one_smul]; exact hint_all v
    · rw [one_smul]
      have hord0 : ordPlace v petscheCubicWitness.critDiscr = 0 :=
        ordPlace_eq_zero_of_notMem_sUnitSupport petscheCubicWitness.critDiscr_ne_zero hv_not
      exact (finitePlace_eq_one_iff_ordPlace_eq_zero v petscheCubicWitness.critDiscr_ne_zero).mpr
        hord0
  obtain ⟨_, _, hthm⟩ := petsche_cubic_effective_shafarevich.{0} 1 (ε := 1) zero_lt_one
  have hdeg_Q : Module.finrank ℚ ℚ ≤ 1 := by simp
  obtain ⟨φ_std, hiso, ha2, hb1, _, hnp, _, _⟩ := hthm hdeg_Q S petscheCubicWitness hgood
  refine ⟨S, petscheCubicWitness.f3_cond, hgood, φ_std, hiso, ha2, hb1, fun v => ?_⟩
  exact hnp v (by simpa using finitePlace_intCast_le_one_rat v 2)

/-- Concrete degree-$2$ homogeneous morphism $F_{\mathrm{JKLM}}(X_0, X_1) = (X_0^2, X_1^2)$ on
$\mathbb{P}^1_\mathbb{Q}$. -/
noncomputable def jklmQuadraticWitness : HomogEndo ℚ 1 2 where
  coords i := if i = 0 then MvPolynomial.X 0 ^ 2 else MvPolynomial.X 1 ^ 2
  isHomog i := by
    fin_cases i
    · dsimp only [↓reduceIte]; exact (MvPolynomial.isHomogeneous_X ℚ 0).pow 2
    · dsimp only [fin2_one_ne_zero, ↓reduceIte]; exact (MvPolynomial.isHomogeneous_X ℚ 1).pow 2

/-- Primitive integer coordinates of the $6$-point configuration
$X = \{[1:0], [0:1], [1:1], [-1:1], [2:1], [4:1]\} \subset \mathbb{P}^1(\mathbb{Q})$. -/
def jklmWitnessIntPts (r : Fin 6) (j : Fin 2) : ℤ :=
  if r.val = 0 then (if j.val = 0 then 1 else 0)
  else if r.val = 1 then (if j.val = 0 then 0 else 1)
  else if r.val = 2 then 1
  else if r.val = 3 then (if j.val = 0 then -1 else 1)
  else if r.val = 4 then (if j.val = 0 then 2 else 1)
  else (if j.val = 0 then 4 else 1)

def jklmWitnessPts (r : Fin 6) (j : Fin 2) : ℚ :=
  (jklmWitnessIntPts r j : ℚ)

def jklmSrc (r : Fin 5) : Fin 6 := ⟨r.val, by omega⟩

def jklmTgt (r : Fin 5) : Fin 6 :=
  if r.val = 0 then 0
  else if r.val = 1 then 1
  else if r.val = 2 then 2
  else if r.val = 3 then 2
  else 5

private lemma vecPlaceSup_jklmWitnessPts (v : FinitePlace ℚ) (r : Fin 6) :
    vecPlaceSup v (jklmWitnessPts r) = 1 := by
  have hle : vecPlaceSup v (jklmWitnessPts r) ≤ 1 :=
    Finset.sup'_le Finset.univ_nonempty _ fun j _ =>
      finitePlace_intCast_le_one_rat v (jklmWitnessIntPts r j)
  refine le_antisymm hle ?_
  have hbez : ∃ u w : ℤ,
      (u : ℚ) * jklmWitnessPts r 0 + (w : ℚ) * jklmWitnessPts r 1 = 1 := by
    rcases r with ⟨rv, hrv⟩
    interval_cases rv
    · exact ⟨1, 0, by norm_num [jklmWitnessPts, jklmWitnessIntPts]⟩
    · exact ⟨0, 1, by norm_num [jklmWitnessPts, jklmWitnessIntPts]⟩
    · exact ⟨0, 1, by norm_num [jklmWitnessPts, jklmWitnessIntPts]⟩
    · exact ⟨0, 1, by norm_num [jklmWitnessPts, jklmWitnessIntPts]⟩
    · exact ⟨0, 1, by norm_num [jklmWitnessPts, jklmWitnessIntPts]⟩
    · exact ⟨0, 1, by norm_num [jklmWitnessPts, jklmWitnessIntPts]⟩
  obtain ⟨u, w, huw⟩ := hbez
  have h1 : (1 : ℝ) = v ((u : ℚ) * jklmWitnessPts r 0 + (w : ℚ) * jklmWitnessPts r 1) := by
    rw [huw, map_one]
  rw [h1]
  refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc
      v (u : ℚ) * v (jklmWitnessPts r 0)
        ≤ 1 * vecPlaceSup v (jklmWitnessPts r) :=
          mul_le_mul (finitePlace_intCast_le_one_rat v u)
            (Finset.le_sup' (fun k => v (jklmWitnessPts r k)) (Finset.mem_univ 0))
            (apply_nonneg v _) zero_le_one
      _ = vecPlaceSup v (jklmWitnessPts r) := one_mul _
  · rw [map_mul]
    calc
      v (w : ℚ) * v (jklmWitnessPts r 1)
        ≤ 1 * vecPlaceSup v (jklmWitnessPts r) :=
          mul_le_mul (finitePlace_intCast_le_one_rat v w)
            (Finset.le_sup' (fun k => v (jklmWitnessPts r k)) (Finset.mem_univ 1))
            (apply_nonneg v _) zero_le_one
      _ = vecPlaceSup v (jklmWitnessPts r) := one_mul _

/-- **Machine-Checked Non-Vacuity of Non-Forward-Invariant JKLM Triples $(F, X, Y)$**:
Verifies that $F(X_0, X_1) = (X_0^2, X_1^2)$, $X = \{[1:0], [0:1], [1:1], [-1:1], [2:1], [4:1]\}$,
and $Y = \{[1:0], [0:1], [1:1], [-1:1], [2:1]\}$ satisfy $F(Y) \subseteq X$ while $X$ is **not**
forward-invariant ($F([4:1]) = [16:1] \notin X$), satisfy `HasNoBasepointsOver`,
`NotContainedInDegreeHypersurface 4 Y`, and `HasLinearGoodReductionOutside`, and instantiate
`jklm_higher_dim_effective_dynamical_shafarevich_coprime`. -/
theorem jklmWitness_nonvacuous :
    ∃ S : Finset (FinitePlace ℚ),
      (jklmQuadraticWitness.map (algebraMap ℚ ℚ)).HasNoBasepointsOver (AlgebraicClosure ℚ) ∧
      FamilyInGeneralLinearPosition jklmWitnessPts ∧
      IsGaloisInvariantProjectiveFamily ℚ jklmWitnessPts ∧
      HasLinearGoodReductionOutside ℚ S jklmWitnessPts ∧
      (∀ r : Fin 5,
        ProjEquiv
          ((jklmQuadraticWitness.map (algebraMap ℚ ℚ)).eval (jklmWitnessPts (jklmSrc r)))
          (jklmWitnessPts (jklmTgt r))) ∧
      (¬ ∃ r : Fin 6, ProjEquiv (jklmQuadraticWitness.eval (jklmWitnessPts 5)) (jklmWitnessPts r)) ∧
      NotContainedInDegreeHypersurface (2 * 2) (fun r => jklmWitnessPts (jklmSrc r)) ∧
      ∃ (A_K : Matrix (Fin 2) (Fin 2) ℚ) (hAK : IsUnit A_K.det) (F_int : HomogEndo ℚ 1 2),
        F_int.coeffVec ≠ 0 ∧
        HomogEndo.ProjEquiv (jklmQuadraticWitness.conj A_K hAK) F_int ∧
        (∀ p : Fin 2 × MonomIdx 1 2, ∀ v : FinitePlace ℚ, v (F_int.coeffVec p) ≤ 1) := by
  have hmap_id : jklmQuadraticWitness.map (algebraMap ℚ ℚ) = jklmQuadraticWitness := by
    apply HomogEndo.ext; intro i
    change MvPolynomial.map (RingHom.id ℚ) (jklmQuadraticWitness.coords i) = _
    exact MvPolynomial.map_id _
  have hnobp :
      (jklmQuadraticWitness.map (algebraMap ℚ ℚ)).HasNoBasepointsOver (AlgebraicClosure ℚ) := by
    rw [hmap_id]
    intro x hx_ne hev
    apply hx_ne
    have h0 : (x 0) ^ 2 = 0 := by
      have h := congrFun hev 0
      simpa [HomogEndo.eval, HomogEndo.map, jklmQuadraticWitness] using h
    have h1 : (x 1) ^ 2 = 0 := by
      have h := congrFun hev 1
      simpa [HomogEndo.eval, HomogEndo.map, jklmQuadraticWitness, fin2_one_ne_zero] using h
    ext j; fin_cases j
    · change x 0 = 0
      exact mul_self_eq_zero.mp (by linear_combination h0)
    · change x 1 = 0
      exact mul_self_eq_zero.mp (by linear_combination h1)
  have hglp : FamilyInGeneralLinearPosition jklmWitnessPts := by
    intro f
    have hne : (f 0).val ≠ (f 1).val := fun h =>
      absurd (f.injective (Fin.ext h)) (by decide)
    have hdet_ne : (tupleColMatrix jklmWitnessPts f).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      dsimp only [tupleColMatrix, Matrix.of_apply]
      rcases h0 : f 0 with ⟨av, hav⟩
      rcases h1 : f 1 with ⟨bv, hbv⟩
      rw [h0, h1] at hne
      change av ≠ bv at hne
      interval_cases av <;> interval_cases bv <;>
        first
        | exact absurd rfl hne
        | norm_num [jklmWitnessPts, jklmWitnessIntPts]
    exact Ne.isUnit hdet_ne
  have hgal : IsGaloisInvariantProjectiveFamily ℚ jklmWitnessPts := by
    intro σ
    refine ⟨Equiv.refl (Fin 6), fun k => ⟨1, ?_⟩⟩
    have hσ_rat : ∀ q : ℚ, σ q = q := AlgEquiv.commutes σ
    ext j; simp [hσ_rat]
  let S : Finset (FinitePlace ℚ) :=
    Finset.univ.biUnion (fun f : Fin 2 ↪ Fin 6 =>
      sUnitSupport (tupleColMatrix jklmWitnessPts f).det (hglp f).ne_zero)
  have hgood : HasLinearGoodReductionOutside ℚ S jklmWitnessPts := by
    intro w hw f
    have hdet_ne : (tupleColMatrix jklmWitnessPts f).det ≠ 0 := (hglp f).ne_zero
    have hnot_supp :
        restrictFinitePlace ℚ w ∉
          sUnitSupport (tupleColMatrix jklmWitnessPts f).det hdet_ne :=
      fun hmem => hw (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hmem⟩)
    have hord0 :
        ordPlace (restrictFinitePlace ℚ w) (tupleColMatrix jklmWitnessPts f).det = 0 :=
      ordPlace_eq_zero_of_notMem_sUnitSupport hdet_ne hnot_supp
    have hv_rest : (restrictFinitePlace ℚ w) (tupleColMatrix jklmWitnessPts f).det = 1 := by
      rw [finitePlace_eq_absNorm_zpow_neg_ordPlace _ hdet_ne, hord0, neg_zero, zpow_zero]
    have halg :
        algebraMap ℚ ℚ (tupleColMatrix jklmWitnessPts f).det =
          (tupleColMatrix jklmWitnessPts f).det := RingHom.id_apply _
    have hw_det : w (tupleColMatrix jklmWitnessPts f).det = 1 := by
      rw [← halg, finitePlace_algebraMap_eq_pow_restrict (K := ℚ) (L := ℚ) w, hv_rest, one_pow]
    rw [hw_det, Fin.prod_univ_two,
      vecPlaceSup_jklmWitnessPts w (f 0), vecPlaceSup_jklmWitnessPts w (f 1), mul_one]
  have hmap_pts :
      ∀ r : Fin 5,
        ProjEquiv
          ((jklmQuadraticWitness.map (algebraMap ℚ ℚ)).eval (jklmWitnessPts (jklmSrc r)))
          (jklmWitnessPts (jklmTgt r)) := by
    rw [hmap_id]
    rintro ⟨rv, hrv⟩
    interval_cases rv <;>
      refine ⟨1, ?_⟩ <;>
      (ext j; fin_cases j <;>
        (simp [HomogEndo.eval, jklmQuadraticWitness, jklmWitnessPts, jklmWitnessIntPts,
          jklmSrc, jklmTgt]; try norm_num))
  have hnot_fwd :
      ¬ ∃ r : Fin 6, ProjEquiv (jklmQuadraticWitness.eval (jklmWitnessPts 5)) (jklmWitnessPts r) := by
    rintro ⟨⟨rv, hrv⟩, u, hu⟩
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [Pi.smul_apply, smul_eq_mul, HomogEndo.eval, jklmQuadraticWitness,
      ↓reduceIte] at h0 h1
    interval_cases rv <;>
      (simp [jklmWitnessPts, jklmWitnessIntPts] at h0 h1; try linarith)
  have hhyp : NotContainedInDegreeHypersurface (2 * 2) (fun r => jklmWitnessPts (jklmSrc r)) := by
    intro P hP hev
    let e4 : ℕ → (Fin 2 →₀ ℕ) := fun k => Finsupp.single 0 k + Finsupp.single 1 (4 - k)
    have he4_0 : ∀ k, (e4 k) 0 = k := fun k => by simp [e4]
    have he4_1 : ∀ k, (e4 k) 1 = 4 - k := fun k => by simp [e4]
    have hsub_supp : P.support ⊆ (Finset.range 5).image e4 := by
      intro s hs
      have hs_deg : (s.sum fun _ c => c) = 4 := by
        change s.degree = 4
        rw [Finsupp.degree_eq_weight_one]
        exact hP (MvPolynomial.mem_support_iff.mp hs)
      have hs_sum : s 0 + s 1 = 4 := by
        unfold Finsupp.sum at hs_deg
        have h1 : (∑ i ∈ s.support, s i) = ∑ i : Fin 2, s i :=
          Finset.sum_subset (Finset.subset_univ s.support)
            (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        rw [h1, Fin.sum_univ_two] at hs_deg
        exact hs_deg
      refine Finset.mem_image.mpr ⟨s 0, Finset.mem_range.mpr (by omega), ?_⟩
      ext j; fin_cases j
      · simp [he4_0]
      · change (e4 (s 0)) 1 = s 1; rw [he4_1]; omega
    have hP_sum :
        P = ∑ k ∈ Finset.range 5, MvPolynomial.monomial (e4 k) (P.coeff (e4 k)) := by
      conv_lhs => rw [P.as_sum]
      rw [Finset.sum_subset hsub_supp
        (fun s _ hs => by rw [MvPolynomial.notMem_support_iff.mp hs, MvPolynomial.monomial_zero])]
      exact Finset.sum_image fun a _ b _ hab => by
        have h := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hab
        simpa [he4_0] using h
    rw [hP_sum] at hev ⊢
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hev ⊢
    have h0 := hev 0
    have h1 := hev 1
    have h2 := hev 2
    have h3 := hev 3
    have h4 := hev 4
    have h1_idx : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
    simp only [map_add, MvPolynomial.eval_monomial, Finsupp.prod_pow,
      Fin.prod_univ_succ, Fin.prod_univ_zero, h1_idx, he4_0, he4_1,
      jklmWitnessPts, jklmWitnessIntPts, jklmSrc] at h0 h1 h2 h3 h4
    norm_num at h0 h1 h2 h3 h4
    have hc0 : P.coeff (e4 0) = 0 := by linarith
    have hc4 : P.coeff (e4 4) = 0 := by linarith
    have hc1 : P.coeff (e4 1) = 0 := by linarith
    have hc2 : P.coeff (e4 2) = 0 := by linarith
    have hc3 : P.coeff (e4 3) = 0 := by linarith
    simp [hc0, hc1, hc2, hc3, hc4]
  obtain ⟨_, _, hthm⟩ :=
    jklm_higher_dim_effective_dynamical_shafarevich_coprime.{0, 0}
      (N := 1) (d := 2) (n := 6) le_rfl le_rfl (by omega) 1 (ε := 1) zero_lt_one
  have hdeg_Q : Module.finrank ℚ ℚ ≤ 1 := by simp
  obtain ⟨A_K, hAK, F_int, hF_ne, hproj, hint, _⟩ :=
    hthm (K := ℚ) (E := ℚ) hdeg_Q S jklmQuadraticWitness hnobp jklmWitnessPts
      jklmSrc jklmTgt hglp hgal hgood hmap_pts hhyp (Or.inl (by decide))
  exact ⟨S, hnobp, hglp, hgal, hgood, hmap_pts, hnot_fwd, hhyp, A_K, hAK, F_int, hF_ne, hproj, hint⟩

/-! ## Open next questions in the vein -/

/-- **Petsche's Linear Minimal Critical Discriminant Conjecture on $\mathcal{F}_{3,\lambda}(K)$**:
Asks whether for every base-field degree bound $d_{\max} \in \mathbb{N}$ and $\varepsilon > 0$,
there exist constants $\kappa, C > 0$ such that for every algebraic number field $K$
(`[K : ℚ] ≤ d_max`), every nonzero multiplier $\lambda \in K^\times$, and every cubic rational map
$\phi \in \mathcal{F}_{3,\lambda}(K)$ (`PetscheCubicMap K lam`),
$$\mathrm{petscheLogMinCritDiscr}(\phi) \le
  (12 + \varepsilon) \cdot \left(\frac{1}{[K : \mathbb{Q}]}
    \sum_{v \in \mathrm{petscheCritSepBadPlaces}(\phi)} \log N(v)\right)
  + \kappa \cdot \left(h(\lambda) + \frac{\log |\mathrm{discr}(K)|}{[K : \mathbb{Q}]}\right) + C$$
(Petsche, *Compos. Math.* **148**(6), 2012, Conjecture 1, p. 19, where $(2d - 2)(2d - 3) = 12$ for
$d = 3$; compare our unconditional polynomial bound `petsche_cubic_logMinCritDiscr_bound`). -/
@[open_question, search_keys "Petsche Conjecture 1" "minimal critical discriminant conjecture" "critically separable good reduction" "cubic rational maps"]
def PetscheCubicLinearCriticalDiscriminantConjecture : Prop :=
  ∀ (d_max : ℕ) {ε : ℝ}, 0 < ε →
    ∃ (κ C : ℝ), 0 < κ ∧ 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ {lam : K} (φ : PetscheCubicMap K lam),
          φ.petscheLogMinCritDiscr ≤
            (12 + ε) * ((∑ v ∈ φ.petscheCritSepBadPlaces,
                    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
                  (Module.finrank ℚ K : ℝ)) +
              κ * (absoluteLogHeight lam +
                  Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) + C

end TruthMines.EffectiveDynamicalShafarevich
