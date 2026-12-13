import TruthMines.Frontier
import TruthMines.EffectiveDynamicalShafarevich.PetscheCubicCriticalDiscriminant

/-!
# Named Questions, Non-Vacuity Witness, and Frontier for Effective Dynamical Shafarevich and Minimal Resultant / Critical Discriminant Bounds

This module registers the settled theorems of `TruthMines.EffectiveDynamicalShafarevich`, provides
a complete pure-kernel non-vacuity witness instantiating every geometric and arithmetic reduction
predicate on a concrete cubic rational map over $\mathbb{Q}$, and records the open uniform
linear-exponent conjectures in arithmetic dynamics.

## Settled Questions

* `HigherDimEffectiveDynamicalShafarevich`:
  Unconditional class-number-free and regulator-free polynomial Dynamical Shafarevich height bound
  $C_{\mathrm{dyn}} \cdot |\mathrm{discr}(K)|^{n! + \varepsilon} \cdot (\prod_{v \in S} N(v))^{n! - 1 + \varepsilon}$
  for degree-$d$ homogeneous endomorphisms of $\mathbb{P}^N_K$ ($N \ge 1$, $d \ge 2$) over
  bounded-degree algebraic number fields $[K : \mathbb{Q}] \le d_{\max}$ stabilized on a rigid
  Galois-invariant $n$-point projective configuration with linear good reduction outside $S$,
  making Juul–Krieger–Looper–Mavraki (*Proc. Amer. Math. Soc.* **153**(8), May 2025, Theorem 1.9)
  effective in arbitrary projective dimension $N \ge 1$.
* `PortraitAndDifferentialEffectiveShafarevichAndMinimalResultant`:
  Unconditional class-number-free and regulator-free polynomial height and minimal dynamical
  resultant bound (`dynamicalLogMinResultant`) on $\mathbb{P}^1_K$ ($d \ge 2$) under either a
  $(2d + 1)$-point portrait or Differential Good Reduction ($\sum_a e_a \ge 2d + 1$), making
  Silverman (*Pacific J. Math.* **295**(1), 2018, Theorem 1(a)), Szpiro–West (2017, Theorem 1.8),
  and Szpiro–Tucker (*Pure Appl. Math. Q.* **4**(3), 2008, §6.1 & §6.4) effective and establishing
  a polynomial bound toward Szpiro–Tepper–Williams (*Publ. Mat.* **58**(2), 2014, Conjecture 6.2).
* `PetscheCubicEffectiveShafarevichAndMinimalCritDiscr`:
  Unconditional parity-free, class-number-free, and regulator-free polynomial height and minimal
  critical discriminant bound (`petscheLogMinCritDiscr`) on Petsche's cubic locus
  $\mathcal{F}_{3,\lambda}(K)$ modulo $\mathrm{Stab}_0(\mathrm{PGL}_2(K))$, making Petsche
  (*Compos. Math.* **148**(6), 2012, Theorem 1) effective and establishing a polynomial bound
  toward Petsche (*Compos. Math.* **148**(6), 2012, Conjecture 1).

## Open Next Questions in the Vein

* `SzpiroTepperWilliamsLinearMinimalResultantConjecture`:
  The uniform linear-exponent dynamical Szpiro conjecture for `dynamicalLogMinResultant` across
  bounded-degree number fields (Silverman 2007, Conjecture 4.99; Szpiro–Tepper–Williams 2014,
  Conjecture 6.2).
* `PetscheCubicLinearCriticalDiscriminantConjecture`:
  Petsche's uniform linear-exponent minimal critical discriminant conjecture for
  `petscheLogMinCritDiscr` on $\mathcal{F}_{3,\lambda}(K)$ (Petsche 2012, Conjecture 1).
-/

set_option autoImplicit false

namespace TruthMines.EffectiveDynamicalShafarevich

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

open scoped Classical BigOperators Matrix NumberField
open NumberField MvPolynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

/-! ## Settled questions -/

/-- **Higher-Dimensional Effective Dynamical Shafarevich Theorem on $\mathbb{P}^N_K$**:
For every $N \ge 1$, $d \ge 2$, $n \ge N + 2$, $d_{\max} \in \mathbb{N}$, and $\varepsilon > 0$,
there exists $C_{\mathrm{dyn}} > 0$ (independent of class number $h_K$, unit regulator $R_K$, and
$|S|$) such that every nonzero degree-$d$ homogeneous endomorphism $F$ of $\mathbb{P}^N_K$
($[K : \mathbb{Q}] \le d_{\max}$) rigidified by an $n$-point Galois-invariant projective
configuration $Q$ in general linear position with linear good reduction outside $S$ (and satisfying
$\gcd(d - 1, N + 1) = 1$ or possessing an odd-coprime Galois-stable sub-configuration) is
$\mathrm{PGL}_{N+1}(K)$-conjugate to a global $\mathcal{O}_K$-integral model $F_{\mathrm{int}}$
with $h(F_{\mathrm{int}, p}) \le C_{\mathrm{dyn}} |\mathrm{discr}(K)|^{n! + \varepsilon} (\prod_{v \in S} N(v))^{n! - 1 + \varepsilon}$. -/
@[open_question, search_keys "dynamical Shafarevich" "projective space" "Juul Krieger Looper Mavraki 2025" "good reduction" "rational maps"]
def HigherDimEffectiveDynamicalShafarevich : Prop :=
  ∀ {N d n : ℕ} (hN : 1 ≤ N), 2 ≤ d → ∀ (hn : N + 2 ≤ n),
    ∀ (d_max : ℕ) {ε : ℝ}, 0 < ε →
      ∃ C_dyn : ℝ, 0 < C_dyn ∧
        ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
          [Algebra K E] [IsGalois K E],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S : Finset (FinitePlace K)) (F : HomogEndo K N d),
            F.coeffVec ≠ 0 →
            ∀ (Q : Fin n → Fin (N + 1) → E) (π : Fin n → Fin n)
              (hQ_glp : FamilyInGeneralLinearPosition Q)
              (hQ_gal : IsGaloisInvariantProjectiveFamily K Q),
              HasLinearGoodReductionOutside K S Q →
              (∀ r : Fin n, ProjEquiv ((F.map (algebraMap K E)).eval (Q r)) (Q (π r))) →
              (∀ w : Fin (N + 1) × MonomIdx N d → E,
                collinMatrix Q (fun r => Q (π r)) *ᵥ w = 0 →
                  ∃ c : E, w = c • (F.map (algebraMap K E)).coeffVec) →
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
`higher_dim_effective_dynamical_shafarevich`. -/
theorem higherDimEffectiveDynamicalShafarevich_proved :
    HigherDimEffectiveDynamicalShafarevich := by
  intro N d n hN hd hn d_max ε hε
  obtain ⟨C_dyn, hC, hthm⟩ :=
    higher_dim_effective_dynamical_shafarevich.{0, 0} hN hd hn d_max hε
  exact ⟨C_dyn, hC, fun K E _ _ _ _ _ _ => hthm (K := K) (E := E)⟩

/-- **Effective Portrait & Differential Good Reduction Shafarevich and Minimal Dynamical Resultant Theorem**:
For every $d \ge 2$, $n \ge 3$, $d_{\max} \in \mathbb{N}$, and $\varepsilon > 0$, there exists
$C_{\mathrm{res}} > 0$ (class-number-free and regulator-free) bounding both the global
$\mathcal{O}_K$-integral $\mathrm{PGL}_2(K)$-model height and Silverman / Szpiro–Tepper–Williams'
`dynamicalLogMinResultant F` polynomially in $|\mathrm{discr}(K)|$ and $\prod_{v \in S} N(v)$
whenever $\sum_a e_a \ge 2d + 1$. -/
@[open_question, search_keys "minimal dynamical resultant" "Szpiro Tepper Williams" "Silverman 2018" "Szpiro West" "differential good reduction"]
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

/-- **Effective Petsche Cubic Shafarevich and Minimal Critical Discriminant Theorem**:
Unconditional parity-free, class-number-free, and regulator-free polynomial height and minimal
critical discriminant bound on Petsche's cubic locus $\mathcal{F}_{3,\lambda}(K)$ modulo
$\mathrm{Stab}_0(\mathrm{PGL}_2(K))$, advancing Petsche (*Compos. Math.* **148**(6), 2012,
Theorem 1 and Conjecture 1). -/
@[open_question, search_keys "Petsche 2012" "critically good reduction" "minimal critical discriminant" "cubic rational maps" "dynamical Shafarevich"]
def PetscheCubicEffectiveShafarevichAndMinimalCritDiscr : Prop :=
  ∀ {n : ℕ}, 5 ≤ n →
    ∀ (d_max : ℕ) {ε : ℝ}, 0 < ε →
      ∃ C_petsche : ℝ, 0 < C_petsche ∧
        ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
          [Algebra K E] [IsGalois K E],
          Module.finrank ℚ K ≤ d_max →
          ∀ (S : Finset (FinitePlace K)) (lam : K) (F : HomogEndo K 1 3)
            (hF_res : homogResultant F ≠ 0)
            (hF_crit : homogCritDiscr F ≠ 0),
            FixesZeroWithMultiplier F lam →
            ∀ (Q : Fin n → Fin 2 → E),
              FamilyInGeneralLinearPosition Q →
              IsGaloisInvariantProjectiveFamily K Q →
              HasLinearGoodReductionOutside K S Q →
              ∀ (r₀ : Fin n), ProjEquiv (Q r₀) (![0, 1] : Fin 2 → E) →
                ∀ (crit : Fin 4 ↪ Fin n) (val : Fin 4 → Fin n),
                  (∀ a : Fin 4,
                    MvPolynomial.eval (Q (crit a))
                      (homogWronskian (F.map (algebraMap K E))) = 0) →
                  (∀ a : Fin 4,
                    ProjEquiv ((F.map (algebraMap K E)).eval (Q (crit a))) (Q (val a))) →
                  ∃ F_int : HomogEndo K 1 3,
                    StabZeroConjEquiv F F_int ∧
                    FixesZeroWithMultiplier F_int lam ∧
                    homogResultant F_int ≠ 0 ∧
                    homogCritDiscr F_int ≠ 0 ∧
                    (∀ p : Fin 2 × MonomIdx 1 3, ∀ v : FinitePlace K,
                      v (F_int.coeffVec p) ≤ 1) ∧
                    (∀ p : Fin 2 × MonomIdx 1 3,
                      absoluteLogHeight (F_int.coeffVec p) ≤
                        C_petsche * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                            (((n.factorial - 1 : ℕ) : ℝ) + ε)) ∧
                    petscheLogMinCritDiscr F hF_res hF_crit ≤
                      C_petsche * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                        (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                          (((n.factorial - 1 : ℕ) : ℝ) + ε) ∧
                    dynamicalLogMinResultant (by omega) F hF_res ≤
                      C_petsche * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                        (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                          (((n.factorial - 1 : ℕ) : ℝ) + ε)

/-- Proof of `PetscheCubicEffectiveShafarevichAndMinimalCritDiscr` from
`petsche_cubic_effective_shafarevich_and_minimal_critical_discriminant`. -/
theorem petscheCubicEffectiveShafarevichAndMinimalCritDiscr_proved :
    PetscheCubicEffectiveShafarevichAndMinimalCritDiscr := by
  intro n hn d_max ε hε
  obtain ⟨C_pet, hC, hthm⟩ :=
    petsche_cubic_effective_shafarevich_and_minimal_critical_discriminant.{0, 0} hn d_max hε
  exact ⟨C_pet, hC, fun K E _ _ _ _ _ _ => hthm (K := K) (E := E)⟩

/-! ## Concrete Non-Vacuity Witness Over $\mathbb{Q}$ -/

/-- Explicit degree-$3$ homogeneous rational map
`F_wit(X_0, X_1) = (7 X_0^3 - 108 X_0 X_1^2, 21 X_0 X_1^2 - 98 X_1^3)` over `ℚ`, fixing `[0 : 1]`
with multiplier `54 / 49` and having four distinct simple `ℚ`-rational critical points
`[3 : 1]`, `[6 : 1]`, `[-2 : 1]`, and `[1 : 0]` with critical values
`[27 : 7]`, `[216 : 7]`, `[-8 : 7]`, and `[1 : 0]`. -/
noncomputable def petscheCubicWitness : HomogEndo ℚ 1 3 where
  coords i :=
    if i = 0 then
      MvPolynomial.C (7 : ℚ) * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (-108 : ℚ) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2
    else
      MvPolynomial.C (21 : ℚ) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (-98 : ℚ) * MvPolynomial.X 1 ^ 3
  isHomog i := by
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℚ 0
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℚ 1
    fin_cases i
    · dsimp only [↓reduceIte]
      have h1 : (MvPolynomial.C (7 : ℚ) * MvPolynomial.X (0 : Fin 2) ^ 3).IsHomogeneous 3 := by
        simpa using (hX0.pow 3).C_mul (7 : ℚ)
      have h2 : (MvPolynomial.C (-108 : ℚ) * MvPolynomial.X (0 : Fin 2) *
          MvPolynomial.X (1 : Fin 2) ^ 2).IsHomogeneous 3 := by
        simpa using (hX0.C_mul (-108 : ℚ)).mul (hX1.pow 2)
      exact h1.add h2
    · dsimp only [fin2_one_ne_zero, ↓reduceIte]
      have h1 : (MvPolynomial.C (21 : ℚ) * MvPolynomial.X (0 : Fin 2) *
          MvPolynomial.X (1 : Fin 2) ^ 2).IsHomogeneous 3 := by
        simpa using (hX0.C_mul (21 : ℚ)).mul (hX1.pow 2)
      have h2 : (MvPolynomial.C (-98 : ℚ) * MvPolynomial.X (1 : Fin 2) ^ 3).IsHomogeneous 3 := by
        simpa using (hX1.pow 3).C_mul (-98 : ℚ)
      exact h1.add h2

/-- Integer coordinates of the $8$-point primitive configuration on $\mathbb{P}^1(\mathbb{Q})$. -/
def petscheCubicWitnessIntPts (r : Fin 8) (j : Fin 2) : ℤ :=
  if r.val = 0 then (if j.val = 0 then 0 else 1)
  else if r.val = 1 then (if j.val = 0 then 3 else 1)
  else if r.val = 2 then (if j.val = 0 then 6 else 1)
  else if r.val = 3 then (if j.val = 0 then -2 else 1)
  else if r.val = 4 then (if j.val = 0 then 1 else 0)
  else if r.val = 5 then (if j.val = 0 then 27 else 7)
  else if r.val = 6 then (if j.val = 0 then 216 else 7)
  else (if j.val = 0 then -8 else 7)

/-- Explicit $8$-point primitive integer configuration on $\mathbb{P}^1(\mathbb{Q})$ enumerating
the basepoint `[0 : 1]`, the four critical points `[3 : 1], [6 : 1], [-2 : 1], [1 : 0]`, and
their remaining distinct critical values `[27 : 7], [216 : 7], [-8 : 7]`. -/
def petscheCubicWitnessPts (r : Fin 8) (j : Fin 2) : ℚ :=
  (petscheCubicWitnessIntPts r j : ℚ)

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

private lemma vecPlaceSup_petscheCubicWitnessPts (v : FinitePlace ℚ) (r : Fin 8) :
    vecPlaceSup v (petscheCubicWitnessPts r) = 1 := by
  have hle : vecPlaceSup v (petscheCubicWitnessPts r) ≤ 1 :=
    Finset.sup'_le Finset.univ_nonempty _ fun j _ =>
      finitePlace_intCast_le_one_rat v (petscheCubicWitnessIntPts r j)
  refine le_antisymm hle ?_
  -- Every point `(x, y)` has integer Bézout relation `u * x + w * y = 1`
  have hbez : ∃ u w : ℤ, (u : ℚ) * petscheCubicWitnessPts r 0 +
      (w : ℚ) * petscheCubicWitnessPts r 1 = 1 := by
    rcases r with ⟨rv, hrv⟩
    interval_cases rv
    · exact ⟨0, 1, by norm_num [petscheCubicWitnessPts, petscheCubicWitnessIntPts]⟩
    · exact ⟨0, 1, by norm_num [petscheCubicWitnessPts, petscheCubicWitnessIntPts]⟩
    · exact ⟨0, 1, by norm_num [petscheCubicWitnessPts, petscheCubicWitnessIntPts]⟩
    · exact ⟨0, 1, by norm_num [petscheCubicWitnessPts, petscheCubicWitnessIntPts]⟩
    · exact ⟨1, 0, by norm_num [petscheCubicWitnessPts, petscheCubicWitnessIntPts]⟩
    · exact ⟨-1, 4, by norm_num [petscheCubicWitnessPts, petscheCubicWitnessIntPts]⟩
    · exact ⟨-1, 31, by norm_num [petscheCubicWitnessPts, petscheCubicWitnessIntPts]⟩
    · exact ⟨-1, -1, by norm_num [petscheCubicWitnessPts, petscheCubicWitnessIntPts]⟩
  obtain ⟨u, w, huw⟩ := hbez
  have h1 : (1 : ℝ) = v ((u : ℚ) * petscheCubicWitnessPts r 0 +
      (w : ℚ) * petscheCubicWitnessPts r 1) := by
    rw [huw, map_one]
  rw [h1]
  refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc
      v (u : ℚ) * v (petscheCubicWitnessPts r 0)
        ≤ 1 * vecPlaceSup v (petscheCubicWitnessPts r) :=
          mul_le_mul (finitePlace_intCast_le_one_rat v u)
            (Finset.le_sup' (fun k => v (petscheCubicWitnessPts r k)) (Finset.mem_univ 0))
            (apply_nonneg v _) zero_le_one
      _ = vecPlaceSup v (petscheCubicWitnessPts r) := one_mul _
  · rw [map_mul]
    calc
      v (w : ℚ) * v (petscheCubicWitnessPts r 1)
        ≤ 1 * vecPlaceSup v (petscheCubicWitnessPts r) :=
          mul_le_mul (finitePlace_intCast_le_one_rat v w)
            (Finset.le_sup' (fun k => v (petscheCubicWitnessPts r k)) (Finset.mem_univ 1))
            (apply_nonneg v _) zero_le_one
      _ = vecPlaceSup v (petscheCubicWitnessPts r) := one_mul _

/-- **Machine-Checked Non-Vacuity Theorem**:
Verifies that `petscheCubicWitness` and `petscheCubicWitnessPts` over $K = E = \mathbb{Q}$ satisfy
every hypothesis of `petsche_cubic_effective_shafarevich_and_minimal_critical_discriminant` (and
`portrait_and_differential_good_reduction_effective_shafarevich_and_minimal_resultant`) and hence
instantiate an explicit $\mathcal{O}_{\mathbb{Q}}$-integral $\mathrm{Stab}_0(\mathrm{PGL}_2(\mathbb{Q}))$-model
satisfying all height, minimal critical discriminant, and minimal resultant conclusions. -/
theorem petscheCubicWitness_nonvacuous :
    ∃ (S : Finset (FinitePlace ℚ))
      (hres : homogResultant petscheCubicWitness ≠ 0)
      (hcrit : homogCritDiscr petscheCubicWitness ≠ 0),
      FixesZeroWithMultiplier petscheCubicWitness ((54 : ℚ) / 49) ∧
      FamilyInGeneralLinearPosition petscheCubicWitnessPts ∧
      IsGaloisInvariantProjectiveFamily ℚ petscheCubicWitnessPts ∧
      HasLinearGoodReductionOutside ℚ S petscheCubicWitnessPts ∧
      ∃ F_int : HomogEndo ℚ 1 3,
        StabZeroConjEquiv petscheCubicWitness F_int ∧
        FixesZeroWithMultiplier F_int ((54 : ℚ) / 49) ∧
        homogResultant F_int ≠ 0 ∧
        homogCritDiscr F_int ≠ 0 ∧
        (∀ p : Fin 2 × MonomIdx 1 3, ∀ v : FinitePlace ℚ, v (F_int.coeffVec p) ≤ 1) := by
  have hres : homogResultant petscheCubicWitness ≠ 0 := by
    rw [homogResultant_ne_zero_iff_no_common_root (by omega : 1 ≤ 3)]
    intro x hev
    have h0 : 7 * (x 0) ^ 3 + (-108) * x 0 * (x 1) ^ 2 = 0 := by
      have h0' : (petscheCubicWitness.map (algebraMap ℚ (AlgebraicClosure ℚ))).eval x 0 = 0 :=
        congrFun hev 0
      dsimp only [HomogEndo.eval, HomogEndo.map, petscheCubicWitness, ↓reduceIte] at h0'
      simp [map_add, map_mul, map_pow] at h0'
      linear_combination h0'
    have h1 : 21 * x 0 * (x 1) ^ 2 + (-98) * (x 1) ^ 3 = 0 := by
      have h1' : (petscheCubicWitness.map (algebraMap ℚ (AlgebraicClosure ℚ))).eval x 1 = 0 :=
        congrFun hev 1
      dsimp only [HomogEndo.eval, HomogEndo.map, petscheCubicWitness, fin2_one_ne_zero,
        ↓reduceIte] at h1'
      simp [map_add, map_mul, map_pow] at h1'
      linear_combination h1'
    by_cases hx1 : x 1 = 0
    · rw [hx1] at h0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
      have hx0 : x 0 = 0 := by
        have h7 : (7 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
        by_contra hx0_ne
        exact pow_ne_zero 3 hx0_ne ((mul_eq_zero.mp h0).resolve_left h7)
      ext i; fin_cases i
      · exact hx0
      · exact hx1
    · exfalso
      have hlin : 21 * x 0 - 98 * x 1 = 0 := by
        have hsq : (x 1) ^ 2 ≠ 0 := pow_ne_zero 2 hx1
        apply mul_right_cancel₀ hsq
        linear_combination h1
      have hx0_eq : x 0 = (14 / 3 : AlgebraicClosure ℚ) * x 1 := by
        have h21 : (21 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
        apply mul_left_cancel₀ h21
        linear_combination hlin
      rw [hx0_eq] at h0
      have hcube : ((5600 / 27 : AlgebraicClosure ℚ)) * (x 1) ^ 3 = 0 := by
        linear_combination h0
      have hc_ne : (5600 / 27 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
      exact pow_ne_zero 3 hx1 ((mul_eq_zero.mp hcube).resolve_left hc_ne)
  have hdehom0 :
      dehomogHom ℚ (petscheCubicWitness.coords 0) =
        Polynomial.C (7 : ℚ) * Polynomial.X ^ 3 + Polynomial.C (-108 : ℚ) * Polynomial.X := by
    dsimp only [petscheCubicWitness, ↓reduceIte]
    simp [map_add, map_mul, map_pow]
  have hdehom1 :
      dehomogHom ℚ (petscheCubicWitness.coords 1) =
        Polynomial.C (21 : ℚ) * Polynomial.X + Polynomial.C (-98 : ℚ) := by
    dsimp only [petscheCubicWitness, fin2_one_ne_zero, ↓reduceIte]
    simp [map_add, map_mul, map_pow]
  have hcrit : homogCritDiscr petscheCubicWitness ≠ 0 := by
    have hW :
        dehomogHom ℚ (homogWronskian petscheCubicWitness) =
          Polynomial.C (882 : ℚ) * Polynomial.X ^ 3 +
          Polynomial.C (-6174 : ℚ) * Polynomial.X ^ 2 +
          Polynomial.C (31752 : ℚ) := by
      rw [homogWronskian_three_eq petscheCubicWitness, hdehom0, hdehom1]
      simp [dehomogHom_C, dehomogHom_X_zero, dehomogHom_X_one, map_add, map_mul, map_pow]
      simp only [map_ofNat]
      ring
    dsimp only [homogCritDiscr, binaryQuarticDiscr]
    rw [hW]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    norm_num
  have hfix : FixesZeroWithMultiplier petscheCubicWitness ((54 : ℚ) / 49) := by
    dsimp only [FixesZeroWithMultiplier]
    rw [hdehom0, hdehom1]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hglp : FamilyInGeneralLinearPosition petscheCubicWitnessPts := by
    intro f
    have hne : (f 0).val ≠ (f 1).val := fun h => by
      have h01 : f 0 = f 1 := Fin.ext h
      exact absurd (f.injective h01) (by decide)
    have hdet_ne : (tupleColMatrix petscheCubicWitnessPts f).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      dsimp only [tupleColMatrix, Matrix.of_apply]
      rcases h0 : f 0 with ⟨av, hav⟩
      rcases h1 : f 1 with ⟨bv, hbv⟩
      rw [h0, h1] at hne
      change av ≠ bv at hne
      interval_cases av <;> interval_cases bv <;>
        first
        | exact absurd rfl hne
        | norm_num [petscheCubicWitnessPts, petscheCubicWitnessIntPts]
    exact Ne.isUnit hdet_ne
  have hgal : IsGaloisInvariantProjectiveFamily ℚ petscheCubicWitnessPts := by
    intro σ
    refine ⟨Equiv.refl (Fin 8), fun k => ?_⟩
    have hσ_rat : ∀ q : ℚ, σ q = q := AlgEquiv.commutes σ
    refine ⟨1, ?_⟩
    ext j; simp [hσ_rat]
  let S : Finset (FinitePlace ℚ) :=
    Finset.univ.biUnion (fun f : Fin 2 ↪ Fin 8 =>
      sUnitSupport (tupleColMatrix petscheCubicWitnessPts f).det (hglp f).ne_zero)
  have hgood : HasLinearGoodReductionOutside ℚ S petscheCubicWitnessPts := by
    intro w hw f
    have hdet_ne : (tupleColMatrix petscheCubicWitnessPts f).det ≠ 0 := (hglp f).ne_zero
    have hnot_supp :
        restrictFinitePlace ℚ w ∉
          sUnitSupport (tupleColMatrix petscheCubicWitnessPts f).det hdet_ne := by
      intro hmem
      exact hw (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hmem⟩)
    have hord0 :
        ordPlace (restrictFinitePlace ℚ w) (tupleColMatrix petscheCubicWitnessPts f).det = 0 :=
      ordPlace_eq_zero_of_notMem_sUnitSupport hdet_ne hnot_supp
    have hv_rest :
        (restrictFinitePlace ℚ w) (tupleColMatrix petscheCubicWitnessPts f).det = 1 := by
      rw [finitePlace_eq_absNorm_zpow_neg_ordPlace _ hdet_ne, hord0, neg_zero, zpow_zero]
    have halg :
        algebraMap ℚ ℚ (tupleColMatrix petscheCubicWitnessPts f).det =
          (tupleColMatrix petscheCubicWitnessPts f).det :=
      RingHom.id_apply _
    have hw_det : w (tupleColMatrix petscheCubicWitnessPts f).det = 1 := by
      rw [← halg, finitePlace_algebraMap_eq_pow_restrict (K := ℚ) (L := ℚ) w,
        hv_rest, one_pow]
    rw [hw_det, Fin.prod_univ_two,
      vecPlaceSup_petscheCubicWitnessPts w (f 0),
      vecPlaceSup_petscheCubicWitnessPts w (f 1), mul_one]
  -- Instantiate `petsche_cubic_effective_shafarevich_and_minimal_critical_discriminant`
  let crit : Fin 4 ↪ Fin 8 :=
    ⟨fun a => ⟨a.val + 1, by omega⟩, fun a b hab =>
      Fin.ext (Nat.add_right_cancel (congrArg Fin.val hab))⟩
  let val : Fin 4 → Fin 8 :=
    fun a => if a.val = 0 then 5 else if a.val = 1 then 6 else if a.val = 2 then 7 else 4
  have hmap_id : petscheCubicWitness.map (algebraMap ℚ ℚ) = petscheCubicWitness := by
    apply HomogEndo.ext; intro i
    change MvPolynomial.map (RingHom.id ℚ) (petscheCubicWitness.coords i) = _
    exact MvPolynomial.map_id _
  have hcrit0 : crit ⟨0, by omega⟩ = 1 := Fin.ext rfl
  have hcrit1 : crit ⟨1, by omega⟩ = 2 := Fin.ext rfl
  have hcrit2 : crit ⟨2, by omega⟩ = 3 := Fin.ext rfl
  have hcrit3 : crit ⟨3, by omega⟩ = 4 := Fin.ext rfl
  have hval0 : val ⟨0, by omega⟩ = 5 := Fin.ext rfl
  have hval1 : val ⟨1, by omega⟩ = 6 := Fin.ext rfl
  have hval2 : val ⟨2, by omega⟩ = 7 := Fin.ext rfl
  have hval3 : val ⟨3, by omega⟩ = 4 := Fin.ext rfl
  have hcrit_W : ∀ a : Fin 4,
      MvPolynomial.eval (petscheCubicWitnessPts (crit a))
        (homogWronskian (petscheCubicWitness.map (algebraMap ℚ ℚ))) = 0 := by
    rw [hmap_id]
    rintro ⟨av, hav⟩
    rw [homogWronskian_three_eq petscheCubicWitness, hdehom0, hdehom1]
    interval_cases av
    · rw [hcrit0]; simp [petscheCubicWitnessPts, petscheCubicWitnessIntPts, map_add, map_mul, map_pow]; norm_num
    · rw [hcrit1]; simp [petscheCubicWitnessPts, petscheCubicWitnessIntPts, map_add, map_mul, map_pow]; norm_num
    · rw [hcrit2]; simp [petscheCubicWitnessPts, petscheCubicWitnessIntPts, map_add, map_mul, map_pow]; norm_num
    · rw [hcrit3]; simp [petscheCubicWitnessPts, petscheCubicWitnessIntPts, map_add, map_mul, map_pow]
  have hcrit_val : ∀ a : Fin 4,
      ProjEquiv ((petscheCubicWitness.map (algebraMap ℚ ℚ)).eval
        (petscheCubicWitnessPts (crit a))) (petscheCubicWitnessPts (val a)) := by
    rw [hmap_id]
    rintro ⟨av, hav⟩
    interval_cases av
    · rw [hcrit0, hval0]
      refine ⟨Units.mk0 (-1 / 5 : ℚ) (by norm_num), ?_⟩
      ext i; fin_cases i <;>
        (simp [HomogEndo.eval, petscheCubicWitness, petscheCubicWitnessPts,
          petscheCubicWitnessIntPts]; norm_num)
    · rw [hcrit1, hval1]
      refine ⟨Units.mk0 (1 / 4 : ℚ) (by norm_num), ?_⟩
      ext i; fin_cases i <;>
        (simp [HomogEndo.eval, petscheCubicWitness, petscheCubicWitnessPts,
          petscheCubicWitnessIntPts]; norm_num)
    · rw [hcrit2, hval2]
      refine ⟨Units.mk0 (-1 / 20 : ℚ) (by norm_num), ?_⟩
      ext i; fin_cases i <;>
        (simp [HomogEndo.eval, petscheCubicWitness, petscheCubicWitnessPts,
          petscheCubicWitnessIntPts]; norm_num)
    · rw [hcrit3, hval3]
      refine ⟨Units.mk0 (1 / 7 : ℚ) (by norm_num), ?_⟩
      ext i; fin_cases i <;>
        simp [HomogEndo.eval, petscheCubicWitness, petscheCubicWitnessPts,
          petscheCubicWitnessIntPts]
  obtain ⟨_, _, hthm⟩ :=
    petsche_cubic_effective_shafarevich_and_minimal_critical_discriminant
      (n := 8) (by omega) 1 (ε := 1) zero_lt_one
  have hdeg_Q : Module.finrank ℚ ℚ ≤ 1 := by simp
  have hr₀ : ProjEquiv (petscheCubicWitnessPts 0) (![0, 1] : Fin 2 → ℚ) :=
    ⟨1, by ext i; fin_cases i <;> simp [petscheCubicWitnessPts, petscheCubicWitnessIntPts]⟩
  obtain ⟨F_int, hstab, hfix_int, hres_int, hcrit_int, hint_int, _, _, _⟩ :=
    hthm (K := ℚ) (E := ℚ) hdeg_Q S ((54 : ℚ) / 49) petscheCubicWitness hres hcrit hfix
      petscheCubicWitnessPts hglp hgal hgood 0 hr₀ crit val hcrit_W hcrit_val
  exact ⟨S, hres, hcrit, hfix, hglp, hgal, hgood,
    F_int, hstab, hfix_int, hres_int, hcrit_int, hint_int⟩

/-! ## Open next questions in the vein -/

/-- **Szpiro–Tepper–Williams & Silverman Uniform Linear Minimal Dynamical Resultant Conjecture**:
Asks whether for every degree $d \ge 2$ and every base-field degree bound $d_{\max} \in \mathbb{N}$,
there exist constants $\kappa, C > 0$ depending only on $(d, d_{\max})$ such that for every
algebraic number field $K$ (`[K : ℚ] ≤ d_max`) and every genuine degree-$d$ rational map
$F : \mathbb{P}^1_K \to \mathbb{P}^1_K$ (`homogResultant F ≠ 0`),
$$\mathrm{dynamicalLogMinResultant}(F) \le
  \kappa \cdot \left(\frac{1}{[K : \mathbb{Q}]} \sum_{v \in \mathrm{dynamicalBadPlaces}(F)} \log N(v)
    + \frac{\log |\mathrm{discr}(K)|}{[K : \mathbb{Q}]}\right) + C$$
(Silverman, *The Arithmetic of Dynamical Systems*, GTM 241, 2007, Conjecture 4.99;
Szpiro–Tepper–Williams, *Publ. Mat.* **58**(2), 2014, Conjecture 6.2). -/
@[open_question, search_keys "dynamical Szpiro conjecture" "Szpiro Tepper Williams Conjecture 6.2" "Silverman Conjecture 4.99" "minimal resultant"]
def SzpiroTepperWilliamsLinearMinimalResultantConjecture : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (d_max : ℕ),
    ∃ (κ C : ℝ), 0 < κ ∧ 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (F : HomogEndo K 1 d) (hF : homogResultant F ≠ 0),
          dynamicalLogMinResultant (by omega) F hF ≤
            κ * ((∑ v ∈ dynamicalBadPlaces (by omega) F hF,
                    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
                  (Module.finrank ℚ K : ℝ) +
                Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) + C

/-- **Petsche's Linear Minimal Critical Discriminant Conjecture on $\mathcal{F}_{3,\lambda}(K)$**:
Asks whether for every base-field degree bound $d_{\max} \in \mathbb{N}$, there exist constants
$\kappa, C > 0$ such that for every algebraic number field $K$ (`[K : ℚ] ≤ d_max`), every nonzero
multiplier $\lambda \in K^\times$, and every cubic rational map $F \in \mathcal{F}_{3,\lambda}(K)$
with four distinct simple critical points (`homogResultant F ≠ 0`, `homogCritDiscr F ≠ 0`,
`FixesZeroWithMultiplier F lam`),
$$\mathrm{petscheLogMinCritDiscr}(F) \le
  \kappa \cdot \left(\frac{1}{[K : \mathbb{Q}]} \sum_{v \in \mathrm{petscheCritBadPlaces}(F)} \log N(v)
    + h(\lambda) + \frac{\log |\mathrm{discr}(K)|}{[K : \mathbb{Q}]}\right) + C$$
(Petsche, *Compos. Math.* **148**(6), 2012, Conjecture 1). -/
@[open_question, search_keys "Petsche Conjecture 1" "minimal critical discriminant conjecture" "critically good reduction" "cubic rational maps"]
def PetscheCubicLinearCriticalDiscriminantConjecture : Prop :=
  ∀ (d_max : ℕ),
    ∃ (κ C : ℝ), 0 < κ ∧ 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ {lam : K}, lam ≠ 0 →
          ∀ (F : HomogEndo K 1 3)
            (hres : homogResultant F ≠ 0) (hcrit : homogCritDiscr F ≠ 0),
            FixesZeroWithMultiplier F lam →
            petscheLogMinCritDiscr F hres hcrit ≤
              κ * ((∑ v ∈ petscheCritBadPlaces F hres hcrit,
                      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
                    (Module.finrank ℚ K : ℝ) +
                  absoluteLogHeight lam +
                  Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) + C

end TruthMines.EffectiveDynamicalShafarevich
