import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TruthMines.PiPlusEAndHermiteLindemann.PiPlusEDisjunctionsAndPencils

/-!
# Exact Rank-Two Schanuel Equivalence and Method Barriers for `π + e` and `π · e`

Establishes three structural results governing `π + e`, `π · e`, and `(e, π)`:

1. **Exact Non-Weakening Rank-Two Schanuel Equivalence**:
   Proves `LinearIndependent ℚ ![(1 : ℂ), i · π]`, proves the exact transcendence-degree identity
   `Algebra.trdeg ℚ ℚ[e, π] = Algebra.trdeg ℚ ℚ[1, i · π, e, -1]` via a symmetric Gaussian
   quadratic subalgebra sandwich, bounds `1 ≤ Algebra.trdeg ℚ (schanuelSubalgebra eulerPiTuple) ≤ 2`
   unconditionally, and deduces the exact biconditional
   `SchanuelEulerPiClause ↔ AlgebraicIndependentEulerPi`.

2. **Transcendence-Degree-One Curve Realization Barriers (Additive Line vs. Multiplicative Hyperbola)**:
   - *Additive Line Barrier*: For every nonzero `q ∈ ℚ`, the real pair `(u, v) = (e, q - e)` has
     `u` and `v` both transcendental over `ℚ`, `LinearIndependent ℚ ![u, v]`, `u · v`, `u - v`,
     and `u / v` all transcendental over `ℚ`, and `Algebra.trdeg ℚ ℚ[u, v] = 1`, yet `u + v = q ∈ ℚ`.
   - *Multiplicative Hyperbola Barrier*: Dually, for every nonzero `q ∈ ℚ`, the real pair
     `(u, v) = (e, q / e)` has `u` and `v` both transcendental over `ℚ`, full affine `ℚ`-linear
     independence `LinearIndependent ℚ ![1, u, v]`, `u + v`, `u - v`, and `u / v` all
     transcendental over `ℚ`, and `Algebra.trdeg ℚ ℚ[u, v] = 1`, yet `u * v = q ∈ ℚ`.

3. **Hermite–Lindemann / Baker Locus Separation and Rank-One Schanuel Exponential Model Barrier**:
   - Proves unconditionally from `hermite_lindemann_complex` that the Baker logarithm locus
     `{z ∈ ℂ | exp(z) ∈ ℚ̄}` intersects `ℚ̄` solely at `{0}`, while the Hermite–Lindemann
     exponential locus `{exp(α) | α ∈ ℚ̄ \ {0}}` is strictly disjoint from `ℚ̄`, placing `(1, e)`
     and `(i · π, -1)` on strictly separated axes of the graph of `Complex.exp`.
   - Constructs for every rational `q > e` a global exponential homomorphism `E : ℂ → ℂ`
     (`E 0 = 1`, `E (z + w) = E z * E w`, `E z ≠ 0`) together with a positive transcendental real
     constant `ϖ = q - e > 0` such that `E 1 = e`, `E (i · ϖ) = -1`,
     `LinearIndependent ℚ ![(1 : ℂ), i · ϖ]`, and the full rank-one Schanuel / root-of-unity
     trichotomy holds at **every** nonzero point `z = a + b · (i · ϖ)` of `span_ℚ {1, i · ϖ}`,
     yet `ϖ + e = q ∈ ℚ` is rational and `Algebra.trdeg ℚ ℚ[1, i · ϖ, E 1, E (i · ϖ)] = 1 < 2`.
-/

set_option autoImplicit false

noncomputable section

open scoped Polynomial Cardinal

namespace TruthMines.PiPlusEAndHermiteLindemann

/-! ## Gaussian Quadratic Subalgebra Extensions and Transcendence-Degree Sandwiches -/

/-- Given a `ℚ`-subalgebra `S ≤ ℂ`, `S + S · i` is a `ℚ`-subalgebra of `ℂ` because `i² = -1 ∈ S`. -/
private def gaussianSpanSubalgebra (S : Subalgebra ℚ ℂ) : Subalgebra ℚ ℂ where
  carrier := {z : ℂ | ∃ a ∈ S, ∃ b ∈ S, z = a + b * Complex.I}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    refine ⟨a * c - b * d, S.sub_mem (S.mul_mem ha hc) (S.mul_mem hb hd),
      a * d + b * c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), ?_⟩
    calc
      (a + b * Complex.I) * (c + d * Complex.I)
          = (a * c + b * d * Complex.I ^ 2) + (a * d + b * c) * Complex.I := by ring
      _ = (a * c - b * d) + (a * d + b * c) * Complex.I := by
          rw [Complex.I_sq]
          ring
  one_mem' := ⟨1, S.one_mem, 0, S.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, S.add_mem ha hc, b + d, S.add_mem hb hd, by ring⟩
  zero_mem' := ⟨0, S.zero_mem, 0, S.zero_mem, by simp⟩
  algebraMap_mem' q := ⟨algebraMap ℚ ℂ q, S.algebraMap_mem q, 0, S.zero_mem, by simp⟩

private lemma mem_gaussianSpanSubalgebra_of_mem {S : Subalgebra ℚ ℂ} {x : ℂ} (hx : x ∈ S) :
    x ∈ gaussianSpanSubalgebra S :=
  ⟨x, hx, 0, S.zero_mem, by simp⟩

private lemma complex_I_mem_gaussianSpanSubalgebra (S : Subalgebra ℚ ℂ) :
    Complex.I ∈ gaussianSpanSubalgebra S :=
  ⟨0, S.zero_mem, 1, S.one_mem, by simp⟩

private lemma trdeg_eq_zero_of_algebra_isAlgebraic
    {R A : Type*} [CommRing R] [CommRing A] [NoZeroDivisors A] [Algebra R A]
    [FaithfulSMul R A] [alg : Algebra.IsAlgebraic R A] :
    Algebra.trdeg R A = 0 := by
  let B : Subalgebra R A := Algebra.adjoin R (∅ : Set A)
  have hf_inj : Function.Injective (algebraMap R B) := by
    intro r₁ r₂ h
    exact FaithfulSMul.algebraMap_injective R A (congrArg Subtype.val h)
  have : Algebra.IsAlgebraic B A := by
    refine ⟨fun x => ?_⟩
    rcases alg.isAlgebraic x with ⟨p, hp_ne, hp_eval⟩
    refine ⟨p.map (algebraMap R B), (Polynomial.map_ne_zero_iff hf_inj).mpr hp_ne, ?_⟩
    simpa [Polynomial.aeval_map_algebraMap] using hp_eval
  have hle : Algebra.trdeg R A ≤ #((∅ : Set A)) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk R (∅ : Set A)
  simpa using hle

private lemma trdeg_eq_of_le_gaussianSpanSubalgebra
    {S T : Subalgebra ℚ ℂ} (hST : S ≤ T) (hgauss : T ≤ gaussianSpanSubalgebra S) :
    Algebra.trdeg ℚ S = Algebra.trdeg ℚ T := by
  let _ : Algebra S T := (Subalgebra.inclusion hST).toAlgebra
  have : IsScalarTower ℚ S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul ℚ S :=
    (faithfulSMul_iff_algebraMap_injective ℚ S).mpr (RingHom.injective (algebraMap ℚ S))
  have : FaithfulSMul S T :=
    (faithfulSMul_iff_algebraMap_injective S T).mpr (Subalgebra.inclusion_injective hST)
  have : Algebra.IsAlgebraic S T := by
    refine ⟨fun z => ?_⟩
    rcases hgauss z.2 with ⟨a, ha, b, hb, hz⟩
    let aS : S := ⟨a, ha⟩
    let bS : S := ⟨b, hb⟩
    let P : Polynomial S :=
      Polynomial.X ^ 2 - Polynomial.C (2 * aS) * Polynomial.X + Polynomial.C (aS ^ 2 + bS ^ 2)
    refine ⟨P, ?_, ?_⟩
    · intro hP
      have hc : P.coeff 2 = 0 := by rw [hP]; simp
      have hcalc : P.coeff 2 = 1 := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        simp
      rw [hcalc] at hc
      exact one_ne_zero hc
    · apply Subtype.ext
      have heval : ((Polynomial.aeval z P : T) : ℂ) =
          (z : ℂ) ^ 2 - 2 * a * (z : ℂ) + (a ^ 2 + b ^ 2) := by
        dsimp [P]
        simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        have htwo : (((algebraMap S T 2 : T)) : ℂ) = 2 := rfl
        have ha_coe : (((algebraMap S T aS : T)) : ℂ) = a := rfl
        have hab_coe : (((algebraMap S T (aS ^ 2 + bS ^ 2) : T)) : ℂ) = a ^ 2 + b ^ 2 := rfl
        simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
        rfl
      rw [heval, hz]
      calc
        (a + b * Complex.I) ^ 2 - 2 * a * (a + b * Complex.I) + (a ^ 2 + b ^ 2)
            = b ^ 2 * (Complex.I ^ 2 + 1) := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
  have hzero : Algebra.trdeg S T = 0 := trdeg_eq_zero_of_algebra_isAlgebraic
  have hadd : Algebra.trdeg ℚ S + Algebra.trdeg S T = Algebra.trdeg ℚ T :=
    trdeg_add_eq ℚ S (A := T)
  simpa [hzero] using hadd

private lemma isAlgebraic_over_adjoin_generators
    {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A] {ι : Type*} (v : ι → A) :
    let S : Subalgebra ℚ A := Algebra.adjoin ℚ (Set.range v)
    let g : ι → S := fun i => ⟨v i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    Algebra.IsAlgebraic (↥(Algebra.adjoin ℚ (Set.range g))) S := by
  intro S g
  have hmem : ∀ (x : A) (hx : x ∈ Algebra.adjoin ℚ (Set.range v)),
      (⟨x, hx⟩ : S) ∈ Algebra.adjoin ℚ (Set.range g) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
        rcases hy with ⟨i, rfl⟩
        exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap q =>
        exact (Algebra.adjoin ℚ (Set.range g)).algebraMap_mem q
    | add y w _ _ ihy ihw =>
        exact (Algebra.adjoin ℚ (Set.range g)).add_mem ihy ihw
    | mul y w _ _ ihy ihw =>
        exact (Algebra.adjoin ℚ (Set.range g)).mul_mem ihy ihw
  have : Nontrivial ↥(Algebra.adjoin ℚ (Set.range g)) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg (fun u => (u.1 : A)) h)⟩⟩
  refine ⟨fun y => ?_⟩
  let ySub : ↥(Algebra.adjoin ℚ (Set.range g)) := ⟨y, hmem y.1 y.2⟩
  refine ⟨Polynomial.X - Polynomial.C ySub, Polynomial.X_sub_C_ne_zero ySub, ?_⟩
  simp [ySub]

/-! ## Exact Rank-Two Schanuel Equivalence at `(1, i · π)` -/

/-- The canonical rank-two tuple `eulerPiTuple = (1, i · π)` is `ℚ`-linearly independent. -/
theorem linearIndependent_eulerPiTuple : LinearIndependent ℚ eulerPiTuple := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0 : ℂ) + (g 1 : ℂ) * (Complex.I * (Real.pi : ℂ)) = 0 := by
    simpa [Fin.sum_univ_two, eulerPiTuple, Algebra.smul_def] using hg
  have him : (g 1 : ℝ) * Real.pi = 0 := by
    have h := congrArg Complex.im hsum
    simpa [Complex.add_im, Complex.mul_im] using h
  have hg_one_real : (g 1 : ℝ) = 0 :=
    (mul_eq_zero.mp him).resolve_right Real.pi_ne_zero
  have hg_one : g 1 = 0 := by exact_mod_cast hg_one_real
  have hg_zero : g 0 = 0 := by
    rw [hg_one] at hsum
    simp only [Rat.cast_zero, zero_mul, add_zero] at hsum
    exact_mod_cast hsum
  intro i
  fin_cases i
  · exact hg_zero
  · exact hg_one

/-- The `ℚ`-subalgebra `ℚ[e, π] ≤ ℂ` generated by `Complex.exp 1` and `(Real.pi : ℂ)`. -/
def eulerPiComplexSubalgebra : Subalgebra ℚ ℂ :=
  Algebra.adjoin ℚ (Set.range ![(Complex.exp 1 : ℂ), (Real.pi : ℂ)])

/-- **Exact Transcendence-Degree Identity**:
`ℚ[e, π]` and the Schanuel subalgebra `ℚ[1, i · π, e, -1]` have the exact same transcendence
degree over `ℚ`. -/
theorem trdeg_eulerPiComplexSubalgebra_eq_schanuelSubalgebra :
    Algebra.trdeg ℚ eulerPiComplexSubalgebra =
    Algebra.trdeg ℚ (schanuelSubalgebra eulerPiTuple) := by
  let T : Subalgebra ℚ ℂ :=
    Algebra.adjoin ℚ ({(Complex.exp 1 : ℂ), (Real.pi : ℂ), Complex.I} : Set ℂ)
  have he_ep : (Complex.exp 1 : ℂ) ∈ eulerPiComplexSubalgebra :=
    Algebra.subset_adjoin ⟨0, rfl⟩
  have hpi_ep : (Real.pi : ℂ) ∈ eulerPiComplexSubalgebra :=
    Algebra.subset_adjoin ⟨1, rfl⟩
  have hep_le_T : eulerPiComplexSubalgebra ≤ T := by
    unfold eulerPiComplexSubalgebra
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
  have hT_gauss_ep : T ≤ gaussianSpanSubalgebra eulerPiComplexSubalgebra := by
    dsimp [T]
    rw [Algebra.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact mem_gaussianSpanSubalgebra_of_mem he_ep
    · exact mem_gaussianSpanSubalgebra_of_mem hpi_ep
    · exact complex_I_mem_gaussianSpanSubalgebra eulerPiComplexSubalgebra
  have he_sch : (Complex.exp 1 : ℂ) ∈ schanuelSubalgebra eulerPiTuple := by
    apply Algebra.subset_adjoin
    right
    exact ⟨0, by simp [eulerPiTuple]⟩
  have hipi_sch : Complex.I * (Real.pi : ℂ) ∈ schanuelSubalgebra eulerPiTuple := by
    apply Algebra.subset_adjoin
    left
    exact ⟨1, by simp [eulerPiTuple]⟩
  have hsch_le_T : schanuelSubalgebra eulerPiTuple ≤ T := by
    unfold schanuelSubalgebra
    rw [Algebra.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · simp [eulerPiTuple]
      · simpa [eulerPiTuple] using T.mul_mem
          (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
    · fin_cases i
      · simpa [eulerPiTuple] using
          (Algebra.subset_adjoin (by simp) : (Complex.exp 1 : ℂ) ∈ T)
      · change Complex.exp (eulerPiTuple 1) ∈ T
        have hexp : Complex.exp (eulerPiTuple 1) = -1 := by
          dsimp [eulerPiTuple]
          rw [mul_comm, Complex.exp_pi_mul_I]
        rw [hexp]
        exact T.neg_mem T.one_mem
  have hT_gauss_sch : T ≤ gaussianSpanSubalgebra (schanuelSubalgebra eulerPiTuple) := by
    dsimp [T]
    rw [Algebra.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact mem_gaussianSpanSubalgebra_of_mem he_sch
    · refine ⟨0, (schanuelSubalgebra eulerPiTuple).zero_mem,
        -(Complex.I * (Real.pi : ℂ)), (schanuelSubalgebra eulerPiTuple).neg_mem hipi_sch, ?_⟩
      calc
        (Real.pi : ℂ) = -(Complex.I ^ 2) * (Real.pi : ℂ) := by rw [Complex.I_sq]; ring
        _ = 0 + -(Complex.I * (Real.pi : ℂ)) * Complex.I := by ring
    · exact complex_I_mem_gaussianSpanSubalgebra (schanuelSubalgebra eulerPiTuple)
  calc
    Algebra.trdeg ℚ eulerPiComplexSubalgebra
        = Algebra.trdeg ℚ T := trdeg_eq_of_le_gaussianSpanSubalgebra hep_le_T hT_gauss_ep
    _ = Algebra.trdeg ℚ (schanuelSubalgebra eulerPiTuple) :=
        (trdeg_eq_of_le_gaussianSpanSubalgebra hsch_le_T hT_gauss_sch).symm

/-- Unconditional upper bound: `Algebra.trdeg ℚ (schanuelSubalgebra eulerPiTuple) ≤ 2`. -/
theorem trdeg_schanuelSubalgebra_eulerPiTuple_le_two :
    Algebra.trdeg ℚ (schanuelSubalgebra eulerPiTuple) ≤ 2 := by
  rw [← trdeg_eulerPiComplexSubalgebra_eq_schanuelSubalgebra]
  let v : Fin 2 → ℂ := ![(Complex.exp 1 : ℂ), (Real.pi : ℂ)]
  let g : Fin 2 → eulerPiComplexSubalgebra :=
    fun i => ⟨v i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have : Algebra.IsAlgebraic (↥(Algebra.adjoin ℚ (Set.range g))) eulerPiComplexSubalgebra :=
    isAlgebraic_over_adjoin_generators v
  calc
    Algebra.trdeg ℚ eulerPiComplexSubalgebra
        ≤ #(Set.range g) :=
          Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (Set.range g)
    _ ≤ #(Fin 2) := Cardinal.mk_range_le
    _ = 2 := by simp

/-- Unconditional lower bound: `1 ≤ Algebra.trdeg ℚ (schanuelSubalgebra eulerPiTuple)`
(consequence of Hermite's theorem `Transcendental ℚ (Complex.exp 1)`). -/
theorem one_le_trdeg_schanuelSubalgebra_eulerPiTuple :
    (1 : Cardinal) ≤ Algebra.trdeg ℚ (schanuelSubalgebra eulerPiTuple) := by
  rw [← trdeg_eulerPiComplexSubalgebra_eq_schanuelSubalgebra]
  let u : Unit → eulerPiComplexSubalgebra :=
    fun _ => ⟨Complex.exp 1, Algebra.subset_adjoin ⟨0, rfl⟩⟩
  have hind : AlgebraicIndependent ℚ u := by
    rw [← AlgHom.algebraicIndependent_iff eulerPiComplexSubalgebra.val Subtype.val_injective]
    exact algebraicIndependent_unique_type_iff.mpr transcendental_complex_exp_one
  simpa using hind.cardinalMk_le_trdeg

/-- **Exact Non-Weakening Rank-Two Schanuel Equivalence**:
Schanuel's Conjecture specialized to `eulerPiTuple = (1, i · π)` holds **if and only if**
Euler's number `e` and Archimedes' constant `π` are algebraically independent over `ℚ`. -/
theorem schanuelEulerPiClause_iff_algebraicIndependentEulerPi :
    SchanuelEulerPiClause ↔ AlgebraicIndependentEulerPi := by
  unfold SchanuelEulerPiClause SchanuelClauseAt
  rw [algebraicIndependentEulerPi_iff_complex]
  unfold AlgebraicIndependentComplexEulerPi
  let v : Fin 2 → ℂ := ![(Complex.exp 1 : ℂ), (Real.pi : ℂ)]
  let g : Fin 2 → eulerPiComplexSubalgebra :=
    fun i => ⟨v i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have : FaithfulSMul ℚ eulerPiComplexSubalgebra :=
    (faithfulSMul_iff_algebraMap_injective ℚ eulerPiComplexSubalgebra).mpr
      (RingHom.injective (algebraMap ℚ eulerPiComplexSubalgebra))
  have : Algebra.IsAlgebraic (↥(Algebra.adjoin ℚ (Set.range g))) eulerPiComplexSubalgebra :=
    isAlgebraic_over_adjoin_generators v
  have hg_iff : AlgebraicIndependent ℚ g ↔ AlgebraicIndependent ℚ v := by
    have hcomp : eulerPiComplexSubalgebra.val ∘ g = v := rfl
    rw [← hcomp]
    exact (AlgHom.algebraicIndependent_iff eulerPiComplexSubalgebra.val Subtype.val_injective).symm
  constructor
  · intro hsch
    have hle : (2 : Cardinal) ≤ Algebra.trdeg ℚ eulerPiComplexSubalgebra := by
      rw [trdeg_eulerPiComplexSubalgebra_eq_schanuelSubalgebra]
      simpa using hsch linearIndependent_eulerPiTuple
    have hcard : #(Fin 2) ≤ Algebra.trdeg ℚ eulerPiComplexSubalgebra := by
      simpa using hle
    have hbasis : IsTranscendenceBasis ℚ g :=
      Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ g hcard
    exact hg_iff.mp hbasis.1
  · intro hind _
    rw [← trdeg_eulerPiComplexSubalgebra_eq_schanuelSubalgebra]
    have hg : AlgebraicIndependent ℚ g := hg_iff.mpr hind
    simpa using hg.cardinalMk_le_trdeg

/-- Schanuel's Conjecture implies `AlgebraicIndependentEulerPi`, and hence simultaneous
transcendence and irrationality of `π + e` and `π · e`. -/
theorem schanuelConjecture_implies_irrational_piPlusE_and_piTimesE
    (hsch : SchanuelConjecture) :
    AlgebraicIndependentEulerPi ∧
    Transcendental ℚ piPlusE ∧
    Transcendental ℚ piTimesE ∧
    Irrational piPlusE ∧
    Irrational piTimesE := by
  have hindep : AlgebraicIndependentEulerPi :=
    schanuelEulerPiClause_iff_algebraicIndependentEulerPi.mp (hsch 2 eulerPiTuple)
  have hsim := simultaneous_transcendence_and_irrationality_of_algebraicIndependentEulerPi hindep
  exact ⟨hindep, hsim.1, hsim.2.1, hsim.2.2.2.2.1, hsim.2.2.2.2.2⟩

/-! ## Method Barrier I: Transcendence-Degree-One Curve Realization Barriers -/

/-- The `ℚ`-subalgebra generated by a single transcendental element over `ℚ` has exact
transcendence degree `1`. -/
theorem trdeg_singleton_transcendental_eq_one
    {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] {x : A} (hx : Transcendental ℚ x) :
    Algebra.trdeg ℚ (Algebra.adjoin ℚ ({x} : Set A)) = 1 := by
  let v : Unit → A := fun _ => x
  have hrange : Set.range v = ({x} : Set A) := by
    ext y
    simp [v, eq_comm]
  let e := Subalgebra.equivOfEq (Algebra.adjoin ℚ (Set.range v))
    (Algebra.adjoin ℚ ({x} : Set A)) (by rw [hrange])
  rw [← e.trdeg_eq]
  let S : Subalgebra ℚ A := Algebra.adjoin ℚ (Set.range v)
  let g : Unit → S := fun i => ⟨v i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have : Algebra.IsAlgebraic (↥(Algebra.adjoin ℚ (Set.range g))) S :=
    isAlgebraic_over_adjoin_generators v
  have hg : AlgebraicIndependent ℚ g := by
    rw [← AlgHom.algebraicIndependent_iff S.val Subtype.val_injective]
    exact algebraicIndependent_unique_type_iff.mpr hx
  have hlow : (1 : Cardinal) ≤ Algebra.trdeg ℚ S := by
    simpa using hg.cardinalMk_le_trdeg
  have hhigh : Algebra.trdeg ℚ S ≤ 1 := by
    calc
      Algebra.trdeg ℚ S ≤ #(Set.range g) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (Set.range g)
      _ ≤ #Unit := Cardinal.mk_range_le
      _ = 1 := by simp
  exact le_antisymm hhigh hlow

/-- **Method Barrier I-A (Additive Line Realization Barrier)**:
For every nonzero rational `q ∈ ℚ`, there exists a pair `(u, v) ∈ ℝ × ℝ` satisfying:
- `Transcendental ℚ u` and `Transcendental ℚ v`,
- `LinearIndependent ℚ ![u, v]`,
- `Transcendental ℚ (u * v)`, `Transcendental ℚ (u - v)`, and `Transcendental ℚ (u / v)`,
- `Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range ![u, v])) = 1`,
- **yet `u + v = (q : ℝ) ∈ ℚ` is rational (`¬ Irrational (u + v)`)**. -/
theorem additive_transcendence_degree_one_curve_barrier
    (q : ℚ) (hq : q ≠ 0) :
    ∃ u v : ℝ,
      Transcendental ℚ u ∧
      Transcendental ℚ v ∧
      LinearIndependent ℚ ![u, v] ∧
      Transcendental ℚ (u * v) ∧
      Transcendental ℚ (u - v) ∧
      Transcendental ℚ (u / v) ∧
      Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range ![u, v])) = 1 ∧
      u + v = (q : ℝ) ∧
      ¬ Irrational (u + v) := by
  let u : ℝ := Real.exp 1
  let v : ℝ := (q : ℝ) - Real.exp 1
  have hu : Transcendental ℚ u := transcendental_eulerNumber
  have hq_alg : IsAlgebraic ℚ (q : ℝ) := isAlgebraic_algebraMap q
  have hv : Transcendental ℚ v := by
    intro hv_alg
    have heq : u = (q : ℝ) - v := by dsimp [u, v]; ring
    rw [heq] at hu
    exact hu (isAlgebraic_sub hq_alg hv_alg)
  have hlin : LinearIndependent ℚ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) * u + (g 1 : ℝ) * ((q : ℝ) - u) = 0 := by
      simpa [Fin.sum_univ_two, v, Algebra.smul_def] using hg
    have hpoly_eval :
        Polynomial.aeval u
          (Polynomial.C (g 0 - g 1) * Polynomial.X + Polynomial.C (g 1 * q)) = 0 := by
      simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
      linarith
    have hpoly_zero :
        (Polynomial.C (g 0 - g 1) * Polynomial.X + Polynomial.C (g 1 * q) : ℚ[X]) = 0 := by
      by_contra hne
      exact hu ⟨_, hne, hpoly_eval⟩
    have hc_zero : g 1 * q = 0 := by
      have h := congrArg (fun p : ℚ[X] => p.coeff 0) hpoly_zero
      simpa using h
    have hc_one : g 0 - g 1 = 0 := by
      have h := congrArg (fun p : ℚ[X] => p.coeff 1) hpoly_zero
      simpa using h
    have hg_one : g 1 = 0 := (mul_eq_zero.mp hc_zero).resolve_right hq
    have hg_zero : g 0 = 0 := by linarith
    intro i
    fin_cases i
    · exact hg_zero
    · exact hg_one
  have huv_mul : Transcendental ℚ (u * v) := by
    intro hmul_alg
    let S := algebraicClosure ℚ ℝ
    have hmem : u * v ∈ S := (mem_algebraicClosure_iff_isAlgebraic _).mpr hmul_alg
    have hq_mem : (q : ℝ) ∈ S := (mem_algebraicClosure_iff_isAlgebraic _).mpr hq_alg
    let P : Polynomial S :=
      Polynomial.X ^ 2 - Polynomial.C ⟨(q : ℝ), hq_mem⟩ * Polynomial.X +
        Polynomial.C ⟨u * v, hmem⟩
    have hP_ne : P ≠ 0 := by
      intro hP
      have hc : P.coeff 2 = 0 := by rw [hP]; simp
      have hcalc : P.coeff 2 = 1 := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        simp
      rw [hcalc] at hc
      exact one_ne_zero hc
    have hP_eval : Polynomial.aeval u P = 0 := by
      dsimp [P, u, v]
      simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      change u ^ 2 - (q : ℝ) * u + u * v = 0
      dsimp [u, v]
      ring
    have hu_alg_S : IsAlgebraic S u := ⟨P, hP_ne, hP_eval⟩
    exact hu (hu_alg_S.restrictScalars ℚ)
  have huv_sub : Transcendental ℚ (u - v) := by
    intro hsub_alg
    have htwo : IsAlgebraic ℚ (2 : ℝ) := by
      simpa using (isAlgebraic_algebraMap (2 : ℚ) : IsAlgebraic ℚ ((2 : ℚ) : ℝ))
    have heq : u = ((u - v) + (q : ℝ)) / 2 := by dsimp [u, v]; ring
    rw [heq] at hu
    exact hu (isAlgebraic_div (isAlgebraic_add hsub_alg hq_alg) htwo)
  have huv_div : Transcendental ℚ (u / v) := by
    intro hdiv_alg
    have hv_ne : v ≠ 0 := by
      intro hvz
      apply hv
      rw [hvz]
      exact isAlgebraic_zero
    have hsum_div : (u / v) + 1 = (q : ℝ) / v := by
      have hsum : u + v = (q : ℝ) := by dsimp [u, v]; ring
      rw [div_add_one hv_ne, hsum]
    have heq : u = ((q : ℝ) * (u / v)) / ((u / v) + 1) := by
      rw [hsum_div]
      field_simp [hv_ne, Rat.cast_ne_zero.mpr hq]
    have hone : IsAlgebraic ℚ (1 : ℝ) := by
      simpa using (isAlgebraic_algebraMap (1 : ℚ) : IsAlgebraic ℚ ((1 : ℚ) : ℝ))
    rw [heq] at hu
    exact hu (isAlgebraic_div (isAlgebraic_mul hq_alg hdiv_alg) (isAlgebraic_add hdiv_alg hone))
  have hadjoin : Algebra.adjoin ℚ (Set.range ![u, v]) = Algebra.adjoin ℚ ({u} : Set ℝ) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Algebra.subset_adjoin (Set.mem_singleton u)
      · change (q : ℝ) - u ∈ Algebra.adjoin ℚ ({u} : Set ℝ)
        exact (Algebra.adjoin ℚ ({u} : Set ℝ)).sub_mem
          ((Algebra.adjoin ℚ ({u} : Set ℝ)).algebraMap_mem q)
          (Algebra.subset_adjoin (Set.mem_singleton u))
    · rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact Algebra.subset_adjoin ⟨0, rfl⟩
  have htrdeg : Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range ![u, v])) = 1 := by
    rw [hadjoin]
    exact trdeg_singleton_transcendental_eq_one hu
  have hsum_eq : u + v = (q : ℝ) := by dsimp [u, v]; ring
  have hnot_irr : ¬ Irrational (u + v) := by
    rw [hsum_eq]
    exact Rat.not_irrational q
  exact ⟨u, v, hu, hv, hlin, huv_mul, huv_sub, huv_div, htrdeg, hsum_eq, hnot_irr⟩

/-- **Method Barrier I-B (Multiplicative Hyperbola Realization Barrier)**:
Dually, for every nonzero rational `q ∈ ℚ`, there exists a pair `(u, v) ∈ ℝ × ℝ` satisfying:
- `Transcendental ℚ u` and `Transcendental ℚ v`,
- Full affine `ℚ`-linear independence `LinearIndependent ℚ ![(1 : ℝ), u, v]`,
- `Transcendental ℚ (u + v)`, `Transcendental ℚ (u - v)`, and `Transcendental ℚ (u / v)`,
- `Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range ![u, v])) = 1`,
- **yet `u * v = (q : ℝ) ∈ ℚ` is rational (`¬ Irrational (u * v)`)**. -/
theorem multiplicative_transcendence_degree_one_curve_barrier
    (q : ℚ) (hq : q ≠ 0) :
    ∃ u v : ℝ,
      Transcendental ℚ u ∧
      Transcendental ℚ v ∧
      LinearIndependent ℚ ![(1 : ℝ), u, v] ∧
      Transcendental ℚ (u + v) ∧
      Transcendental ℚ (u - v) ∧
      Transcendental ℚ (u / v) ∧
      Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range ![u, v])) = 1 ∧
      u * v = (q : ℝ) ∧
      ¬ Irrational (u * v) := by
  let u : ℝ := Real.exp 1
  let v : ℝ := (q : ℝ) / Real.exp 1
  have hu_ne : u ≠ 0 := (Real.exp_pos 1).ne'
  have hu : Transcendental ℚ u := transcendental_eulerNumber
  have hq_alg : IsAlgebraic ℚ (q : ℝ) := isAlgebraic_algebraMap q
  have hv : Transcendental ℚ v := by
    intro hv_alg
    have hv_ne : v ≠ 0 := div_ne_zero (Rat.cast_ne_zero.mpr hq) hu_ne
    have heq : u = (q : ℝ) / v := by
      dsimp [u, v]
      field_simp [hu_ne, Rat.cast_ne_zero.mpr hq]
    rw [heq] at hu
    exact hu (isAlgebraic_div hq_alg hv_alg)
  have hlin : LinearIndependent ℚ ![(1 : ℝ), u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) + (g 1 : ℝ) * u + (g 2 : ℝ) * ((q : ℝ) / u) = 0 := by
      simpa [Fin.sum_univ_three, v, Algebra.smul_def] using hg
    have hquad : (g 1 : ℝ) * u ^ 2 + (g 0 : ℝ) * u + (g 2 : ℝ) * (q : ℝ) = 0 := by
      have hsimp : ((q : ℝ) / u) * u = (q : ℝ) := div_mul_cancel₀ (q : ℝ) hu_ne
      calc
        (g 1 : ℝ) * u ^ 2 + (g 0 : ℝ) * u + (g 2 : ℝ) * (q : ℝ)
            = ((g 0 : ℝ) + (g 1 : ℝ) * u) * u + (g 2 : ℝ) * (((q : ℝ) / u) * u) := by
                rw [hsimp]; ring
        _ = ((g 0 : ℝ) + (g 1 : ℝ) * u + (g 2 : ℝ) * ((q : ℝ) / u)) * u := by ring
        _ = 0 := by rw [hsum, zero_mul]
    let P : ℚ[X] :=
      Polynomial.C (g 1) * Polynomial.X ^ 2 +
      Polynomial.C (g 0) * Polynomial.X +
      Polynomial.C (g 2 * q)
    have hP_eval : Polynomial.aeval u P = 0 := by
      dsimp [P]
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
      exact hquad
    have hP_zero : P = 0 := by
      by_contra hne
      exact hu ⟨P, hne, hP_eval⟩
    have hc_two : g 1 = 0 := by
      have h := congrArg (fun p : ℚ[X] => p.coeff 2) hP_zero
      simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X] using h
    have hc_one : g 0 = 0 := by
      have h := congrArg (fun p : ℚ[X] => p.coeff 1) hP_zero
      simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X] using h
    have hc_zero : g 2 * q = 0 := by
      have h := congrArg (fun p : ℚ[X] => p.coeff 0) hP_zero
      simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X] using h
    have hg_two : g 2 = 0 := (mul_eq_zero.mp hc_zero).resolve_right hq
    intro i
    fin_cases i
    · exact hc_one
    · exact hc_two
    · exact hg_two
  have huv_add : Transcendental ℚ (u + v) := by
    intro hadd_alg
    let S := algebraicClosure ℚ ℝ
    have hmem : u + v ∈ S := (mem_algebraicClosure_iff_isAlgebraic _).mpr hadd_alg
    have hq_mem : (q : ℝ) ∈ S := (mem_algebraicClosure_iff_isAlgebraic _).mpr hq_alg
    let P : Polynomial S :=
      Polynomial.X ^ 2 - Polynomial.C ⟨u + v, hmem⟩ * Polynomial.X +
        Polynomial.C ⟨(q : ℝ), hq_mem⟩
    have hP_ne : P ≠ 0 := by
      intro hP
      have hc : P.coeff 2 = 0 := by rw [hP]; simp
      have hcalc : P.coeff 2 = 1 := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        simp
      rw [hcalc] at hc
      exact one_ne_zero hc
    have hP_eval : Polynomial.aeval u P = 0 := by
      dsimp [P]
      simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      change u ^ 2 - (u + v) * u + (q : ℝ) = 0
      have hprod : v * u = (q : ℝ) := div_mul_cancel₀ (q : ℝ) hu_ne
      linarith
    have hu_alg_S : IsAlgebraic S u := ⟨P, hP_ne, hP_eval⟩
    exact hu (hu_alg_S.restrictScalars ℚ)
  have huv_sub : Transcendental ℚ (u - v) := by
    intro hsub_alg
    let S := algebraicClosure ℚ ℝ
    have hmem : u - v ∈ S := (mem_algebraicClosure_iff_isAlgebraic _).mpr hsub_alg
    have hq_mem : (q : ℝ) ∈ S := (mem_algebraicClosure_iff_isAlgebraic _).mpr hq_alg
    let P : Polynomial S :=
      Polynomial.X ^ 2 - Polynomial.C ⟨u - v, hmem⟩ * Polynomial.X -
        Polynomial.C ⟨(q : ℝ), hq_mem⟩
    have hP_ne : P ≠ 0 := by
      intro hP
      have hc : P.coeff 2 = 0 := by rw [hP]; simp
      have hcalc : P.coeff 2 = 1 := by
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        simp
      rw [hcalc] at hc
      exact one_ne_zero hc
    have hP_eval : Polynomial.aeval u P = 0 := by
      dsimp [P]
      simp only [map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      change u ^ 2 - (u - v) * u - (q : ℝ) = 0
      have hprod : v * u = (q : ℝ) := div_mul_cancel₀ (q : ℝ) hu_ne
      linarith
    have hu_alg_S : IsAlgebraic S u := ⟨P, hP_ne, hP_eval⟩
    exact hu (hu_alg_S.restrictScalars ℚ)
  have huv_div : Transcendental ℚ (u / v) := by
    intro hdiv_alg
    have hprod_sq : (u / v) * (q : ℝ) = u ^ 2 := by
      dsimp [u, v]
      field_simp [hu_ne, Rat.cast_ne_zero.mpr hq]
    have hu_sq_alg : IsAlgebraic ℚ (u ^ 2) := by
      rw [← hprod_sq]
      exact isAlgebraic_mul hdiv_alg hq_alg
    let S := algebraicClosure ℚ ℝ
    have hmem : u ^ 2 ∈ S := (mem_algebraicClosure_iff_isAlgebraic _).mpr hu_sq_alg
    let P : Polynomial S := Polynomial.X ^ 2 - Polynomial.C ⟨u ^ 2, hmem⟩
    have hP_ne : P ≠ 0 := by
      intro hP
      have hc : P.coeff 2 = 0 := by rw [hP]; simp
      have hcalc : P.coeff 2 = 1 := by
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        simp
      rw [hcalc] at hc
      exact one_ne_zero hc
    have hP_eval : Polynomial.aeval u P = 0 := by
      dsimp [P]
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change u ^ 2 - u ^ 2 = 0
      ring
    have hu_alg_S : IsAlgebraic S u := ⟨P, hP_ne, hP_eval⟩
    exact hu (hu_alg_S.restrictScalars ℚ)
  have hadjoin :
      Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range ![u, v])) = 1 := by
    let S_uv : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range ![u, v])
    let S_inv : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({u, u⁻¹} : Set ℝ)
    have hle : S_uv ≤ S_inv := by
      dsimp [S_uv]
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Algebra.subset_adjoin (by simp)
      · change (q : ℝ) / u ∈ S_inv
        rw [div_eq_mul_inv]
        exact S_inv.mul_mem (S_inv.algebraMap_mem q) (Algebra.subset_adjoin (by simp))
    have hu_in_uv : u ∈ S_uv := Algebra.subset_adjoin ⟨0, rfl⟩
    have hlow : (1 : Cardinal) ≤ Algebra.trdeg ℚ S_uv := by
      let g : Unit → S_uv := fun _ => ⟨u, hu_in_uv⟩
      have hg : AlgebraicIndependent ℚ g := by
        rw [← AlgHom.algebraicIndependent_iff S_uv.val Subtype.val_injective]
        exact algebraicIndependent_unique_type_iff.mpr hu
      simpa using hg.cardinalMk_le_trdeg
    have hhigh_inv : Algebra.trdeg ℚ S_inv ≤ 1 := by
      let u_sub : Set S_inv := {⟨u, Algebra.subset_adjoin (by simp)⟩}
      let Asub : Subalgebra ℚ S_inv := Algebra.adjoin ℚ u_sub
      have hmem_alg : ∀ (x : ℝ) (hx : x ∈ S_inv), IsAlgebraic Asub (⟨x, hx⟩ : S_inv) := by
        intro x hx
        induction hx using Algebra.adjoin_induction with
        | mem y hy =>
            rcases hy with rfl | rfl
            · let uA : Asub := ⟨⟨u, Algebra.subset_adjoin (by simp)⟩,
                Algebra.subset_adjoin (Set.mem_singleton _)⟩
              exact isAlgebraic_algebraMap uA
            · let uA : Asub := ⟨⟨u, Algebra.subset_adjoin (by simp)⟩,
                Algebra.subset_adjoin (Set.mem_singleton _)⟩
              have huA_ne : uA ≠ 0 := by
                intro h
                exact hu_ne (congrArg (fun s : Asub => (s.1 : ℝ)) h)
              refine ⟨Polynomial.C uA * Polynomial.X - 1, ?_, ?_⟩
              · intro hP
                have hc : (Polynomial.C uA * Polynomial.X - 1 : Polynomial Asub).coeff 1 = 0 := by
                  rw [hP]; simp
                simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                  mul_one, Polynomial.coeff_one, one_ne_zero, ↓reduceIte, sub_zero] at hc
                exact huA_ne hc
              · apply Subtype.ext
                simp only [map_sub, map_mul, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
                  Subalgebra.coe_sub, Subalgebra.coe_mul, OneMemClass.coe_one]
                change u * u⁻¹ - 1 = 0
                rw [mul_inv_cancel₀ hu_ne, sub_self]
        | algebraMap r =>
            have hcast :
                (⟨algebraMap ℚ ℝ r, S_inv.algebraMap_mem r⟩ : S_inv) =
                algebraMap Asub S_inv (algebraMap ℚ Asub r) := by
              ext; rfl
            rw [hcast]
            exact isAlgebraic_algebraMap (algebraMap ℚ Asub r)
        | add y w _ _ ihy ihw => exact ihy.add ihw
        | mul y w _ _ ihy ihw => exact ihy.mul ihw
      have : Algebra.IsAlgebraic (↥(Algebra.adjoin ℚ u_sub)) S_inv :=
        ⟨fun z => hmem_alg z.1 z.2⟩
      calc
        Algebra.trdeg ℚ S_inv ≤ #u_sub :=
          Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ u_sub
        _ = 1 := by simp [u_sub]
    have hhigh : Algebra.trdeg ℚ S_uv ≤ 1 :=
      (trdeg_le_of_injective (Subalgebra.inclusion hle) (Subalgebra.inclusion_injective hle)).trans
        hhigh_inv
    exact le_antisymm hhigh hlow
  have hmul_eq : u * v = (q : ℝ) := mul_div_cancel₀ (q : ℝ) hu_ne
  have hnot_irr : ¬ Irrational (u * v) := by
    rw [hmul_eq]
    exact Rat.not_irrational q
  exact ⟨u, v, hu, hv, hlin, huv_add, huv_sub, huv_div, hadjoin, hmul_eq, hnot_irr⟩

/-! ## Method Barrier II: Hermite–Lindemann / Baker Locus Separation & Sheared Exponential Model -/

/-- The **Baker Logarithm Locus** `{z ∈ ℂ | IsAlgebraic ℚ (Complex.exp z)}` of complex numbers whose
exponential is algebraic over `ℚ`. -/
def bakerLogarithmLocus : Set ℂ :=
  {z : ℂ | IsAlgebraic ℚ (Complex.exp z)}

/-- The **Hermite–Lindemann Exponential Locus** `{exp(α) | α ∈ ℚ̄ \ {0}}` of exponentials of
nonzero algebraic numbers. -/
def algebraicExponentialLocus : Set ℂ :=
  {w : ℂ | ∃ α : ℂ, α ≠ 0 ∧ IsAlgebraic ℚ α ∧ w = Complex.exp α}

/-- Unconditional consequence of `hermite_lindemann_complex`: the Baker logarithm locus intersects
`ℚ̄` solely at `{0}`. -/
theorem bakerLogarithmLocus_inter_algebraic_eq_singleton_zero :
    bakerLogarithmLocus ∩ {z : ℂ | IsAlgebraic ℚ z} = {(0 : ℂ)} := by
  ext z
  simp only [bakerLogarithmLocus, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hexp_alg, hz_alg⟩
    by_contra hz_ne
    exact hermite_lindemann_complex z hz_alg hz_ne hexp_alg
  · rintro rfl
    refine ⟨?_, isAlgebraic_zero⟩
    rw [Complex.exp_zero]
    simpa using (isAlgebraic_algebraMap (1 : ℚ) : IsAlgebraic ℚ ((1 : ℚ) : ℂ))

/-- Unconditional consequence of `hermite_lindemann_complex`: the Hermite–Lindemann exponential
locus is strictly disjoint from `ℚ̄`. -/
theorem algebraicExponentialLocus_disjoint_algebraic :
    Disjoint algebraicExponentialLocus {w : ℂ | IsAlgebraic ℚ w} := by
  rw [Set.disjoint_iff]
  rintro w ⟨⟨α, hα_ne, hα_alg, rfl⟩, hw_alg⟩
  exact hermite_lindemann_complex α hα_alg hα_ne hw_alg

/-- **Type-Mismatch Locus Separation of `(1, e)` and `(i · π, -1)`**:
- `1 ∈ ℚ̄ \ bakerLogarithmLocus` and `e = exp(1) ∈ algebraicExponentialLocus`, whereas
- `i · π ∈ bakerLogarithmLocus \ ℚ̄` and `exp(i · π) = -1 ∉ algebraicExponentialLocus`. -/
theorem euler_and_pi_exponential_locus_separation :
    (1 : ℂ) ∈ {z : ℂ | IsAlgebraic ℚ z} \ bakerLogarithmLocus ∧
    Complex.exp 1 ∈ algebraicExponentialLocus ∧
    Complex.I * (Real.pi : ℂ) ∈ bakerLogarithmLocus \ {z : ℂ | IsAlgebraic ℚ z} ∧
    Complex.exp (Complex.I * (Real.pi : ℂ)) ∉ algebraicExponentialLocus := by
  have hone_alg : IsAlgebraic ℚ (1 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (1 : ℚ) : IsAlgebraic ℚ ((1 : ℚ) : ℂ))
  have hone_not_baker : (1 : ℂ) ∉ bakerLogarithmLocus :=
    transcendental_complex_exp_one
  have hexp_one_mem : Complex.exp 1 ∈ algebraicExponentialLocus :=
    ⟨1, one_ne_zero, hone_alg, rfl⟩
  have hipi_baker : Complex.I * (Real.pi : ℂ) ∈ bakerLogarithmLocus := by
    change IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi : ℂ)))
    rw [mul_comm, Complex.exp_pi_mul_I]
    simpa using (isAlgebraic_algebraMap (-1 : ℚ) : IsAlgebraic ℚ ((-1 : ℚ) : ℂ))
  have hipi_not_alg : ¬ IsAlgebraic ℚ (Complex.I * (Real.pi : ℂ)) := by
    intro halg
    have hpi_alg : IsAlgebraic ℚ (Real.pi : ℂ) := by
      have heq : (Real.pi : ℂ) = (-Complex.I) * (Complex.I * (Real.pi : ℂ)) := by
        calc
          (Real.pi : ℂ) = -(Complex.I ^ 2) * (Real.pi : ℂ) := by rw [Complex.I_sq]; ring
          _ = (-Complex.I) * (Complex.I * (Real.pi : ℂ)) := by ring
      rw [heq]
      exact isAlgebraic_mul (isAlgebraic_neg isAlgebraic_complex_I) halg
    exact transcendental_complex_pi hpi_alg
  have hexp_ipi_not_locus : Complex.exp (Complex.I * (Real.pi : ℂ)) ∉ algebraicExponentialLocus := by
    intro hmem
    have hneg_one_alg : IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi : ℂ))) := hipi_baker
    exact Set.disjoint_left.mp algebraicExponentialLocus_disjoint_algebraic hmem hneg_one_alg
  exact ⟨⟨hone_alg, hone_not_baker⟩, hexp_one_mem, ⟨hipi_baker, hipi_not_alg⟩, hexp_ipi_not_locus⟩

/-- The sheared complex exponential homomorphism `E_ϖ(z) = exp(re(z) + i · im(z) · (π / ϖ))`,
which preserves `E_ϖ(1) = e` while rescaling the imaginary half-period from `π` to `ϖ`. -/
def shearedExponentialHom (ϖ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z.re : ℂ) + Complex.I * ((z.im * (Real.pi / ϖ) : ℝ) : ℂ))

@[simp]
theorem shearedExponentialHom_zero (ϖ : ℝ) :
    shearedExponentialHom ϖ 0 = 1 := by
  simp [shearedExponentialHom]

theorem shearedExponentialHom_add (ϖ : ℝ) (z w : ℂ) :
    shearedExponentialHom ϖ (z + w) =
    shearedExponentialHom ϖ z * shearedExponentialHom ϖ w := by
  unfold shearedExponentialHom
  rw [← Complex.exp_add]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem shearedExponentialHom_ne_zero (ϖ : ℝ) (z : ℂ) :
    shearedExponentialHom ϖ z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Helper: for every rational `b ∈ ℚ`, `exp(b · (i · π))` is a root of unity and therefore
algebraic over `ℚ`. -/
private lemma isAlgebraic_exp_rat_mul_I_pi (b : ℚ) :
    IsAlgebraic ℚ (Complex.exp ((b : ℂ) * (Complex.I * (Real.pi : ℂ)))) := by
  let ζ : ℂ := Complex.exp ((b : ℂ) * (Complex.I * (Real.pi : ℂ)))
  let k : ℕ := 2 * b.den
  have hk_pos : 0 < k := Nat.mul_pos (by decide) b.pos
  have hpow : ζ ^ k = 1 := by
    dsimp [ζ, k]
    rw [← Complex.exp_nat_mul]
    have hexp :
        ((2 * b.den : ℕ) : ℂ) * ((b : ℂ) * (Complex.I * (Real.pi : ℂ))) =
        (b.num : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hrat : (b : ℂ) * (b.den : ℂ) = (b.num : ℂ) := by
        exact_mod_cast b.mul_den_eq_num
      push_cast
      calc
        (2 : ℂ) * (b.den : ℂ) * ((b : ℂ) * (Complex.I * (Real.pi : ℂ)))
            = ((b : ℂ) * (b.den : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
        _ = (b.num : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by rw [hrat]
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I b.num
  refine ⟨Polynomial.X ^ k - 1, ?_, ?_⟩
  · intro hP
    have hc : (Polynomial.X ^ k - 1 : ℚ[X]).coeff 0 = 0 := by rw [hP]; simp
    have hk_ne : 0 ≠ k := hk_pos.ne
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      hk_ne, ↓reduceIte] at hc
    norm_num at hc
  · simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
    change ζ ^ k - 1 = 0
    rw [hpow, sub_self]

/-- **Method Barrier II (Sheared Exponential Homomorphism Witness on `span_ℚ {1, i · ϖ}`)**:
For every rational `q ∈ ℚ` with `Real.exp 1 < (q : ℝ)`, setting `ϖ := (q : ℝ) - Real.exp 1 > 0`
and replacing `Complex.exp` by `E := shearedExponentialHom ϖ` yields a global homomorphism
`E : ℂ → ℂ` satisfying `E 0 = 1`, `E (z + w) = E z * E w`, `E z ≠ 0`, `E 1 = e`, `E (i · ϖ) = -1`,
`ℚ`-linear independence of `(1, i · ϖ)`, and the rank-one Hermite–Lindemann / root-of-unity
trichotomy restricted to nonzero points `a + b · (i · ϖ)` (`a, b ∈ ℚ`), while `ϖ + e = q ∈ ℚ` is
rational and `Algebra.trdeg ℚ ℚ[1, i · ϖ, E 1, E (i · ϖ)] = 1 < 2` (this modifies `Complex.exp`
and `π`, checks the rank-one property only on that rational span, and addresses the sum only). -/
theorem rank_one_schanuel_exponential_model_barrier
    (q : ℚ) (hq_gt : Real.exp 1 < (q : ℝ)) :
    let ϖ : ℝ := (q : ℝ) - Real.exp 1
    let E : ℂ → ℂ := shearedExponentialHom ϖ
    0 < ϖ ∧
    Transcendental ℚ ϖ ∧
    E 0 = 1 ∧
    (∀ z w : ℂ, E (z + w) = E z * E w) ∧
    (∀ z : ℂ, E z ≠ 0) ∧
    E 1 = Complex.exp 1 ∧
    E (Complex.I * (ϖ : ℂ)) = -1 ∧
    LinearIndependent ℚ ![(1 : ℂ), Complex.I * (ϖ : ℂ)] ∧
    (∀ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) →
      let z : ℂ := (a : ℂ) + (b : ℂ) * (Complex.I * (ϖ : ℂ))
      z ≠ 0 ∧
      (Transcendental ℚ z ∨ Transcendental ℚ (E z)) ∧
      (a = 0 → IsAlgebraic ℚ (E z)) ∧
      (a ≠ 0 → b ≠ 0 → Transcendental ℚ z ∧ Transcendental ℚ (E z))) ∧
    ϖ + Real.exp 1 = (q : ℝ) ∧
    ¬ Irrational (ϖ + Real.exp 1) ∧
    Algebra.trdeg ℚ
      (Algebra.adjoin ℚ ({(1 : ℂ), Complex.I * (ϖ : ℂ), E 1, E (Complex.I * (ϖ : ℂ))} : Set ℂ)) = 1 := by
  intro ϖ E
  have hϖ_pos : 0 < ϖ := sub_pos.mpr hq_gt
  have hϖ_ne : ϖ ≠ 0 := hϖ_pos.ne'
  have hq_alg : IsAlgebraic ℚ (q : ℝ) := isAlgebraic_algebraMap q
  have hϖ_tr : Transcendental ℚ ϖ := by
    intro hϖ_alg
    have heq : Real.exp 1 = (q : ℝ) - ϖ := by dsimp [ϖ]; ring
    have he_tr : Transcendental ℚ (Real.exp 1) := transcendental_eulerNumber
    rw [heq] at he_tr
    exact he_tr (isAlgebraic_sub hq_alg hϖ_alg)
  have hϖ_tr_complex : Transcendental ℚ (ϖ : ℂ) :=
    (transcendental_complex_ofReal_iff ϖ).mpr hϖ_tr
  have hE_one : E 1 = Complex.exp 1 := by
    dsimp [E, shearedExponentialHom]
    simp
  have hE_ipi : E (Complex.I * (ϖ : ℂ)) = -1 := by
    dsimp [E, shearedExponentialHom]
    have hre : (Complex.I * (ϖ : ℂ)).re = 0 := by simp
    have him : (Complex.I * (ϖ : ℂ)).im = ϖ := by simp
    rw [hre, him, mul_div_cancel₀ Real.pi hϖ_ne]
    simp [mul_comm Complex.I, Complex.exp_pi_mul_I]
  have hlin : LinearIndependent ℚ ![(1 : ℂ), Complex.I * (ϖ : ℂ)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) + (g 1 : ℂ) * (Complex.I * (ϖ : ℂ)) = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
    have him : (g 1 : ℝ) * ϖ = 0 := by
      have h := congrArg Complex.im hsum
      simpa [Complex.add_im, Complex.mul_im] using h
    have hg_one_real : (g 1 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hϖ_ne
    have hg_one : g 1 = 0 := by exact_mod_cast hg_one_real
    have hg_zero : g 0 = 0 := by
      rw [hg_one] at hsum
      simp at hsum
      exact_mod_cast hsum
    intro i
    fin_cases i
    · exact hg_zero
    · exact hg_one
  have hlattice :
      ∀ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) →
        let z : ℂ := (a : ℂ) + (b : ℂ) * (Complex.I * (ϖ : ℂ))
        z ≠ 0 ∧
        (Transcendental ℚ z ∨ Transcendental ℚ (E z)) ∧
        (a = 0 → IsAlgebraic ℚ (E z)) ∧
        (a ≠ 0 → b ≠ 0 → Transcendental ℚ z ∧ Transcendental ℚ (E z)) := by
    intro a b hab
    dsimp only
    set z : ℂ := (a : ℂ) + (b : ℂ) * (Complex.I * (ϖ : ℂ))
    have hz_ne : z ≠ 0 := by
      intro hz
      have hcomb : a • ![(1 : ℂ), Complex.I * (ϖ : ℂ)] 0 +
          b • ![(1 : ℂ), Complex.I * (ϖ : ℂ)] 1 = 0 := by
        simpa [z, Algebra.smul_def] using hz
      have hfn := Fintype.linearIndependent_iff.mp hlin ![a, b]
        (by simpa [Fin.sum_univ_two] using hcomb)
      rcases hab with ha | hb
      · exact ha (hfn 0)
      · exact hb (hfn 1)
    have hEz_formula :
        E z = Complex.exp (a : ℂ) * Complex.exp ((b : ℂ) * (Complex.I * (Real.pi : ℂ))) := by
      change shearedExponentialHom ϖ z = _
      unfold shearedExponentialHom
      have hre : z.re = (a : ℝ) := by
        simp [z, Complex.ratCast_re, Complex.ratCast_im]
      have him : z.im = (b : ℝ) * ϖ := by
        simp [z, Complex.ratCast_re, Complex.ratCast_im]
      rw [hre, him]
      have hmul : ((b : ℝ) * ϖ) * (Real.pi / ϖ) = (b : ℝ) * Real.pi := by
        calc
          ((b : ℝ) * ϖ) * (Real.pi / ϖ) = (b : ℝ) * (ϖ * (Real.pi / ϖ)) := by ring
          _ = (b : ℝ) * Real.pi := by rw [mul_div_cancel₀ Real.pi hϖ_ne]
      rw [hmul, Complex.exp_add]
      congr 1
      · congr 1
        push_cast
        ring
    have hz_tr_of_b : b ≠ 0 → Transcendental ℚ z := by
      intro hb hz_alg
      have ha_alg : IsAlgebraic ℚ (a : ℂ) := isAlgebraic_algebraMap a
      have hb_inv_alg : IsAlgebraic ℚ ((b : ℂ)⁻¹) :=
        isAlgebraic_inv (isAlgebraic_algebraMap b)
      have hb_ne : (b : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hb
      have hϖ_eq : (ϖ : ℂ) = (-Complex.I) * ((b : ℂ)⁻¹ * (z - (a : ℂ))) := by
        have hsub : z - (a : ℂ) = (b : ℂ) * (Complex.I * (ϖ : ℂ)) := by dsimp [z]; ring
        rw [hsub, ← mul_assoc ((b : ℂ)⁻¹), inv_mul_cancel₀ hb_ne, one_mul]
        calc
          (ϖ : ℂ) = -(Complex.I ^ 2) * (ϖ : ℂ) := by rw [Complex.I_sq]; ring
          _ = (-Complex.I) * (Complex.I * (ϖ : ℂ)) := by ring
      apply hϖ_tr_complex
      rw [hϖ_eq]
      exact isAlgebraic_mul (isAlgebraic_neg isAlgebraic_complex_I)
        (isAlgebraic_mul hb_inv_alg (isAlgebraic_sub hz_alg ha_alg))
    have hEz_tr_of_a : a ≠ 0 → Transcendental ℚ (E z) := by
      intro ha hEz_alg
      have hzeta_alg : IsAlgebraic ℚ (Complex.exp ((b : ℂ) * (Complex.I * (Real.pi : ℂ)))) :=
        isAlgebraic_exp_rat_mul_I_pi b
      have hzeta_ne : Complex.exp ((b : ℂ) * (Complex.I * (Real.pi : ℂ))) ≠ 0 :=
        Complex.exp_ne_zero _
      have hexp_a_eq :
          Complex.exp (a : ℂ) =
          E z * (Complex.exp ((b : ℂ) * (Complex.I * (Real.pi : ℂ))))⁻¹ := by
        rw [hEz_formula, mul_inv_cancel_right₀ hzeta_ne]
      have hexp_a_tr : Transcendental ℚ (Complex.exp (a : ℂ)) :=
        hermite_lindemann_complex (a : ℂ) (isAlgebraic_algebraMap a) (Rat.cast_ne_zero.mpr ha)
      rw [hexp_a_eq] at hexp_a_tr
      exact hexp_a_tr (isAlgebraic_mul hEz_alg (isAlgebraic_inv hzeta_alg))
    refine ⟨hz_ne, ?_, ?_, ?_⟩
    · rcases hab with ha | hb
      · exact Or.inr (hEz_tr_of_a ha)
      · exact Or.inl (hz_tr_of_b hb)
    · intro ha0
      rw [hEz_formula, ha0, Rat.cast_zero, Complex.exp_zero, one_mul]
      exact isAlgebraic_exp_rat_mul_I_pi b
    · intro ha hb
      exact ⟨hz_tr_of_b hb, hEz_tr_of_a ha⟩
  have hsum_eq : ϖ + Real.exp 1 = (q : ℝ) := by dsimp [ϖ]; ring
  have hnot_irr : ¬ Irrational (ϖ + Real.exp 1) := by
    rw [hsum_eq]
    exact Rat.not_irrational q
  have htrdeg :
      Algebra.trdeg ℚ
        (Algebra.adjoin ℚ
          ({(1 : ℂ), Complex.I * (ϖ : ℂ), E 1, E (Complex.I * (ϖ : ℂ))} : Set ℂ)) = 1 := by
    rw [hE_one, hE_ipi]
    let S_mod : Subalgebra ℚ ℂ :=
      Algebra.adjoin ℚ ({(1 : ℂ), Complex.I * (ϖ : ℂ), Complex.exp 1, (-1 : ℂ)} : Set ℂ)
    let S_e : Subalgebra ℚ ℂ := Algebra.adjoin ℚ ({Complex.exp 1} : Set ℂ)
    let T_mod : Subalgebra ℚ ℂ := Algebra.adjoin ℚ ({Complex.exp 1, Complex.I} : Set ℂ)
    have hSe_le_T : S_e ≤ T_mod :=
      Algebra.adjoin_mono (by intro x hx; simp at hx; simp [hx])
    have hT_gauss_Se : T_mod ≤ gaussianSpanSubalgebra S_e := by
      dsimp [T_mod]
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · exact mem_gaussianSpanSubalgebra_of_mem (Algebra.subset_adjoin (Set.mem_singleton _))
      · exact complex_I_mem_gaussianSpanSubalgebra S_e
    have hSmod_le_T : S_mod ≤ T_mod := by
      dsimp [S_mod]
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact T_mod.one_mem
      · have hϖ_mem : (ϖ : ℂ) ∈ T_mod := by
          have hcast : (ϖ : ℂ) = (q : ℂ) - Complex.exp 1 := by
            dsimp [ϖ]
            rw [Complex.ofReal_sub, Complex.ofReal_ratCast, Complex.ofReal_exp, Complex.ofReal_one]
          rw [hcast]
          exact T_mod.sub_mem (T_mod.algebraMap_mem q) (Algebra.subset_adjoin (by simp))
        exact T_mod.mul_mem (Algebra.subset_adjoin (by simp)) hϖ_mem
      · exact Algebra.subset_adjoin (by simp)
      · exact T_mod.neg_mem T_mod.one_mem
    have hSe_le_Smod : S_e ≤ S_mod := by
      dsimp [S_e]
      rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact Algebra.subset_adjoin (by simp)
    have htr_Se : Algebra.trdeg ℚ S_e = 1 :=
      trdeg_singleton_transcendental_eq_one transcendental_complex_exp_one
    have htr_T : Algebra.trdeg ℚ T_mod = 1 := by
      rw [← trdeg_eq_of_le_gaussianSpanSubalgebra hSe_le_T hT_gauss_Se, htr_Se]
    have hlow : (1 : Cardinal) ≤ Algebra.trdeg ℚ S_mod := by
      rw [← htr_Se]
      exact trdeg_le_of_injective (Subalgebra.inclusion hSe_le_Smod)
        (Subalgebra.inclusion_injective hSe_le_Smod)
    have hhigh : Algebra.trdeg ℚ S_mod ≤ 1 := by
      rw [← htr_T]
      exact trdeg_le_of_injective (Subalgebra.inclusion hSmod_le_T)
        (Subalgebra.inclusion_injective hSmod_le_T)
    exact le_antisymm hhigh hlow
  exact ⟨hϖ_pos, hϖ_tr, shearedExponentialHom_zero ϖ, shearedExponentialHom_add ϖ,
    shearedExponentialHom_ne_zero ϖ, hE_one, hE_ipi, hlin, hlattice, hsum_eq, hnot_irr, htrdeg⟩

end TruthMines.PiPlusEAndHermiteLindemann

end
