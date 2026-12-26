module

public import TruthMines.Results.MerikoskiVirtanenProductCoefficients.SpectatorExposure
public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrdersCounterexample
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Parameter Perturbation Transfer from Additive `(E_m)` to Multiplicative `(F'_m)`

Combines:
1. Hahn–Banach extraction of a strict complex linear separator `η ∈ ℂ` from the merged additive
   counterexample (`TruthMines.Results.MerikoskiVirtanenFourthCoefficient.allHigherFixedOrdersFail`) in order `m + 1`.
2. Stage 1 (`exists_common_delta`) fixing a single `δ > 0` that strictly excludes all
   class-breaking permutations at `t = 0`.
3. Stage 2 (`exists_lifted_strict_counterexample`) choosing `h ∈ ℂ` with `h^m = η` and a single
   small `ρ > 0` (with `δ` held fixed) so that `t = ρ h` simultaneously preserves all
   class-breaking strict inequalities by continuity and recovers the strict additive separation on
   all class-preserving permutations via `elemCoeff_blockLift_smul`.
4. Reindexing from `(Fin 4 ⊕ Fin (k + 1)) ⊕ (Fin 2 × Fin (m - 1))` to `Fin (3m - 1)`.
-/

@[expose] public section

namespace TruthMines.Results.MerikoskiVirtanenProductCoefficients

open Matrix Polynomial Filter Topology
open scoped BigOperators

/-! ## Coefficientwise continuity of polynomial and characteristic-polynomial curves -/

private def CoeffCont (p : ℝ → ℂ[X]) : Prop :=
  ∀ d : ℕ, Continuous (fun ρ => (p ρ).coeff d)

private theorem coeffCont_const (q : ℂ[X]) : CoeffCont (fun _ => q) :=
  fun _ => continuous_const

private theorem coeffCont_C {g : ℝ → ℂ} (hg : Continuous g) :
    CoeffCont (fun ρ => C (g ρ)) := by
  intro d
  by_cases hd : d = 0
  · subst hd
    simpa [coeff_C_zero] using hg
  · have hzero : (fun ρ => (C (g ρ)).coeff d) = fun _ => 0 := by
      funext ρ
      exact coeff_C_of_ne_zero hd
    rw [hzero]
    exact continuous_const

private theorem CoeffCont.add {p q : ℝ → ℂ[X]} (hp : CoeffCont p) (hq : CoeffCont q) :
    CoeffCont (fun ρ => p ρ + q ρ) := by
  intro d
  have hrew : (fun ρ => (p ρ + q ρ).coeff d) = fun ρ => (p ρ).coeff d + (q ρ).coeff d :=
    funext fun ρ => coeff_add (p ρ) (q ρ) d
  rw [hrew]
  exact (hp d).add (hq d)

private theorem CoeffCont.sub {p q : ℝ → ℂ[X]} (hp : CoeffCont p) (hq : CoeffCont q) :
    CoeffCont (fun ρ => p ρ - q ρ) := by
  intro d
  have hrew : (fun ρ => (p ρ - q ρ).coeff d) = fun ρ => (p ρ).coeff d - (q ρ).coeff d :=
    funext fun ρ => coeff_sub (p ρ) (q ρ) d
  rw [hrew]
  exact (hp d).sub (hq d)

private theorem CoeffCont.zsmul {p : ℝ → ℂ[X]} (n : ℤ) (hp : CoeffCont p) :
    CoeffCont (fun ρ => n • p ρ) := by
  intro d
  have hrew : (fun ρ => (n • p ρ).coeff d) = fun ρ => (n : ℂ) * (p ρ).coeff d := by
    funext ρ
    rw [coeff_smul, zsmul_eq_mul]
  rw [hrew]
  exact continuous_const.mul (hp d)

private theorem CoeffCont.mul {p q : ℝ → ℂ[X]} (hp : CoeffCont p) (hq : CoeffCont q) :
    CoeffCont (fun ρ => p ρ * q ρ) := by
  intro d
  have hrew : (fun ρ => (p ρ * q ρ).coeff d) =
      fun ρ => ∑ ab ∈ Finset.antidiagonal d, (p ρ).coeff ab.1 * (q ρ).coeff ab.2 := by
    funext ρ
    exact Polynomial.coeff_mul (p ρ) (q ρ) d
  rw [hrew]
  exact continuous_finsetSum _ fun ab _ => (hp ab.1).mul (hq ab.2)

private theorem coeffCont_finset_prod {α : Type*} [DecidableEq α] (s : Finset α)
    (F : α → ℝ → ℂ[X]) (hF : ∀ a ∈ s, CoeffCont (F a)) :
    CoeffCont (fun ρ => ∏ a ∈ s, F a ρ) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using coeffCont_const 1
  | @insert a s ha ih =>
    have hmul := (hF a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))
    simpa [Finset.prod_insert ha] using hmul

private theorem coeffCont_finset_sum {α : Type*} [DecidableEq α] (s : Finset α)
    (F : α → ℝ → ℂ[X]) (hF : ∀ a ∈ s, CoeffCont (F a)) :
    CoeffCont (fun ρ => ∑ a ∈ s, F a ρ) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using coeffCont_const 0
  | @insert a s ha ih =>
    have hadd := (hF a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using hadd

/-- Entrywise continuity of a complex matrix curve implies continuity of `elemCoeff m`. -/
theorem continuous_elemCoeff_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (M : ℝ → Matrix ι ι ℂ)
    (hM : ∀ i j : ι, Continuous (fun ρ => M ρ i j)) :
    Continuous (fun ρ => elemCoeff m (M ρ)) := by
  have hentry : ∀ i j : ι, CoeffCont (fun ρ => Matrix.charmatrix (-M ρ) i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hrew : (fun ρ => Matrix.charmatrix (-M ρ) i i) =
          fun ρ => X - C (-M ρ i i) := by
        funext ρ
        simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal]
      rw [hrew]
      exact (coeffCont_const X).sub (coeffCont_C (hM i i).neg)
    · have hrew : (fun ρ => Matrix.charmatrix (-M ρ) i j) =
          fun ρ => (0 : ℂ[X]) - C (-M ρ i j) := by
        funext ρ
        simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal, hij]
      rw [hrew]
      exact (coeffCont_const 0).sub (coeffCont_C (hM i j).neg)
  have hchar : CoeffCont (fun ρ => (-M ρ).charpoly) := by
    have hrew : (fun ρ => (-M ρ).charpoly) =
        fun ρ => ∑ σ : Equiv.Perm ι,
          Equiv.Perm.sign σ • ∏ i : ι, Matrix.charmatrix (-M ρ) (σ i) i := by
      funext ρ
      rw [Matrix.charpoly, Matrix.det_apply]
    rw [hrew]
    refine coeffCont_finset_sum Finset.univ _ fun σ _ => ?_
    refine CoeffCont.zsmul (Equiv.Perm.sign σ) ?_
    exact coeffCont_finset_prod Finset.univ _ fun i _ => hentry (σ i) i
  exact hchar (Fintype.card ι - m)

/-- Continuity of `esymm m` along continuous entry curves. -/
theorem continuous_esymm_of_entries {ι : Type*} [Fintype ι]
    (m : ℕ) (g : ι → ℝ → ℂ) (hg : ∀ i : ι, Continuous (g i)) :
    Continuous (fun ρ => esymm m (fun i => g i ρ)) := by
  unfold esymm
  exact continuous_finsetSum _ fun s _ =>
    continuous_finsetProd _ fun i _ => hg i

/-! ## Strict complex linear separator from the merged additive counterexample -/

/-- Index type `Fin 4 ⊕ Fin (k + 1)` of cardinality `m + 1` for `m = k + 4`. -/
abbrev AddCore (k : ℕ) := Fin 4 ⊕ Fin (k + 1)

theorem card_addCore (k : ℕ) : Fintype.card (AddCore k) = (k + 4) + 1 := by
  simp [AddCore, Fintype.card_sum]
  omega

/-- Extracts an explicit strict complex multiplier `η ∈ ℂ` and real threshold `w` separating
the physical additive `(k + 4)`-th elementary coefficient from all `(k + 5)!` matched vertices. -/
theorem exists_strict_additive_separator (k : ℕ) :
    ∃ (a₀ b₀ : AddCore k → ℂ) (U₀ : Matrix.unitaryGroup (AddCore k) ℂ) (η : ℂ) (w : ℝ),
      (∀ π : Equiv.Perm (AddCore k),
        (η * elemCoeff (k + 4) (Matrix.diagonal fun c => a₀ c + b₀ (π c))).re < w) ∧
      w < (η * elemCoeff (k + 4)
        (Matrix.diagonal a₀ +
          (U₀ : Matrix (AddCore k) (AddCore k) ℂ) * Matrix.diagonal b₀ *
            star (U₀ : Matrix (AddCore k) (AddCore k) ℂ))).re := by
  have hfail := TruthMines.Results.MerikoskiVirtanenFourthCoefficient.allHigherFixedOrdersFail k
  unfold TruthMines.Results.MerikoskiVirtanenFourthCoefficient.NearLastConjecture at hfail
  push Not at hfail
  rcases hfail with ⟨a₀, b₀, U₀, hnot_mem⟩
  have hnear_eq : ∀ M : Matrix (AddCore k) (AddCore k) ℂ,
      TruthMines.Results.MerikoskiVirtanenFourthCoefficient.nearLast M = elemCoeff (k + 4) M := by
    intro M
    unfold TruthMines.Results.MerikoskiVirtanenFourthCoefficient.nearLast elemCoeff
    rw [card_addCore]
    congr 1
    omega
  simp_rw [hnear_eq] at hnot_mem
  let v_phys : ℂ := elemCoeff (k + 4)
    (Matrix.diagonal a₀ +
      (U₀ : Matrix (AddCore k) (AddCore k) ℂ) * Matrix.diagonal b₀ *
        star (U₀ : Matrix (AddCore k) (AddCore k) ℂ))
  let S : Set ℂ := Set.range fun π : Equiv.Perm (AddCore k) =>
    elemCoeff (k + 4) (Matrix.diagonal fun c => a₀ c + b₀ (π c))
  have hK_closed : IsClosed (convexHull ℝ S) :=
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
  obtain ⟨L, u, hL_phys, hL_hull⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hK_closed hnot_mem
  let η : ℂ := ⟨-L 1, L Complex.I⟩
  have hη_eval : ∀ z : ℂ, (η * z).re = -L z := by
    intro z
    have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      simp [Complex.real_smul]
    have hLz : L z = z.re * L 1 + z.im * L Complex.I := by
      conv_lhs => rw [← hz]
      rw [map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
    simp only [Complex.mul_re, η]
    linarith
  refine ⟨a₀, b₀, U₀, η, -u, ?_, ?_⟩
  · intro π
    have hmem : elemCoeff (k + 4) (Matrix.diagonal fun c => a₀ c + b₀ (π c)) ∈ convexHull ℝ S :=
      subset_convexHull ℝ S ⟨π, rfl⟩
    have hu := hL_hull _ hmem
    rw [hη_eval]
    linarith
  · change -u < (η * v_phys).re
    rw [hη_eval]
    linarith

/-! ## Lifted normal factors, physical block decomposition, and class-preserving matchings -/

/-- Lifted diagonal entries of the first normal factor on `Core ⊕ (Fin 2 × Fin (m - 1))`. -/
def liftA {Core : Type*} {m_sub : ℕ} (a₀ : Core → ℂ)
    (f : Core ⊕ (Fin 2 × Fin m_sub) → ℂ) (δ : ℝ) (t : ℂ) :
    Core ⊕ (Fin 2 × Fin m_sub) → ℂ
  | Sum.inl c => 1 + t * a₀ c
  | Sum.inr p => spectFactorA f δ (Sum.inr p)

/-- Lifted diagonal entries of the second normal factor on `Core ⊕ (Fin 2 × Fin (m - 1))`. -/
noncomputable def liftB {Core : Type*} {m_sub : ℕ} (b₀ : Core → ℂ)
    (x f : Core ⊕ (Fin 2 × Fin m_sub) → ℂ) (δ : ℝ) (t : ℂ) :
    Core ⊕ (Fin 2 × Fin m_sub) → ℂ
  | Sum.inl c => 1 + t * b₀ c
  | Sum.inr p => spectFactorB x f δ (Sum.inr p)

/-- Block-diagonal unitary matrix `U₀ ⊕ I` on `Core ⊕ Spect`. -/
def liftUMat {Core Spect : Type*} [DecidableEq Spect]
    (U₀ : Matrix Core Core ℂ) : Matrix (Core ⊕ Spect) (Core ⊕ Spect) ℂ :=
  Matrix.fromBlocks U₀ 0 0 1

theorem liftUMat_mem_unitary {Core Spect : Type*} [Fintype Core] [DecidableEq Core]
    [Fintype Spect] [DecidableEq Spect] (U₀ : Matrix.unitaryGroup Core ℂ) :
    liftUMat (Spect := Spect) (U₀ : Matrix Core Core ℂ) ∈
      Matrix.unitaryGroup (Core ⊕ Spect) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU₀ : (U₀ : Matrix Core Core ℂ) * star (U₀ : Matrix Core Core ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U₀.2
  have hstar : star (liftUMat (Spect := Spect) (U₀ : Matrix Core Core ℂ)) =
      Matrix.fromBlocks (star (U₀ : Matrix Core Core ℂ)) 0 0 1 := by
    ext (i | p) (j | q) <;> simp [liftUMat, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
  rw [hstar]
  unfold liftUMat
  rw [Matrix.fromBlocks_multiply]
  simp [hU₀, Matrix.fromBlocks_one]

/-- Block-diagonal decomposition of the physical product `diag(liftA) * (U * diag(liftB) * U*)`:
spectator `δ`-factors cancel identically for every `(t, δ)` with nonzero denominators. -/
theorem physProduct_eq_blockLift {Core : Type*} [Fintype Core] [DecidableEq Core]
    {m : ℕ} (a₀ b₀ : Core → ℂ) (U₀ : Matrix.unitaryGroup Core ℂ)
    (δ : ℝ) (t : ℂ)
    (hden : ∀ i : Core ⊕ (Fin 2 × Fin (m - 1)),
      spectFactorA (fun j => classLabel m (baseRoot Core m j)) δ i ≠ 0) :
    let x := baseRoot Core m
    let f := fun j => classLabel m (x j)
    let U := liftUMat (Spect := Fin 2 × Fin (m - 1)) (U₀ : Matrix Core Core ℂ)
    let A₀ := Matrix.diagonal a₀
    let B₀ := (U₀ : Matrix Core Core ℂ) * Matrix.diagonal b₀ *
      star (U₀ : Matrix Core Core ℂ)
    Matrix.diagonal (liftA a₀ f δ t) * (U * Matrix.diagonal (liftB b₀ x f δ t) * star U) =
      Matrix.fromBlocks (1 + t • (A₀ + B₀ + t • (A₀ * B₀))) 0 0
        (Matrix.diagonal (spectVec m)) := by
  intro x f U A₀ B₀
  have hU₀ : (U₀ : Matrix Core Core ℂ) * star (U₀ : Matrix Core Core ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U₀.2
  have hstarU : star U =
      Matrix.fromBlocks (star (U₀ : Matrix Core Core ℂ)) 0 0 1 := by
    ext (i | p) (j | q) <;> simp [U, liftUMat, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
  have hdiagA : Matrix.diagonal (liftA a₀ f δ t) =
      Matrix.fromBlocks (1 + t • A₀) 0 0
        (Matrix.diagonal fun p => spectFactorA f δ (Sum.inr p)) := by
    ext (i | p) (j | q)
    · by_cases hij : i = j <;> simp [liftA, A₀, Matrix.diagonal, hij]
    · simp [Matrix.diagonal]
    · simp [Matrix.diagonal]
    · by_cases hpq : p = q <;> simp [liftA, Matrix.diagonal, hpq]
  have hdiagB : Matrix.diagonal (liftB b₀ x f δ t) =
      Matrix.fromBlocks (1 + t • Matrix.diagonal b₀) 0 0
        (Matrix.diagonal fun p => spectFactorB x f δ (Sum.inr p)) := by
    ext (i | p) (j | q)
    · by_cases hij : i = j <;> simp [liftB, Matrix.diagonal, hij]
    · simp [Matrix.diagonal]
    · simp [Matrix.diagonal]
    · by_cases hpq : p = q <;> simp [liftB, Matrix.diagonal, hpq]
  have hconjB : U * Matrix.diagonal (liftB b₀ x f δ t) * star U =
      Matrix.fromBlocks (1 + t • B₀) 0 0
        (Matrix.diagonal fun p => spectFactorB x f δ (Sum.inr p)) := by
    rw [hdiagB, hstarU]
    dsimp only [U, liftUMat]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    congr 1
    calc
      (U₀ : Matrix Core Core ℂ) * (1 + t • Matrix.diagonal b₀) *
          star (U₀ : Matrix Core Core ℂ)
          = (U₀ : Matrix Core Core ℂ) * star (U₀ : Matrix Core Core ℂ) +
              t • ((U₀ : Matrix Core Core ℂ) * Matrix.diagonal b₀ *
                star (U₀ : Matrix Core Core ℂ)) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 + t • B₀ := by rw [hU₀]
  rw [hdiagA, hconjB, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_add]
    abel
  · rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    have hnz : spectFactorA f δ (Sum.inr p) ≠ 0 := hden (Sum.inr p)
    unfold spectFactorB
    change spectFactorA f δ (Sum.inr p) * (spectVec m p / spectFactorA f δ (Sum.inr p)) =
      spectVec m p
    exact mul_div_cancel₀ (spectVec m p) hnz

private theorem exists_core_image {Core : Type*} {m : ℕ} (hm : 2 ≤ m)
    (σ : Equiv.Perm (Core ⊕ (Fin 2 × Fin (m - 1))))
    (hpres : ∀ i, baseRoot Core m i = baseRoot Core m (σ i)) (c : Core) :
    ∃ c' : Core, σ (Sum.inl c) = Sum.inl c' := by
  cases h : σ (Sum.inl c) with
  | inl c' => exact ⟨c', rfl⟩
  | inr p =>
    have hx := hpres (Sum.inl c)
    rw [h] at hx
    exact False.elim (spectRoot_ne_one hm p.2 hx.symm)

private theorem exists_core_preimage {Core : Type*} {m : ℕ} (hm : 2 ≤ m)
    (σ : Equiv.Perm (Core ⊕ (Fin 2 × Fin (m - 1))))
    (hpres : ∀ i, baseRoot Core m i = baseRoot Core m (σ i)) (c : Core) :
    ∃ c' : Core, σ.symm (Sum.inl c) = Sum.inl c' := by
  cases h : σ.symm (Sum.inl c) with
  | inl c' => exact ⟨c', rfl⟩
  | inr p =>
    have hx := hpres (σ.symm (Sum.inl c))
    rw [Equiv.apply_symm_apply, h] at hx
    exact False.elim (spectRoot_ne_one hm p.2 hx)

private noncomputable def coreRestriction {Core : Type*} {m : ℕ} (hm : 2 ≤ m)
    (σ : Equiv.Perm (Core ⊕ (Fin 2 × Fin (m - 1))))
    (hpres : ∀ i, baseRoot Core m i = baseRoot Core m (σ i)) :
    Equiv.Perm Core where
  toFun c := (exists_core_image hm σ hpres c).choose
  invFun c := (exists_core_preimage hm σ hpres c).choose
  left_inv c := Sum.inl.inj (β := Fin 2 × Fin (m - 1)) <| by
    rw [← (exists_core_preimage hm σ hpres _).choose_spec,
      ← (exists_core_image hm σ hpres c).choose_spec, Equiv.symm_apply_apply]
  right_inv c := Sum.inl.inj (β := Fin 2 × Fin (m - 1)) <| by
    rw [← (exists_core_image hm σ hpres _).choose_spec,
      ← (exists_core_preimage hm σ hpres c).choose_spec, Equiv.apply_symm_apply]

private theorem coreRestriction_spec {Core : Type*} {m : ℕ} (hm : 2 ≤ m)
    (σ : Equiv.Perm (Core ⊕ (Fin 2 × Fin (m - 1))))
    (hpres : ∀ i, baseRoot Core m i = baseRoot Core m (σ i)) (c : Core) :
    σ (Sum.inl c) = Sum.inl (coreRestriction hm σ hpres c) :=
  (exists_core_image hm σ hpres c).choose_spec

/-- Every root-class preserving permutation restricts to a permutation of `Core` and cancels all
spectator `δ`-factors identically, yielding the diagonal `(m + 1)`-core extraction. -/
private theorem esymm_matched_of_preserves {Core : Type*} [Fintype Core] [DecidableEq Core]
    {m : ℕ} (hm : 2 ≤ m) (hCore : Fintype.card Core = m + 1)
    (a₀ b₀ : Core → ℂ) (δ : ℝ) (t : ℂ)
    (hden : ∀ i : Core ⊕ (Fin 2 × Fin (m - 1)),
      spectFactorA (fun j => classLabel m (baseRoot Core m j)) δ i ≠ 0)
    (σ : Equiv.Perm (Core ⊕ (Fin 2 × Fin (m - 1))))
    (hpres : ∀ i, baseRoot Core m i = baseRoot Core m (σ i)) :
    let x := baseRoot Core m
    let f := fun j => classLabel m (x j)
    let π := coreRestriction hm σ hpres
    esymm m (fun i => liftA a₀ f δ t i * liftB b₀ x f δ t (σ i)) =
      t ^ m * elemCoeff m (Matrix.diagonal fun c =>
        a₀ c + b₀ (π c) + t * (a₀ c * b₀ (π c))) - 2 * (-1 : ℂ) ^ m := by
  intro x f π
  let Idx := Core ⊕ (Fin 2 × Fin (m - 1))
  have hm_le : m ≤ Fintype.card Idx := by
    simp [Idx, Fintype.card_sum, Fintype.card_prod, hCore]
    omega
  rw [← elemCoeff_diagonal_eq_esymm hm_le]
  have hdiag_eq :
      Matrix.diagonal (fun i : Idx => liftA a₀ f δ t i * liftB b₀ x f δ t (σ i)) =
        Matrix.fromBlocks
          (1 + t • Matrix.diagonal (fun c => a₀ c + b₀ (π c) + t * (a₀ c * b₀ (π c))))
          0 0 (Matrix.diagonal (spectVec m)) := by
    ext (i | p) (j | q)
    · by_cases hij : i = j
      · subst hij
        have hπ : σ (Sum.inl i) = Sum.inl (π i) := coreRestriction_spec hm σ hpres i
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq, hπ, liftA, liftB,
          Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
        ring
      · have hij' : (Sum.inl i : Idx) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
        simp [Matrix.fromBlocks_apply₁₁, Matrix.diagonal, hij, hij']
    · simp [Matrix.diagonal]
    · simp [Matrix.diagonal]
    · by_cases hpq : p = q
      · subst hpq
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq]
        have hσp : ∃ r : Fin 2 × Fin (m - 1), σ (Sum.inr p) = Sum.inr r := by
          cases hcase : σ (Sum.inr p) with
          | inl c =>
            have hx_eq := hpres (Sum.inr p)
            rw [hcase] at hx_eq
            exact False.elim (spectRoot_ne_one hm p.2 hx_eq)
          | inr r => exact ⟨r, rfl⟩
        rcases hσp with ⟨r, hr⟩
        have hxr : x (Sum.inr r) = x (Sum.inr p) := by
          change baseRoot Core m (Sum.inr r) = baseRoot Core m (Sum.inr p)
          rw [← hr, ← hpres (Sum.inr p)]
        have hfr : f (Sum.inr r) = f (Sum.inr p) := by
          dsimp only [f]
          rw [hxr]
        rw [hr]
        dsimp only [liftA, liftB, spectFactorB]
        rw [hxr, hfr]
        exact mul_div_cancel₀ (spectVec m p) (hden (Sum.inr p))
      · have hpq' : (Sum.inr p : Idx) ≠ Sum.inr q := fun h => hpq (Sum.inr.inj h)
        simp [Matrix.fromBlocks_apply₂₂, Matrix.diagonal, hpq, hpq']
  rw [hdiag_eq]
  exact elemCoeff_blockLift_smul hm hCore t
    (Matrix.diagonal fun c => a₀ c + b₀ (π c) + t * (a₀ c * b₀ (π c)))

/-! ## Stage 2: Common `ρ > 0` with `δ` fixed, and reindexing to `Fin (3m - 1)` -/

/-- For every `k : ℕ` (`m = k + 4`), there exist `a, b` and unitary `U` on
`AddCore k ⊕ (Fin 2 × Fin (m - 1))` whose physical product `elemCoeff m` has strictly larger real
part than `esymm m (fun i => a i * b (σ i))` for every permutation `σ` simultaneously. -/
theorem exists_lifted_strict_counterexample (k : ℕ) :
    let m := k + 4
    let Idx := AddCore k ⊕ (Fin 2 × Fin (m - 1))
    ∃ (a b : Idx → ℂ) (U : Matrix.unitaryGroup Idx ℂ),
      ∀ σ : Equiv.Perm Idx,
        (esymm m (fun i => a i * b (σ i))).re <
          (elemCoeff m (Matrix.diagonal a *
            ((U : Matrix Idx Idx ℂ) * Matrix.diagonal b *
              star (U : Matrix Idx Idx ℂ)))).re := by
  intro m Idx
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hCore : Fintype.card (AddCore k) = m + 1 := card_addCore k
  let x : Idx → ℂ := baseRoot (AddCore k) m
  let f : Idx → ℂ := fun i => classLabel m (x i)
  -- Stage 1: choose one fixed δ > 0 separating all class-breaking permutations at t = 0.
  obtain ⟨δ, _hδ_pos, hden, hbreak0⟩ := exists_common_delta hm hCore
  -- Additive input: extract strict complex linear separator η and w in order m + 1.
  obtain ⟨a₀, b₀, U₀, η, w, hadd_vert, hadd_phys⟩ := exists_strict_additive_separator k
  -- Choose h ∈ ℂ with h^m = η.
  obtain ⟨h, hhm⟩ := IsAlgClosed.exists_pow_nat_eq η hm_pos
  let U : Matrix.unitaryGroup Idx ℂ :=
    ⟨liftUMat (Spect := Fin 2 × Fin (m - 1)) (U₀ : Matrix (AddCore k) (AddCore k) ℂ),
      liftUMat_mem_unitary U₀⟩
  let A₀ : Matrix (AddCore k) (AddCore k) ℂ := Matrix.diagonal a₀
  let B₀ : Matrix (AddCore k) (AddCore k) ℂ :=
    (U₀ : Matrix (AddCore k) (AddCore k) ℂ) * Matrix.diagonal b₀ *
      star (U₀ : Matrix (AddCore k) (AddCore k) ℂ)
  let physVal : ℝ → ℂ := fun ρ =>
    elemCoeff m (Matrix.diagonal (liftA a₀ f δ ((ρ : ℂ) * h)) *
      ((U : Matrix Idx Idx ℂ) * Matrix.diagonal (liftB b₀ x f δ ((ρ : ℂ) * h)) *
        star (U : Matrix Idx Idx ℂ)))
  let Y_phys : ℝ → Matrix (AddCore k) (AddCore k) ℂ :=
    fun ρ => A₀ + B₀ + ((ρ : ℂ) * h) • (A₀ * B₀)
  have hphys_eq : ∀ ρ : ℝ,
      physVal ρ = (((ρ : ℂ) * h) ^ m) * elemCoeff m (Y_phys ρ) - 2 * (-1 : ℂ) ^ m := by
    intro ρ
    dsimp only [physVal, U, Y_phys]
    rw [physProduct_eq_blockLift a₀ b₀ U₀ δ ((ρ : ℂ) * h) hden]
    exact elemCoeff_blockLift_smul hm hCore ((ρ : ℂ) * h) (Y_phys ρ)
  have hY_phys_cont : Continuous (fun ρ : ℝ => elemCoeff m (Y_phys ρ)) := by
    refine continuous_elemCoeff_of_entries m Y_phys fun i j => ?_
    dsimp only [Y_phys]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.add
      ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
  have hphys_cont : Continuous physVal := by
    have hrew : physVal = fun ρ : ℝ =>
        (((ρ : ℂ) * h) ^ m) * elemCoeff m (Y_phys ρ) - 2 * (-1 : ℂ) ^ m :=
      funext hphys_eq
    rw [hrew]
    exact (((Complex.continuous_ofReal.mul continuous_const).pow m).mul hY_phys_cont).sub
      continuous_const
  have hbase_esymm : esymm m x = -2 * (-1 : ℂ) ^ m := by
    have hm_le : m ≤ Fintype.card Idx := by
      simp [Idx, Fintype.card_sum, Fintype.card_prod, hCore]
      omega
    rw [← elemCoeff_diagonal_eq_esymm hm_le]
    have hdiag_x : Matrix.diagonal x =
        Matrix.fromBlocks (1 + (0 : Matrix (AddCore k) (AddCore k) ℂ)) 0 0
          (Matrix.diagonal (spectVec m)) := by
      ext (i | p) (j | q)
      · by_cases hij : i = j
        · subst hij; simp [x, baseRoot, Matrix.diagonal]
        · have hij' : (Sum.inl i : Idx) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
          simp [Matrix.fromBlocks_apply₁₁, Matrix.diagonal, hij, hij']
      · simp [Matrix.diagonal]
      · simp [Matrix.diagonal]
      · by_cases hpq : p = q
        · subst hpq; simp [x, baseRoot, Matrix.diagonal]
        · have hpq' : (Sum.inr p : Idx) ≠ Sum.inr q := fun h => hpq (Sum.inr.inj h)
          simp [Matrix.fromBlocks_apply₂₂, Matrix.diagonal, hpq, hpq']
    rw [hdiag_x, elemCoeff_blockLift hm hCore 0]
    have h0 : elemCoeff m (0 : Matrix (AddCore k) (AddCore k) ℂ) = 0 := by
      have hsm := elemCoeff_smul (ι := AddCore k) (m := m) (by omega) (by omega) 0 0
      simpa [zero_pow hm_pos.ne'] using hsm
    rw [h0]
    ring
  have hphys0 : physVal 0 = esymm m x := by
    rw [hphys_eq 0, hbase_esymm]
    simp [zero_pow hm_pos.ne']
  -- Stage 2: with δ fixed, find one common ρ > 0 working for EVERY permutation σ : Perm Idx.
  have hall_σ : ∀ᶠ (ρ : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      ∀ σ : Equiv.Perm Idx,
        (esymm m (fun i =>
          liftA a₀ f δ ((ρ : ℂ) * h) i * liftB b₀ x f δ ((ρ : ℂ) * h) (σ i))).re <
          (physVal ρ).re := by
    rw [Filter.eventually_all]
    intro σ
    by_cases hmove : ∃ i : Idx, x i ≠ x (σ i)
    · -- Class-breaking permutation: strict Stage-1 gap at ρ = 0 persists by continuity.
      let matchVal : ℝ → ℂ := fun ρ =>
        esymm m (fun i =>
          liftA a₀ f δ ((ρ : ℂ) * h) i * liftB b₀ x f δ ((ρ : ℂ) * h) (σ i))
      have hmatch_cont : Continuous matchVal := by
        refine continuous_esymm_of_entries m
          (fun i ρ => liftA a₀ f δ ((ρ : ℂ) * h) i * liftB b₀ x f δ ((ρ : ℂ) * h) (σ i))
          fun i => ?_
        have hA : Continuous (fun ρ : ℝ => liftA a₀ f δ ((ρ : ℂ) * h) i) := by
          cases i with
          | inl c =>
            dsimp [liftA]
            exact continuous_const.add
              ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
          | inr p =>
            dsimp [liftA]
            exact continuous_const
        have hB : Continuous (fun ρ : ℝ => liftB b₀ x f δ ((ρ : ℂ) * h) (σ i)) := by
          cases σ i with
          | inl c =>
            dsimp [liftB]
            exact continuous_const.add
              ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
          | inr p =>
            dsimp [liftB]
            exact continuous_const
        exact hA.mul hB
      have hmatch0 : matchVal 0 =
          esymm m (fun i => spectFactorA f δ i * spectFactorB x f δ (σ i)) := by
        dsimp only [matchVal]
        congr 1
        funext i
        have hA0 : liftA a₀ f δ ((0 : ℂ) * h) i = spectFactorA f δ i := by
          cases i with
          | inl c => simp [liftA, spectFactorA, f, x, baseRoot, classLabel_one hm]
          | inr p => rfl
        have hB0 : liftB b₀ x f δ ((0 : ℂ) * h) (σ i) = spectFactorB x f δ (σ i) := by
          cases hσ : σ i with
          | inl c => simp [liftB, spectFactorB, f, x, baseRoot, classLabel_one hm]
          | inr p => rfl
        rw [Complex.ofReal_zero, hA0, hB0]
      have hstrict0 : (matchVal 0).re < (physVal 0).re := by
        rw [hmatch0, hphys0]
        exact hbreak0 σ hmove
      have hdiff_cont : Continuous (fun ρ : ℝ => (physVal ρ).re - (matchVal ρ).re) :=
        (Complex.continuous_re.comp hphys_cont).sub (Complex.continuous_re.comp hmatch_cont)
      have hpos0 : 0 < (physVal 0).re - (matchVal 0).re := sub_pos.mpr hstrict0
      have hev : ∀ᶠ (ρ : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
          0 < (physVal ρ).re - (matchVal ρ).re :=
        (hdiff_cont.continuousAt.eventually (lt_mem_nhds hpos0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev] with ρ hρ
      exact sub_pos.mp hρ
    · -- Class-preserving permutation: δ cancels identically and ρ^m η recovers additive gap.
      push Not at hmove
      let π : Equiv.Perm (AddCore k) := coreRestriction hm σ hmove
      let Y_diag : ℝ → Matrix (AddCore k) (AddCore k) ℂ :=
        fun ρ => Matrix.diagonal fun c => a₀ c + b₀ (π c) + ((ρ : ℂ) * h) * (a₀ c * b₀ (π c))
      have hmatch_eq : ∀ ρ : ℝ,
          esymm m (fun i =>
            liftA a₀ f δ ((ρ : ℂ) * h) i * liftB b₀ x f δ ((ρ : ℂ) * h) (σ i)) =
            (((ρ : ℂ) * h) ^ m) * elemCoeff m (Y_diag ρ) - 2 * (-1 : ℂ) ^ m :=
        fun ρ => esymm_matched_of_preserves hm hCore a₀ b₀ δ ((ρ : ℂ) * h) hden σ hmove
      have hY_diag_cont : Continuous (fun ρ : ℝ => elemCoeff m (Y_diag ρ)) := by
        refine continuous_elemCoeff_of_entries m Y_diag fun i j => ?_
        by_cases hij : i = j
        · subst hij
          simp only [Y_diag, Matrix.diagonal_apply_eq]
          exact continuous_const.add
            ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
        · simp only [Y_diag, Matrix.diagonal_apply_ne _ hij]
          exact continuous_const
      let Δ : ℝ → ℝ := fun ρ =>
        (η * elemCoeff m (Y_phys ρ)).re - (η * elemCoeff m (Y_diag ρ)).re
      have hΔ_cont : Continuous Δ :=
        (Complex.continuous_re.comp (continuous_const.mul hY_phys_cont)).sub
          (Complex.continuous_re.comp (continuous_const.mul hY_diag_cont))
      have hΔ0_pos : 0 < Δ 0 := by
        dsimp only [Δ]
        have hYp0 : Y_phys 0 = A₀ + B₀ := by
          dsimp [Y_phys]
          simp
        have hYd0 : Y_diag 0 = Matrix.diagonal (fun c => a₀ c + b₀ (π c)) := by
          ext i j
          by_cases hij : i = j <;> simp [Y_diag, Matrix.diagonal, hij]
        rw [hYp0, hYd0]
        have h1 := hadd_vert π
        have h2 := hadd_phys
        dsimp only [m, A₀, B₀] at h1 h2 ⊢
        linarith
      have hev : ∀ᶠ (ρ : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), 0 < Δ ρ :=
        (hΔ_cont.continuousAt.eventually (lt_mem_nhds hΔ0_pos)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev, self_mem_nhdsWithin] with ρ hρ_Δ hρ_pos
      have hρ_pos' : 0 < ρ := hρ_pos
      rw [hmatch_eq ρ, hphys_eq ρ]
      have hpow_ρh : ((ρ : ℂ) * h) ^ m = ((ρ ^ m : ℝ) : ℂ) * η := by
        rw [mul_pow, hhm, Complex.ofReal_pow]
      have hdiff_re :
          ((((ρ : ℂ) * h) ^ m * elemCoeff m (Y_phys ρ) - 2 * (-1 : ℂ) ^ m).re) -
            ((((ρ : ℂ) * h) ^ m * elemCoeff m (Y_diag ρ) - 2 * (-1 : ℂ) ^ m).re) =
            ρ ^ m * Δ ρ := by
        rw [hpow_ρh]
        simp only [Complex.sub_re, mul_assoc, Complex.re_ofReal_mul, Δ]
        ring
      have hprod_pos : 0 < ρ ^ m * Δ ρ := mul_pos (pow_pos hρ_pos' m) hρ_Δ
      linarith
  have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨ρ, hρ_all⟩ := hall_σ.exists
  exact ⟨liftA a₀ f δ ((ρ : ℂ) * h), liftB b₀ x f δ ((ρ : ℂ) * h), U, hρ_all⟩

/-- Refutation of `ProductCoefficientConjecture m (3 * m - 1)` for every `m ≥ 4`. -/
theorem not_productCoefficientConjecture (m : ℕ) (hm : 4 ≤ m) :
    ¬ ProductCoefficientConjecture m (3 * m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 4 := ⟨m - 4, by omega⟩
  obtain ⟨a_idx, b_idx, U_idx, hstrict⟩ := exists_lifted_strict_counterexample k
  let Idx := AddCore k ⊕ (Fin 2 × Fin ((k + 4) - 1))
  let n := 3 * (k + 4) - 1
  have hcard : Fintype.card Idx = Fintype.card (Fin n) := by
    simp [Idx, n, Fintype.card_sum, Fintype.card_prod]
    omega
  let e : Idx ≃ Fin n := Fintype.equivOfCardEq hcard
  let a : Fin n → ℂ := fun j => a_idx (e.symm j)
  let b : Fin n → ℂ := fun j => b_idx (e.symm j)
  let U_mat : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.reindex e e (U_idx : Matrix Idx Idx ℂ)
  have hstar_reindex : star U_mat = Matrix.reindex e e (star (U_idx : Matrix Idx Idx ℂ)) := by
    ext i j
    rfl
  have hmul_re : ∀ P Q : Matrix Idx Idx ℂ,
      Matrix.reindex e e P * Matrix.reindex e e Q = Matrix.reindex e e (P * Q) := by
    intro P Q
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact Equiv.sum_comp e.symm fun r => P (e.symm i) r * Q r (e.symm j)
  have hU_mem : U_mat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, hstar_reindex]
    dsimp only [U_mat]
    rw [hmul_re, Matrix.mem_unitaryGroup_iff.mp U_idx.2]
    ext i j
    simp [Matrix.one_apply]
  let U : Matrix.unitaryGroup (Fin n) ℂ := ⟨U_mat, hU_mem⟩
  intro hconj
  have hmem := hconj a b U
  have hphys_reindex :
      Matrix.diagonal a *
        ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal b *
          star (U : Matrix (Fin n) (Fin n) ℂ)) =
        Matrix.reindex e e
          (Matrix.diagonal a_idx *
            ((U_idx : Matrix Idx Idx ℂ) * Matrix.diagonal b_idx *
              star (U_idx : Matrix Idx Idx ℂ))) := by
    have hda : Matrix.diagonal a = Matrix.reindex e e (Matrix.diagonal a_idx) := by
      ext i j
      simp [a, Matrix.diagonal]
    have hdb : Matrix.diagonal b = Matrix.reindex e e (Matrix.diagonal b_idx) := by
      ext i j
      simp [b, Matrix.diagonal]
    change Matrix.diagonal a * (U_mat * Matrix.diagonal b * star U_mat) = _
    rw [hda, hdb, hstar_reindex]
    dsimp only [U_mat]
    rw [hmul_re, hmul_re, hmul_re]
  have hphys_coeff :
      elemCoeff (k + 4) (Matrix.diagonal a *
        ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal b *
          star (U : Matrix (Fin n) (Fin n) ℂ))) =
        elemCoeff (k + 4) (Matrix.diagonal a_idx *
          ((U_idx : Matrix Idx Idx ℂ) * Matrix.diagonal b_idx *
            star (U_idx : Matrix Idx Idx ℂ))) := by
    rw [hphys_reindex, elemCoeff_reindex]
  have hall_fin : ∀ τ : Equiv.Perm (Fin n),
      (esymm (k + 4) (fun j => a j * b (τ j))).re <
        (elemCoeff (k + 4) (Matrix.diagonal a *
          ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal b *
            star (U : Matrix (Fin n) (Fin n) ℂ)))).re := by
    intro τ
    let σ : Equiv.Perm Idx := e.trans (τ.trans e.symm)
    have hmatch_eq : esymm (k + 4) (fun j => a j * b (τ j)) =
        esymm (k + 4) (fun i => a_idx i * b_idx (σ i)) := by
      have hfn : (fun j => a j * b (τ j)) =
          fun j => (fun i => a_idx i * b_idx (σ i)) (e.symm j) := by
        funext j
        simp [a, b, σ]
      rw [hfn]
      exact esymm_comp_equiv e.symm (k + 4) (fun i => a_idx i * b_idx (σ i))
    rw [hmatch_eq, hphys_coeff]
    exact hstrict σ
  let hne_univ : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    ⟨1, Finset.mem_univ 1⟩
  let M : ℝ := Finset.univ.sup' hne_univ fun τ => (esymm (k + 4) (fun j => a j * b (τ j))).re
  have hsub : Set.range (fun τ : Equiv.Perm (Fin n) =>
      esymm (k + 4) (fun j => a j * b (τ j))) ⊆ {z : ℂ | Complex.reLm z ≤ M} := by
    rintro _ ⟨τ, rfl⟩
    exact Finset.le_sup' (f := fun τ => (esymm (k + 4) (fun j => a j * b (τ j))).re)
      (Finset.mem_univ τ)
  have hhull := convexHull_min hsub (convex_halfSpace_le Complex.reLm.isLinear M) hmem
  have hM_lt : M < (elemCoeff (k + 4) (Matrix.diagonal a *
      ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal b *
        star (U : Matrix (Fin n) (Fin n) ℂ)))).re :=
    (Finset.sup'_lt_iff hne_univ).mpr fun τ _ => hall_fin τ
  change (elemCoeff (k + 4) _).re ≤ M at hhull
  exact (not_le_of_gt hM_lt) hhull

end TruthMines.Results.MerikoskiVirtanenProductCoefficients
