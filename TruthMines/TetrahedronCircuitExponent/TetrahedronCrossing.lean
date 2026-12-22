import TruthMines.TetrahedronCircuitExponent.Circuit
import TruthMines.Core.Complexity.ArithmeticCircuit.Accumulation
import TruthMines.Core.NumberTheory.Transcendence.Shared.SpectralBooks.Extraction
import TruthMines.Core.NumberTheory.Transcendence.Shared.SpectralBooks.Energy
import TruthMines.TetrahedronCircuitExponent.RectangularMatMul

/-!
# Shifted Fermionic Crossing and the Unit-Tetrahedron Arithmetic Circuit Exponent

This module proves that over **every** field `K`, for every integer `n ≥ 1`, the unit-weight
tetrahedron graph tensor `GT_n(K₄)` (`tetrahedronTensor K n`) has asymptotic division-free
arithmetic circuit size at most
`n ^ (3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2))`,
and hence uniformly for every integer base `n ≥ 2` its base-`n` circuit exponent satisfies
`tetrahedronCircuitExponent K n ≤ 3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2) ≈ 3.9559184846`.

This improves the best known upper bound `4 - 23 / 120000 ≈ 3.99980833` of Wang, Cao, Li, and Gao
(`arXiv:2611.37796v1`, Nov 27, 2026, Proposition 38 & §9.2) and Huanyi Zhou (`arXiv:2611.38525v3`,
Dec 7, 2026, eq. (39) & Table 4), enlarging the saving below `4` from `23 / 120000 ≈ 0.00019167`
to `≈ 0.04408152` (nearly `230×`, `≈ 229.99×`).
-/

set_option autoImplicit false

namespace TruthMines.TetrahedronCircuitExponent

open TruthMines.Core.Complexity.DivisionFree

open scoped BigOperators Classical
open Filter Topology
open TruthMines.Core.NumberTheory.Transcendence.Shared.SpectralBooks

/-! ## Unit-weight tetrahedron graph tensor and circuit exponent -/

/-- Local leg alphabet of vertex `i : Fin 4` in `GT_n(K₄)`: an edge color in `Fin n` on each
incident edge `{i, j}` (`j ≠ i`). -/
abbrev TetLeg (n : ℕ) (i : Fin 4) : Type := {j : Fin 4 // j ≠ i} → Fin n

/-- Unit-weight tetrahedron graph tensor `GT_n(K₄)` over `K` (Wang–Cao–Li–Gao `arXiv:2611.37796v1`,
Definition 2 & Proposition 38; Zhou `arXiv:2611.38525v3`, Definition 6.1 & eq. (39)). -/
def tetrahedronTensor (K : Type) [CommSemiring K] (n : ℕ) :
    (∀ i : Fin 4, TetLeg n i) → K :=
  fun a => if ∀ (i j : Fin 4) (h : j ≠ i), a i ⟨j, h⟩ = a j ⟨i, h.symm⟩ then 1 else 0

/-- Exact closed-form upper bound `3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2) ≈ 3.9559184846`
on the unit-tetrahedron division-free arithmetic circuit exponent. -/
noncomputable def tetrahedronExponentBound : ℝ :=
  3 / 2 - Real.sqrt 2 + 3 / 2 * Real.sqrt (1 + 4 * Real.sqrt 2)

/-- Base-`n` division-free arithmetic circuit exponent of `GT_n(K₄)` (`n ≥ 2`):
`log_n (asymptoticCircuitSize (tetrahedronTensor K n))`. -/
noncomputable def tetrahedronCircuitExponent (K : Type) [CommRing K] (n : ℕ) : ℝ :=
  Real.logb n (asymptoticCircuitSize (tetrahedronTensor K n))

lemma tetrahedronExponentBound_pos : 0 < tetrahedronExponentBound := by
  unfold tetrahedronExponentBound
  have h1 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    norm_num
  have h2 : 0 < Real.sqrt (1 + 4 * Real.sqrt 2) :=
    Real.sqrt_pos.mpr (by positivity)
  linarith

/-! ## Kronecker-power scale invariance `GT_n(K₄)^{⊗ M} ≅ GT_{n^M}(K₄)` -/

theorem circuitSize_kroneckerPower_tetrahedronTensor (K : Type) [CommRing K] (n M : ℕ) :
    circuitSize (kroneckerPower (tetrahedronTensor K n) M) =
      circuitSize (tetrahedronTensor K (n ^ M)) := by
  let φ : (Fin M → Fin n) ≃ Fin (n ^ M) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
  let eLeg (i : Fin 4) : (Fin M → TetLeg n i) ≃ TetLeg (n ^ M) i :=
    { toFun := fun b j => φ (fun l => b l j)
      invFun := fun c l j => φ.symm (c j) l
      left_inv := fun b => by
        funext l j
        change φ.symm (φ (fun l' => b l' j)) l = b l j
        rw [φ.symm_apply_apply]
      right_inv := fun c => by
        funext j
        exact φ.apply_symm_apply (c j) }
  let eVar : (Σ i : Fin 4, (Fin M → TetLeg n i)) ≃ (Σ i : Fin 4, TetLeg (n ^ M) i) :=
    Equiv.sigmaCongrRight eLeg
  let eTuple : (∀ i : Fin 4, Fin M → TetLeg n i) ≃ (∀ i : Fin 4, TetLeg (n ^ M) i) :=
    Equiv.piCongrRight eLeg
  unfold circuitSize
  rw [← polyCircuitSize_renameEquiv eVar]
  congr 1
  unfold coeffPoly
  simp only [map_sum, map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.rename_X]
  have hval :
      ∀ a : (∀ i : Fin 4, Fin M → TetLeg n i),
        kroneckerPower (tetrahedronTensor K n) M a =
          tetrahedronTensor K (n ^ M) (eTuple a) := by
    intro a
    unfold kroneckerPower tetrahedronTensor
    rw [Finset.prod_boole]
    congr 1
    apply propext
    simp only [Finset.mem_univ, forall_true_left, eTuple, Equiv.piCongrRight_apply, eLeg,
      Equiv.coe_fn_mk]
    constructor
    · intro h i j hij
      exact congrArg φ (funext fun l => h l i j hij)
    · intro h l i j hij
      exact congrFun (φ.injective (h i j hij)) l
  convert Fintype.sum_equiv eTuple
    (fun a => MvPolynomial.C (kroneckerPower (tetrahedronTensor K n) M a) *
      ∏ x : Fin 4, MvPolynomial.X (eVar ⟨x, a x⟩))
    (fun b => MvPolynomial.C (tetrahedronTensor K (n ^ M) b) *
      ∏ x : Fin 4, MvPolynomial.X ⟨x, b x⟩)
    (fun a => by rw [hval a]; rfl)

/-! ## Six-edge parameterization and 4-cycle trace form of `coeffPoly (tetrahedronTensor K N)` -/

/-- Construct a leg assignment on `K₄` from the 2 crossing diagonal edge colors `(x, y)` on
`{0, 2}` and `{1, 3}` and the 4 cycle edge colors `(r₁, s₁, s₂, r₂)` on
`{0, 3}, {0, 1}, {1, 2}, {2, 3}`. -/
def mkTetAssign {N : ℕ} (x y r₁ s₁ s₂ r₂ : Fin N) : ∀ i : Fin 4, TetLeg N i
  | 0, ⟨1, _⟩ => s₁
  | 0, ⟨2, _⟩ => x
  | 0, ⟨3, _⟩ => r₁
  | 0, ⟨0, h⟩ => (h rfl).elim
  | 1, ⟨0, _⟩ => s₁
  | 1, ⟨2, _⟩ => s₂
  | 1, ⟨3, _⟩ => y
  | 1, ⟨1, h⟩ => (h rfl).elim
  | 2, ⟨0, _⟩ => x
  | 2, ⟨1, _⟩ => s₂
  | 2, ⟨3, _⟩ => r₂
  | 2, ⟨2, h⟩ => (h rfl).elim
  | 3, ⟨0, _⟩ => r₁
  | 3, ⟨1, _⟩ => y
  | 3, ⟨2, _⟩ => r₂
  | 3, ⟨3, h⟩ => (h rfl).elim

/-- Variable at vertex `0` incident to edges `({0, 3}=r₁, {0, 1}=s₁, {0, 2}=x)`. -/
def varA (N : ℕ) (x r₁ s₁ : Fin N) : Σ i : Fin 4, TetLeg N i :=
  ⟨0, mkTetAssign x x r₁ s₁ s₁ r₁ 0⟩

/-- Variable at vertex `1` incident to edges `({1, 0}=s₁, {1, 2}=s₂, {1, 3}=y)`. -/
def varB (N : ℕ) (y s₁ s₂ : Fin N) : Σ i : Fin 4, TetLeg N i :=
  ⟨1, mkTetAssign y y s₁ s₁ s₂ s₂ 1⟩

/-- Variable at vertex `2` incident to edges `({2, 1}=s₂, {2, 3}=r₂, {2, 0}=x)`. -/
def varC (N : ℕ) (x s₂ r₂ : Fin N) : Σ i : Fin 4, TetLeg N i :=
  ⟨2, mkTetAssign x x r₂ s₂ s₂ r₂ 2⟩

/-- Variable at vertex `3` incident to edges `({3, 2}=r₂, {3, 0}=r₁, {3, 1}=y)`. -/
def varD (N : ℕ) (y r₂ r₁ : Fin N) : Σ i : Fin 4, TetLeg N i :=
  ⟨3, mkTetAssign y y r₁ r₁ r₂ r₂ 3⟩

private lemma mkTetAssign_symm {N : ℕ} (x y r₁ s₁ s₂ r₂ : Fin N) :
    ∀ (i j : Fin 4) (h : j ≠ i),
      mkTetAssign x y r₁ s₁ s₂ r₂ i ⟨j, h⟩ =
        mkTetAssign x y r₁ s₁ s₂ r₂ j ⟨i, h.symm⟩ := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | rfl

private lemma mkTetAssign_vars {N : ℕ} (x y r₁ s₁ s₂ r₂ : Fin N) :
    (⟨0, mkTetAssign x y r₁ s₁ s₂ r₂ 0⟩ : Σ i : Fin 4, TetLeg N i) = varA N x r₁ s₁ ∧
    (⟨1, mkTetAssign x y r₁ s₁ s₂ r₂ 1⟩ : Σ i : Fin 4, TetLeg N i) = varB N y s₁ s₂ ∧
    (⟨2, mkTetAssign x y r₁ s₁ s₂ r₂ 2⟩ : Σ i : Fin 4, TetLeg N i) = varC N x s₂ r₂ ∧
    (⟨3, mkTetAssign x y r₁ s₁ s₂ r₂ 3⟩ : Σ i : Fin 4, TetLeg N i) = varD N y r₂ r₁ := by
  refine ⟨Sigma.ext rfl (heq_of_eq ?_), Sigma.ext rfl (heq_of_eq ?_),
    Sigma.ext rfl (heq_of_eq ?_), Sigma.ext rfl (heq_of_eq ?_)⟩
  all_goals
    funext ⟨j, hj⟩
    fin_cases j <;> first | exact (hj rfl).elim | rfl

private lemma eq_mkTetAssign_of_symm {N : ℕ} {a : ∀ i : Fin 4, TetLeg N i}
    (ha : ∀ (i j : Fin 4) (h : j ≠ i), a i ⟨j, h⟩ = a j ⟨i, h.symm⟩) :
    a = mkTetAssign
      (a 0 ⟨2, by decide⟩) (a 1 ⟨3, by decide⟩)
      (a 0 ⟨3, by decide⟩) (a 0 ⟨1, by decide⟩)
      (a 1 ⟨2, by decide⟩) (a 2 ⟨3, by decide⟩) := by
  funext i ⟨j, hj⟩
  fin_cases i <;> fin_cases j
  · exact (hj rfl).elim
  · rfl
  · rfl
  · rfl
  · exact ha 1 0 hj
  · exact (hj rfl).elim
  · rfl
  · rfl
  · exact ha 2 0 hj
  · exact ha 2 1 hj
  · exact (hj rfl).elim
  · rfl
  · exact ha 3 0 hj
  · exact ha 3 1 hj
  · exact ha 3 2 hj
  · exact (hj rfl).elim

private lemma mkTetAssign_inj (N : ℕ) :
    Function.Injective (fun t : (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) =>
      mkTetAssign t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2) := by
  rintro ⟨⟨x, y⟩, ⟨r₁, s₁⟩, ⟨s₂, r₂⟩⟩ ⟨⟨x', y'⟩, ⟨r₁', s₁'⟩, ⟨s₂', r₂'⟩⟩ h
  have h02 : x = x' := congrFun (congrFun h 0) ⟨2, by decide⟩
  have h13 : y = y' := congrFun (congrFun h 1) ⟨3, by decide⟩
  have h03 : r₁ = r₁' := congrFun (congrFun h 0) ⟨3, by decide⟩
  have h01 : s₁ = s₁' := congrFun (congrFun h 0) ⟨1, by decide⟩
  have h12 : s₂ = s₂' := congrFun (congrFun h 1) ⟨2, by decide⟩
  have h23 : r₂ = r₂' := congrFun (congrFun h 2) ⟨3, by decide⟩
  subst h02 h13 h03 h01 h12 h23
  rfl

/-- Four-cycle trace representation of the formal polynomial of `GT_N(K₄)`:
`coeffPoly (tetrahedronTensor K N) = ∑_{x, y} ∑_{r₁, s₁, s₂, r₂} X₀(x,r₁,s₁) X₁(y,s₁,s₂) X₂(x,s₂,r₂) X₃(y,r₂,r₁)`. -/
theorem coeffPoly_tetrahedronTensor_eq_fourCycle (K : Type) [CommRing K] (N : ℕ) :
    coeffPoly (tetrahedronTensor K N) =
      ∑ x : Fin N, ∑ y : Fin N, ∑ r₁ : Fin N, ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ r₂ : Fin N,
        MvPolynomial.X (varA N x r₁ s₁) * MvPolynomial.X (varB N y s₁ s₂) *
          MvPolynomial.X (varC N x s₂ r₂) * MvPolynomial.X (varD N y r₂ r₁) := by
  let f : (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) → (∀ i : Fin 4, TetLeg N i) :=
    fun t => mkTetAssign t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2
  unfold coeffPoly
  have huniv :
      (@Finset.univ (∀ i : Fin 4, TetLeg N i)
        (@Pi.instFintype (Fin 4) (TetLeg N) (fun a b => Classical.propDecidable (a = b))
          (Fin.fintype 4) (fun _ => inferInstance))) =
      Finset.univ :=
    congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [huniv]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (s₂ := Finset.univ) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun u _ v _ huv => mkTetAssign_inj N huv)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun s₁ _ =>
      Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    have hsym := mkTetAssign_symm x y r₁ s₁ s₂ r₂
    have ht : tetrahedronTensor K N (mkTetAssign x y r₁ s₁ s₂ r₂) = 1 :=
      ite_eq_left_iff.mpr fun h => (h hsym).elim
    rw [ht, map_one, one_mul, Fin.prod_univ_four]
    obtain ⟨hA, hB, hC, hD⟩ := mkTetAssign_vars x y r₁ s₁ s₂ r₂
    rw [hA, hB, hC, hD]
  · intro a _ ha
    have hnsym : ¬ ∀ (i j : Fin 4) (h : j ≠ i), a i ⟨j, h⟩ = a j ⟨i, h.symm⟩ := by
      intro hsym
      refine ha (Finset.mem_image.mpr ?_)
      refine ⟨((a 0 ⟨2, by decide⟩, a 1 ⟨3, by decide⟩),
        (a 0 ⟨3, by decide⟩, a 0 ⟨1, by decide⟩),
        (a 1 ⟨2, by decide⟩, a 2 ⟨3, by decide⟩)), Finset.mem_univ _, ?_⟩
      exact (eq_mkTetAssign_of_symm hsym).symm
    have ht : tetrahedronTensor K N a = 0 :=
      ite_eq_right_iff.mpr fun h => (hnsym h).elim
    rw [ht, map_zero, zero_mul]

/-! ## General shifted-crossing division-free circuit for 4-cycle trace contractions -/

/-- Polynomial computed by a single leaf reference in `V ⊕ K`. -/
noncomputable abbrev leafPoly {K V : Type*} [CommRing K] (w : V ⊕ K) : MvPolynomial V K :=
  Sum.elim MvPolynomial.X MvPolynomial.C w

private lemma plusBranch_exists
    {K V Z I J R P : Type*} [CommRing K]
    [Fintype Z] [Fintype I] [Fintype J] [Fintype R] [Fintype P]
    (uL uR : I → J → P → ℤ)
    (mm : MultiCircuit K (((Z × R) × (R × J)) ⊕ ((R × J) × (Z × R))) ((Z × R) × (Z × R)))
    (hmm : ∀ ac : (Z × R) × (Z × R),
      mm.eval ac =
        ∑ b : R × J, MvPolynomial.X (Sum.inl (ac.1, b)) * MvPolynomial.X (Sum.inr (b, ac.2)))
    (fA : (Z × I) → R → R → V ⊕ K)
    (fB : (Z × J) → R → R → V ⊕ K)
    (fC : (Z × I) → R → R → V ⊕ K)
    (fD : (Z × J) → R → R → V ⊕ K) :
    ∃ C_plus : MultiCircuit K V Unit,
      C_plus.size =
        Fintype.card P *
          (4 * Fintype.card Z * Fintype.card R ^ 2 * Fintype.card I * Fintype.card J +
            2 * mm.size + 2 * Fintype.card Z ^ 2 * Fintype.card R ^ 2 + 1) ∧
      C_plus.eval () =
        ∑ z₁ : Z, ∑ z₂ : Z, ∑ r₁ : R, ∑ s₁ : R, ∑ s₂ : R, ∑ r₂ : R,
          ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J,
            MvPolynomial.C (∑ k : P, (uL i₁ j₁ k : K) * (uR i₂ j₂ k : K)) *
              (leafPoly (fA (z₁, i₁) r₁ s₁) * leafPoly (fB (z₂, j₁) s₁ s₂) *
                leafPoly (fC (z₁, i₂) s₂ r₂) * leafPoly (fD (z₂, j₂) r₂ r₁)) := by
  let plusSlice (k : P) : MultiCircuit K V Unit :=
    let tildeA_entry (ab : (Z × R) × (R × J)) : MultiCircuit K V Unit :=
      (MultiCircuit.ofLeaves (fun i₁ : I => fA (ab.1.1, i₁) ab.1.2 ab.2.1)).splice
        (linearFormCircuit (fun i₁ : I => (uL i₁ ab.2.2 k : K))).toMulti
    let tildeA := (MultiCircuit.piConst tildeA_entry).reindexOut (fun ab => (ab, ()))
    let tildeB : MultiCircuit K V ((R × J) × (Z × R)) :=
      MultiCircuit.ofLeaves (fun ba => fB (ba.2.1, ba.1.2) ba.1.1 ba.2.2)
    let prodAB := (tildeA.pair tildeB).splice mm
    let tildeC_entry (ab : (Z × R) × (R × J)) : MultiCircuit K V Unit :=
      (MultiCircuit.ofLeaves (fun i₂ : I => fC (ab.1.1, i₂) ab.1.2 ab.2.1)).splice
        (linearFormCircuit (fun i₂ : I => (uR i₂ ab.2.2 k : K))).toMulti
    let tildeC := (MultiCircuit.piConst tildeC_entry).reindexOut (fun ab => (ab, ()))
    let tildeD : MultiCircuit K V ((R × J) × (Z × R)) :=
      MultiCircuit.ofLeaves (fun ba => fD (ba.2.1, ba.1.2) ba.1.1 ba.2.2)
    let prodCD := (tildeC.pair tildeD).splice mm
    let paired := prodAB.pair (prodCD.reindexOut
      (fun u : (Z × R) × (Z × R) => ((u.1.1, u.2.2), (u.2.1, u.1.2))))
    paired.splice (dotProductCircuit K ((Z × R) × (Z × R))).toMulti
  let plusTotal : MultiCircuit K V Unit :=
    ((MultiCircuit.piConst plusSlice).reindexOut (fun k => (k, ()))).splice
      (sumCircuit K P).toMulti
  refine ⟨plusTotal, ?_, ?_⟩
  · dsimp [plusTotal, plusSlice]
    simp only [MultiCircuit.size_pair, MultiCircuit.size_splice, MultiCircuit.size_reindexOut,
      MultiCircuit.size_piConst, MultiCircuit.size_ofLeaves, ArithmeticCircuit.size_toMulti,
      size_sumCircuit, size_dotProductCircuit, size_linearFormCircuit,
      zero_add, add_zero, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]
    ring
  · have hev :
        plusTotal.eval () =
          ∑ k : P, ∑ z₁ : Z, ∑ z₂ : Z, ∑ r₁ : R, ∑ s₂ : R,
            (∑ s₁ : R, ∑ j₁ : J, ∑ i₁ : I,
              MvPolynomial.C (uL i₁ j₁ k : K) * leafPoly (fA (z₁, i₁) r₁ s₁) *
                leafPoly (fB (z₂, j₁) s₁ s₂)) *
            (∑ r₂ : R, ∑ j₂ : J, ∑ i₂ : I,
              MvPolynomial.C (uR i₂ j₂ k : K) * leafPoly (fC (z₁, i₂) s₂ r₂) *
                leafPoly (fD (z₂, j₂) r₂ r₁)) := by
      dsimp [plusTotal]
      simp only [MultiCircuit.eval_splice, ArithmeticCircuit.eval_toMulti, eval_sumCircuit,
        map_sum, MvPolynomial.bind₁_X_right, MultiCircuit.eval_reindexOut,
        MultiCircuit.eval_piConst]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [plusSlice]
      simp only [MultiCircuit.eval_splice, ArithmeticCircuit.eval_toMulti, eval_dotProductCircuit,
        map_sum, map_mul, MvPolynomial.bind₁_X_right, MultiCircuit.eval_pair_inl,
        MultiCircuit.eval_pair_inr, MultiCircuit.eval_reindexOut, hmm,
        eval_linearFormCircuit, MvPolynomial.bind₁_C_right, MultiCircuit.eval_ofLeaves,
        MultiCircuit.eval_piConst, Finset.sum_mul]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
    rw [hev]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    -- Remaining variables for fixed `(z₁, z₂, r₁)`: `k ∈ P`, `s₂ ∈ R`, `(s₁, j₁, i₁)`, `(r₂, j₂, i₂)`
    let e5 :
        (P × R × (R × J × I) × (R × J × I)) ≃
          (R × R × R × I × I × J × J × P) :=
      { toFun := fun ⟨k, s₂, ⟨s₁, j₁, i₁⟩, ⟨r₂, j₂, i₂⟩⟩ =>
          (s₁, s₂, r₂, i₁, i₂, j₁, j₂, k)
        invFun := fun ⟨s₁, s₂, r₂, i₁, i₂, j₁, j₂, k⟩ =>
          (k, s₂, (s₁, j₁, i₁), (r₂, j₂, i₂))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    trans (∑ t : P × R × (R × J × I) × (R × J × I),
      (MvPolynomial.C (uL t.2.2.1.2.2 t.2.2.1.2.1 t.1 : K) *
        leafPoly (fA (z₁, t.2.2.1.2.2) r₁ t.2.2.1.1) *
        leafPoly (fB (z₂, t.2.2.1.2.1) t.2.2.1.1 t.2.1)) *
      (MvPolynomial.C (uR t.2.2.2.2.2 t.2.2.2.2.1 t.1 : K) *
        leafPoly (fC (z₁, t.2.2.2.2.2) t.2.1 t.2.2.2.1) *
        leafPoly (fD (z₂, t.2.2.2.2.1) t.2.2.2.1 r₁)))
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun j₁ _ =>
        Finset.sum_congr rfl fun i₁ _ => ?_
      simp_rw [Finset.mul_sum]
    · trans (∑ u : R × R × R × I × I × J × J × P,
        MvPolynomial.C ((uL u.2.2.2.1 u.2.2.2.2.2.1 u.2.2.2.2.2.2.2 : K) *
          (uR u.2.2.2.2.1 u.2.2.2.2.2.2.1 u.2.2.2.2.2.2.2 : K)) *
          (leafPoly (fA (z₁, u.2.2.2.1) r₁ u.1) *
            leafPoly (fB (z₂, u.2.2.2.2.2.1) u.1 u.2.1) *
            leafPoly (fC (z₁, u.2.2.2.2.1) u.2.1 u.2.2.1) *
            leafPoly (fD (z₂, u.2.2.2.2.2.2.1) u.2.2.1 r₁)))
      · apply Fintype.sum_equiv e5
        intro t
        dsimp [e5]
        simp only [map_mul]
        ring
      · rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ =>
          Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun j₂ _ => ?_
        rw [map_sum, Finset.sum_mul]

private lemma minusBranch_exists
    {K V Z I J R M : Type*} [CommRing K]
    [Fintype Z] [Fintype I] [Fintype J] [Fintype R] [Fintype M]
    (vL vR : I → J → M → ℤ)
    (mm : MultiCircuit K (((Z × R) × (R × J)) ⊕ ((R × J) × (Z × R))) ((Z × R) × (Z × R)))
    (hmm : ∀ ac : (Z × R) × (Z × R),
      mm.eval ac =
        ∑ b : R × J, MvPolynomial.X (Sum.inl (ac.1, b)) * MvPolynomial.X (Sum.inr (b, ac.2)))
    (fA : (Z × I) → R → R → V ⊕ K)
    (fB : (Z × J) → R → R → V ⊕ K)
    (fC : (Z × I) → R → R → V ⊕ K)
    (fD : (Z × J) → R → R → V ⊕ K) :
    ∃ C_minus : MultiCircuit K V Unit,
      C_minus.size =
        Fintype.card M *
          (4 * Fintype.card Z * Fintype.card R ^ 2 * Fintype.card I * Fintype.card J +
            2 * mm.size + 2 * Fintype.card Z ^ 2 * Fintype.card R ^ 2 + 1) ∧
      C_minus.eval () =
        ∑ z₁ : Z, ∑ z₂ : Z, ∑ r₁ : R, ∑ s₁ : R, ∑ s₂ : R, ∑ r₂ : R,
          ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J,
            MvPolynomial.C (∑ k' : M, (vL i₁ j₂ k' : K) * (vR i₂ j₁ k' : K)) *
              (leafPoly (fA (z₁, i₁) r₁ s₁) * leafPoly (fB (z₂, j₁) s₁ s₂) *
                leafPoly (fC (z₁, i₂) s₂ r₂) * leafPoly (fD (z₂, j₂) r₂ r₁)) := by
  let minusSlice (k' : M) : MultiCircuit K V Unit :=
    let hatD : MultiCircuit K V ((Z × R) × (R × J)) :=
      MultiCircuit.ofLeaves (fun ab => fD (ab.1.1, ab.2.2) ab.1.2 ab.2.1)
    let hatA_entry (ba : (R × J) × (Z × R)) : MultiCircuit K V Unit :=
      (MultiCircuit.ofLeaves (fun i₁ : I => fA (ba.2.1, i₁) ba.1.1 ba.2.2)).splice
        (linearFormCircuit (fun i₁ : I => (vL i₁ ba.1.2 k' : K))).toMulti
    let hatA := (MultiCircuit.piConst hatA_entry).reindexOut (fun ba => (ba, ()))
    let prodDA := (hatD.pair hatA).splice mm
    let hatB : MultiCircuit K V ((Z × R) × (R × J)) :=
      MultiCircuit.ofLeaves (fun ab => fB (ab.1.1, ab.2.2) ab.1.2 ab.2.1)
    let hatC_entry (ba : (R × J) × (Z × R)) : MultiCircuit K V Unit :=
      (MultiCircuit.ofLeaves (fun i₂ : I => fC (ba.2.1, i₂) ba.1.1 ba.2.2)).splice
        (linearFormCircuit (fun i₂ : I => (vR i₂ ba.1.2 k' : K))).toMulti
    let hatC := (MultiCircuit.piConst hatC_entry).reindexOut (fun ba => (ba, ()))
    let prodBC := (hatB.pair hatC).splice mm
    let paired := prodDA.pair (prodBC.reindexOut
      (fun u : (Z × R) × (Z × R) => ((u.1.1, u.2.2), (u.2.1, u.1.2))))
    paired.splice (dotProductCircuit K ((Z × R) × (Z × R))).toMulti
  let minusTotal : MultiCircuit K V Unit :=
    ((MultiCircuit.piConst minusSlice).reindexOut (fun k' => (k', ()))).splice
      (sumCircuit K M).toMulti
  refine ⟨minusTotal, ?_, ?_⟩
  · dsimp [minusTotal, minusSlice]
    simp only [MultiCircuit.size_pair, MultiCircuit.size_splice, MultiCircuit.size_reindexOut,
      MultiCircuit.size_piConst, MultiCircuit.size_ofLeaves, ArithmeticCircuit.size_toMulti,
      size_sumCircuit, size_dotProductCircuit, size_linearFormCircuit,
      zero_add, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]
    ring
  · have hev :
        minusTotal.eval () =
          ∑ k' : M, ∑ z₂ : Z, ∑ z₁ : Z, ∑ r₂ : R, ∑ s₁ : R,
            (∑ r₁ : R, ∑ j₂ : J, ∑ i₁ : I,
              leafPoly (fD (z₂, j₂) r₂ r₁) *
                (MvPolynomial.C (vL i₁ j₂ k' : K) * leafPoly (fA (z₁, i₁) r₁ s₁))) *
            (∑ s₂ : R, ∑ j₁ : J, ∑ i₂ : I,
              leafPoly (fB (z₂, j₁) s₁ s₂) *
                (MvPolynomial.C (vR i₂ j₁ k' : K) * leafPoly (fC (z₁, i₂) s₂ r₂))) := by
      dsimp [minusTotal]
      simp only [MultiCircuit.eval_splice, ArithmeticCircuit.eval_toMulti, eval_sumCircuit,
        map_sum, MvPolynomial.bind₁_X_right, MultiCircuit.eval_reindexOut,
        MultiCircuit.eval_piConst]
      refine Finset.sum_congr rfl fun k' _ => ?_
      dsimp [minusSlice]
      simp only [MultiCircuit.eval_splice, ArithmeticCircuit.eval_toMulti, eval_dotProductCircuit,
        map_sum, map_mul, MvPolynomial.bind₁_X_right, MultiCircuit.eval_pair_inl,
        MultiCircuit.eval_pair_inr, MultiCircuit.eval_reindexOut, hmm,
        eval_linearFormCircuit, MvPolynomial.bind₁_C_right, MultiCircuit.eval_ofLeaves,
        MultiCircuit.eval_piConst, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.sum_comm]
    rw [hev]
    rw [Finset.sum_comm]
    trans (∑ z₂ : Z, ∑ z₁ : Z, ∑ r₁ : R, ∑ s₁ : R, ∑ s₂ : R, ∑ r₂ : R,
      ∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J,
        MvPolynomial.C (∑ k' : M, (vL i₁ j₂ k' : K) * (vR i₂ j₁ k' : K)) *
          (leafPoly (fA (z₁, i₁) r₁ s₁) * leafPoly (fB (z₂, j₁) s₁ s₂) *
            leafPoly (fC (z₁, i₂) s₂ r₂) * leafPoly (fD (z₂, j₂) r₂ r₁)))
    · refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      let e6 :
          (M × R × R × (R × J × I) × (R × J × I)) ≃
            (R × R × R × R × I × I × J × J × M) :=
        { toFun := fun ⟨k', r₂, s₁, ⟨r₁, j₂, i₁⟩, ⟨s₂, j₁, i₂⟩⟩ =>
            (r₁, s₁, s₂, r₂, i₁, i₂, j₁, j₂, k')
          invFun := fun ⟨r₁, s₁, s₂, r₂, i₁, i₂, j₁, j₂, k'⟩ =>
            (k', r₂, s₁, (r₁, j₂, i₁), (s₂, j₁, i₂))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      trans (∑ t : M × R × R × (R × J × I) × (R × J × I),
        (leafPoly (fD (z₂, t.2.2.2.1.2.1) t.2.1 t.2.2.2.1.1) *
          (MvPolynomial.C (vL t.2.2.2.1.2.2 t.2.2.2.1.2.1 t.1 : K) *
            leafPoly (fA (z₁, t.2.2.2.1.2.2) t.2.2.2.1.1 t.2.2.1))) *
        (leafPoly (fB (z₂, t.2.2.2.2.2.1) t.2.2.1 t.2.2.2.2.1) *
          (MvPolynomial.C (vR t.2.2.2.2.2.2 t.2.2.2.2.2.1 t.1 : K) *
            leafPoly (fC (z₁, t.2.2.2.2.2.2) t.2.2.2.2.1 t.2.1))))
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun i₁ _ => ?_
        simp_rw [Finset.mul_sum]
      · trans (∑ u : R × R × R × R × I × I × J × J × M,
          MvPolynomial.C ((vL u.2.2.2.2.1 u.2.2.2.2.2.2.2.1 u.2.2.2.2.2.2.2.2 : K) *
            (vR u.2.2.2.2.2.1 u.2.2.2.2.2.2.1 u.2.2.2.2.2.2.2.2 : K)) *
            (leafPoly (fA (z₁, u.2.2.2.2.1) u.1 u.2.1) *
              leafPoly (fB (z₂, u.2.2.2.2.2.2.1) u.2.1 u.2.2.1) *
              leafPoly (fC (z₁, u.2.2.2.2.2.1) u.2.2.1 u.2.2.2.1) *
              leafPoly (fD (z₂, u.2.2.2.2.2.2.2.1) u.2.2.2.1 u.1)))
        · apply Fintype.sum_equiv e6
          intro t
          dsimp [e6]
          simp only [map_mul]
          ring
        · rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun s₁ _ =>
            Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun r₂ _ =>
            Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
            Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          rw [map_sum, Finset.sum_mul]
    · exact Finset.sum_comm

/-- Given an integral shifted crossing factorization `F : Fermion.Factors I J P M`
(`F.entry i₁ i₂ j₁ j₂ = 𝟏_{i₁ = i₂ ∧ j₁ = j₂}`) and a bilinear rectangular matrix multiplication
scheme `S` with `(Z × R)` padded into `I₀^L` and `(R × J)` padded into `J₀^L`, the coupled 4-cycle
trace sum over `z₁, z₂ ∈ Z`, `i ∈ I`, `j ∈ J`, and `r₁, s₁, s₂, r₂ ∈ R` is computed by an explicit
division-free arithmetic circuit of gate size at most
`(|P| + |M|) * (4 * |Z| * |R|^2 * |I| * |J| + 2 * (blockMatMulCircuit S L).size + 2 * |Z|^2 * |R|^2 + 1) + 1`. -/
theorem polyCircuitSize_fourCycle_crossing_le
    {K V Z I J R P M I₀ J₀ R₀ : Type*} [CommRing K]
    [Fintype Z] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [Fintype P] [Fintype M]
    [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype R₀]
    (F : Fermion.Factors I J P M)
    (hF : ∀ (i₁ i₂ : I) (j₁ j₂ : J), F.entry i₁ i₂ j₁ j₂ = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0)
    (S : BilinearMatMulScheme K I₀ J₀ R₀) (L : ℕ)
    (hα : Fintype.card (Z × R) ≤ Fintype.card I₀ ^ L)
    (hβ : Fintype.card (R × J) ≤ Fintype.card J₀ ^ L)
    (fA : (Z × I) → R → R → V ⊕ K)
    (fB : (Z × J) → R → R → V ⊕ K)
    (fC : (Z × I) → R → R → V ⊕ K)
    (fD : (Z × J) → R → R → V ⊕ K) :
    polyCircuitSize
      (∑ z₁ : Z, ∑ z₂ : Z, ∑ i : I, ∑ j : J,
        ∑ r₁ : R, ∑ s₁ : R, ∑ s₂ : R, ∑ r₂ : R,
          leafPoly (fA (z₁, i) r₁ s₁) * leafPoly (fB (z₂, j) s₁ s₂) *
            leafPoly (fC (z₁, i) s₂ r₂) * leafPoly (fD (z₂, j) r₂ r₁)) ≤
      (Fintype.card P + Fintype.card M) *
        (4 * Fintype.card Z * Fintype.card R ^ 2 * Fintype.card I * Fintype.card J +
          2 * (blockMatMulCircuit S L).size +
          2 * Fintype.card Z ^ 2 * Fintype.card R ^ 2 + 1) + 1 := by
  let mm := paddedMatMulCircuit (α := Z × R) (β := R × J) S L hα hβ
  have hmm_eval := eval_paddedMatMulCircuit (α := Z × R) (β := R × J) S L hα hβ
  obtain ⟨Cp, hsp, hep⟩ := plusBranch_exists F.plusLeft F.plusRight mm hmm_eval fA fB fC fD
  obtain ⟨Cm, hsm, hem⟩ := minusBranch_exists F.minusLeft F.minusRight mm hmm_eval fA fB fC fD
  let both := Cp.pair Cm
  let finalCircuit : ArithmeticCircuit K V :=
    ⟨both.size + 1,
     .snoc both.dag .add (both.outs (.inl ())) (both.outs (.inr ())),
     .inr (.inr (Fin.last both.size))⟩
  refine (polyCircuitSize_le_of_circuit finalCircuit ?_).trans ?_
  · have heval_final :
        finalCircuit.eval = Cp.eval () + Cm.eval () := by
      dsimp [finalCircuit, ArithmeticCircuit.eval]
      rw [evalWire_last]
      change (GateOp.add).applyPoly (both.eval (.inl ())) (both.eval (.inr ())) = _
      simp [both, GateOp.applyPoly]
    rw [heval_final, hep, hem, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    trans (∑ r₁ : R, ∑ s₁ : R, ∑ s₂ : R, ∑ r₂ : R,
      ∑ i : I, ∑ j : J,
        leafPoly (fA (z₁, i) r₁ s₁) * leafPoly (fB (z₂, j) s₁ s₂) *
          leafPoly (fC (z₁, i) s₂ r₂) * leafPoly (fD (z₂, j) r₂ r₁))
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [← Finset.sum_add_distrib]
      trans (∑ i₁ : I, ∑ i₂ : I, ∑ j₁ : J, ∑ j₂ : J,
        if i₁ = i₂ ∧ j₁ = j₂ then
          leafPoly (fA (z₁, i₁) r₁ s₁) * leafPoly (fB (z₂, j₁) s₁ s₂) *
            leafPoly (fC (z₁, i₂) s₂ r₂) * leafPoly (fD (z₂, j₂) r₂ r₁)
        else 0)
      · refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [← add_mul, ← map_add]
        have hentry :
            (∑ k : P, (F.plusLeft i₁ j₁ k : K) * (F.plusRight i₂ j₂ k : K)) +
              (∑ k' : M, (F.minusLeft i₁ j₂ k' : K) * (F.minusRight i₂ j₁ k' : K)) =
            ((F.entry i₁ i₂ j₁ j₂ : ℤ) : K) := by
          unfold Fermion.Factors.entry
          push_cast
          rfl
        rw [hentry, hF i₁ i₂ j₁ j₂]
        split_ifs <;> simp
      · refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_eq_single i₁]
        · refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_eq_single j₁]
          · simp
          · intro j₂ _ hj₂
            simp [Ne.symm hj₂]
          · intro hj₁
            exact (hj₁ (Finset.mem_univ _)).elim
        · intro i₂ _ hi₂
          refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
          simp [Ne.symm hi₂]
        · intro hi₁
          exact (hi₁ (Finset.mem_univ _)).elim
    · trans (∑ p : (R × R × R × R), ∑ q : (I × J),
        leafPoly (fA (z₁, q.1) p.1 p.2.1) * leafPoly (fB (z₂, q.2) p.2.1 p.2.2.1) *
          leafPoly (fC (z₁, q.1) p.2.2.1 p.2.2.2) * leafPoly (fD (z₂, q.2) p.2.2.2 p.1))
      · symm
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
      · rw [Finset.sum_comm]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
  · dsimp [finalCircuit, both]
    rw [MultiCircuit.size_pair, hsp, hsm]
    have hmm : mm.size = (blockMatMulCircuit S L).size :=
      size_paddedMatMulCircuit (α := Z × R) (β := R × J) S L hα hβ
    rw [hmm]
    exact le_of_eq (by ring)

/-! ## Specialization of the crossing circuit to `tetrahedronTensor K N` -/

private noncomputable def invEmbTet {α β : Type*} (e : α ↪ β) (y : β) : Option α :=
  if h : ∃ a : α, e a = y then some (Classical.choose h) else none

@[simp]
private lemma invEmbTet_apply {α β : Type*} (e : α ↪ β) (a : α) :
    invEmbTet e (e a) = some a := by
  unfold invEmbTet
  split_ifs with h
  · exact congrArg some (e.injective (Classical.choose_spec h))
  · exact (h ⟨a, rfl⟩).elim

private lemma invEmbTet_eq_none {α β : Type*} (e : α ↪ β) {y : β}
    (h : ¬ ∃ a : α, e a = y) :
    invEmbTet e y = none := by
  simp [invEmbTet, h]

theorem circuitSize_tetrahedronTensor_le_of_crossing
    {K : Type} {I J P M I₀ J₀ R₀ : Type*} [CommRing K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype P] [Fintype M]
    [Fintype I₀] [DecidableEq I₀] [DecidableEq J₀] [Fintype J₀] [Fintype R₀]
    (N : ℕ) (hI : 0 < Fintype.card I) (hJ : 0 < Fintype.card J)
    (F : Fermion.Factors I J P M)
    (hF : ∀ (i₁ i₂ : I) (j₁ j₂ : J), F.entry i₁ i₂ j₁ j₂ = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0)
    (S : BilinearMatMulScheme K I₀ J₀ R₀) (L : ℕ)
    (hα : (N / min (Fintype.card I) (Fintype.card J) + 1) * N ≤ Fintype.card I₀ ^ L)
    (hβ : N * Fintype.card J ≤ Fintype.card J₀ ^ L) :
    circuitSize (tetrahedronTensor K N) ≤
      (Fintype.card P + Fintype.card M) *
        (4 * (N / min (Fintype.card I) (Fintype.card J) + 1) * N ^ 2 *
            Fintype.card I * Fintype.card J +
          2 * (blockMatMulCircuit S L).size +
          2 * (N / min (Fintype.card I) (Fintype.card J) + 1) ^ 2 * N ^ 2 + 1) + 1 := by
  let ZN := N / min (Fintype.card I) (Fintype.card J) + 1
  have hm_pos : 0 < min (Fintype.card I) (Fintype.card J) := lt_min hI hJ
  have hN_le_min : N ≤ ZN * min (Fintype.card I) (Fintype.card J) := by
    dsimp [ZN]
    have hdiv := Nat.div_add_mod N (min (Fintype.card I) (Fintype.card J))
    have hmod := Nat.mod_lt N hm_pos
    nlinarith
  have hcardI : Fintype.card (Fin N) ≤ Fintype.card (Fin ZN × I) := by
    simp only [Fintype.card_fin, Fintype.card_prod]
    exact hN_le_min.trans (Nat.mul_le_mul_left ZN (min_le_left _ _))
  have hcardJ : Fintype.card (Fin N) ≤ Fintype.card (Fin ZN × J) := by
    simp only [Fintype.card_fin, Fintype.card_prod]
    exact hN_le_min.trans (Nat.mul_le_mul_left ZN (min_le_right _ _))
  let eI : Fin N ↪ Fin ZN × I :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcardI)
  let eJ : Fin N ↪ Fin ZN × J :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcardJ)
  let fA : (Fin ZN × I) → Fin N → Fin N → (Σ i : Fin 4, TetLeg N i) ⊕ K :=
    fun zi r₁ s₁ =>
      match invEmbTet eI zi with
      | some x => .inl (varA N x r₁ s₁)
      | none => .inr 0
  let fC : (Fin ZN × I) → Fin N → Fin N → (Σ i : Fin 4, TetLeg N i) ⊕ K :=
    fun zi s₂ r₂ =>
      match invEmbTet eI zi with
      | some x => .inl (varC N x s₂ r₂)
      | none => .inr 0
  let fB : (Fin ZN × J) → Fin N → Fin N → (Σ i : Fin 4, TetLeg N i) ⊕ K :=
    fun zj s₁ s₂ =>
      match invEmbTet eJ zj with
      | some y => .inl (varB N y s₁ s₂)
      | none => .inr 0
  let fD : (Fin ZN × J) → Fin N → Fin N → (Σ i : Fin 4, TetLeg N i) ⊕ K :=
    fun zj r₂ r₁ =>
      match invEmbTet eJ zj with
      | some y => .inl (varD N y r₂ r₁)
      | none => .inr 0
  have hα' : Fintype.card (Fin ZN × Fin N) ≤ Fintype.card I₀ ^ L := by
    simpa [Fintype.card_prod, Fintype.card_fin, ZN] using hα
  have hβ' : Fintype.card (Fin N × J) ≤ Fintype.card J₀ ^ L := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hβ
  have hpoly :
      coeffPoly (tetrahedronTensor K N) =
        ∑ z₁ : Fin ZN, ∑ z₂ : Fin ZN, ∑ i : I, ∑ j : J,
          ∑ r₁ : Fin N, ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ r₂ : Fin N,
            leafPoly (fA (z₁, i) r₁ s₁) * leafPoly (fB (z₂, j) s₁ s₂) *
              leafPoly (fC (z₁, i) s₂ r₂) * leafPoly (fD (z₂, j) r₂ r₁) := by
    rw [coeffPoly_tetrahedronTensor_eq_fourCycle]
    symm
    let eZIJ : (Fin ZN × Fin ZN × I × J) ≃ ((Fin ZN × I) × (Fin ZN × J)) :=
      { toFun := fun ⟨z₁, z₂, i, j⟩ => ((z₁, i), (z₂, j))
        invFun := fun ⟨⟨z₁, i⟩, ⟨z₂, j⟩⟩ => (z₁, z₂, i, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    trans (∑ zi : Fin ZN × I, ∑ zj : Fin ZN × J,
      ∑ r₁ : Fin N, ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ r₂ : Fin N,
        leafPoly (fA zi r₁ s₁) * leafPoly (fB zj s₁ s₂) *
          leafPoly (fC zi s₂ r₂) * leafPoly (fD zj r₂ r₁))
    · trans (∑ p : Fin ZN × Fin ZN × I × J,
        ∑ r₁ : Fin N, ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ r₂ : Fin N,
          leafPoly (fA (p.1, p.2.2.1) r₁ s₁) * leafPoly (fB (p.2.1, p.2.2.2) s₁ s₂) *
            leafPoly (fC (p.1, p.2.2.1) s₂ r₂) * leafPoly (fD (p.2.1, p.2.2.2) r₂ r₁))
      · symm
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
      · trans (∑ q : (Fin ZN × I) × (Fin ZN × J),
          ∑ r₁ : Fin N, ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ r₂ : Fin N,
            leafPoly (fA q.1 r₁ s₁) * leafPoly (fB q.2 s₁ s₂) *
              leafPoly (fC q.1 s₂ r₂) * leafPoly (fD q.2 r₂ r₁))
        · apply Fintype.sum_equiv eZIJ
          intro p
          rfl
        · exact Fintype.sum_prod_type _
    · rw [← Finset.sum_subset (s₁ := Finset.univ.image eI) (s₂ := Finset.univ)
        (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun u _ v _ huv => eI.injective huv)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_subset (s₁ := Finset.univ.image eJ) (s₂ := Finset.univ)
          (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun u _ v _ huv => eJ.injective huv)]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp [fA, fB, fC, fD, leafPoly]
        · intro zj _ hzj
          have hny : ¬ ∃ y : Fin N, eJ y = zj := by
            rintro ⟨y, rfl⟩
            exact hzj (Finset.mem_image_of_mem eJ (Finset.mem_univ y))
          simp [fB, leafPoly, invEmbTet_eq_none eJ hny]
      · intro zi _ hzi
        have hnx : ¬ ∃ x : Fin N, eI x = zi := by
          rintro ⟨x, rfl⟩
          exact hzi (Finset.mem_image_of_mem eI (Finset.mem_univ x))
        simp [fA, leafPoly, invEmbTet_eq_none eI hnx]
  unfold circuitSize
  rw [hpoly]
  simpa [Fintype.card_fin, ZN] using
    polyCircuitSize_fourCycle_crossing_le F hF S L hα' hβ' fA fB fC fD

/-! ## Asymptotic scaling and rational optimization to `3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2)` -/

/-- Rational-parameter exponent `4 - (2 - √2) α + 9 α² / (4 (1 + α))`. -/
noncomputable def tetRationalExp (α : ℝ) : ℝ :=
  4 - (2 - Real.sqrt 2) * α + 9 * α ^ 2 / (4 * (1 + α))

private lemma bernoulli_nonneg {c : ℝ} (hc : 0 ≤ c) (M : ℕ) :
    1 + (M : ℝ) * c ≤ (1 + c) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [pow_succ]
      push_cast
      have hp : 0 ≤ (1 + c) ^ M := pow_nonneg (by linarith) M
      have hsq : 0 ≤ (M : ℝ) * c ^ 2 := mul_nonneg (Nat.cast_nonneg M) (sq_nonneg c)
      nlinarith

private lemma eventually_const_mul_succ_rpow_le (C a b : ℝ) (_hC : 0 ≤ C) (hab : a < b) :
    ∀ᶠ M : ℕ in Filter.atTop,
      C * ((M : ℝ) + 1) * (2 : ℝ) ^ (a * (M : ℝ)) ≤ (2 : ℝ) ^ (b * (M : ℝ)) := by
  let ε := (b - a) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have h2ε : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  let c := (2 : ℝ) ^ ε - 1
  have hc : 0 < c := by dsimp [c]; linarith
  have hc1 : 1 + c = (2 : ℝ) ^ ε := by dsimp [c]; ring
  let M₀ := max ⌈C / c⌉₊ (⌈1 / c ^ 2⌉₊ + 1)
  filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
  have hM1 : ⌈C / c⌉₊ ≤ M := (le_max_left _ _).trans hM
  have hM2 : ⌈1 / c ^ 2⌉₊ + 1 ≤ M := (le_max_right _ _).trans hM
  have hC_le : C ≤ (2 : ℝ) ^ (ε * (M : ℝ)) := by
    have h1 : C / c ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM1)
    have h2 : C ≤ 1 + (M : ℝ) * c := by
      have := (div_le_iff₀ hc).mp h1
      linarith
    calc
      C ≤ (1 + c) ^ M := h2.trans (bernoulli_nonneg hc.le M)
      _ = ((2 : ℝ) ^ ε) ^ M := by rw [hc1]
      _ = (2 : ℝ) ^ (ε * (M : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * ε * (M : ℝ)) := by
    have h1 : 1 / c ^ 2 ≤ (M : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (Nat.le_succ _).trans hM2
    have h2 : 1 ≤ (M : ℝ) * c ^ 2 := (div_le_iff₀ (by positivity)).mp h1
    have h3 : (M : ℝ) + 1 ≤ (1 + (M : ℝ) * c) ^ 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg M) hc.le,
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)]
    have hbern := bernoulli_nonneg hc.le M
    calc
      (M : ℝ) + 1 ≤ (1 + (M : ℝ) * c) ^ 2 := h3
      _ ≤ ((1 + c) ^ M) ^ 2 := pow_le_pow_left₀ (by positivity) hbern 2
      _ = (((2 : ℝ) ^ ε) ^ M) ^ 2 := by rw [hc1]
      _ = (2 : ℝ) ^ (2 * ε * (M : ℝ)) := by
          rw [← Real.rpow_natCast (((2 : ℝ) ^ ε) ^ M), ← Real.rpow_natCast ((2 : ℝ) ^ ε),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
  calc
    C * ((M : ℝ) + 1) * (2 : ℝ) ^ (a * (M : ℝ))
        ≤ (2 : ℝ) ^ (ε * (M : ℝ)) * (2 : ℝ) ^ (2 * ε * (M : ℝ)) *
            (2 : ℝ) ^ (a * (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hC_le hM_le (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (b * (M : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          dsimp [ε]
          ring

private lemma eventually_dim_rpow_bounds {D : ℕ → ℕ} {w δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ᶠ k : ℕ in Filter.atTop, 0 < D k)
    (htend : Tendsto (fun k : ℕ => Real.logb 2 (D k) / (k : ℝ)) Filter.atTop (𝓝 w)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (2 : ℝ) ^ ((w - δ) * (k : ℝ)) ≤ (D k : ℝ) ∧
        (D k : ℝ) ≤ (2 : ℝ) ^ ((w + δ) * (k : ℝ)) := by
  have hlo := htend.eventually (lt_mem_nhds (by linarith : w - δ < w))
  have hhi := htend.eventually (gt_mem_nhds (by linarith : w < w + δ))
  filter_upwards [Filter.eventually_gt_atTop 0, hpos, hlo, hhi] with k hk hDk hk_lo hk_hi
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hDr : (0 : ℝ) < D k := Nat.cast_pos.mpr hDk
  have h1 : (w - δ) * (k : ℝ) ≤ Real.logb 2 (D k) := ((lt_div_iff₀ hkr).mp hk_lo).le
  have h2 : Real.logb 2 (D k) ≤ (w + δ) * (k : ℝ) := ((div_lt_iff₀ hkr).mp hk_hi).le
  have hexp : (2 : ℝ) ^ Real.logb 2 (D k) = (D k : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hDr
  exact ⟨(Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans_eq hexp,
    hexp.symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2)⟩

private lemma crossing_pads_and_zn
    {c d m₀ M N k dI dJ L : ℕ} {γ δ : ℝ}
    (_hc : 0 < c) (hcd : 4 * c < d) (hm₀ : 0 < m₀)
    (hγ_pos : 0 < γ) (hδ_pos : 0 < δ)
    (hδ_α : δ ≤ ((c : ℝ) / (d : ℝ)) / 2)
    (hL_lo : ((1 + 2 * δ) * γ * (M : ℝ) + ((c : ℝ) / (d : ℝ)) + 2) /
      ((m₀ : ℝ) * (d : ℝ)) ≤ (L : ℝ))
    (hN_r : (N : ℝ) = (2 : ℝ) ^ (γ * (M : ℝ)))
    (hk_le : (k : ℝ) ≤ γ * (M : ℝ))
    (hk_gt : γ * (M : ℝ) - 1 < (k : ℝ))
    (hdI_pos : 0 < dI) (hdJ_pos : 0 < dJ)
    (hdI_lo : (2 : ℝ) ^ ((((c : ℝ) / (d : ℝ)) - δ) * (k : ℝ)) ≤ (dI : ℝ))
    (hdJ_lo : (2 : ℝ) ^ ((((c : ℝ) / (d : ℝ)) - δ) * (k : ℝ)) ≤ (dJ : ℝ))
    (hdJ_hi : (dJ : ℝ) ≤ (2 : ℝ) ^ ((((c : ℝ) / (d : ℝ)) + δ) * (k : ℝ))) :
    let α := (c : ℝ) / (d : ℝ)
    ((N / min dI dJ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α + 1) ∧
      (N / min dI dJ + 1) * N ≤ (2 ^ ((2 * d - c) * m₀)) ^ L ∧
      N * dJ ≤ (2 ^ ((d + c) * m₀)) ^ L := by
  intro α
  have hd_pos : 0 < d := by omega
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hm₀_r : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr _hc) hd_r
  have hα_lt : α < 1 / 4 := by
    dsimp [α]
    rw [div_lt_iff₀ hd_r]
    have : 4 * (c : ℝ) < (d : ℝ) := by exact_mod_cast hcd
    linarith
  have hmd_pos : 0 < (m₀ : ℝ) * (d : ℝ) := mul_pos hm₀_r hd_r
  have hmdL_lo : (1 + 2 * δ) * γ * (M : ℝ) + α + 2 ≤ (m₀ : ℝ) * (d : ℝ) * (L : ℝ) := by
    have h1 := (div_le_iff₀ hmd_pos).mp hL_lo
    dsimp [α]
    linarith
  let ZN : ℕ := N / min dI dJ + 1
  have hγM_nn : 0 ≤ γ * (M : ℝ) := mul_nonneg hγ_pos.le (Nat.cast_nonneg M)
  have hα_sq_lt : α ^ 2 < 1 / 16 := by
    have := mul_lt_mul'' hα_lt hα_lt hα_pos.le hα_pos.le
    linarith [show α * α = α ^ 2 by ring]
  have hδ_lt_α : δ < α := by
    have : δ ≤ α / 2 := hδ_α
    linarith only [this, hα_pos]
  have hmin_lo : (2 : ℝ) ^ ((α - δ) * (k : ℝ)) ≤ ((min dI dJ : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min hdI_lo hdJ_lo
  have hZN_hi : (ZN : ℝ) ≤ (2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α + 1) := by
    have hmin_pos : (0 : ℝ) < (min dI dJ : ℕ) := Nat.cast_pos.mpr (lt_min hdI_pos hdJ_pos)
    have hdiv_r : ((N / min dI dJ : ℕ) : ℝ) ≤ (N : ℝ) / ((min dI dJ : ℕ) : ℝ) := by
      rw [le_div_iff₀ hmin_pos, ← Nat.cast_mul]
      exact_mod_cast Nat.div_mul_le_self N _
    have hexp_lo : (α - δ) * (γ * (M : ℝ) - 1) ≤ (α - δ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hk_gt.le (by linarith)
    have hquot :
        (N : ℝ) / ((min dI dJ : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α) := by
      calc
        (N : ℝ) / ((min dI dJ : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ (γ * (M : ℝ)) / (2 : ℝ) ^ ((α - δ) * (k : ℝ)) := by
              rw [hN_r]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmin_lo
        _ = (2 : ℝ) ^ (γ * (M : ℝ) - (α - δ) * (k : ℝ)) :=
              (Real.rpow_sub (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              linarith
    have h1a_nn : 0 ≤ (1 - α + δ) * γ * (M : ℝ) + α := by
      have : 0 ≤ (1 - α + δ) * (γ * (M : ℝ)) := mul_nonneg (by linarith) hγM_nn
      linarith
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α) :=
      Real.one_le_rpow (by norm_num) h1a_nn
    dsimp [ZN]
    push_cast
    calc
      ((N / min dI dJ : ℕ) : ℝ) + 1
          ≤ (2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α) +
              (2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α) :=
            add_le_add (hdiv_r.trans hquot) h1_le
      _ = (2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α + 1) := by
            rw [← two_mul, ← Real.rpow_one_add' (by norm_num) (by linarith)]
            congr 1
            ring
  have hpad_α : ZN * N ≤ (2 ^ ((2 * d - c) * m₀)) ^ L := by
    have hI₀_pow : (((2 ^ ((2 * d - c) * m₀)) ^ L : ℕ) : ℝ) =
        (2 : ℝ) ^ ((2 - α) * ((m₀ : ℝ) * (d : ℝ) * (L : ℝ))) := by
      rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1
      dsimp [α]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hd_r.ne']
    have hZN_N : ((ZN * N : ℕ) : ℝ) ≤ (((2 ^ ((2 * d - c) * m₀)) ^ L : ℕ) : ℝ) := by
      rw [Nat.cast_mul, hN_r, hI₀_pow]
      calc
        (ZN : ℝ) * (2 : ℝ) ^ (γ * (M : ℝ))
            ≤ (2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α + 1) * (2 : ℝ) ^ (γ * (M : ℝ)) :=
              mul_le_mul_of_nonneg_right hZN_hi (by positivity)
        _ = (2 : ℝ) ^ ((2 - α + δ) * γ * (M : ℝ) + α + 1) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1
              ring
        _ ≤ (2 : ℝ) ^ ((2 - α) * ((m₀ : ℝ) * (d : ℝ) * (L : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hmul := mul_le_mul_of_nonneg_left hmdL_lo (by linarith : 0 ≤ 2 - α)
              have hcoeff : 2 - α + δ ≤ (2 - α) * (1 + 2 * δ) := by
                have : δ ≤ (3 - 2 * α) * δ := le_mul_of_one_le_left hδ_pos.le (by linarith)
                linarith
              have hterm1 : (2 - α + δ) * (γ * (M : ℝ)) ≤
                  ((2 - α) * (1 + 2 * δ)) * (γ * (M : ℝ)) :=
                mul_le_mul_of_nonneg_right hcoeff hγM_nn
              have hconst : α + 1 ≤ (2 - α) * (α + 2) := by
                linarith [hα_sq_lt, show (2 - α) * (α + 2) = 4 - α ^ 2 by ring]
              linarith
    exact Nat.cast_le.mp hZN_N
  have hpad_β : N * dJ ≤ (2 ^ ((d + c) * m₀)) ^ L := by
    have hJ₀_pow : (((2 ^ ((d + c) * m₀)) ^ L : ℕ) : ℝ) =
        (2 : ℝ) ^ ((1 + α) * ((m₀ : ℝ) * (d : ℝ) * (L : ℝ))) := by
      rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1
      dsimp [α]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add]
      field_simp [hd_r.ne']
    have hN_Jk : ((N * dJ : ℕ) : ℝ) ≤ (((2 ^ ((d + c) * m₀)) ^ L : ℕ) : ℝ) := by
      rw [Nat.cast_mul, hN_r, hJ₀_pow]
      calc
        (2 : ℝ) ^ (γ * (M : ℝ)) * (dJ : ℝ)
            ≤ (2 : ℝ) ^ (γ * (M : ℝ)) * (2 : ℝ) ^ ((α + δ) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hdJ_hi (by positivity)
        _ ≤ (2 : ℝ) ^ (γ * (M : ℝ)) * (2 : ℝ) ^ ((α + δ) * (γ * (M : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_left hk_le (by linarith))
        _ = (2 : ℝ) ^ ((1 + α + δ) * γ * (M : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1
              ring
        _ ≤ (2 : ℝ) ^ ((1 + α) * ((m₀ : ℝ) * (d : ℝ) * (L : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hmul := mul_le_mul_of_nonneg_left hmdL_lo (by linarith : 0 ≤ 1 + α)
              have hcoeff : 1 + α + δ ≤ (1 + α) * (1 + 2 * δ) := by
                have : δ ≤ 2 * (1 + α) * δ := le_mul_of_one_le_left hδ_pos.le (by linarith)
                linarith
              have hterm1 : (1 + α + δ) * (γ * (M : ℝ)) ≤
                  ((1 + α) * (1 + 2 * δ)) * (γ * (M : ℝ)) :=
                mul_le_mul_of_nonneg_right hcoeff hγM_nn
              have hconst : 0 ≤ (1 + α) * (α + 2) :=
                mul_nonneg (by linarith) (by linarith)
              linarith
    exact Nat.cast_le.mp hN_Jk
  exact ⟨hZN_hi, hpad_α, hpad_β⟩

/-- Top-level real-exponent assembly for one crossing scale `(M, N, k)` with abstracted Fock
cardinalities `(dI, dJ, dP, dM)` (isolated from `Fermion` definitions so `whnf` never unfolds
Fock types). -/
private lemma crossing_numeric_step
    {c d m₀ r₀ B_mat M N k dI dJ dP dM L : ℕ}
    {γ η δ : ℝ}
    (_hc : 0 < c) (hcd : 4 * c < d) (hm₀ : 0 < m₀)
    (hγ_pos : 0 < γ) (_hη_pos : 0 < η) (hδ_pos : 0 < δ)
    (hδ_α : δ ≤ ((c : ℝ) / (d : ℝ)) / 2) (hδ_η : 20 * δ ≤ η)
    (hL_lo : ((1 + 2 * δ) * γ * (M : ℝ) + ((c : ℝ) / (d : ℝ)) + 2) /
      ((m₀ : ℝ) * (d : ℝ)) ≤ (L : ℝ))
    (hL_hi : (L : ℝ) ≤ ((1 + 2 * δ) * γ * (M : ℝ) + ((c : ℝ) / (d : ℝ)) + 2) /
      ((m₀ : ℝ) * (d : ℝ)) + 1)
    (hB_mat : (B_mat : ℝ) ≤
      (2 : ℝ) ^ (((d : ℝ) * (4 - 2 * ((c : ℝ) / (d : ℝ)) +
        9 * ((c : ℝ) / (d : ℝ)) ^ 2 / (4 * (1 + ((c : ℝ) / (d : ℝ))))) + (d : ℝ) * δ) * (m₀ : ℝ)))
    (hN_r : (N : ℝ) = (2 : ℝ) ^ (γ * (M : ℝ)))
    (hk_le : (k : ℝ) ≤ γ * (M : ℝ))
    (hk_gt : γ * (M : ℝ) - 1 < (k : ℝ))
    (hdI_pos : 0 < dI) (hdJ_pos : 0 < dJ)
    (hdI_lo : (2 : ℝ) ^ ((((c : ℝ) / (d : ℝ)) - δ) * (k : ℝ)) ≤ (dI : ℝ))
    (hdI_hi : (dI : ℝ) ≤ (2 : ℝ) ^ ((((c : ℝ) / (d : ℝ)) + δ) * (k : ℝ)))
    (hdJ_lo : (2 : ℝ) ^ ((((c : ℝ) / (d : ℝ)) - δ) * (k : ℝ)) ≤ (dJ : ℝ))
    (hdJ_hi : (dJ : ℝ) ≤ (2 : ℝ) ^ ((((c : ℝ) / (d : ℝ)) + δ) * (k : ℝ)))
    (hdP_hi : (dP : ℝ) ≤ (2 : ℝ) ^ ((Real.sqrt 2 * ((c : ℝ) / (d : ℝ)) + δ) * (k : ℝ)))
    (hdM_hi : (dM : ℝ) ≤ (2 : ℝ) ^ ((Real.sqrt 2 * ((c : ℝ) / (d : ℝ)) + δ) * (k : ℝ))) :
    let α := (c : ℝ) / (d : ℝ)
    let C_lin := ((6 * r₀ + 1 : ℕ) : ℝ) *
      (((1 + 2 * δ) * γ + α + 2) / ((m₀ : ℝ) * (d : ℝ)) + 2)
    let C_const := (2 : ℝ) ^ (14 + ((4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α)) + δ) *
      (α + 2 + (m₀ : ℝ) * (d : ℝ)))) * (C_lin + 16)
    (N / min dI dJ + 1) * N ≤ (2 ^ ((2 * d - c) * m₀)) ^ L ∧
      N * dJ ≤ (2 ^ ((d + c) * m₀)) ^ L ∧
      ((((dP + dM) *
        (4 * (N / min dI dJ + 1) * N ^ 2 * dI * dJ +
          2 * ((6 * r₀ + 1) * (L + 1) * B_mat ^ L) +
          2 * (N / min dI dJ + 1) ^ 2 * N ^ 2 + 1) + 1 : ℕ) : ℝ) ≤
        C_const * ((M : ℝ) + 1) *
          (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ))) := by
  intro α C_lin C_const
  obtain ⟨hZN_hi, hpad_α, hpad_β⟩ :=
    crossing_pads_and_zn _hc hcd hm₀ hγ_pos hδ_pos hδ_α hL_lo hN_r hk_le hk_gt
      hdI_pos hdJ_pos hdI_lo hdJ_lo hdJ_hi
  have hd_pos : 0 < d := by omega
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hm₀_r : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr _hc) hd_r
  have hα_lt : α < 1 / 4 := by
    dsimp [α]
    rw [div_lt_iff₀ hd_r]
    have : 4 * (c : ℝ) < (d : ℝ) := by exact_mod_cast hcd
    linarith
  have hmd_pos : 0 < (m₀ : ℝ) * (d : ℝ) := mul_pos hm₀_r hd_r
  have hmdL_hi : (m₀ : ℝ) * (d : ℝ) * (L : ℝ) ≤
      (1 + 2 * δ) * γ * (M : ℝ) + α + 2 + (m₀ : ℝ) * (d : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hL_hi hmd_pos.le
    rw [mul_add, mul_div_cancel₀ _ hmd_pos.ne', mul_one] at h1
    dsimp [α]
    linarith
  let ZN : ℕ := N / min dI dJ + 1
  have hγM_nn : 0 ≤ γ * (M : ℝ) := mul_nonneg hγ_pos.le (Nat.cast_nonneg M)
  have hα_sq_lt : α ^ 2 < 1 / 16 := by
    have := mul_lt_mul'' hα_lt hα_lt hα_pos.le hα_pos.le
    linarith [show α * α = α ^ 2 by ring]
  have hδ_lt_α : δ < α := by
    have : δ ≤ α / 2 := hδ_α
    linarith only [this, hα_pos]
  let g₀ : ℝ := 4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α))
  have hg₀_lt5 : g₀ < 5 := by
    dsimp [g₀]
    have hterm : 9 * α ^ 2 / (4 * (1 + α)) < 1 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  have hPM_r : ((dP + dM : ℕ) : ℝ) ≤
      2 * (2 : ℝ) ^ ((Real.sqrt 2 * α + δ) * γ * (M : ℝ)) := by
    have hle_k : (Real.sqrt 2 * α + δ) * (k : ℝ) ≤
        (Real.sqrt 2 * α + δ) * γ * (M : ℝ) := by
      have hpos_c : 0 ≤ Real.sqrt 2 * α + δ :=
        add_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hα_pos.le) hδ_pos.le
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hk_le hpos_c
    have hrp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle_k
    push_cast
    linarith [hdP_hi.trans hrp, hdM_hi.trans hrp]
  have hBmat_L : ((B_mat ^ L : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
        (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) := by
    calc
      ((B_mat ^ L : ℕ) : ℝ) = (B_mat : ℝ) ^ L := Nat.cast_pow _ _
      _ ≤ ((2 : ℝ) ^ (((d : ℝ) * g₀ + (d : ℝ) * δ) * (m₀ : ℝ))) ^ L :=
            pow_le_pow_left₀ (by positivity) hB_mat L
      _ = (2 : ℝ) ^ ((g₀ + δ) * ((m₀ : ℝ) * (d : ℝ) * (L : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1
            ring
      _ ≤ (2 : ℝ) ^ ((g₀ + δ) * ((1 + 2 * δ) * γ * (M : ℝ) + α + 2 + (m₀ : ℝ) * (d : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hg₀_nn : 0 ≤ g₀ + δ := by
              dsimp [g₀]
              have : 0 ≤ 9 * α ^ 2 / (4 * (1 + α)) :=
                div_nonneg (by positivity) (by linarith)
              linarith
            exact mul_le_mul_of_nonneg_left hmdL_hi hg₀_nn
      _ ≤ (2 : ℝ) ^ ((g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ)) + (g₀ + 13 * δ) * γ * (M : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hdiff : 0 ≤ (12 - 2 * g₀ - 2 * δ) * (δ * (γ * (M : ℝ))) :=
              mul_nonneg (by linarith) (mul_nonneg hδ_pos.le hγM_nn)
            linarith
      _ = (2 : ℝ) ^ ((g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
            (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) :=
            Real.rpow_add (by norm_num) _ _
  have hL1_le : ((6 * r₀ + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ≤ C_lin * ((M : ℝ) + 1) := by
    have hL_r : (L : ℝ) ≤ (((1 + 2 * δ) * γ + α + 2) / ((m₀ : ℝ) * (d : ℝ)) + 1) *
        ((M : ℝ) + 1) := by
      have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hnum :
          ((1 + 2 * δ) * γ * (M : ℝ) + α + 2) / ((m₀ : ℝ) * (d : ℝ)) ≤
            (((1 + 2 * δ) * γ + α + 2) / ((m₀ : ℝ) * (d : ℝ))) * ((M : ℝ) + 1) := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hmd_pos.le
        have h1 : 0 ≤ (1 + 2 * δ) * γ := mul_nonneg (by linarith) hγ_pos.le
        have h2 : 0 ≤ (α + 2) * (M : ℝ) := mul_nonneg (by linarith) hM_nn
        linarith
      linarith [hL_hi, Nat.cast_nonneg (α := ℝ) M]
    have hL1 : ((L + 1 : ℕ) : ℝ) ≤
        (((1 + 2 * δ) * γ + α + 2) / ((m₀ : ℝ) * (d : ℝ)) + 2) * ((M : ℝ) + 1) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) M]
    dsimp [C_lin]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg _)
  have hterm_pre :
      4 * (ZN : ℝ) * (N : ℝ) ^ 2 * (dI : ℝ) * (dJ : ℝ) ≤
        (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ ((g₀ + 3 * δ) * γ * (M : ℝ)) := by
    have hle_aδ : (α + δ) * (k : ℝ) ≤ (α + δ) * γ * (M : ℝ) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hk_le (by linarith : 0 ≤ α + δ)
    have hIk_M : (dI : ℝ) ≤ (2 : ℝ) ^ ((α + δ) * γ * (M : ℝ)) :=
      hdI_hi.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_aδ)
    have hJk_M : (dJ : ℝ) ≤ (2 : ℝ) ^ ((α + δ) * γ * (M : ℝ)) :=
      hdJ_hi.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_aδ)
    have hN2 : (N : ℝ) ^ 2 = (2 : ℝ) ^ (2 * γ * (M : ℝ)) := by
      rw [hN_r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    calc
      4 * (ZN : ℝ) * (N : ℝ) ^ 2 * (dI : ℝ) * (dJ : ℝ)
          ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α + 1) *
              (2 : ℝ) ^ (2 * γ * (M : ℝ)) * (2 : ℝ) ^ ((α + δ) * γ * (M : ℝ)) *
              (2 : ℝ) ^ ((α + δ) * γ * (M : ℝ)) := by
            rw [h4, hN2]
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hZN_hi (by positivity)) (by positivity))
              hIk_M (by positivity) (by positivity)) hJk_M (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (3 + α + (3 + α + 3 * δ) * γ * (M : ℝ)) := by
            simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
            ring
      _ ≤ (2 : ℝ) ^ (4 + (g₀ + 3 * δ) * γ * (M : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have h3a : 3 + α ≤ g₀ := by
              dsimp [g₀]
              have hnn : 0 ≤ 9 * α ^ 2 / (4 * (1 + α)) :=
                div_nonneg (by positivity) (by linarith)
              linarith
            have hmul3 := mul_le_mul_of_nonneg_right (add_le_add_right h3a (3 * δ)) hγM_nn
            linarith
      _ = (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ ((g₀ + 3 * δ) * γ * (M : ℝ)) :=
            Real.rpow_add (by norm_num) _ _
  have hterm_dot :
      2 * (ZN : ℝ) ^ 2 * (N : ℝ) ^ 2 + 1 ≤
        (2 : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ ((g₀ + 2 * δ) * γ * (M : ℝ)) := by
    have hZN2 : (ZN : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * ((1 - α + δ) * γ * (M : ℝ) + α + 1)) := by
      calc
        (ZN : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((1 - α + δ) * γ * (M : ℝ) + α + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hZN_hi 2
        _ = (2 : ℝ) ^ (2 * ((1 - α + δ) * γ * (M : ℝ) + α + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
    have hN2 : (N : ℝ) ^ 2 = (2 : ℝ) ^ (2 * γ * (M : ℝ)) := by
      rw [hN_r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (4 + (g₀ + 2 * δ) * γ * (M : ℝ)) := by
      refine Real.one_le_rpow (by norm_num) ?_
      have hg₀_nn : 0 ≤ g₀ + 2 * δ := by
        dsimp [g₀]
        have : 0 ≤ 9 * α ^ 2 / (4 * (1 + α)) := div_nonneg (by positivity) (by linarith)
        linarith
      linarith [mul_nonneg hg₀_nn hγM_nn]
    have hmain :
        2 * (ZN : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
          (2 : ℝ) ^ (4 + (g₀ + 2 * δ) * γ * (M : ℝ)) := by
      calc
        2 * (ZN : ℝ) ^ 2 * (N : ℝ) ^ 2
            ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * ((1 - α + δ) * γ * (M : ℝ) + α + 1)) *
                (2 : ℝ) ^ (2 * γ * (M : ℝ)) := by
              rw [Real.rpow_one, hN2]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hZN2 (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (3 + 2 * α + (4 - 2 * α + 2 * δ) * γ * (M : ℝ)) := by
              simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1
              ring
        _ ≤ (2 : ℝ) ^ (4 + (g₀ + 2 * δ) * γ * (M : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have h4a : 4 - 2 * α ≤ g₀ := by
                dsimp [g₀]
                have hnn : 0 ≤ 9 * α ^ 2 / (4 * (1 + α)) :=
                  div_nonneg (by positivity) (by linarith)
                linarith
              have hmul4 := mul_le_mul_of_nonneg_right (add_le_add_right h4a (2 * δ)) hγM_nn
              linarith
    calc
      2 * (ZN : ℝ) ^ 2 * (N : ℝ) ^ 2 + 1
          ≤ 2 * (2 : ℝ) ^ (4 + (g₀ + 2 * δ) * γ * (M : ℝ)) := by linarith only [hmain, h1_le]
      _ ≤ (2 : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ ((g₀ + 2 * δ) * γ * (M : ℝ)) := by
            rw [Real.rpow_add (by norm_num)]
            have h246 : (2 : ℝ) * (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right h246 (by positivity)
  have hClin_nn : 0 ≤ C_lin := by
    dsimp [C_lin]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (div_nonneg
        (by linarith only [hα_pos, mul_nonneg (by linarith only [hδ_pos] : 0 ≤ 1 + 2 * δ) hγ_pos.le])
        hmd_pos.le) (by norm_num))
  have hinner :
      4 * (ZN : ℝ) * (N : ℝ) ^ 2 * (dI : ℝ) * (dJ : ℝ) +
        2 * ((6 * r₀ + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * ((B_mat ^ L : ℕ) : ℝ) +
        (2 * (ZN : ℝ) ^ 2 * (N : ℝ) ^ 2 + 1) ≤
      (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
        (C_lin + 14) * ((M : ℝ) + 1) *
        (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) := by
    let K_exp := (2 : ℝ) ^ ((g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ)))
    have hK_ge1 : (1 : ℝ) ≤ K_exp := by
      dsimp [K_exp]
      refine Real.one_le_rpow (by norm_num) ?_
      have hg₀_nn : 0 ≤ g₀ + δ := by
        dsimp [g₀]
        have h9nn : 0 ≤ 9 * α ^ 2 / (4 * (1 + α)) := div_nonneg (by positivity) (by linarith only [hα_pos])
        linarith only [hα_lt, hδ_pos, h9nn]
      exact mul_nonneg hg₀_nn (by linarith only [hα_pos, mul_pos hm₀_r hd_r])
    have hE3 : (2 : ℝ) ^ ((g₀ + 3 * δ) * γ * (M : ℝ)) ≤
        (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (by linarith only [hδ_pos] : g₀ + 3 * δ ≤ g₀ + 13 * δ) hγM_nn)
    have hE2 : (2 : ℝ) ^ ((g₀ + 2 * δ) * γ * (M : ℝ)) ≤
        (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (by linarith only [hδ_pos] : g₀ + 2 * δ ≤ g₀ + 13 * δ) hγM_nn)
    have hM1_ge1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) M]
    have hKM_ge1 : (1 : ℝ) ≤ K_exp * ((M : ℝ) + 1) := by
      simpa using mul_le_mul hK_ge1 hM1_ge1 (by norm_num) (by linarith only [hK_ge1])
    have ht1 :
        4 * (ZN : ℝ) * (N : ℝ) ^ 2 * (dI : ℝ) * (dJ : ℝ) ≤
          (2 : ℝ) ^ (6 : ℝ) * K_exp * ((M : ℝ) + 1) *
            (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) := by
      have h46 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) * K_exp * ((M : ℝ) + 1) := by
        calc
          (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) * 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (6 : ℝ) * (K_exp * ((M : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hKM_ge1 (by norm_num)
          _ = (2 : ℝ) ^ (6 : ℝ) * K_exp * ((M : ℝ) + 1) := by ring
      exact hterm_pre.trans (mul_le_mul h46 hE3 (by positivity) (by linarith only [hKM_ge1, show (0 : ℝ) < (2 : ℝ) ^ (6 : ℝ) by norm_num]))
    have ht2 :
        2 * ((6 * r₀ + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * ((B_mat ^ L : ℕ) : ℝ) ≤
          2 * K_exp * C_lin * ((M : ℝ) + 1) *
            (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul hL1_le hBmat_L (Nat.cast_nonneg _)
          (mul_nonneg hClin_nn (by linarith only [hM1_ge1])))
        (by norm_num : (0 : ℝ) ≤ 2)
      have hlhs :
          2 * (((6 * r₀ + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * ((B_mat ^ L : ℕ) : ℝ)) =
            2 * ((6 * r₀ + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * ((B_mat ^ L : ℕ) : ℝ) := by ring
      have hrhs :
          2 * (C_lin * ((M : ℝ) + 1) *
            ((2 : ℝ) ^ ((g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
              (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)))) =
          2 * K_exp * C_lin * ((M : ℝ) + 1) *
            (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) := by dsimp [K_exp]; ring
      rwa [hlhs, hrhs] at hmul
    have ht3 :
        2 * (ZN : ℝ) ^ 2 * (N : ℝ) ^ 2 + 1 ≤
          (2 : ℝ) ^ (6 : ℝ) * K_exp * ((M : ℝ) + 1) *
            (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) := by
      have h66 : (2 : ℝ) ^ (6 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) * K_exp * ((M : ℝ) + 1) := by
        calc
          (2 : ℝ) ^ (6 : ℝ) = (2 : ℝ) ^ (6 : ℝ) * 1 := by ring
          _ ≤ (2 : ℝ) ^ (6 : ℝ) * (K_exp * ((M : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hKM_ge1 (by norm_num)
          _ = (2 : ℝ) ^ (6 : ℝ) * K_exp * ((M : ℝ) + 1) := by ring
      exact hterm_dot.trans (mul_le_mul h66 hE2 (by positivity) (by linarith only [hKM_ge1, show (0 : ℝ) < (2 : ℝ) ^ (6 : ℝ) by norm_num]))
    have hpow12 :
        (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) =
          (2 : ℝ) ^ (12 : ℝ) * K_exp :=
      Real.rpow_add (by norm_num) _ _
    rw [hpow12]
    have h6_val : (2 : ℝ) ^ (6 : ℝ) = 64 := by norm_num
    have h12_val : (2 : ℝ) ^ (12 : ℝ) = 4096 := by norm_num
    rw [h6_val] at ht1 ht3
    rw [h12_val]
    have hK_nn : 0 ≤ K_exp := by linarith only [hK_ge1]
    have hE_nn : 0 ≤ (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) := by positivity
    have hw1 : 0 ≤ K_exp * C_lin * ((M : ℝ) + 1) * (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hK_nn hClin_nn) (by linarith only [hM1_ge1])) hE_nn
    have hw2 : 0 ≤ K_exp * ((M : ℝ) + 1) * (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) :=
      mul_nonneg (mul_nonneg hK_nn (by linarith only [hM1_ge1])) hE_nn
    linarith only [ht1, ht2, ht3, hw1, hw2]
  refine ⟨hpad_α, hpad_β, ?_⟩
  have hexp_sum :
      (2 : ℝ) ^ ((Real.sqrt 2 * α + δ) * γ * (M : ℝ)) *
        (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ)) ≤
      (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hfg : Real.sqrt 2 * α + g₀ = tetRationalExp α := by
      dsimp [g₀, tetRationalExp]
      ring
    have hmul_sum := mul_le_mul_of_nonneg_right
      (by linarith only [hfg, hδ_η, hδ_pos] : Real.sqrt 2 * α + g₀ + 14 * δ ≤ tetRationalExp α + η) hγM_nn
    linarith only [hmul_sum]
  have h1_le_exp : (1 : ℝ) ≤
      (2 : ℝ) ^ (14 + ((g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ)))) *
        ((M : ℝ) + 1) * (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ)) := by
    have hA : (1 : ℝ) ≤ (2 : ℝ) ^ (14 + ((g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ)))) := by
      refine Real.one_le_rpow (by norm_num) ?_
      have hg₀_nn : 0 ≤ g₀ + δ := by
        dsimp [g₀]
        have h9nn : 0 ≤ 9 * α ^ 2 / (4 * (1 + α)) := div_nonneg (by positivity) (by linarith only [hα_pos])
        linarith only [hα_lt, hδ_pos, h9nn]
      exact add_nonneg (by norm_num)
        (mul_nonneg hg₀_nn (add_nonneg (add_nonneg hα_pos.le (by norm_num)) hmd_pos.le))
    have hB : (1 : ℝ) ≤ (M : ℝ) + 1 :=
      le_add_of_nonneg_of_le (Nat.cast_nonneg M) le_rfl
    have hC : (1 : ℝ) ≤ (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ)) := by
      refine Real.one_le_rpow (by norm_num) ?_
      have htet_nn : 0 ≤ tetRationalExp α + η := by
        unfold tetRationalExp
        have h9nn : 0 ≤ 9 * α ^ 2 / (4 * (1 + α)) := div_nonneg (by positivity) (by linarith only [hα_pos])
        have hsqnn : 0 ≤ Real.sqrt 2 * α := mul_nonneg (Real.sqrt_nonneg 2) hα_pos.le
        linarith only [hα_lt, _hη_pos, h9nn, hsqnn]
      exact mul_nonneg (mul_nonneg htet_nn hγ_pos.le) (Nat.cast_nonneg M)
    have hAB : (1 : ℝ) ≤
        (2 : ℝ) ^ (14 + ((g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ)))) * ((M : ℝ) + 1) := by
      have h := mul_le_mul hA hB (by norm_num) (( by norm_num : (0 : ℝ) ≤ 1 ).trans hA)
      rwa [mul_one] at h
    have hABC := mul_le_mul hAB hC (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans hAB)
    rwa [mul_one] at hABC
  have hprod := mul_le_mul hPM_r hinner (by positivity) (by positivity)
  have h14_split :
      (2 : ℝ) ^ (14 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) =
        4 * (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) := by
    have : (14 : ℝ) + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ)) =
        2 + (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) := by ring
    rw [this, Real.rpow_add (by norm_num)]
    norm_num
  have hcast_lhs :
      (((dP + dM) *
        (4 * ZN * N ^ 2 * dI * dJ +
          2 * ((6 * r₀ + 1) * (L + 1) * B_mat ^ L) +
          2 * ZN ^ 2 * N ^ 2 + 1) + 1 : ℕ) : ℝ) =
      ((dP + dM : ℕ) : ℝ) *
        (4 * (ZN : ℝ) * (N : ℝ) ^ 2 * (dI : ℝ) * (dJ : ℝ) +
          2 * ((6 * r₀ + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * ((B_mat ^ L : ℕ) : ℝ) +
          (2 * (ZN : ℝ) ^ 2 * (N : ℝ) ^ 2 + 1)) + 1 := by
    push_cast
    ring
  dsimp [ZN] at hcast_lhs
  rw [hcast_lhs]
  have hsum_step :
      ((dP + dM : ℕ) : ℝ) *
        (4 * ((N / min dI dJ + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 * (dI : ℝ) * (dJ : ℝ) +
          2 * ((6 * r₀ + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * ((B_mat ^ L : ℕ) : ℝ) +
          (2 * ((N / min dI dJ + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ 2 + 1)) ≤
      2 * (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
        (C_lin + 14) * ((M : ℝ) + 1) *
        (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ)) := by
    dsimp [ZN] at hprod
    calc
      _ ≤ (2 * (2 : ℝ) ^ ((Real.sqrt 2 * α + δ) * γ * (M : ℝ))) *
            ((2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
              (C_lin + 14) * ((M : ℝ) + 1) *
              (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ))) := hprod
      _ = 2 * (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
            (C_lin + 14) * ((M : ℝ) + 1) *
            ((2 : ℝ) ^ ((Real.sqrt 2 * α + δ) * γ * (M : ℝ)) *
              (2 : ℝ) ^ ((g₀ + 13 * δ) * γ * (M : ℝ))) := by ring
      _ ≤ 2 * (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
            (C_lin + 14) * ((M : ℝ) + 1) *
            (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ)) := by
            refine mul_le_mul_of_nonneg_left hexp_sum ?_
            exact mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
                (add_nonneg hClin_nn (by norm_num)))
              (add_nonneg (Nat.cast_nonneg M) (by norm_num))
  have hadd := add_le_add hsum_step h1_le_exp
  change _ ≤ (2 : ℝ) ^ (14 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
    (C_lin + 16) * ((M : ℝ) + 1) *
    (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ))
  rw [h14_split] at hadd ⊢
  refine hadd.trans ?_
  have hK12_nn : 0 ≤ (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) := by positivity
  have hEfin_nn : 0 ≤ (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ)) := by positivity
  have hM1_nn : 0 ≤ (M : ℝ) + 1 := add_nonneg (Nat.cast_nonneg M) (by norm_num)
  have hdiff :
      4 * (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
        (C_lin + 16) * ((M : ℝ) + 1) *
        (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ)) -
      (2 * (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
        (C_lin + 14) * ((M : ℝ) + 1) *
        (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ)) +
       4 * (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
        ((M : ℝ) + 1) *
        (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ))) =
      (2 : ℝ) ^ (12 + (g₀ + δ) * (α + 2 + (m₀ : ℝ) * (d : ℝ))) *
        (2 * C_lin + 32) * ((M : ℝ) + 1) *
        (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ)) := by ring
  refine sub_nonneg.mp ?_
  rw [hdiff]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg hK12_nn (add_nonneg (mul_nonneg (by norm_num) hClin_nn) (by norm_num)))
      hM1_nn) hEfin_nn

/-- Rational-parameter upper bound on `asymptoticCircuitSize (tetrahedronTensor K n)` for
`α = c / d ∈ (0, 1 / 4)`. -/
theorem tetrahedron_asymptoticCircuitSize_le_rational (K : Type) [Field K]
    {n : ℕ} (hn : 1 ≤ n) {c d : ℕ} (hc : 0 < c) (hcd : 4 * c < d) :
    asymptoticCircuitSize (tetrahedronTensor K n) ≤
      (n : ℝ) ^ tetRationalExp ((c : ℝ) / (d : ℝ)) := by
  let α : ℝ := (c : ℝ) / (d : ℝ)
  have hc_r : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hd_pos : 0 < d := by omega
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hcd_r : 4 * (c : ℝ) < (d : ℝ) := by exact_mod_cast hcd
  have hα_pos : 0 < α := div_pos hc_r hd_r
  have hα_lt : α < 1 / 4 := by
    dsimp [α]
    rw [div_lt_iff₀ hd_r]
    linarith
  have h1α_pos : 0 < 1 + α := by linarith
  have hf_gt3 : 3 < tetRationalExp α := by
    unfold tetRationalExp
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hterm : 0 ≤ 9 * α ^ 2 / (4 * (1 + α)) := by positivity
    nlinarith
  have hf_lt5 : tetRationalExp α < 5 := by
    unfold tetRationalExp
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hterm : 9 * α ^ 2 / (4 * (1 + α)) < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  rcases eq_or_lt_of_le hn with rfl | hn2
  · -- Degenerate base `n = 1`
    rw [Nat.cast_one, Real.one_rpow]
    refine asymptoticCircuitSize_le_of_eventually_pow _ zero_le_one fun B' hB' => ?_
    let c' := B' - 1
    have hc' : 0 < c' := by dsimp [c']; linarith
    filter_upwards [Filter.eventually_ge_atTop ⌈5 / c'⌉₊] with M hM
    rw [circuitSize_kroneckerPower_tetrahedronTensor, one_pow]
    have hsize5 : (circuitSize (tetrahedronTensor K 1) : ℝ) ≤ 5 := by
      have hnaive := circuitSize_le_naive (tetrahedronTensor K 1)
      have hcard1 : @Fintype.card (∀ i : Fin 4, TetLeg 1 i)
          (@Pi.instFintype (Fin 4) (TetLeg 1) (fun a b => Classical.propDecidable (a = b))
            (Fin.fintype 4) (fun _ => inferInstance)) = 1 := by
        convert (show Fintype.card (∀ i : Fin 4, TetLeg 1 i) = 1 by simp)
      have h5 : circuitSize (tetrahedronTensor K 1) ≤ 5 := by
        simpa [hcard1] using hnaive
      exact_mod_cast h5
    have hM_r : 5 / c' ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
    have h5_le : (5 : ℝ) ≤ 1 + (M : ℝ) * c' := by
      have := (div_le_iff₀ hc').mp hM_r
      linarith
    have hbern := bernoulli_nonneg hc'.le M
    have heq : 1 + c' = B' := by dsimp [c']; ring
    rw [heq] at hbern
    exact hsize5.trans (h5_le.trans hbern)
  · -- Principal case `n ≥ 2`
    have hn_r : (1 : ℝ) < n := by exact_mod_cast hn2
    let γ : ℝ := Real.logb 2 n
    have hγ_pos : 0 < γ := Real.logb_pos (by norm_num) hn_r
    have h2γ : (2 : ℝ) ^ γ = (n : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    refine asymptoticCircuitSize_le_of_eventually_pow _ (by positivity) fun B' hB' => ?_
    have hB'_pos : 0 < B' := lt_trans (by positivity) hB'
    let β' : ℝ := Real.logb n B'
    have hnβ' : (n : ℝ) ^ β' = B' :=
      Real.rpow_logb (by positivity) hn_r.ne' hB'_pos
    have hlt_β' : tetRationalExp α < β' := by
      by_contra! hle
      have := Real.rpow_le_rpow_of_exponent_le hn_r.le hle
      rw [hnβ'] at this
      linarith
    let η : ℝ := (β' - tetRationalExp α) / 4
    have hη_pos : 0 < η := by dsimp [η]; linarith
    let δ : ℝ := min (α / 2) (η / 20)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_α : δ ≤ α / 2 := min_le_left _ _
    have hδ_η : 20 * δ ≤ η := by
      have := min_le_right (α / 2) (η / 20)
      linarith
    -- Rectangular matrix multiplication scheme for `P₀ = 2^(2 d - c)`, `Q₀ = 2^(d + c)`
    let P₀ : ℕ := 2 ^ (2 * d - c)
    let Q₀ : ℕ := 2 ^ (d + c)
    have hP₀ : 1 < P₀ := Nat.one_lt_two_pow (by omega)
    have hQ₀ : 1 < Q₀ := Nat.one_lt_two_pow (by omega)
    have hlogP₀ : Real.logb 2 P₀ = (d : ℝ) * (2 - α) := by
      dsimp [P₀, α]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hd_r.ne']
    have hlogQ₀ : Real.logb 2 Q₀ = (d : ℝ) * (1 + α) := by
      dsimp [Q₀, α]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one, Nat.cast_add]
      field_simp [hd_r.ne']
    let U₀ : ℝ := 2 * Real.logb 2 P₀ +
      (2 * Real.logb 2 Q₀ - Real.logb 2 P₀) ^ 2 / (4 * Real.logb 2 Q₀)
    have hU₀ : U₀ = (d : ℝ) * (4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α))) := by
      dsimp [U₀]
      rw [hlogP₀, hlogQ₀]
      field_simp [hd_r.ne', h1α_pos.ne']
      ring
    have hU₀_lt : (2 : ℝ) ^ U₀ < (2 : ℝ) ^ (U₀ + (d : ℝ) * δ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [mul_pos hd_r hδ_pos])
    obtain ⟨m₀, r₀, hm₀, hr₀, ⟨S⟩⟩ :=
      exists_bilinearMatMulScheme K hP₀ hQ₀ hU₀_lt
    have hm₀_r : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
    let I₀ := Fin m₀ → Fin P₀
    let J₀ := Fin m₀ → Fin Q₀
    let B_mat : ℕ := max r₀ (max (Fintype.card I₀ * Fintype.card J₀) (Fintype.card I₀ ^ 2))
    have hB_mat : (B_mat : ℝ) ≤ (2 : ℝ) ^ ((U₀ + (d : ℝ) * δ) * (m₀ : ℝ)) := by
      have hr₀' : (r₀ : ℝ) ≤ (2 : ℝ) ^ ((U₀ + (d : ℝ) * δ) * (m₀ : ℝ)) := by
        refine hr₀.trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hIJ' : ((Fintype.card I₀ * Fintype.card J₀ : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((U₀ + (d : ℝ) * δ) * (m₀ : ℝ)) := by
        have hcard : Fintype.card I₀ * Fintype.card J₀ = 2 ^ (3 * d * m₀) := by
          dsimp [I₀, J₀, P₀, Q₀]
          simp only [Fintype.card_pi, Finset.prod_const, Finset.card_fin, Fintype.card_fin]
          rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.add_mul]
          congr 2
          omega
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [hU₀]
        push_cast
        have hnn : 0 ≤ 9 * α ^ 2 / (4 * (1 + α)) := by positivity
        have h3 : (3 : ℝ) ≤ 4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α)) + δ := by linarith
        calc
          3 * (d : ℝ) * (m₀ : ℝ) = (d : ℝ) * 3 * (m₀ : ℝ) := by ring
          _ ≤ (d : ℝ) * (4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α)) + δ) * (m₀ : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hd_r.le) hm₀_r.le
          _ = ((d : ℝ) * (4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α))) + (d : ℝ) * δ) * (m₀ : ℝ) := by
            ring
      have hII' : ((Fintype.card I₀ ^ 2 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((U₀ + (d : ℝ) * δ) * (m₀ : ℝ)) := by
        have hcard : Fintype.card I₀ ^ 2 = 2 ^ (2 * (2 * d - c) * m₀) := by
          dsimp [I₀, P₀]
          simp only [Fintype.card_pi, Finset.prod_const, Finset.card_fin, Fintype.card_fin]
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h2dc : ((2 * (2 * d - c) : ℕ) : ℝ) = (d : ℝ) * (4 - 2 * α) := by
          dsimp [α]
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hd_r.ne']
          ring
        rw [Nat.cast_mul, h2dc, hU₀]
        have hnn : 0 ≤ 9 * α ^ 2 / (4 * (1 + α)) := by positivity
        have h4 : 4 - 2 * α ≤ 4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α)) + δ := by linarith
        calc
          (d : ℝ) * (4 - 2 * α) * (m₀ : ℝ)
              ≤ (d : ℝ) * (4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α)) + δ) * (m₀ : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hd_r.le) hm₀_r.le
          _ = ((d : ℝ) * (4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α))) + (d : ℝ) * δ) * (m₀ : ℝ) := by
            ring
      have hmax1 : ((max (Fintype.card I₀ * Fintype.card J₀) (Fintype.card I₀ ^ 2) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((U₀ + (d : ℝ) * δ) * (m₀ : ℝ)) := by
        rw [Nat.cast_max]
        exact max_le hIJ' hII'
      dsimp [B_mat]
      rw [Nat.cast_max]
      exact max_le hr₀' hmax1
    -- Shifted fermionic crossing family at rate `(α, α, 0)`
    obtain ⟨H, E, sh, hpos_IJ, htI, htJ, htP, htM⟩ :=
      Fermion.exists_scaled_dimensions α α 0 hα_pos hα_pos (by nlinarith) (by positivity)
    have hsqrt_eq1 : Real.sqrt (α ^ 2 + α ^ 2 + 0) = Real.sqrt 2 * α := by
      have : α ^ 2 + α ^ 2 + 0 = 2 * α ^ 2 := by ring
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq hα_pos.le]
    have hsqrt_eq2 : Real.sqrt (α ^ 2 + α ^ 2 - 0) = Real.sqrt 2 * α := by
      have : α ^ 2 + α ^ 2 - 0 = 2 * α ^ 2 := by ring
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq hα_pos.le]
    rw [hsqrt_eq1] at htP
    rw [hsqrt_eq2] at htM
    have hposI : ∀ᶠ k : ℕ in Filter.atTop, 0 < Fintype.card (Fermion.Label (H k)) :=
      hpos_IJ.mono fun _ h => h.1
    have hposJ : ∀ᶠ k : ℕ in Filter.atTop, 0 < (Fermion.states (E k : ℤ)).card :=
      hpos_IJ.mono fun _ h => h.2
    have hbI := eventually_dim_rpow_bounds hδ_pos hposI htI
    have hbJ := eventually_dim_rpow_bounds hδ_pos hposJ htJ
    have hposP : ∀ᶠ k : ℕ in Filter.atTop,
        0 < (H k + 1) ^ 3 * (Fermion.states ((E k : ℤ) + H k + 2 * sh k)).card := by
      filter_upwards [htP.eventually_const_lt (by positivity : 0 < Real.sqrt 2 * α)] with k hk
      by_contra! h0
      simp [Nat.eq_zero_of_le_zero h0] at hk
    have hposM : ∀ᶠ k : ℕ in Filter.atTop,
        0 < (H k + 1) ^ 3 * (Fermion.states ((E k : ℤ) + H k - 2 * sh k)).card := by
      filter_upwards [htM.eventually_const_lt (by positivity : 0 < Real.sqrt 2 * α)] with k hk
      by_contra! h0
      simp [Nat.eq_zero_of_le_zero h0] at hk
    have hbP := eventually_dim_rpow_bounds hδ_pos hposP htP
    have hbM := eventually_dim_rpow_bounds hδ_pos hposM htM
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (hpos_IJ.and (hbI.and (hbJ.and (hbP.and hbM))))
    -- Exponential domination of the polynomial factor at the end
    let C_lin : ℝ := ((6 * r₀ + 1 : ℕ) : ℝ) *
      (((1 + 2 * δ) * γ + α + 2) / ((m₀ : ℝ) * (d : ℝ)) + 2)
    let C_const : ℝ := (2 : ℝ) ^ (14 + ((4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α)) + δ) *
      (α + 2 + (m₀ : ℝ) * (d : ℝ)))) * (C_lin + 16)
    have hev_dom := eventually_const_mul_succ_rpow_le C_const
      ((tetRationalExp α + η) * γ) (β' * γ) (by positivity)
      (mul_lt_mul_of_pos_right (by dsimp [η]; linarith) hγ_pos)
    let M_min : ℕ := ⌈((K₀ + 2 : ℕ) : ℝ) / γ⌉₊ + 1
    filter_upwards [Filter.eventually_ge_atTop M_min, hev_dom] with M hM_min hdom
    rw [circuitSize_kroneckerPower_tetrahedronTensor]
    let N := n ^ M
    have hN_r : (N : ℝ) = (2 : ℝ) ^ (γ * (M : ℝ)) := by
      dsimp [N]
      rw [Nat.cast_pow, ← h2γ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    let k : ℕ := ⌊γ * (M : ℝ)⌋₊
    have hγM_ge : ((K₀ + 2 : ℕ) : ℝ) ≤ γ * (M : ℝ) := by
      have : ((K₀ + 2 : ℕ) : ℝ) / γ ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hM_min)
      linarith [(div_le_iff₀ hγ_pos).mp this]
    have hk_ge : K₀ ≤ k := by
      have : (K₀ : ℝ) ≤ γ * (M : ℝ) := by push_cast at hγM_ge; linarith
      exact Nat.le_floor this
    have hk_le : (k : ℝ) ≤ γ * (M : ℝ) := Nat.floor_le (by positivity)
    have hk_gt : γ * (M : ℝ) - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one (γ * (M : ℝ))
      dsimp [k] at *
      linarith
    obtain ⟨⟨hIk_pos, hJk_pos'⟩, ⟨hIk_lo, hIk_hi⟩, ⟨hJk_lo', hJk_hi'⟩,
      ⟨_, hPk_hi'⟩, ⟨_, hMk_hi'⟩⟩ := hK₀ k hk_ge
    let Ik := Fermion.Label (H k)
    let Jk := ↥(Fermion.states (E k : ℤ))
    let Pk := Fermion.Channel (H k) (Fermion.PlusStates (H k) (E k) (sh k))
    let Mk := Fermion.Channel (H k) (Fermion.MinusStates (H k) (E k) (sh k))
    have hJk_card : Fintype.card Jk = (Fermion.states (E k : ℤ)).card := Fintype.card_coe _
    have hJk_pos : 0 < Fintype.card Jk := hJk_card.symm ▸ hJk_pos'
    have hJk_lo : (2 : ℝ) ^ ((α - δ) * (k : ℝ)) ≤ (Fintype.card Jk : ℝ) := hJk_card.symm ▸ hJk_lo'
    have hJk_hi : (Fintype.card Jk : ℝ) ≤ (2 : ℝ) ^ ((α + δ) * (k : ℝ)) := hJk_card.symm ▸ hJk_hi'
    have hPk_hi : (Fintype.card Pk : ℝ) ≤ (2 : ℝ) ^ ((Real.sqrt 2 * α + δ) * (k : ℝ)) := by
      have hcP : Fintype.card Pk =
          (H k + 1) ^ 3 * (Fermion.states ((E k : ℤ) + H k + 2 * sh k)).card := by
        rw [Fermion.card_channel, Fintype.card_coe]
      exact hcP.symm ▸ hPk_hi'
    have hMk_hi : (Fintype.card Mk : ℝ) ≤ (2 : ℝ) ^ ((Real.sqrt 2 * α + δ) * (k : ℝ)) := by
      have hcM : Fintype.card Mk =
          (H k + 1) ^ 3 * (Fermion.states ((E k : ℤ) + H k - 2 * sh k)).card := by
        rw [Fermion.card_channel, Fintype.card_coe]
      exact hcM.symm ▸ hMk_hi'
    -- Integral crossing factors at scale `k`
    obtain ⟨B_inv, hB_inv⟩ := Fermion.pairing_left_inverse (H k)
    have hcid := Fermion.coefficientIdentity_of_truncated
      (Fermion.truncatedIdentity_of_laurent Fermion.laurentCrossingIdentity)
    obtain ⟨F, hF⟩ := Fermion.exists_integral_factors hcid
      (fun i j hij => by simp [Fermion.pairing, Fermion.stateMinor, Ne.symm hij])
      (H k) (E k) (sh k) B_inv hB_inv
    -- Abstract away `Fintype.card` of Fock types via top-level `crossing_numeric_step`
    let L : ℕ := ⌈((1 + 2 * δ) * γ * (M : ℝ) + α + 2) / ((m₀ : ℝ) * (d : ℝ))⌉₊
    have hI₀_card : Fintype.card I₀ = 2 ^ ((2 * d - c) * m₀) := by
      dsimp [I₀, P₀]
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_fin, Fintype.card_fin, ← pow_mul]
    have hJ₀_card : Fintype.card J₀ = 2 ^ ((d + c) * m₀) := by
      dsimp [J₀, Q₀]
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_fin, Fintype.card_fin, ← pow_mul]
    have hblk' : (blockMatMulCircuit S L).size ≤ (6 * r₀ + 1) * (L + 1) * B_mat ^ L := by
      simpa [Fintype.card_fin, B_mat, I₀, J₀] using size_blockMatMulCircuit_le S L
    have hB_mat' : (B_mat : ℝ) ≤
        (2 : ℝ) ^ (((d : ℝ) * (4 - 2 * α + 9 * α ^ 2 / (4 * (1 + α))) + (d : ℝ) * δ) * (m₀ : ℝ)) := by
      rwa [← hU₀]
    obtain ⟨hpad_α0, hpad_β0, hnum_le⟩ :=
      crossing_numeric_step (r₀ := r₀) (L := L) hc hcd hm₀ hγ_pos hη_pos hδ_pos hδ_α hδ_η
        (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le
        hB_mat' hN_r hk_le hk_gt
        hIk_pos hJk_pos hIk_lo hIk_hi hJk_lo hJk_hi hPk_hi hMk_hi
    have hpad_α : (N / min (Fintype.card Ik) (Fintype.card Jk) + 1) * N ≤ Fintype.card I₀ ^ L :=
      hI₀_card.symm ▸ hpad_α0
    have hpad_β : N * Fintype.card Jk ≤ Fintype.card J₀ ^ L :=
      hJ₀_card.symm ▸ hpad_β0
    have hcross := circuitSize_tetrahedronTensor_le_of_crossing N hIk_pos hJk_pos F hF S L
      hpad_α hpad_β
    have h1 : circuitSize (tetrahedronTensor K N) ≤
        (Fintype.card Pk + Fintype.card Mk) *
          (4 * (N / min (Fintype.card Ik) (Fintype.card Jk) + 1) * N ^ 2 *
              Fintype.card Ik * Fintype.card Jk +
            2 * ((6 * r₀ + 1) * (L + 1) * B_mat ^ L) +
            2 * (N / min (Fintype.card Ik) (Fintype.card Jk) + 1) ^ 2 * N ^ 2 + 1) + 1 :=
      hcross.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hblk') _) _) 1)) 1)
    have htot_le :
        (circuitSize (tetrahedronTensor K N) : ℝ) ≤
          C_const * ((M : ℝ) + 1) * (2 : ℝ) ^ (((tetRationalExp α + η) * γ) * (M : ℝ)) :=
      ((Nat.cast_le (α := ℝ)).mpr h1).trans hnum_le
    refine (htot_le.trans hdom).trans_eq ?_
    calc
      (2 : ℝ) ^ (β' * γ * (M : ℝ))
          = (((2 : ℝ) ^ γ) ^ β') ^ M := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                ← Real.rpow_mul (by norm_num)]
              congr 1
              ring
      _ = B' ^ M := by rw [h2γ, hnβ']

/-- **Unit-Tetrahedron Asymptotic Division-Free Circuit Size Bound**:
Over every field `K`, for every integer `n ≥ 1`,
`asymptoticCircuitSize (tetrahedronTensor K n) ≤ n ^ (3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2))`. -/
theorem tetrahedron_asymptoticCircuitSize_le (K : Type) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    asymptoticCircuitSize (tetrahedronTensor K n) ≤ (n : ℝ) ^ tetrahedronExponentBound := by
  let S : ℝ := Real.sqrt (1 + 4 * Real.sqrt 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 1 + 4 * Real.sqrt 2 := Real.sq_sqrt (by positivity)
  let αStar : ℝ := 3 / S - 1
  have hS_lt3 : S < 3 := by
    dsimp [S]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hS_gt : (12 / 5 : ℝ) < S := by
    dsimp [S]
    have hsqrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by positivity)]
      norm_num
    rw [Real.lt_sqrt (by positivity)]
    linarith
  have hα_pos : 0 < αStar := by
    dsimp [αStar]
    rw [sub_pos, lt_div_iff₀ hS_pos]
    linarith
  have hα_lt : αStar < 1 / 4 := by
    dsimp [αStar]
    have : 3 / S < 5 / 4 := by
      rw [div_lt_div_iff₀ hS_pos (by norm_num)]
      linarith
    linarith
  have h1α_pos : 0 < 1 + αStar := by linarith
  have hval_opt : tetRationalExp αStar = tetrahedronExponentBound := by
    unfold tetRationalExp tetrahedronExponentBound
    change 4 - (2 - Real.sqrt 2) * (3 / S - 1) +
        9 * (3 / S - 1) ^ 2 / (4 * (1 + (3 / S - 1))) =
      3 / 2 - Real.sqrt 2 + 3 / 2 * S
    have h1 : 1 + (3 / S - 1) = 3 / S := by ring
    rw [h1]
    field_simp [hS_pos.ne']
    linear_combination -18 * hS_sq
  let dSeq (k : ℕ) : ℕ := k + 1
  let cSeq (k : ℕ) : ℕ := ⌊αStar * (dSeq k : ℝ)⌋₊
  have htend_rat :
      Tendsto (fun k : ℕ => (cSeq k : ℝ) / (dSeq k : ℝ)) Filter.atTop (𝓝 αStar) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have hinv0 : Tendsto (fun k : ℕ => (1 : ℝ) / (dSeq k : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (a := (1 : ℝ))
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hinv0
    have hd_pos : (0 : ℝ) < dSeq k := by dsimp [dSeq]; positivity
    have hlo : αStar * (dSeq k : ℝ) - 1 ≤ (cSeq k : ℝ) :=
      (Nat.lt_floor_add_one (αStar * (dSeq k : ℝ))).le |> fun h => by dsimp [cSeq]; linarith
    have hhi : (cSeq k : ℝ) ≤ αStar * (dSeq k : ℝ) := Nat.floor_le (by positivity)
    have hdiv_lo : αStar - 1 / (dSeq k : ℝ) ≤ (cSeq k : ℝ) / (dSeq k : ℝ) := by
      have hq := div_le_div_of_nonneg_right hlo hd_pos.le
      rwa [sub_div, mul_div_cancel_right₀ _ hd_pos.ne'] at hq
    have hdiv_hi : (cSeq k : ℝ) / (dSeq k : ℝ) ≤ αStar :=
      (div_le_iff₀ hd_pos).mpr hhi
    have hinv_nn : (0 : ℝ) ≤ 1 / (dSeq k : ℝ) := by positivity
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcont :
      ContinuousAt (fun x : ℝ => (n : ℝ) ^ tetRationalExp x) αStar := by
    unfold tetRationalExp
    refine ContinuousAt.rpow continuousAt_const ?_ (Or.inl hn_pos.ne')
    refine ContinuousAt.add (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_
    refine ContinuousAt.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) ?_
    linarith
  have htend_pow :
      Tendsto (fun k : ℕ => (n : ℝ) ^ tetRationalExp ((cSeq k : ℝ) / (dSeq k : ℝ)))
        Filter.atTop (𝓝 ((n : ℝ) ^ tetrahedronExponentBound)) := by
    rw [← hval_opt]
    exact hcont.tendsto.comp htend_rat
  refine ge_of_tendsto htend_pow ?_
  filter_upwards [Filter.eventually_ge_atTop (⌈1 / αStar⌉₊ + 1)] with k hk
  have hc_pos : 0 < cSeq k := by
    have h1 : 1 / αStar ≤ (dSeq k : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      dsimp [dSeq]
      exact_mod_cast (Nat.le_succ _).trans (Nat.le_succ_of_le hk)
    have h2 : ((1 : ℕ) : ℝ) ≤ αStar * (dSeq k : ℝ) := by
      have := (div_le_iff₀ hα_pos).mp h1
      push_cast
      linarith
    exact Nat.pos_of_ne_zero (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor h2)))
  have hcd : 4 * cSeq k < dSeq k := by
    have hhi : (cSeq k : ℝ) ≤ αStar * (dSeq k : ℝ) := Nat.floor_le (by positivity)
    have hd_pos : (0 : ℝ) < dSeq k := by dsimp [dSeq]; positivity
    have hlt_r : 4 * (cSeq k : ℝ) < (dSeq k : ℝ) := by nlinarith
    exact_mod_cast hlt_r
  exact tetrahedron_asymptoticCircuitSize_le_rational K hn hc_pos hcd

/-- **Unit-Tetrahedron Division-Free Arithmetic Circuit Exponent Bound**:
Over every field `K` and uniformly for every integer base `n ≥ 2`,
`tetrahedronCircuitExponent K n ≤ 3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2) ≈ 3.9559184846`. -/
theorem tetrahedronCircuitExponent_le (K : Type) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    tetrahedronCircuitExponent K n ≤ tetrahedronExponentBound := by
  unfold tetrahedronCircuitExponent
  have hn1 : 1 ≤ n := by omega
  have hn_r : (1 : ℝ) < n := by exact_mod_cast hn
  have hle := tetrahedron_asymptoticCircuitSize_le K hn1
  have hnn := asymptoticCircuitSize_nonneg (tetrahedronTensor K n)
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0, Real.logb_zero]
    exact tetrahedronExponentBound_pos.le
  · calc
      Real.logb n (asymptoticCircuitSize (tetrahedronTensor K n))
          ≤ Real.logb n ((n : ℝ) ^ tetrahedronExponentBound) :=
            Real.logb_le_logb_of_le hn_r hpos hle
      _ = tetrahedronExponentBound := by
            rw [Real.logb_rpow (by positivity) hn_r.ne']

end TruthMines.TetrahedronCircuitExponent
