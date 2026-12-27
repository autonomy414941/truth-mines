module

public import TruthMines.Results.ABN24SuperpolynomialBarrier.BulkBellDistribution

/-!
# Block Operator Lifting and Exact Frustration-Freeness of `abnGroundState`

Proves:
1. Positive-semidefinite square expectation identity
   `expVal (Bᴴ * B) ψ = ∑ x, ‖(B *ᵥ ψ) x‖ ^ 2`, Hermiticity and pairwise commutativity of
   `abnLambda` at distinct shifted-EPR locations, and Hermiticity/idempotence of the bulk and
   final-layer Choi projectors `Pchoi` in `abnGatePropTerm`;
2. The single-block operator embedding `liftBlockMat hkD r₀ : ABNMat (2^k) D → ABNMat (2^D) D`,
   its `*`-algebra homomorphism laws, and exact expectation factorization `expVal_liftBlockMat_prod`
   on `R`-block tensor-product states (`abnGroundState` and `abnFlipState`);
3. Disjoint-wire factorization of wire-partitioning layer unitaries (`ActsOutsidePair`); and
4. Exact frustration-freeness
   `expVal (abnHParent hD (2^D) (abnTreeLayers D k hk1 hkD) δ) (abnGroundState D k hk1 hkD δ) = 0`
   together with the final-layer Choi invariance equation on `Λ_2 *ᵥ blockGroundState`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ABN24SuperpolynomialBarrier

noncomputable section

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

/-! ## 1. `L²`-Square Expectations, `abnLambda` Commutativity, and Choi Projectors -/

theorem expVal_conjTranspose_mul_self {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    expVal (Bᴴ * B) ψ = ∑ x : ι, ‖(B *ᵥ ψ) x‖ ^ 2 := by
  unfold expVal
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hstar : Matrix.vecMul (star ψ) (Bᴴ) = star (B *ᵥ ψ) := by
    funext i
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul, mul_comm]
  rw [hstar]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re]

theorem expVal_conjTranspose_mul_self_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    0 ≤ expVal (Bᴴ * B) ψ := by
  rw [expVal_conjTranspose_mul_self]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem expVal_conjTranspose_mul_self_eq_zero_of_mulVec_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (ψ : ι → ℂ) (h0 : B *ᵥ ψ = 0) :
    expVal (Bᴴ * B) ψ = 0 := by
  rw [expVal_conjTranspose_mul_self, h0]
  simp

private theorem ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  cases ‹Decidable P› with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

theorem conjTranspose_abnBellProj {n D : ℕ} (ℓ : Fin D) (j : Fin n) (p : ABNBellLabel) :
    (abnBellProj ℓ j p)ᴴ = abnBellProj ℓ j p := by
  ext x y
  simp only [Matrix.conjTranspose_apply, abnBellProj, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rw [star_mul, star_star, mul_comm]
  · exfalso; exact h2 ⟨h1.1.symm, fun ℓ' j' hb hne => (h1.2 ℓ' j' hb hne).symm⟩
  · exfalso; exact h1 ⟨h2.1.symm, fun ℓ' j' hb hne => (h2.2 ℓ' j' hb hne).symm⟩
  · simp

theorem conjTranspose_abnLambda {n D : ℕ} (ℓ : Fin D) (j : Fin n) (δ : ℝ) :
    (abnLambda ℓ j δ)ᴴ = abnLambda ℓ j δ := by
  unfold abnLambda
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_abnBellProj]

theorem abnBellProj_mul_comm_of_ne {n D : ℕ} {ℓ₁ ℓ₂ : Fin D} {j₁ j₂ : Fin n}
    (hne : (ℓ₁, j₁) ≠ (ℓ₂, j₂)) (p₁ p₂ : ABNBellLabel) :
    abnBellProj ℓ₁ j₁ p₁ * abnBellProj ℓ₂ j₂ p₂ =
      abnBellProj ℓ₂ j₂ p₂ * abnBellProj ℓ₁ j₁ p₁ := by
  have heval : ∀ (la lb : Fin D) (ja jb : Fin n), (la, ja) ≠ (lb, jb) →
      ∀ (pa pb : ABNBellLabel) (x z : ABNSystem n D),
        (abnBellProj la ja pa * abnBellProj lb jb pb) x z =
          if x.2 = z.2 ∧
             (∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
               (ℓ', j') ≠ (la, ja) → (ℓ', j') ≠ (lb, jb) → x.1 (ℓ', j', h) = z.1 (ℓ', j', h))
          then pa.vec (x.1 (la, ja, 0), x.1 (la, ja, 1)) *
                 star (pa.vec (z.1 (la, ja, 0), z.1 (la, ja, 1))) *
               (pb.vec (x.1 (lb, jb, 0), x.1 (lb, jb, 1)) *
                 star (pb.vec (z.1 (lb, jb, 0), z.1 (lb, jb, 1))))
          else 0 := by
    intro la lb ja jb hne_ab pa pb x z
    rw [Matrix.mul_apply]
    split_ifs with hc
    · let y₀ : ABNSystem n D :=
        (fun t => if (t.1, t.2.1) = (la, ja) then z.1 t else x.1 t, x.2)
      rw [Finset.sum_eq_single y₀]
      · unfold abnBellProj
        rw [Matrix.of_apply, Matrix.of_apply]
        have h1 : x.2 = y₀.2 ∧
            (∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
              (ℓ', j') ≠ (la, ja) → x.1 (ℓ', j', h) = y₀.1 (ℓ', j', h)) := by
          refine ⟨rfl, fun ℓ' j' hb h1 => ?_⟩
          dsimp [y₀]; simp [h1]
        have h2 : y₀.2 = z.2 ∧
            (∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2),
              (ℓ', j') ≠ (lb, jb) → y₀.1 (ℓ', j', h) = z.1 (ℓ', j', h)) := by
          refine ⟨hc.1, fun ℓ' j' hb h2 => ?_⟩
          dsimp [y₀]
          split_ifs with h1
          · rfl
          · exact hc.2 ℓ' j' hb h1 h2
        rw [ite_true_of h1, ite_true_of h2]
        have hy_a0 : y₀.1 (la, ja, 0) = z.1 (la, ja, 0) := by simp [y₀]
        have hy_a1 : y₀.1 (la, ja, 1) = z.1 (la, ja, 1) := by simp [y₀]
        have hy_b0 : y₀.1 (lb, jb, 0) = x.1 (lb, jb, 0) := by
          dsimp [y₀]; simp [Ne.symm hne_ab]
        have hy_b1 : y₀.1 (lb, jb, 1) = x.1 (lb, jb, 1) := by
          dsimp [y₀]; simp [Ne.symm hne_ab]
        rw [hy_a0, hy_a1, hy_b0, hy_b1]
      · intro y _ hy_ne
        unfold abnBellProj
        simp only [Matrix.of_apply]
        split_ifs with h1 h2
        · exfalso; apply hy_ne
          refine Prod.ext ?_ h1.1.symm
          funext ⟨ℓ', j', hb⟩
          dsimp [y₀]
          split_ifs with ha
          · have hnb : (ℓ', j') ≠ (lb, jb) := by rw [ha]; exact hne_ab
            exact h2.2 ℓ' j' hb hnb
          · exact (h1.2 ℓ' j' hb ha).symm
        all_goals ring
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun y _ => ?_
      unfold abnBellProj
      simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; apply hc
        refine ⟨h1.1.trans h2.1, fun ℓ' j' hb ha hb' => ?_⟩
        exact (h1.2 ℓ' j' hb ha).trans (h2.2 ℓ' j' hb hb')
      all_goals ring
  ext x z
  rw [heval ℓ₁ ℓ₂ j₁ j₂ hne p₁ p₂ x z, heval ℓ₂ ℓ₁ j₂ j₁ (Ne.symm hne) p₂ p₁ x z]
  split_ifs with h1 h2 h2
  · ring
  · exfalso; exact h2 ⟨h1.1, fun ℓ' j' hb ha hb' => h1.2 ℓ' j' hb hb' ha⟩
  · exfalso; exact h1 ⟨h2.1, fun ℓ' j' hb ha hb' => h2.2 ℓ' j' hb hb' ha⟩
  · rfl

theorem abnLambda_mul_comm_of_ne {n D : ℕ} {ℓ₁ ℓ₂ : Fin D} {j₁ j₂ : Fin n}
    (hne : (ℓ₁, j₁) ≠ (ℓ₂, j₂)) (δ : ℝ) :
    abnLambda ℓ₁ j₁ δ * abnLambda ℓ₂ j₂ δ = abnLambda ℓ₂ j₂ δ * abnLambda ℓ₁ j₁ δ := by
  unfold abnLambda
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    abnBellProj_mul_comm_of_ne hne]
  ext x z
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem sum_unitary_norm_sq_four {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    (∑ c : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2, star (U c a) * U c a) = 4 := by
  have hUU : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  rw [Finset.sum_comm]
  have hdiag : ∀ a : Fin 2 × Fin 2,
      (∑ c : Fin 2 × Fin 2, star (U c a) * U c a) = 1 := by
    intro a
    have h := congrFun (congrFun hUU a) a
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h
  simp_rw [hdiag]
  simp [Fintype.card_prod]

/-- Explicit bulk Choi projector `Pchoi` for gate `g` between layers `ℓ` and `ℓ' = ℓ + 1`. -/
def abnBulkChoiProj {n D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D) (g : ABNTwoQubitGate n) :
    ABNMat n D :=
  let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
  Matrix.of fun x y =>
    if x.2 = y.2 ∧
       (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
         (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
         (l, w, h) ≠ (ℓ', g.j₁, 0) → (l, w, h) ≠ (ℓ', g.j₂, 0) →
         x.1 (l, w, h) = y.1 (l, w, h))
    then (4⁻¹ : ℂ) *
         g.U (x.1 (ℓ', g.j₁, 0), x.1 (ℓ', g.j₂, 0)) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
         star (g.U (y.1 (ℓ', g.j₁, 0), y.1 (ℓ', g.j₂, 0)) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))
    else 0

/-- Explicit final-layer Choi projector `Pchoi` for gate `g` at layer `ℓ`. -/
def abnFinalChoiProj {n D : ℕ} (ℓ : Fin D) (g : ABNTwoQubitGate n) : ABNMat n D :=
  Matrix.of fun x y =>
    if (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → x.2 w = y.2 w) ∧
       (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
         (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
         x.1 (l, w, h) = y.1 (l, w, h))
    then (4⁻¹ : ℂ) *
         g.U (x.2 g.j₁, x.2 g.j₂) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
         star (g.U (y.2 g.j₁, y.2 g.j₂) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))
    else 0

theorem conjTranspose_abnBulkChoiProj {n D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D)
    (g : ABNTwoQubitGate n) :
    (abnBulkChoiProj ℓ hlt g)ᴴ = abnBulkChoiProj ℓ hlt g := by
  ext x y
  simp only [Matrix.conjTranspose_apply, abnBulkChoiProj, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · simp only [star_mul, star_inv₀, star_ofNat, star_star]; ring
  · exfalso; exact h2 ⟨h1.1.symm, fun l w hb a b c d => (h1.2 l w hb a b c d).symm⟩
  · exfalso; exact h1 ⟨h2.1.symm, fun l w hb a b c d => (h2.2 l w hb a b c d).symm⟩
  · simp

theorem conjTranspose_abnFinalChoiProj {n D : ℕ} (ℓ : Fin D) (g : ABNTwoQubitGate n) :
    (abnFinalChoiProj ℓ g)ᴴ = abnFinalChoiProj ℓ g := by
  ext x y
  simp only [Matrix.conjTranspose_apply, abnFinalChoiProj, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · simp only [star_mul, star_inv₀, star_ofNat, star_star]; ring
  · exfalso; exact h2 ⟨fun w a b => (h1.1 w a b).symm, fun l w hb a b => (h1.2 l w hb a b).symm⟩
  · exfalso; exact h1 ⟨fun w a b => (h2.1 w a b).symm, fun l w hb a b => (h2.2 l w hb a b).symm⟩
  · simp

theorem abnBulkChoiProj_mul_self {n D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D)
    (g : ABNTwoQubitGate n) (hU : g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    abnBulkChoiProj ℓ hlt g * abnBulkChoiProj ℓ hlt g = abnBulkChoiProj ℓ hlt g := by
  let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
  have hll' : ℓ ≠ ℓ' := by intro h; have := congrArg Fin.val h; dsimp [ℓ'] at this; omega
  ext x z
  rw [Matrix.mul_apply]
  have hcond_z : abnBulkChoiProj ℓ hlt g x z =
      if x.2 = z.2 ∧
         (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
           (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
           (l, w, h) ≠ (ℓ', g.j₁, 0) → (l, w, h) ≠ (ℓ', g.j₂, 0) →
           x.1 (l, w, h) = z.1 (l, w, h))
      then (4⁻¹ : ℂ) *
           g.U (x.1 (ℓ', g.j₁, 0), x.1 (ℓ', g.j₂, 0)) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
           star (g.U (z.1 (ℓ', g.j₁, 0), z.1 (ℓ', g.j₂, 0)) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1)))
      else 0 := rfl
  rw [hcond_z]
  split_ifs with hc
  · let mkY : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ABNSystem n D := fun ca =>
      (fun t =>
        if t = (ℓ, g.j₁, 1) then ca.2.1
        else if t = (ℓ, g.j₂, 1) then ca.2.2
        else if t = (ℓ', g.j₁, 0) then ca.1.1
        else if t = (ℓ', g.j₂, 0) then ca.1.2
        else x.1 t, x.2)
    let S : Finset (ABNSystem n D) := Finset.univ.image mkY
    have hsub : (∑ y : ABNSystem n D, abnBulkChoiProj ℓ hlt g x y * abnBulkChoiProj ℓ hlt g y z) =
        ∑ y ∈ S, abnBulkChoiProj ℓ hlt g x y * abnBulkChoiProj ℓ hlt g y z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun y _ hy => ?_
      unfold abnBulkChoiProj
      simp only [Matrix.of_apply]
      split_ifs with hxy hyz
      · exfalso; apply hy
        rw [Finset.mem_image]
        refine ⟨((y.1 (ℓ', g.j₁, 0), y.1 (ℓ', g.j₂, 0)), (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1))),
          Finset.mem_univ _, ?_⟩
        refine Prod.ext ?_ hxy.1
        funext t
        dsimp [mkY]
        split_ifs with h1 h2 h3 h4
        · subst h1; rfl
        · subst h2; rfl
        · subst h3; rfl
        · subst h4; rfl
        · exact hxy.2 t.1 t.2.1 t.2.2 h1 h2 h3 h4
      all_goals ring
    rw [hsub]
    have hinj : ∀ ca₁ ∈ (Finset.univ : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))),
        ∀ ca₂ ∈ (Finset.univ : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))),
        mkY ca₁ = mkY ca₂ → ca₁ = ca₂ := by
      intro ca₁ _ ca₂ _ heq
      have ha1 := congrFun (congrArg Prod.fst heq) (ℓ, g.j₁, 1)
      have ha2 := congrFun (congrArg Prod.fst heq) (ℓ, g.j₂, 1)
      have hc1 := congrFun (congrArg Prod.fst heq) (ℓ', g.j₁, 0)
      have hc2 := congrFun (congrArg Prod.fst heq) (ℓ', g.j₂, 0)
      have hne12 : (ℓ, g.j₂, (1 : Fin 2)) ≠ (ℓ, g.j₁, 1) := by
        intro h; exact g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      have hne_l1 : (ℓ', g.j₁, (0 : Fin 2)) ≠ (ℓ, g.j₁, 1) := fun h => hll' (Prod.mk.inj h).1.symm
      have hne_l2 : (ℓ', g.j₁, (0 : Fin 2)) ≠ (ℓ, g.j₂, 1) := fun h => hll' (Prod.mk.inj h).1.symm
      have hne_r1 : (ℓ', g.j₂, (0 : Fin 2)) ≠ (ℓ, g.j₁, 1) := fun h => hll' (Prod.mk.inj h).1.symm
      have hne_r2 : (ℓ', g.j₂, (0 : Fin 2)) ≠ (ℓ, g.j₂, 1) := fun h => hll' (Prod.mk.inj h).1.symm
      have hne34 : (ℓ', g.j₂, (0 : Fin 2)) ≠ (ℓ', g.j₁, 0) := by
        intro h; exact g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      dsimp [mkY] at ha1 ha2 hc1 hc2
      simp only [↓reduceIte, hne12, hne_l1, hne_l2, hne_r1, hne_r2, hne34] at ha1 ha2 hc1 hc2
      exact Prod.ext (Prod.ext hc1 hc2) (Prod.ext ha1 ha2)
    rw [Finset.sum_image hinj]
    have hpt : ∀ ca : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        abnBulkChoiProj ℓ hlt g x (mkY ca) * abnBulkChoiProj ℓ hlt g (mkY ca) z =
        ((4⁻¹ : ℂ) *
          g.U (x.1 (ℓ', g.j₁, 0), x.1 (ℓ', g.j₂, 0)) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
          star (g.U (z.1 (ℓ', g.j₁, 0), z.1 (ℓ', g.j₂, 0)) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1))) *
          (4⁻¹ : ℂ)) * (star (g.U ca.1 ca.2) * g.U ca.1 ca.2) := by
      intro ca
      unfold abnBulkChoiProj
      rw [Matrix.of_apply, Matrix.of_apply]
      have h1 : x.2 = (mkY ca).2 ∧
          (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
            (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
            (l, w, h) ≠ (ℓ', g.j₁, 0) → (l, w, h) ≠ (ℓ', g.j₂, 0) →
            x.1 (l, w, h) = (mkY ca).1 (l, w, h)) := by
        refine ⟨rfl, fun l w hb a b c d => ?_⟩
        dsimp [mkY]; simp [a, b, c, d]
      have h2 : (mkY ca).2 = z.2 ∧
          (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
            (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
            (l, w, h) ≠ (ℓ', g.j₁, 0) → (l, w, h) ≠ (ℓ', g.j₂, 0) →
            (mkY ca).1 (l, w, h) = z.1 (l, w, h)) := by
        refine ⟨hc.1, fun l w hb a b c d => ?_⟩
        dsimp [mkY]; simp [a, b, c, d, hc.2 l w hb a b c d]
      have hne12 : (ℓ, g.j₂, (1 : Fin 2)) ≠ (ℓ, g.j₁, 1) := by
        intro h; exact g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      have hne_l1 : (ℓ', g.j₁, (0 : Fin 2)) ≠ (ℓ, g.j₁, 1) := fun h => hll' (Prod.mk.inj h).1.symm
      have hne_l2 : (ℓ', g.j₁, (0 : Fin 2)) ≠ (ℓ, g.j₂, 1) := fun h => hll' (Prod.mk.inj h).1.symm
      have hne_r1 : (ℓ', g.j₂, (0 : Fin 2)) ≠ (ℓ, g.j₁, 1) := fun h => hll' (Prod.mk.inj h).1.symm
      have hne_r2 : (ℓ', g.j₂, (0 : Fin 2)) ≠ (ℓ, g.j₂, 1) := fun h => hll' (Prod.mk.inj h).1.symm
      have hne34 : (ℓ', g.j₂, (0 : Fin 2)) ≠ (ℓ', g.j₁, 0) := by
        intro h; exact g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      have v1 : (mkY ca).1 (ℓ, g.j₁, 1) = ca.2.1 := by dsimp [mkY]; simp
      have v2 : (mkY ca).1 (ℓ, g.j₂, 1) = ca.2.2 := by dsimp [mkY]; simp [hne12]
      have v3 : (mkY ca).1 (ℓ', g.j₁, 0) = ca.1.1 := by dsimp [mkY]; simp [hne_l1, hne_l2]
      have v4 : (mkY ca).1 (ℓ', g.j₂, 0) = ca.1.2 := by dsimp [mkY]; simp [hne_r1, hne_r2, hne34]
      rw [ite_true_of h1, ite_true_of h2, v1, v2, v3, v4]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type, sum_unitary_norm_sq_four hU]
    ring
  · refine Finset.sum_eq_zero fun y _ => ?_
    unfold abnBulkChoiProj
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply hc
      exact ⟨h1.1.trans h2.1, fun l w hb a b c d => (h1.2 l w hb a b c d).trans (h2.2 l w hb a b c d)⟩
    all_goals ring

theorem abnFinalChoiProj_mul_self {n D : ℕ} (ℓ : Fin D)
    (g : ABNTwoQubitGate n) (hU : g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    abnFinalChoiProj ℓ g * abnFinalChoiProj ℓ g = abnFinalChoiProj ℓ g := by
  ext x z
  rw [Matrix.mul_apply]
  have hcond_z : abnFinalChoiProj ℓ g x z =
      if (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → x.2 w = z.2 w) ∧
         (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
           (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
           x.1 (l, w, h) = z.1 (l, w, h))
      then (4⁻¹ : ℂ) *
           g.U (x.2 g.j₁, x.2 g.j₂) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
           star (g.U (z.2 g.j₁, z.2 g.j₂) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1)))
      else 0 := rfl
  rw [hcond_z]
  split_ifs with hc
  · let mkY : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ABNSystem n D := fun ca =>
      (fun t =>
        if t = (ℓ, g.j₁, 1) then ca.2.1
        else if t = (ℓ, g.j₂, 1) then ca.2.2
        else x.1 t,
       fun w =>
        if w = g.j₁ then ca.1.1
        else if w = g.j₂ then ca.1.2
        else x.2 w)
    let S : Finset (ABNSystem n D) := Finset.univ.image mkY
    have hsub : (∑ y : ABNSystem n D, abnFinalChoiProj ℓ g x y * abnFinalChoiProj ℓ g y z) =
        ∑ y ∈ S, abnFinalChoiProj ℓ g x y * abnFinalChoiProj ℓ g y z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun y _ hy => ?_
      unfold abnFinalChoiProj
      simp only [Matrix.of_apply]
      split_ifs with hxy hyz
      · exfalso; apply hy
        rw [Finset.mem_image]
        refine ⟨((y.2 g.j₁, y.2 g.j₂), (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1))),
          Finset.mem_univ _, ?_⟩
        refine Prod.ext ?_ ?_
        · funext t
          dsimp [mkY]
          split_ifs with h1 h2
          · subst h1; rfl
          · subst h2; rfl
          · exact hxy.2 t.1 t.2.1 t.2.2 h1 h2
        · funext w
          dsimp [mkY]
          split_ifs with h1 h2
          · subst h1; rfl
          · subst h2; rfl
          · exact hxy.1 w h1 h2
      all_goals ring
    rw [hsub]
    have hne12_b : (ℓ, g.j₂, (1 : Fin 2)) ≠ (ℓ, g.j₁, 1) := by
      intro h; exact g.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    have hinj : ∀ ca₁ ∈ (Finset.univ : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))),
        ∀ ca₂ ∈ (Finset.univ : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))),
        mkY ca₁ = mkY ca₂ → ca₁ = ca₂ := by
      intro ca₁ _ ca₂ _ heq
      have ha1 := congrFun (congrArg Prod.fst heq) (ℓ, g.j₁, 1)
      have ha2 := congrFun (congrArg Prod.fst heq) (ℓ, g.j₂, 1)
      have hc1 := congrFun (congrArg Prod.snd heq) g.j₁
      have hc2 := congrFun (congrArg Prod.snd heq) g.j₂
      dsimp [mkY] at ha1 ha2 hc1 hc2
      simp only [↓reduceIte, hne12_b, Ne.symm g.hne] at ha1 ha2 hc1 hc2
      exact Prod.ext (Prod.ext hc1 hc2) (Prod.ext ha1 ha2)
    rw [Finset.sum_image hinj]
    have hpt : ∀ ca : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        abnFinalChoiProj ℓ g x (mkY ca) * abnFinalChoiProj ℓ g (mkY ca) z =
        ((4⁻¹ : ℂ) *
          g.U (x.2 g.j₁, x.2 g.j₂) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
          star (g.U (z.2 g.j₁, z.2 g.j₂) (z.1 (ℓ, g.j₁, 1), z.1 (ℓ, g.j₂, 1))) *
          (4⁻¹ : ℂ)) * (star (g.U ca.1 ca.2) * g.U ca.1 ca.2) := by
      intro ca
      unfold abnFinalChoiProj
      rw [Matrix.of_apply, Matrix.of_apply]
      have h1 : (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → x.2 w = (mkY ca).2 w) ∧
          (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
            (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
            x.1 (l, w, h) = (mkY ca).1 (l, w, h)) := by
        refine ⟨fun w a b => by dsimp [mkY]; simp [a, b],
                fun l w hb a b => by dsimp [mkY]; simp [a, b]⟩
      have h2 : (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → (mkY ca).2 w = z.2 w) ∧
          (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
            (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
            (mkY ca).1 (l, w, h) = z.1 (l, w, h)) := by
        refine ⟨fun w a b => by dsimp [mkY]; simp [a, b, hc.1 w a b],
                fun l w hb a b => by dsimp [mkY]; simp [a, b, hc.2 l w hb a b]⟩
      have v1 : (mkY ca).1 (ℓ, g.j₁, 1) = ca.2.1 := by dsimp [mkY]; simp
      have v2 : (mkY ca).1 (ℓ, g.j₂, 1) = ca.2.2 := by dsimp [mkY]; simp [hne12_b]
      have v3 : (mkY ca).2 g.j₁ = ca.1.1 := by dsimp [mkY]; simp
      have v4 : (mkY ca).2 g.j₂ = ca.1.2 := by dsimp [mkY]; simp [Ne.symm g.hne]
      rw [ite_true_of h1, ite_true_of h2, v1, v2, v3, v4]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    rw [Fintype.sum_prod_type, sum_unitary_norm_sq_four hU]
    ring
  · refine Finset.sum_eq_zero fun y _ => ?_
    unfold abnFinalChoiProj
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply hc
      exact ⟨fun w a b => (h1.1 w a b).trans (h2.1 w a b),
             fun l w hb a b => (h1.2 l w hb a b).trans (h2.2 l w hb a b)⟩
    all_goals ring

theorem sand_one_sub_proj_eq_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ P : Matrix ι ι ℂ) (hΛ : Λᴴ = Λ) (hPH : Pᴴ = P) (hPP : P * P = P) :
    Λ * (1 - P) * Λ = ((1 - P) * Λ)ᴴ * ((1 - P) * Λ) := by
  have h1H : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have h1P : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP]
    abel
  rw [Matrix.conjTranspose_mul, h1H, hΛ]
  symm
  calc (Λ * (1 - P)) * ((1 - P) * Λ)
      = Λ * ((1 - P) * (1 - P)) * Λ := by simp only [Matrix.mul_assoc]
    _ = Λ * (1 - P) * Λ := by rw [h1P]

theorem abnGatePropTerm_of_lt_eq_sq {n D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D)
    (g : ABNTwoQubitGate n) (hU : g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (δ : ℝ) :
    let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
    let Λ := abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ * abnLambda ℓ' g.j₁ δ * abnLambda ℓ' g.j₂ δ
    abnGatePropTerm ℓ g δ = ((1 - abnBulkChoiProj ℓ hlt g) * Λ)ᴴ *
      ((1 - abnBulkChoiProj ℓ hlt g) * Λ) := by
  dsimp only
  set ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
  set Λ := abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ * abnLambda ℓ' g.j₁ δ * abnLambda ℓ' g.j₂ δ
  have hll' : ℓ ≠ ℓ' := by intro h; have := congrArg Fin.val h; dsimp [ℓ'] at this; omega
  have h12 : abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ = abnLambda ℓ g.j₂ δ * abnLambda ℓ g.j₁ δ :=
    abnLambda_mul_comm_of_ne (fun h => g.hne (Prod.mk.inj h).2) δ
  have h34 : abnLambda ℓ' g.j₁ δ * abnLambda ℓ' g.j₂ δ = abnLambda ℓ' g.j₂ δ * abnLambda ℓ' g.j₁ δ :=
    abnLambda_mul_comm_of_ne (fun h => g.hne (Prod.mk.inj h).2) δ
  have h13 : abnLambda ℓ g.j₁ δ * abnLambda ℓ' g.j₁ δ = abnLambda ℓ' g.j₁ δ * abnLambda ℓ g.j₁ δ :=
    abnLambda_mul_comm_of_ne (fun h => hll' (Prod.mk.inj h).1) δ
  have h14 : abnLambda ℓ g.j₁ δ * abnLambda ℓ' g.j₂ δ = abnLambda ℓ' g.j₂ δ * abnLambda ℓ g.j₁ δ :=
    abnLambda_mul_comm_of_ne (fun h => hll' (Prod.mk.inj h).1) δ
  have h23 : abnLambda ℓ g.j₂ δ * abnLambda ℓ' g.j₁ δ = abnLambda ℓ' g.j₁ δ * abnLambda ℓ g.j₂ δ :=
    abnLambda_mul_comm_of_ne (fun h => hll' (Prod.mk.inj h).1) δ
  have h24 : abnLambda ℓ g.j₂ δ * abnLambda ℓ' g.j₂ δ = abnLambda ℓ' g.j₂ δ * abnLambda ℓ g.j₂ δ :=
    abnLambda_mul_comm_of_ne (fun h => hll' (Prod.mk.inj h).1) δ
  have hΛH : Λᴴ = Λ := by
    dsimp [Λ]
    simp only [Matrix.conjTranspose_mul, conjTranspose_abnLambda]
    calc abnLambda ℓ' g.j₂ δ * (abnLambda ℓ' g.j₁ δ * (abnLambda ℓ g.j₂ δ * abnLambda ℓ g.j₁ δ))
        = (abnLambda ℓ' g.j₂ δ * abnLambda ℓ' g.j₁ δ) * (abnLambda ℓ g.j₂ δ * abnLambda ℓ g.j₁ δ) := by
            simp only [Matrix.mul_assoc]
      _ = (abnLambda ℓ' g.j₁ δ * abnLambda ℓ' g.j₂ δ) * (abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ) := by
            rw [h34, h12]
      _ = abnLambda ℓ' g.j₁ δ * (abnLambda ℓ' g.j₂ δ * abnLambda ℓ g.j₁ δ) * abnLambda ℓ g.j₂ δ := by
            simp only [Matrix.mul_assoc]
      _ = (abnLambda ℓ' g.j₁ δ * abnLambda ℓ g.j₁ δ) * (abnLambda ℓ' g.j₂ δ * abnLambda ℓ g.j₂ δ) := by
            rw [← h14]; simp only [Matrix.mul_assoc]
      _ = abnLambda ℓ g.j₁ δ * (abnLambda ℓ' g.j₁ δ * abnLambda ℓ g.j₂ δ) * abnLambda ℓ' g.j₂ δ := by
            rw [← h13, ← h24]; simp only [Matrix.mul_assoc]
      _ = abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ * abnLambda ℓ' g.j₁ δ * abnLambda ℓ' g.j₂ δ := by
            rw [← h23]; simp only [Matrix.mul_assoc]
  have hdef : abnGatePropTerm ℓ g δ = Λ * (1 - abnBulkChoiProj ℓ hlt g) * Λ := by
    unfold abnGatePropTerm abnBulkChoiProj
    simp only [hlt, ↓reduceDIte]
    rfl
  rw [hdef]
  exact sand_one_sub_proj_eq_sq Λ _ hΛH (conjTranspose_abnBulkChoiProj ℓ hlt g)
    (abnBulkChoiProj_mul_self ℓ hlt g hU)

theorem abnGatePropTerm_of_not_lt_eq_sq {n D : ℕ} (ℓ : Fin D) (hnlt : ¬ (ℓ.1 + 1 < D))
    (g : ABNTwoQubitGate n) (hU : g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (δ : ℝ) :
    let Λ := abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ
    abnGatePropTerm ℓ g δ = ((1 - abnFinalChoiProj ℓ g) * Λ)ᴴ *
      ((1 - abnFinalChoiProj ℓ g) * Λ) := by
  dsimp only
  set Λ := abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ
  have hΛH : Λᴴ = Λ := by
    dsimp [Λ]
    rw [Matrix.conjTranspose_mul, conjTranspose_abnLambda, conjTranspose_abnLambda,
      abnLambda_mul_comm_of_ne (fun h => g.hne (Prod.mk.inj h).2.symm) δ]
  have hdef : abnGatePropTerm ℓ g δ = Λ * (1 - abnFinalChoiProj ℓ g) * Λ := by
    unfold abnGatePropTerm abnFinalChoiProj
    simp only [hnlt, ↓reduceDIte]
    rfl
  rw [hdef]
  exact sand_one_sub_proj_eq_sq Λ _ hΛH (conjTranspose_abnFinalChoiProj ℓ g)
    (abnFinalChoiProj_mul_self ℓ g hU)

theorem abnInTerm_eq_sq {n D : ℕ} (ℓ0 : Fin D) (j : Fin n) (δ : ℝ) :
    let P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (ℓ0, j, 0) = 1 then 1 else 0
    abnLambda ℓ0 j δ * P1 * abnLambda ℓ0 j δ =
      (P1 * abnLambda ℓ0 j δ)ᴴ * (P1 * abnLambda ℓ0 j δ) := by
  dsimp only
  set P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (ℓ0, j, 0) = 1 then 1 else 0
  have hPH : P1ᴴ = P1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [P1, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [P1, Matrix.diagonal, hxy, Ne.symm hxy]
  have hPP : P1 * P1 = P1 := by
    dsimp [P1]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext x
    split_ifs <;> norm_num
  rw [Matrix.conjTranspose_mul, hPH, conjTranspose_abnLambda]
  symm
  calc (abnLambda ℓ0 j δ * P1) * (P1 * abnLambda ℓ0 j δ)
      = abnLambda ℓ0 j δ * (P1 * P1) * abnLambda ℓ0 j δ := by simp only [Matrix.mul_assoc]
    _ = abnLambda ℓ0 j δ * P1 * abnLambda ℓ0 j δ := by rw [hPP]

/-! ## 2. Block Operator Embedding `liftBlockMat` and Tensor-Product Expectation Factorization -/

/-- Full-system block-decomposition equivalence
`ABNSystem (2^D) D ≃ (Fin (2^(D - k)) → ABNSystem (2^k) D)`. -/
def sysBlockEquiv {k D : ℕ} (hkD : k ≤ D) :
    ABNSystem (2 ^ D) D ≃ (Fin (2 ^ (D - k)) → ABNSystem (2 ^ k) D) where
  toFun x r := (blockBulkSlice hkD x.1 r, blockSlice hkD x.2 r)
  invFun f :=
    ((bulkBlockEquiv hkD).symm (fun r => (f r).1),
     (outBlockEquiv hkD).symm (fun r => (f r).2))
  left_inv x := by
    rcases x with ⟨b, y⟩
    exact Prod.ext ((bulkBlockEquiv hkD).symm_apply_apply b)
      ((outBlockEquiv hkD).symm_apply_apply y)
  right_inv f := by
    funext r
    have hb : blockBulkSlice hkD ((bulkBlockEquiv hkD).symm (fun r => (f r).1)) r = (f r).1 :=
      congrFun ((bulkBlockEquiv hkD).apply_symm_apply (fun r => (f r).1)) r
    have hy : blockSlice hkD ((outBlockEquiv hkD).symm (fun r => (f r).2)) r = (f r).2 :=
      congrFun ((outBlockEquiv hkD).apply_symm_apply (fun r => (f r).2)) r
    exact Prod.ext hb hy

/-- Embed a single-block operator `M₀ : ABNMat (2^k) D` into block `r₀ : Fin (2^(D - k))`
acting as the identity on all other blocks `r ≠ r₀`. -/
def liftBlockMat {k D : ℕ} (hkD : k ≤ D) (r₀ : Fin (2 ^ (D - k)))
    (M₀ : ABNMat (2 ^ k) D) : ABNMat (2 ^ D) D :=
  Matrix.of fun x y =>
    if ∀ r : Fin (2 ^ (D - k)), r ≠ r₀ → sysBlockEquiv hkD x r = sysBlockEquiv hkD y r
    then M₀ (sysBlockEquiv hkD x r₀) (sysBlockEquiv hkD y r₀)
    else 0

theorem liftBlockMat_entry_eq_prod {k D : ℕ} (hkD : k ≤ D) (r₀ : Fin (2 ^ (D - k)))
    (M₀ : ABNMat (2 ^ k) D) (x y : ABNSystem (2 ^ D) D) :
    liftBlockMat hkD r₀ M₀ x y =
      ∏ r : Fin (2 ^ (D - k)),
        if r = r₀ then M₀ (sysBlockEquiv hkD x r) (sysBlockEquiv hkD y r)
        else if sysBlockEquiv hkD x r = sysBlockEquiv hkD y r then 1 else 0 := by
  unfold liftBlockMat
  simp only [Matrix.of_apply]
  split_ifs with hc
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    simp only [↓reduceIte]
    have hrest : (∏ r ∈ Finset.univ.erase r₀,
        if r = r₀ then M₀ (sysBlockEquiv hkD x r) (sysBlockEquiv hkD y r)
        else if sysBlockEquiv hkD x r = sysBlockEquiv hkD y r then (1 : ℂ) else 0) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      simp [hne, hc r hne]
    rw [hrest, mul_one]
  · have hex : ∃ r : Fin (2 ^ (D - k)), r ≠ r₀ ∧ sysBlockEquiv hkD x r ≠ sysBlockEquiv hkD y r := by
      by_contra hnone
      apply hc; intro r hr; by_contra hne; exact hnone ⟨r, hr, hne⟩
    rcases hex with ⟨r₁, hr₁, hne₁⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ r₁) (by simp [hr₁, hne₁])

theorem liftBlockMat_one {k D : ℕ} (hkD : k ≤ D) (r₀ : Fin (2 ^ (D - k))) :
    liftBlockMat hkD r₀ (1 : ABNMat (2 ^ k) D) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [liftBlockMat]
  · have hnot : ¬ ((∀ r : Fin (2 ^ (D - k)), r ≠ r₀ →
        sysBlockEquiv hkD x r = sysBlockEquiv hkD y r) ∧
        sysBlockEquiv hkD x r₀ = sysBlockEquiv hkD y r₀) := by
      rintro ⟨h1, h2⟩
      apply hxy
      apply (sysBlockEquiv hkD).injective
      funext r
      by_cases hr : r = r₀
      · subst hr; exact h2
      · exact h1 r hr
    unfold liftBlockMat
    simp only [Matrix.of_apply, Matrix.one_apply, hxy, ↓reduceIte]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hnot
    · rfl
    · rfl

theorem liftBlockMat_add {k D : ℕ} (hkD : k ≤ D) (r₀ : Fin (2 ^ (D - k)))
    (A B : ABNMat (2 ^ k) D) :
    liftBlockMat hkD r₀ (A + B) = liftBlockMat hkD r₀ A + liftBlockMat hkD r₀ B := by
  ext x y
  unfold liftBlockMat
  simp only [Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring

theorem liftBlockMat_sub {k D : ℕ} (hkD : k ≤ D) (r₀ : Fin (2 ^ (D - k)))
    (A B : ABNMat (2 ^ k) D) :
    liftBlockMat hkD r₀ (A - B) = liftBlockMat hkD r₀ A - liftBlockMat hkD r₀ B := by
  ext x y
  unfold liftBlockMat
  simp only [Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> ring

theorem liftBlockMat_smul {k D : ℕ} (hkD : k ≤ D) (r₀ : Fin (2 ^ (D - k)))
    (c : ℂ) (A : ABNMat (2 ^ k) D) :
    liftBlockMat hkD r₀ (c • A) = c • liftBlockMat hkD r₀ A := by
  ext x y
  unfold liftBlockMat
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem liftBlockMat_mul {k D : ℕ} (hkD : k ≤ D) (r₀ : Fin (2 ^ (D - k)))
    (A B : ABNMat (2 ^ k) D) :
    liftBlockMat hkD r₀ (A * B) = liftBlockMat hkD r₀ A * liftBlockMat hkD r₀ B := by
  ext x z
  rw [Matrix.mul_apply, ← Equiv.sum_comp (sysBlockEquiv hkD).symm]
  have hpt : ∀ g : Fin (2 ^ (D - k)) → ABNSystem (2 ^ k) D,
      liftBlockMat hkD r₀ A x ((sysBlockEquiv hkD).symm g) *
        liftBlockMat hkD r₀ B ((sysBlockEquiv hkD).symm g) z =
      ∏ r : Fin (2 ^ (D - k)),
        ((if r = r₀ then A (sysBlockEquiv hkD x r) (g r)
          else if sysBlockEquiv hkD x r = g r then 1 else 0) *
         (if r = r₀ then B (g r) (sysBlockEquiv hkD z r)
          else if g r = sysBlockEquiv hkD z r then 1 else 0)) := by
    intro g
    rw [liftBlockMat_entry_eq_prod hkD r₀ A x ((sysBlockEquiv hkD).symm g),
      liftBlockMat_entry_eq_prod hkD r₀ B ((sysBlockEquiv hkD).symm g) z,
      (sysBlockEquiv hkD).apply_symm_apply g, ← Finset.prod_mul_distrib]
  simp_rw [hpt]
  have hps := (Fintype.prod_sum (fun (r : Fin (2 ^ (D - k))) (yr : ABNSystem (2 ^ k) D) =>
    (if r = r₀ then A (sysBlockEquiv hkD x r) yr
      else if sysBlockEquiv hkD x r = yr then (1 : ℂ) else 0) *
    (if r = r₀ then B yr (sysBlockEquiv hkD z r)
      else if yr = sysBlockEquiv hkD z r then (1 : ℂ) else 0))).symm
  rw [hps, liftBlockMat_entry_eq_prod hkD r₀ (A * B) x z]
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases hr : r = r₀
  · subst hr
    simp [Matrix.mul_apply]
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single (sysBlockEquiv hkD x r)]
    · simp
    · intro yr _ hyr; simp [Ne.symm hyr]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem expVal_liftBlockMat_prod {k D : ℕ} (hkD : k ≤ D) (r₀ : Fin (2 ^ (D - k)))
    (M₀ : ABNMat (2 ^ k) D)
    (ψ : Fin (2 ^ (D - k)) → ABNVec (2 ^ k) D)
    (hunit : ∀ r : Fin (2 ^ (D - k)), r ≠ r₀ → IsUnitVec (ψ r)) :
    expVal (liftBlockMat hkD r₀ M₀)
      (fun x : ABNSystem (2 ^ D) D => ∏ r : Fin (2 ^ (D - k)), ψ r (sysBlockEquiv hkD x r)) =
    expVal M₀ (ψ r₀) := by
  unfold expVal
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [← Equiv.sum_comp (sysBlockEquiv hkD).symm]
  conv_lhs =>
    arg 2; ext f
    rw [Finset.mul_sum, ← Equiv.sum_comp (sysBlockEquiv hkD).symm]
  have hpt : ∀ f g : Fin (2 ^ (D - k)) → ABNSystem (2 ^ k) D,
      star (∏ r : Fin (2 ^ (D - k)),
          ψ r (sysBlockEquiv hkD ((sysBlockEquiv hkD).symm f) r)) *
        (liftBlockMat hkD r₀ M₀ ((sysBlockEquiv hkD).symm f) ((sysBlockEquiv hkD).symm g) *
          ∏ r : Fin (2 ^ (D - k)),
            ψ r (sysBlockEquiv hkD ((sysBlockEquiv hkD).symm g) r)) =
      ∏ r : Fin (2 ^ (D - k)),
        (star (ψ r (f r)) *
          ((if r = r₀ then M₀ (f r) (g r) else if f r = g r then 1 else 0) * ψ r (g r))) := by
    intro f g
    rw [liftBlockMat_entry_eq_prod, (sysBlockEquiv hkD).apply_symm_apply f,
      (sysBlockEquiv hkD).apply_symm_apply g, star_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
  simp_rw [hpt]
  have hps_g : ∀ f : Fin (2 ^ (D - k)) → ABNSystem (2 ^ k) D,
      (∑ g : Fin (2 ^ (D - k)) → ABNSystem (2 ^ k) D,
        ∏ r : Fin (2 ^ (D - k)),
          (star (ψ r (f r)) *
            ((if r = r₀ then M₀ (f r) (g r) else if f r = g r then 1 else 0) * ψ r (g r)))) =
      ∏ r : Fin (2 ^ (D - k)),
        ∑ yr : ABNSystem (2 ^ k) D,
          star (ψ r (f r)) *
            ((if r = r₀ then M₀ (f r) yr else if f r = yr then 1 else 0) * ψ r yr) := by
    intro f
    exact (Fintype.prod_sum (fun (r : Fin (2 ^ (D - k))) (yr : ABNSystem (2 ^ k) D) =>
      star (ψ r (f r)) *
        ((if r = r₀ then M₀ (f r) yr else if f r = yr then 1 else 0) * ψ r yr))).symm
  simp_rw [hps_g]
  have hps_f := (Fintype.prod_sum (fun (r : Fin (2 ^ (D - k))) (xr : ABNSystem (2 ^ k) D) =>
    ∑ yr : ABNSystem (2 ^ k) D,
      star (ψ r xr) *
        ((if r = r₀ then M₀ xr yr else if xr = yr then 1 else 0) * ψ r yr))).symm
  rw [hps_f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  have hrest : (∏ r ∈ Finset.univ.erase r₀,
      ∑ xr : ABNSystem (2 ^ k) D, ∑ yr : ABNSystem (2 ^ k) D,
        star (ψ r xr) *
          ((if r = r₀ then M₀ xr yr else if xr = yr then 1 else 0) * ψ r yr)) = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    simp only [hne, ↓reduceIte]
    have hcoll : ∀ xr : ABNSystem (2 ^ k) D,
        (∑ yr : ABNSystem (2 ^ k) D,
          star (ψ r xr) * ((if xr = yr then (1 : ℂ) else 0) * ψ r yr)) =
        ((‖ψ r xr‖ ^ 2 : ℝ) : ℂ) := by
      intro xr
      rw [Finset.sum_eq_single xr]
      · simp only [↓reduceIte, one_mul]
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
      · intro yr _ hyr; simp [Ne.symm hyr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu : ∑ xr : ABNSystem (2 ^ k) D, ‖ψ r xr‖ ^ 2 = 1 := hunit r hne
    simp_rw [hcoll, ← Complex.ofReal_sum, hu, Complex.ofReal_one]
  rw [hrest, mul_one]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun xr _ => (Finset.mul_sum _ _ _).symm

theorem liftBlockMat_abnBellProj {k D : ℕ} (hkD : k ≤ D)
    (r₀ : Fin (2 ^ (D - k))) (ℓ : Fin D) (u : Fin (2 ^ k)) (p : ABNBellLabel) :
    abnBellProj ℓ (mkWire hkD r₀ u) p = liftBlockMat hkD r₀ (abnBellProj ℓ u p) := by
  ext x y
  unfold abnBellProj liftBlockMat
  simp only [Matrix.of_apply]
  have hiff :
      (x.2 = y.2 ∧
        ∀ (ℓ' : Fin D) (j' : Fin (2 ^ D)) (h : Fin 2),
          (ℓ', j') ≠ (ℓ, mkWire hkD r₀ u) → x.1 (ℓ', j', h) = y.1 (ℓ', j', h)) ↔
      ((∀ r : Fin (2 ^ (D - k)), r ≠ r₀ → sysBlockEquiv hkD x r = sysBlockEquiv hkD y r) ∧
       ((sysBlockEquiv hkD x r₀).2 = (sysBlockEquiv hkD y r₀).2 ∧
        ∀ (ℓ' : Fin D) (u' : Fin (2 ^ k)) (h : Fin 2),
          (ℓ', u') ≠ (ℓ, u) →
            (sysBlockEquiv hkD x r₀).1 (ℓ', u', h) = (sysBlockEquiv hkD y r₀).1 (ℓ', u', h))) := by
    constructor
    · rintro ⟨hy, hb⟩
      refine ⟨fun r hr => Prod.ext ?_ ?_, ?_, ?_⟩
      · funext ⟨ℓ', u', h⟩
        dsimp [sysBlockEquiv, blockBulkSlice]
        refine hb ℓ' (mkWire hkD r u') h fun heq => hr ?_
        have := congrArg (wireBlock hkD) (Prod.mk.inj heq).2
        simpa using this
      · funext u'
        dsimp [sysBlockEquiv, blockSlice]; rw [hy]
      · funext u'
        dsimp [sysBlockEquiv, blockSlice]; rw [hy]
      · intro ℓ' u' h hne
        dsimp [sysBlockEquiv, blockBulkSlice]
        refine hb ℓ' (mkWire hkD r₀ u') h fun heq => hne (Prod.ext (Prod.mk.inj heq).1 ?_)
        have := congrArg (wireLocal k) (Prod.mk.inj heq).2
        simpa using this
    · rintro ⟨hother, hy0, hb0⟩
      refine ⟨?_, ?_⟩
      · funext w
        rw [← mkWire_block_local hkD w]
        by_cases hr : wireBlock hkD w = r₀
        · rw [hr]
          exact congrFun hy0 (wireLocal k w)
        · exact congrFun (congrArg Prod.snd (hother (wireBlock hkD w) hr)) (wireLocal k w)
      · intro ℓ' j' h hne
        rw [← mkWire_block_local hkD j']
        by_cases hr : wireBlock hkD j' = r₀
        · rw [hr]
          refine hb0 ℓ' (wireLocal k j') h fun heq => hne (Prod.ext (Prod.mk.inj heq).1 ?_)
          rw [← mkWire_block_local hkD j', hr, (Prod.mk.inj heq).2]
        · exact congrFun (congrArg Prod.fst (hother (wireBlock hkD j') hr))
            (ℓ', wireLocal k j', h)
  by_cases hc : x.2 = y.2 ∧
      ∀ (ℓ' : Fin D) (j' : Fin (2 ^ D)) (h : Fin 2),
        (ℓ', j') ≠ (ℓ, mkWire hkD r₀ u) → x.1 (ℓ', j', h) = y.1 (ℓ', j', h)
  · obtain ⟨h1, h2⟩ := hiff.mp hc
    rw [ite_true_of hc, ite_true_of h1,
      ite_true_of h2]
    rfl
  · rw [ite_false_of hc]
    split_ifs with h1 h2
    · exact absurd (hiff.mpr ⟨h1, h2⟩) hc
    · rfl
    · rfl

theorem liftBlockMat_abnLambda {k D : ℕ} (hkD : k ≤ D)
    (r₀ : Fin (2 ^ (D - k))) (ℓ : Fin D) (u : Fin (2 ^ k)) (δ : ℝ) :
    abnLambda ℓ (mkWire hkD r₀ u) δ = liftBlockMat hkD r₀ (abnLambda ℓ u δ) := by
  unfold abnLambda
  simp only [liftBlockMat_abnBellProj, liftBlockMat_add, liftBlockMat_smul]

theorem liftBlockMat_abnGatePropTerm {k D : ℕ} (hkD : k ≤ D)
    (r₀ : Fin (2 ^ (D - k))) (ℓ : Fin D) (g₀ : ABNTwoQubitGate (2 ^ k)) (δ : ℝ) :
    abnGatePropTerm ℓ (liftBlockGate hkD r₀ g₀) δ =
      liftBlockMat hkD r₀ (abnGatePropTerm ℓ g₀ δ) := by
  by_cases hlt : ℓ.1 + 1 < D
  · let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
    have hP : abnBulkChoiProj ℓ hlt (liftBlockGate hkD r₀ g₀) =
        liftBlockMat hkD r₀ (abnBulkChoiProj ℓ hlt g₀) := by
      ext x y
      unfold abnBulkChoiProj liftBlockMat
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
      have hiff :
          (x.2 = y.2 ∧
            ∀ (l : Fin D) (w : Fin (2 ^ D)) (h : Fin 2),
              (l, w, h) ≠ (ℓ, mkWire hkD r₀ g₀.j₁, 1) →
              (l, w, h) ≠ (ℓ, mkWire hkD r₀ g₀.j₂, 1) →
              (l, w, h) ≠ (ℓ', mkWire hkD r₀ g₀.j₁, 0) →
              (l, w, h) ≠ (ℓ', mkWire hkD r₀ g₀.j₂, 0) →
              x.1 (l, w, h) = y.1 (l, w, h)) ↔
          ((∀ r : Fin (2 ^ (D - k)), r ≠ r₀ → sysBlockEquiv hkD x r = sysBlockEquiv hkD y r) ∧
           ((sysBlockEquiv hkD x r₀).2 = (sysBlockEquiv hkD y r₀).2 ∧
            ∀ (l : Fin D) (u : Fin (2 ^ k)) (h : Fin 2),
              (l, u, h) ≠ (ℓ, g₀.j₁, 1) → (l, u, h) ≠ (ℓ, g₀.j₂, 1) →
              (l, u, h) ≠ (ℓ', g₀.j₁, 0) → (l, u, h) ≠ (ℓ', g₀.j₂, 0) →
              (sysBlockEquiv hkD x r₀).1 (l, u, h) = (sysBlockEquiv hkD y r₀).1 (l, u, h))) := by
        constructor
        · rintro ⟨hy, hb⟩
          refine ⟨fun r hr => Prod.ext ?_ ?_, ?_, ?_⟩
          · funext ⟨l, u, h⟩
            dsimp [sysBlockEquiv, blockBulkSlice]
            have hne_r : ∀ u', (l, mkWire hkD r u, h) ≠ (ℓ, mkWire hkD r₀ u', 1) ∧
                (l, mkWire hkD r u, h) ≠ (ℓ', mkWire hkD r₀ u', 0) := by
              intro u'
              constructor <;> intro heq <;> apply hr
              · have := congrArg (wireBlock hkD) (Prod.mk.inj (Prod.mk.inj heq).2).1
                simpa using this
              · have := congrArg (wireBlock hkD) (Prod.mk.inj (Prod.mk.inj heq).2).1
                simpa using this
            exact hb l (mkWire hkD r u) h (hne_r g₀.j₁).1 (hne_r g₀.j₂).1
              (hne_r g₀.j₁).2 (hne_r g₀.j₂).2
          · funext u; dsimp [sysBlockEquiv, blockSlice]; rw [hy]
          · funext u; dsimp [sysBlockEquiv, blockSlice]; rw [hy]
          · intro l u h a b c d
            dsimp [sysBlockEquiv, blockBulkSlice]
            have hmk : ∀ (la : Fin D) (ua : Fin (2 ^ k)) (ha : Fin 2),
                (l, u, h) ≠ (la, ua, ha) → (l, mkWire hkD r₀ u, h) ≠ (la, mkWire hkD r₀ ua, ha) := by
              intro la ua ha hne heq
              apply hne
              have h1 := (Prod.mk.inj heq).1
              have h2 := congrArg (wireLocal k) (Prod.mk.inj (Prod.mk.inj heq).2).1
              have h3 := (Prod.mk.inj (Prod.mk.inj heq).2).2
              simp at h2
              exact Prod.ext h1 (Prod.ext h2 h3)
            exact hb l (mkWire hkD r₀ u) h (hmk _ _ _ a) (hmk _ _ _ b) (hmk _ _ _ c) (hmk _ _ _ d)
        · rintro ⟨hother, hy0, hb0⟩
          refine ⟨?_, ?_⟩
          · funext w
            rw [← mkWire_block_local hkD w]
            by_cases hr : wireBlock hkD w = r₀
            · rw [hr]; exact congrFun hy0 (wireLocal k w)
            · exact congrFun (congrArg Prod.snd (hother (wireBlock hkD w) hr)) (wireLocal k w)
          · intro l w h a b c d
            rw [← mkWire_block_local hkD w]
            by_cases hr : wireBlock hkD w = r₀
            · rw [hr]
              have humk : ∀ (la : Fin D) (ua : Fin (2 ^ k)) (ha : Fin 2),
                  (l, w, h) ≠ (la, mkWire hkD r₀ ua, ha) → (l, wireLocal k w, h) ≠ (la, ua, ha) := by
                intro la ua ha hne heq
                apply hne
                rw [← mkWire_block_local hkD w, hr, (Prod.mk.inj heq).1,
                  (Prod.mk.inj (Prod.mk.inj heq).2).1, (Prod.mk.inj (Prod.mk.inj heq).2).2]
              exact hb0 l (wireLocal k w) h (humk _ _ _ a) (humk _ _ _ b)
                (humk _ _ _ c) (humk _ _ _ d)
            · exact congrFun (congrArg Prod.fst (hother (wireBlock hkD w) hr))
                (l, wireLocal k w, h)
      by_cases hc : x.2 = y.2 ∧
          ∀ (l : Fin D) (w : Fin (2 ^ D)) (h : Fin 2),
            (l, w, h) ≠ (ℓ, mkWire hkD r₀ g₀.j₁, 1) →
            (l, w, h) ≠ (ℓ, mkWire hkD r₀ g₀.j₂, 1) →
            (l, w, h) ≠ (ℓ', mkWire hkD r₀ g₀.j₁, 0) →
            (l, w, h) ≠ (ℓ', mkWire hkD r₀ g₀.j₂, 0) →
            x.1 (l, w, h) = y.1 (l, w, h)
      · obtain ⟨h1, h2⟩ := hiff.mp hc
        have hc' : x.2 = y.2 ∧
            ∀ (l : Fin D) (w : Fin (2 ^ D)) (h : Fin 2),
              (l, w, h) ≠ (ℓ, (liftBlockGate hkD r₀ g₀).j₁, 1) →
              (l, w, h) ≠ (ℓ, (liftBlockGate hkD r₀ g₀).j₂, 1) →
              (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, (liftBlockGate hkD r₀ g₀).j₁, 0) →
              (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, (liftBlockGate hkD r₀ g₀).j₂, 0) →
              x.1 (l, w, h) = y.1 (l, w, h) := hc
        have h2' : (sysBlockEquiv hkD x r₀).2 = (sysBlockEquiv hkD y r₀).2 ∧
            ∀ (l : Fin D) (w : Fin (2 ^ k)) (h : Fin 2),
              (l, w, h) ≠ (ℓ, g₀.j₁, 1) → (l, w, h) ≠ (ℓ, g₀.j₂, 1) →
              (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, g₀.j₁, 0) → (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, g₀.j₂, 0) →
              (sysBlockEquiv hkD x r₀).1 (l, w, h) = (sysBlockEquiv hkD y r₀).1 (l, w, h) := h2
        rw [ite_true_of hc', ite_true_of h1, ite_true_of h2']
        rfl
      · have hc' : ¬ (x.2 = y.2 ∧
            ∀ (l : Fin D) (w : Fin (2 ^ D)) (h : Fin 2),
              (l, w, h) ≠ (ℓ, (liftBlockGate hkD r₀ g₀).j₁, 1) →
              (l, w, h) ≠ (ℓ, (liftBlockGate hkD r₀ g₀).j₂, 1) →
              (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, (liftBlockGate hkD r₀ g₀).j₁, 0) →
              (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, (liftBlockGate hkD r₀ g₀).j₂, 0) →
              x.1 (l, w, h) = y.1 (l, w, h)) := hc
        rw [ite_false_of hc']
        by_cases h1 : ∀ r : Fin (2 ^ (D - k)), r ≠ r₀ → sysBlockEquiv hkD x r = sysBlockEquiv hkD y r
        · rw [ite_true_of h1]
          have nh2 : ¬ ((sysBlockEquiv hkD x r₀).2 = (sysBlockEquiv hkD y r₀).2 ∧
              ∀ (l : Fin D) (w : Fin (2 ^ k)) (h : Fin 2),
                (l, w, h) ≠ (ℓ, g₀.j₁, 1) → (l, w, h) ≠ (ℓ, g₀.j₂, 1) →
                (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, g₀.j₁, 0) → (l, w, h) ≠ (⟨ℓ.1 + 1, hlt⟩, g₀.j₂, 0) →
                (sysBlockEquiv hkD x r₀).1 (l, w, h) = (sysBlockEquiv hkD y r₀).1 (l, w, h)) :=
            fun h2 => hc (hiff.mpr ⟨h1, h2⟩)
          rw [ite_false_of nh2]
        · rw [ite_false_of h1]
    have hdef1 : abnGatePropTerm ℓ (liftBlockGate hkD r₀ g₀) δ =
        (abnLambda ℓ (mkWire hkD r₀ g₀.j₁) δ * abnLambda ℓ (mkWire hkD r₀ g₀.j₂) δ *
          abnLambda ℓ' (mkWire hkD r₀ g₀.j₁) δ * abnLambda ℓ' (mkWire hkD r₀ g₀.j₂) δ) *
        (1 - abnBulkChoiProj ℓ hlt (liftBlockGate hkD r₀ g₀)) *
        (abnLambda ℓ (mkWire hkD r₀ g₀.j₁) δ * abnLambda ℓ (mkWire hkD r₀ g₀.j₂) δ *
          abnLambda ℓ' (mkWire hkD r₀ g₀.j₁) δ * abnLambda ℓ' (mkWire hkD r₀ g₀.j₂) δ) := by
      unfold abnGatePropTerm abnBulkChoiProj; simp only [hlt, ↓reduceDIte]; rfl
    have hdef0 : abnGatePropTerm ℓ g₀ δ =
        (abnLambda ℓ g₀.j₁ δ * abnLambda ℓ g₀.j₂ δ *
          abnLambda ℓ' g₀.j₁ δ * abnLambda ℓ' g₀.j₂ δ) *
        (1 - abnBulkChoiProj ℓ hlt g₀) *
        (abnLambda ℓ g₀.j₁ δ * abnLambda ℓ g₀.j₂ δ *
          abnLambda ℓ' g₀.j₁ δ * abnLambda ℓ' g₀.j₂ δ) := by
      unfold abnGatePropTerm abnBulkChoiProj; simp only [hlt, ↓reduceDIte]; rfl
    rw [hdef1, hdef0, hP]
    simp only [liftBlockMat_abnLambda, liftBlockMat_mul, liftBlockMat_sub, liftBlockMat_one]
  · have hP : abnFinalChoiProj ℓ (liftBlockGate hkD r₀ g₀) =
        liftBlockMat hkD r₀ (abnFinalChoiProj ℓ g₀) := by
      ext x y
      unfold abnFinalChoiProj liftBlockMat
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
      have hiff :
          ((∀ w : Fin (2 ^ D), w ≠ mkWire hkD r₀ g₀.j₁ → w ≠ mkWire hkD r₀ g₀.j₂ → x.2 w = y.2 w) ∧
            ∀ (l : Fin D) (w : Fin (2 ^ D)) (h : Fin 2),
              (l, w, h) ≠ (ℓ, mkWire hkD r₀ g₀.j₁, 1) →
              (l, w, h) ≠ (ℓ, mkWire hkD r₀ g₀.j₂, 1) →
              x.1 (l, w, h) = y.1 (l, w, h)) ↔
          ((∀ r : Fin (2 ^ (D - k)), r ≠ r₀ → sysBlockEquiv hkD x r = sysBlockEquiv hkD y r) ∧
           ((∀ u : Fin (2 ^ k), u ≠ g₀.j₁ → u ≠ g₀.j₂ →
              (sysBlockEquiv hkD x r₀).2 u = (sysBlockEquiv hkD y r₀).2 u) ∧
            ∀ (l : Fin D) (u : Fin (2 ^ k)) (h : Fin 2),
              (l, u, h) ≠ (ℓ, g₀.j₁, 1) → (l, u, h) ≠ (ℓ, g₀.j₂, 1) →
              (sysBlockEquiv hkD x r₀).1 (l, u, h) = (sysBlockEquiv hkD y r₀).1 (l, u, h))) := by
        constructor
        · rintro ⟨hy, hb⟩
          refine ⟨fun r hr => Prod.ext ?_ ?_, ?_, ?_⟩
          · funext ⟨l, u, h⟩
            dsimp [sysBlockEquiv, blockBulkSlice]
            have hne_r : ∀ u', (l, mkWire hkD r u, h) ≠ (ℓ, mkWire hkD r₀ u', 1) := by
              intro u' heq; apply hr
              have := congrArg (wireBlock hkD) (Prod.mk.inj (Prod.mk.inj heq).2).1
              simpa using this
            exact hb l (mkWire hkD r u) h (hne_r g₀.j₁) (hne_r g₀.j₂)
          · funext u
            dsimp [sysBlockEquiv, blockSlice]
            have hne_w : ∀ u', mkWire hkD r u ≠ mkWire hkD r₀ u' := by
              intro u' heq; apply hr
              have := congrArg (wireBlock hkD) heq; simpa using this
            exact hy (mkWire hkD r u) (hne_w g₀.j₁) (hne_w g₀.j₂)
          · intro u a b
            dsimp [sysBlockEquiv, blockSlice]
            refine hy (mkWire hkD r₀ u) (fun heq => a ?_) (fun heq => b ?_)
            · have := congrArg (wireLocal k) heq; simpa using this
            · have := congrArg (wireLocal k) heq; simpa using this
          · intro l u h a b
            dsimp [sysBlockEquiv, blockBulkSlice]
            have hmk : ∀ ua, (l, u, h) ≠ (ℓ, ua, 1) →
                (l, mkWire hkD r₀ u, h) ≠ (ℓ, mkWire hkD r₀ ua, 1) := by
              intro ua hne heq; apply hne
              have h1 := (Prod.mk.inj heq).1
              have h2 := congrArg (wireLocal k) (Prod.mk.inj (Prod.mk.inj heq).2).1
              have h3 := (Prod.mk.inj (Prod.mk.inj heq).2).2
              simp at h2
              exact Prod.ext h1 (Prod.ext h2 h3)
            exact hb l (mkWire hkD r₀ u) h (hmk _ a) (hmk _ b)
        · rintro ⟨hother, hy0, hb0⟩
          refine ⟨?_, ?_⟩
          · intro w a b
            rw [← mkWire_block_local hkD w]
            by_cases hr : wireBlock hkD w = r₀
            · rw [hr]
              refine hy0 (wireLocal k w) (fun heq => a ?_) (fun heq => b ?_)
              · rw [← mkWire_block_local hkD w, hr, heq]
              · rw [← mkWire_block_local hkD w, hr, heq]
            · exact congrFun (congrArg Prod.snd (hother (wireBlock hkD w) hr)) (wireLocal k w)
          · intro l w h a b
            rw [← mkWire_block_local hkD w]
            by_cases hr : wireBlock hkD w = r₀
            · rw [hr]
              have humk : ∀ ua, (l, w, h) ≠ (ℓ, mkWire hkD r₀ ua, 1) →
                  (l, wireLocal k w, h) ≠ (ℓ, ua, 1) := by
                intro ua hne heq; apply hne
                rw [← mkWire_block_local hkD w, hr, (Prod.mk.inj heq).1,
                  (Prod.mk.inj (Prod.mk.inj heq).2).1, (Prod.mk.inj (Prod.mk.inj heq).2).2]
              exact hb0 l (wireLocal k w) h (humk _ a) (humk _ b)
            · exact congrFun (congrArg Prod.fst (hother (wireBlock hkD w) hr))
                (l, wireLocal k w, h)
      by_cases hc :
          (∀ w : Fin (2 ^ D), w ≠ mkWire hkD r₀ g₀.j₁ → w ≠ mkWire hkD r₀ g₀.j₂ → x.2 w = y.2 w) ∧
          ∀ (l : Fin D) (w : Fin (2 ^ D)) (h : Fin 2),
            (l, w, h) ≠ (ℓ, mkWire hkD r₀ g₀.j₁, 1) →
            (l, w, h) ≠ (ℓ, mkWire hkD r₀ g₀.j₂, 1) →
            x.1 (l, w, h) = y.1 (l, w, h)
      · obtain ⟨h1, h2⟩ := hiff.mp hc
        have hc' :
            (∀ w : Fin (2 ^ D), w ≠ (liftBlockGate hkD r₀ g₀).j₁ →
              w ≠ (liftBlockGate hkD r₀ g₀).j₂ → x.2 w = y.2 w) ∧
            ∀ (l : Fin D) (w : Fin (2 ^ D)) (h : Fin 2),
              (l, w, h) ≠ (ℓ, (liftBlockGate hkD r₀ g₀).j₁, 1) →
              (l, w, h) ≠ (ℓ, (liftBlockGate hkD r₀ g₀).j₂, 1) →
              x.1 (l, w, h) = y.1 (l, w, h) := hc
        rw [ite_true_of hc', ite_true_of h1, ite_true_of h2]
        rfl
      · have hc' : ¬ (
            (∀ w : Fin (2 ^ D), w ≠ (liftBlockGate hkD r₀ g₀).j₁ →
              w ≠ (liftBlockGate hkD r₀ g₀).j₂ → x.2 w = y.2 w) ∧
            ∀ (l : Fin D) (w : Fin (2 ^ D)) (h : Fin 2),
              (l, w, h) ≠ (ℓ, (liftBlockGate hkD r₀ g₀).j₁, 1) →
              (l, w, h) ≠ (ℓ, (liftBlockGate hkD r₀ g₀).j₂, 1) →
              x.1 (l, w, h) = y.1 (l, w, h)) := hc
        rw [ite_false_of hc']
        by_cases h1 : ∀ r : Fin (2 ^ (D - k)), r ≠ r₀ → sysBlockEquiv hkD x r = sysBlockEquiv hkD y r
        · rw [ite_true_of h1]
          have nh2 : ¬ (
              (∀ w : Fin (2 ^ k), w ≠ g₀.j₁ → w ≠ g₀.j₂ →
                (sysBlockEquiv hkD x r₀).2 w = (sysBlockEquiv hkD y r₀).2 w) ∧
              ∀ (l : Fin D) (w : Fin (2 ^ k)) (h : Fin 2),
                (l, w, h) ≠ (ℓ, g₀.j₁, 1) → (l, w, h) ≠ (ℓ, g₀.j₂, 1) →
                (sysBlockEquiv hkD x r₀).1 (l, w, h) = (sysBlockEquiv hkD y r₀).1 (l, w, h)) :=
            fun h2 => hc (hiff.mpr ⟨h1, h2⟩)
          rw [ite_false_of nh2]
        · rw [ite_false_of h1]
    have hdef1 : abnGatePropTerm ℓ (liftBlockGate hkD r₀ g₀) δ =
        (abnLambda ℓ (mkWire hkD r₀ g₀.j₁) δ * abnLambda ℓ (mkWire hkD r₀ g₀.j₂) δ) *
        (1 - abnFinalChoiProj ℓ (liftBlockGate hkD r₀ g₀)) *
        (abnLambda ℓ (mkWire hkD r₀ g₀.j₁) δ * abnLambda ℓ (mkWire hkD r₀ g₀.j₂) δ) := by
      unfold abnGatePropTerm abnFinalChoiProj; simp only [hlt, ↓reduceDIte]; rfl
    have hdef0 : abnGatePropTerm ℓ g₀ δ =
        (abnLambda ℓ g₀.j₁ δ * abnLambda ℓ g₀.j₂ δ) *
        (1 - abnFinalChoiProj ℓ g₀) *
        (abnLambda ℓ g₀.j₁ δ * abnLambda ℓ g₀.j₂ δ) := by
      unfold abnGatePropTerm abnFinalChoiProj; simp only [hlt, ↓reduceDIte]
    rw [hdef1, hdef0, hP]
    simp only [liftBlockMat_abnLambda, liftBlockMat_mul, liftBlockMat_sub, liftBlockMat_one]

/-! ## 3. Disjoint-Wire Layer Factorization (`ActsOutsidePair`) and `blockPartialState` -/

/-- Zero out wire coordinates `j₁` and `j₂` of an `m`-qubit bitstring. -/
def zeroOnPair {m : ℕ} (j₁ j₂ : Fin m) (x : ABNOut m) : ABNOut m :=
  fun w => if w = j₁ ∨ w = j₂ then 0 else x w

@[simp] theorem zeroOnPair_idem {m : ℕ} (j₁ j₂ : Fin m) (x : ABNOut m) :
    zeroOnPair j₁ j₂ (zeroOnPair j₁ j₂ x) = zeroOnPair j₁ j₂ x := by
  funext w; unfold zeroOnPair; split_ifs <;> rfl

/-- Overwrite wire coordinates `(j₁, j₂)` of `x` with `ab : Fin 2 × Fin 2` (`j₁ ≠ j₂`). -/
def setOnPair {m : ℕ} (j₁ j₂ : Fin m) (x : ABNOut m) (ab : Fin 2 × Fin 2) : ABNOut m :=
  fun w => if w = j₁ then ab.1 else if w = j₂ then ab.2 else x w

@[simp] theorem zeroOnPair_setOnPair {m : ℕ} (j₁ j₂ : Fin m) (x : ABNOut m) (ab : Fin 2 × Fin 2) :
    zeroOnPair j₁ j₂ (setOnPair j₁ j₂ x ab) = zeroOnPair j₁ j₂ x := by
  funext w
  unfold zeroOnPair setOnPair
  by_cases h1 : w = j₁
  · subst h1; simp
  · by_cases h2 : w = j₂
    · subst h2; simp
    · simp [h1, h2]

/-- An `m`-qubit operator `M` acts exclusively on wires outside `{j₁, j₂}`. -/
def ActsOutsidePair {m : ℕ} (j₁ j₂ : Fin m) (M : Matrix (ABNOut m) (ABNOut m) ℂ) : Prop :=
  ∀ x z : ABNOut m,
    M x z = if x j₁ = z j₁ ∧ x j₂ = z j₂ then M (zeroOnPair j₁ j₂ x) (zeroOnPair j₁ j₂ z) else 0

theorem actsOutsidePair_one {m : ℕ} (j₁ j₂ : Fin m) :
    ActsOutsidePair j₁ j₂ (1 : Matrix (ABNOut m) (ABNOut m) ℂ) := by
  intro x z
  by_cases hxz : x = z
  · subst hxz; simp
  · simp only [Matrix.one_apply, hxz, ↓reduceIte]
    split_ifs with hp h0
    · exfalso; apply hxz
      funext w
      by_cases h1 : w = j₁
      · subst h1; exact hp.1
      · by_cases h2 : w = j₂
        · subst h2; exact hp.2
        · have hw := congrFun h0 w
          simpa [zeroOnPair, h1, h2] using hw
    · rfl
    · rfl

theorem actsOutsidePair_abnGateUnitary {m : ℕ} {j₁ j₂ : Fin m} {h : ABNTwoQubitGate m}
    (hd : j₁ ≠ h.j₁ ∧ j₁ ≠ h.j₂ ∧ j₂ ≠ h.j₁ ∧ j₂ ≠ h.j₂) :
    ActsOutsidePair j₁ j₂ (abnGateUnitary h) := by
  rcases hd with ⟨h11, h12, h21, h22⟩
  intro x z
  unfold abnGateUnitary
  simp only [Matrix.of_apply]
  have hx1 : zeroOnPair j₁ j₂ x h.j₁ = x h.j₁ := by
    simp [zeroOnPair, Ne.symm h11, Ne.symm h21]
  have hx2 : zeroOnPair j₁ j₂ x h.j₂ = x h.j₂ := by
    simp [zeroOnPair, Ne.symm h12, Ne.symm h22]
  have hz1 : zeroOnPair j₁ j₂ z h.j₁ = z h.j₁ := by
    simp [zeroOnPair, Ne.symm h11, Ne.symm h21]
  have hz2 : zeroOnPair j₁ j₂ z h.j₂ = z h.j₂ := by
    simp [zeroOnPair, Ne.symm h12, Ne.symm h22]
  rw [hx1, hx2, hz1, hz2]
  by_cases hall : ∀ w : Fin m, w ≠ h.j₁ → w ≠ h.j₂ → x w = z w
  · have hp : x j₁ = z j₁ ∧ x j₂ = z j₂ := ⟨hall j₁ h11 h12, hall j₂ h21 h22⟩
    have hall0 : ∀ w : Fin m, w ≠ h.j₁ → w ≠ h.j₂ →
        zeroOnPair j₁ j₂ x w = zeroOnPair j₁ j₂ z w := by
      intro w hw1 hw2
      unfold zeroOnPair
      split_ifs
      · rfl
      · exact hall w hw1 hw2
    rw [ite_true_of hall, ite_true_of hp,
      ite_true_of hall0]
  · rw [ite_false_of hall]
    split_ifs with hp hall0
    · exfalso; apply hall
      intro w hw1 hw2
      by_cases hw_j1 : w = j₁
      · subst hw_j1; exact hp.1
      · by_cases hw_j2 : w = j₂
        · subst hw_j2; exact hp.2
        · have hw := hall0 w hw1 hw2
          simpa [zeroOnPair, hw_j1, hw_j2] using hw
    · rfl
    · rfl

theorem actsOutsidePair_mul {m : ℕ} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    {A B : Matrix (ABNOut m) (ABNOut m) ℂ}
    (hA : ActsOutsidePair j₁ j₂ A) (hB : ActsOutsidePair j₁ j₂ B) :
    ActsOutsidePair j₁ j₂ (A * B) := by
  intro x z
  by_cases hp : x j₁ = z j₁ ∧ x j₂ = z j₂
  · simp only [hp, and_self, ↓reduceIte, Matrix.mul_apply]
    let swapPair : ABNOut m ≃ ABNOut m :=
      { toFun := fun y w =>
          if w = j₁ then y j₁ + x j₁
          else if w = j₂ then y j₂ + x j₂
          else y w
        invFun := fun y w =>
          if w = j₁ then y j₁ + x j₁
          else if w = j₂ then y j₂ + x j₂
          else y w
        left_inv := fun y => by
          funext w
          by_cases hw1 : w = j₁
          · subst hw1; simp [add_assoc]
          · by_cases hw2 : w = j₂
            · subst hw2; simp [hw1, add_assoc]
            · simp [hw1, hw2]
        right_inv := fun y => by
          funext w
          by_cases hw1 : w = j₁
          · subst hw1; simp [add_assoc]
          · by_cases hw2 : w = j₂
            · subst hw2; simp [hw1, add_assoc]
            · simp [hw1, hw2] }
    rw [← Equiv.sum_comp swapPair]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hA x (swapPair y), hB (swapPair y) z,
      hA (zeroOnPair j₁ j₂ x) y, hB y (zeroOnPair j₁ j₂ z)]
    have hzero_swap : zeroOnPair j₁ j₂ (swapPair y) = zeroOnPair j₁ j₂ y := by
      funext w; unfold zeroOnPair; dsimp [swapPair]
      by_cases hw1 : w = j₁
      · subst hw1; simp
      · by_cases hw2 : w = j₂
        · subst hw2; simp
        · simp [hw1, hw2]
    rw [zeroOnPair_idem, zeroOnPair_idem, hzero_swap]
    have hj1_s : swapPair y j₁ = y j₁ + x j₁ := by dsimp [swapPair]; simp
    have hj2_s : swapPair y j₂ = y j₂ + x j₂ := by dsimp [swapPair]; simp [Ne.symm hne]
    have hj1_0x : zeroOnPair j₁ j₂ x j₁ = 0 := by simp [zeroOnPair]
    have hj2_0x : zeroOnPair j₁ j₂ x j₂ = 0 := by simp [zeroOnPair]
    have hj1_0z : zeroOnPair j₁ j₂ z j₁ = 0 := by simp [zeroOnPair]
    have hj2_0z : zeroOnPair j₁ j₂ z j₂ = 0 := by simp [zeroOnPair]
    rw [hj1_s, hj2_s, hj1_0x, hj2_0x, hj1_0z, hj2_0z, ← hp.1, ← hp.2]
    by_cases hy1 : y j₁ = 0
    · by_cases hy2 : y j₂ = 0
      · simp [hy1, hy2]
      · have hne2 : x j₂ ≠ y j₂ + x j₂ := by
          intro h; apply hy2
          have := congrArg (· + x j₂) h
          simpa [add_assoc] using this.symm
        simp [hy1, hy2, hne2]
    · have hne1 : x j₁ ≠ y j₁ + x j₁ := by
        intro h; apply hy1
        have := congrArg (· + x j₁) h
        simpa [add_assoc] using this.symm
      simp [hy1, hne1]
  · simp only [hp, ↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hA x y, hB y z]
    split_ifs with hxy hyz
    · exact absurd ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩ hp
    all_goals ring

theorem actsOutsidePair_mul_abnGateUnitary_entry {m : ℕ} (g₀ : ABNTwoQubitGate m)
    {R : Matrix (ABNOut m) (ABNOut m) ℂ} (hR : ActsOutsidePair g₀.j₁ g₀.j₂ R)
    (x z : ABNOut m) :
    (abnGateUnitary g₀ * R) x z =
      g₀.U (x g₀.j₁, x g₀.j₂) (z g₀.j₁, z g₀.j₂) *
        R (zeroOnPair g₀.j₁ g₀.j₂ x) (zeroOnPair g₀.j₁ g₀.j₂ z) ∧
    (R * abnGateUnitary g₀) x z =
      g₀.U (x g₀.j₁, x g₀.j₂) (z g₀.j₁, z g₀.j₂) *
        R (zeroOnPair g₀.j₁ g₀.j₂ x) (zeroOnPair g₀.j₁ g₀.j₂ z) := by
  constructor
  · rw [Matrix.mul_apply]
    let y₀ := setOnPair g₀.j₁ g₀.j₂ x (z g₀.j₁, z g₀.j₂)
    rw [Finset.sum_eq_single y₀]
    · rw [hR y₀ z]
      unfold abnGateUnitary
      simp only [Matrix.of_apply]
      have hy0_1 : y₀ g₀.j₁ = z g₀.j₁ := by simp [y₀, setOnPair]
      have hy0_2 : y₀ g₀.j₂ = z g₀.j₂ := by simp [y₀, setOnPair, Ne.symm g₀.hne]
      have hout : ∀ w : Fin m, w ≠ g₀.j₁ → w ≠ g₀.j₂ → x w = y₀ w := by
        intro w a b; simp [y₀, setOnPair, a, b]
      have hz0 : zeroOnPair g₀.j₁ g₀.j₂ y₀ = zeroOnPair g₀.j₁ g₀.j₂ x :=
        zeroOnPair_setOnPair g₀.j₁ g₀.j₂ x _
      rw [ite_true_of hout, hy0_1, hy0_2, hz0]
      simp
    · intro y _ hy_ne
      rw [hR y z]
      unfold abnGateUnitary
      simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; apply hy_ne
        funext w
        dsimp [y₀, setOnPair]
        by_cases a : w = g₀.j₁
        · subst a; simp [h2.1]
        · by_cases b : w = g₀.j₂
          · subst b; simp [a, h2.2]
          · simp [a, b, (h1 w a b).symm]
      all_goals ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.mul_apply]
    let y₁ := setOnPair g₀.j₁ g₀.j₂ z (x g₀.j₁, x g₀.j₂)
    rw [Finset.sum_eq_single y₁]
    · rw [hR x y₁]
      unfold abnGateUnitary
      simp only [Matrix.of_apply]
      have hy1_1 : y₁ g₀.j₁ = x g₀.j₁ := by simp [y₁, setOnPair]
      have hy1_2 : y₁ g₀.j₂ = x g₀.j₂ := by simp [y₁, setOnPair, Ne.symm g₀.hne]
      have hout : ∀ w : Fin m, w ≠ g₀.j₁ → w ≠ g₀.j₂ → y₁ w = z w := by
        intro w a b; simp [y₁, setOnPair, a, b]
      have hz1 : zeroOnPair g₀.j₁ g₀.j₂ y₁ = zeroOnPair g₀.j₁ g₀.j₂ z :=
        zeroOnPair_setOnPair g₀.j₁ g₀.j₂ z _
      rw [ite_true_of hout, hy1_1, hy1_2, hz1]
      simp only [and_self, ↓reduceIte]
      ring
    · intro y _ hy_ne
      rw [hR x y]
      unfold abnGateUnitary
      simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; apply hy_ne
        funext w
        dsimp [y₁, setOnPair]
        by_cases a : w = g₀.j₁
        · subst a; simp [h1.1.symm]
        · by_cases b : w = g₀.j₂
          · subst b; simp [a, h1.2.symm]
          · simp [a, b, h2 w a b]
      all_goals ring
    · intro h; exact absurd (Finset.mem_univ _) h

theorem actsOutsidePair_list_prod {m : ℕ} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (L : List (ABNTwoQubitGate m))
    (hdisj : ∀ h ∈ L, j₁ ≠ h.j₁ ∧ j₁ ≠ h.j₂ ∧ j₂ ≠ h.j₁ ∧ j₂ ≠ h.j₂) :
    ActsOutsidePair j₁ j₂ (L.map abnGateUnitary).prod := by
  induction L with
  | nil => exact actsOutsidePair_one j₁ j₂
  | cons h hs ih =>
      rw [List.map_cons, List.prod_cons]
      exact actsOutsidePair_mul hne
        (actsOutsidePair_abnGateUnitary (hdisj h List.mem_cons_self))
        (ih fun g hg => hdisj g (List.mem_cons_of_mem h hg))

/-- **Wire-Partition Layer Factorization:**
For any `L` satisfying `IsWirePartitionLayer L` and any gate `g₀ ∈ L`, there exists `R` acting
outside `{g₀.j₁, g₀.j₂}` such that
`(L.map abnGateUnitary).prod x z = g₀.U (x g₀.j₁, x g₀.j₂) (z g₀.j₁, z g₀.j₂) * R (zeroOnPair x) (zeroOnPair z)`. -/
theorem isWirePartitionLayer_prod_factor {m : ℕ} {L : List (ABNTwoQubitGate m)}
    (hL : IsWirePartitionLayer L) {g₀ : ABNTwoQubitGate m} (hg₀ : g₀ ∈ L) :
    ∃ R : Matrix (ABNOut m) (ABNOut m) ℂ,
      ActsOutsidePair g₀.j₁ g₀.j₂ R ∧
      ∀ x z : ABNOut m,
        (L.map abnGateUnitary).prod x z =
          g₀.U (x g₀.j₁, x g₀.j₂) (z g₀.j₁, z g₀.j₂) *
            R (zeroOnPair g₀.j₁ g₀.j₂ x) (zeroOnPair g₀.j₁ g₀.j₂ z) := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hg₀
  have hdisj_of_wire : ∀ w : Fin m, (w = g₀.j₁ ∨ w = g₀.j₂) →
      (∀ h ∈ L₁, w ≠ h.j₁ ∧ w ≠ h.j₂) ∧ (∀ h ∈ L₂, w ≠ h.j₁ ∧ w ≠ h.j₂) := by
    intro w hw
    have hcount := hL.2 w
    rw [List.filter_append, List.length_append, List.filter_cons] at hcount
    have htrue : decide (w = g₀.j₁ ∨ w = g₀.j₂) = true := decide_eq_true hw
    rw [htrue] at hcount
    simp only [↓reduceIte, List.length_cons] at hcount
    have hlen1 : (L₁.filter fun g => decide (w = g.j₁ ∨ w = g.j₂)).length = 0 := by omega
    have hlen2 : (L₂.filter fun g => decide (w = g.j₁ ∨ w = g.j₂)).length = 0 := by omega
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hlen1 hlen2
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · have hf := hlen1 h hh
      rw [decide_eq_true_eq] at hf; tauto
    · have hf := hlen2 h hh
      rw [decide_eq_true_eq] at hf; tauto
  obtain ⟨h1_L1, h1_L2⟩ := hdisj_of_wire g₀.j₁ (Or.inl rfl)
  obtain ⟨h2_L1, h2_L2⟩ := hdisj_of_wire g₀.j₂ (Or.inr rfl)
  have hR1 : ActsOutsidePair g₀.j₁ g₀.j₂ (L₁.map abnGateUnitary).prod :=
    actsOutsidePair_list_prod g₀.hne L₁ fun h hh =>
      ⟨(h1_L1 h hh).1, (h1_L1 h hh).2, (h2_L1 h hh).1, (h2_L1 h hh).2⟩
  have hR2 : ActsOutsidePair g₀.j₁ g₀.j₂ (L₂.map abnGateUnitary).prod :=
    actsOutsidePair_list_prod g₀.hne L₂ fun h hh =>
      ⟨(h1_L2 h hh).1, (h1_L2 h hh).2, (h2_L2 h hh).1, (h2_L2 h hh).2⟩
  refine ⟨(L₁.map abnGateUnitary).prod * (L₂.map abnGateUnitary).prod,
    actsOutsidePair_mul g₀.hne hR1 hR2, ?_⟩
  intro x z
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
  have hcomm : (L₁.map abnGateUnitary).prod * abnGateUnitary g₀ =
      abnGateUnitary g₀ * (L₁.map abnGateUnitary).prod := by
    ext a b
    have hboth := actsOutsidePair_mul_abnGateUnitary_entry g₀ hR1 a b
    exact hboth.2.trans hboth.1.symm
  rw [hcomm, Matrix.mul_assoc]
  exact (actsOutsidePair_mul_abnGateUnitary_entry g₀
    (actsOutsidePair_mul g₀.hne hR1 hR2) x z).1

/-! ## 4. Bell-Group Averaging, `blockPartialState`, and Single-Block Contractions -/

/-- Involutive group addition on `ABNBellLabel` (`≃ ℤ₂ × ℤ₂`). -/
def ABNBellLabel.xor : ABNBellLabel → ABNBellLabel → ABNBellLabel
  | .bI, q => q
  | p, .bI => p
  | .bX, .bX => .bI
  | .bX, .bXZ => .bZ
  | .bX, .bZ => .bXZ
  | .bXZ, .bX => .bZ
  | .bXZ, .bXZ => .bI
  | .bXZ, .bZ => .bX
  | .bZ, .bX => .bXZ
  | .bZ, .bXZ => .bX
  | .bZ, .bZ => .bI

theorem ABNBellLabel.xor_invol (p q : ABNBellLabel) : p.xor (p.xor q) = q := by
  cases p <;> cases q <;> rfl

/-- Averaging any function of `P : α → ABNBellLabel` over single-site updates at `loc₀`. -/
theorem sum_bell_avg_update {α : Type*} [Fintype α] [DecidableEq α]
    (loc₀ : α) (f : (α → ABNBellLabel) → ℂ) :
    (∑ P : α → ABNBellLabel, f P) =
      (4⁻¹ : ℂ) * ∑ P : α → ABNBellLabel, ∑ p : ABNBellLabel, f (Function.update P loc₀ p) := by
  have hshift : ∀ p : ABNBellLabel,
      (∑ P : α → ABNBellLabel, f (Function.update P loc₀ ((P loc₀).xor p))) =
      ∑ P : α → ABNBellLabel, f P := by
    intro p
    let eP : (α → ABNBellLabel) ≃ (α → ABNBellLabel) :=
      { toFun := fun P => Function.update P loc₀ ((P loc₀).xor p)
        invFun := fun P => Function.update P loc₀ ((P loc₀).xor p)
        left_inv := fun P => by
          funext x
          by_cases hx : x = loc₀
          · subst hx
            simp only [Function.update_self]
            cases P x <;> cases p <;> rfl
          · simp [hx]
        right_inv := fun P => by
          funext x
          by_cases hx : x = loc₀
          · subst hx
            simp only [Function.update_self]
            cases P x <;> cases p <;> rfl
          · simp [hx] }
    exact Equiv.sum_comp eP f
  have hinner : ∀ P : α → ABNBellLabel,
      (∑ p : ABNBellLabel, f (Function.update P loc₀ ((P loc₀).xor p))) =
      ∑ p : ABNBellLabel, f (Function.update P loc₀ p) := by
    intro P
    let ep : ABNBellLabel ≃ ABNBellLabel :=
      { toFun := fun p => (P loc₀).xor p
        invFun := fun p => (P loc₀).xor p
        left_inv := ABNBellLabel.xor_invol (P loc₀)
        right_inv := ABNBellLabel.xor_invol (P loc₀) }
    exact Equiv.sum_comp ep (fun q => f (Function.update P loc₀ q))
  symm
  simp_rw [← hinner]
  rw [Finset.sum_comm]
  simp_rw [hshift]
  rw [Finset.sum_const]
  have hcard : (Finset.univ : Finset ABNBellLabel).card = 4 := rfl
  rw [hcard]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Partially uniformized Bell weight on `D × m` locations where sites in `S` have uniform weight
`δ` across all four Bell labels. -/
def blockPartialWeight {m D : ℕ} (δ : ℝ) (S : Finset (Fin D × Fin m))
    (P : Fin D × Fin m → ABNBellLabel) : ℝ :=
  ((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ (D * m) *
    ∏ loc : Fin D × Fin m, if loc ∈ S then δ else (if P loc = .bI then 1 else δ)

theorem blockPartialWeight_empty {m D : ℕ} (δ : ℝ) (P : Fin D × Fin m → ABNBellLabel) :
    blockPartialWeight δ ∅ P = blockBellWeight δ P := by
  unfold blockPartialWeight blockBellWeight
  congr 1
  simp only [Finset.notMem_empty, ↓reduceIte]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

theorem blockPartialWeight_update_of_mem {m D : ℕ} (δ : ℝ) (S : Finset (Fin D × Fin m))
    (P : Fin D × Fin m → ABNBellLabel) {loc₀ : Fin D × Fin m} (hmem : loc₀ ∈ S)
    (p : ABNBellLabel) :
    blockPartialWeight δ S (Function.update P loc₀ p) = blockPartialWeight δ S P := by
  unfold blockPartialWeight
  congr 1
  refine Finset.prod_congr rfl fun loc _ => ?_
  by_cases h : loc = loc₀
  · subst h; simp [hmem]
  · simp [Function.update_of_ne h]

/-- Partially uniformized single-block shifted-EPR state on `2^k` wires. -/
def blockPartialState (D k : ℕ) (hk : 1 ≤ k) (δ : ℝ)
    (S : Finset (Fin D × Fin (2 ^ k))) : ABNVec (2 ^ k) D :=
  fun x =>
    ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
      ((blockPartialWeight δ S P : ℝ) : ℂ) *
        blockBulkBellVec P x.1 * blockBellCircuitVec k hk D P x.2

theorem blockPartialState_empty (D k : ℕ) (hk : 1 ≤ k) (δ : ℝ) :
    blockPartialState D k hk δ ∅ = blockGroundState D k hk δ := by
  funext x
  unfold blockPartialState blockGroundState
  simp_rw [blockPartialWeight_empty]

theorem abnBellProj_mulVec_bulkTerm {n D : ℕ} (ℓ : Fin D) (j : Fin n) (p : ABNBellLabel)
    (Q : Fin D × Fin n → ABNBellLabel) (f : ABNOut n → ℂ) (x : ABNSystem n D) :
    (abnBellProj ℓ j p *ᵥ (fun z : ABNSystem n D => blockBulkBellVec Q z.1 * f z.2)) x =
      if Q (ℓ, j) = p then blockBulkBellVec Q x.1 * f x.2 else 0 := by
  let P₀ : ({(ℓ, j)} : Finset (Fin D × Fin n)) → ABNBellLabel := fun _ => p
  have heq : abnBellProj ℓ j p = abnRegionBellProj {(ℓ, j)} P₀ := by
    ext a b
    unfold abnBellProj abnRegionBellProj
    simp only [Matrix.of_apply, Finset.mem_singleton]
    have hprod : (∏ loc : ({(ℓ, j)} : Finset (Fin D × Fin n)),
        (P₀ loc).vec (a.1 (loc.1.1, loc.1.2, 0), a.1 (loc.1.1, loc.1.2, 1)) *
          star ((P₀ loc).vec (b.1 (loc.1.1, loc.1.2, 0), b.1 (loc.1.1, loc.1.2, 1)))) =
        p.vec (a.1 (ℓ, j, 0), a.1 (ℓ, j, 1)) * star (p.vec (b.1 (ℓ, j, 0), b.1 (ℓ, j, 1))) := by
      have huniv : (Finset.univ : Finset ({(ℓ, j)} : Finset (Fin D × Fin n))) =
          {⟨(ℓ, j), Finset.mem_singleton_self _⟩} := by
        ext ⟨z, hz⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp hz
      rw [huniv, Finset.prod_singleton]
    rw [hprod]
  rw [heq, abnRegionBellProj_mulVec_bulkTerm]
  have hiff : (∀ loc : ({(ℓ, j)} : Finset (Fin D × Fin n)), Q loc.1 = P₀ loc) ↔ Q (ℓ, j) = p := by
    constructor
    · intro h; exact h ⟨(ℓ, j), Finset.mem_singleton_self _⟩
    · intro h ⟨z, hz⟩
      have hzeq : z = (ℓ, j) := Finset.mem_singleton.mp hz
      subst hzeq; exact h
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

theorem abnLambda_mulVec_bulkTerm {n D : ℕ} (ℓ : Fin D) (j : Fin n) (δ : ℝ)
    (Q : Fin D × Fin n → ABNBellLabel) (f : ABNOut n → ℂ) (x : ABNSystem n D) :
    (abnLambda ℓ j δ *ᵥ (fun z : ABNSystem n D => blockBulkBellVec Q z.1 * f z.2)) x =
      ((if Q (ℓ, j) = .bI then δ else 1 : ℝ) : ℂ) * (blockBulkBellVec Q x.1 * f x.2) := by
  unfold abnLambda
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    abnBellProj_mulVec_bulkTerm]
  cases Q (ℓ, j) <;> simp

theorem abnLambda_mulVec_blockPartialState (D k : ℕ) (hk : 1 ≤ k) (δ : ℝ)
    (S : Finset (Fin D × Fin (2 ^ k))) {ℓ : Fin D} {u : Fin (2 ^ k)}
    (hnot : (ℓ, u) ∉ S) :
    abnLambda ℓ u δ *ᵥ blockPartialState D k hk δ S =
      blockPartialState D k hk δ (insert (ℓ, u) S) := by
  funext x
  have hstate : blockPartialState D k hk δ S =
      ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
        ((blockPartialWeight δ S P : ℝ) : ℂ) •
          (fun z : ABNSystem (2 ^ k) D =>
            blockBulkBellVec P z.1 * blockBellCircuitVec k hk D P z.2) := by
    funext z
    unfold blockPartialState
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun P _ => by simp [smul_eq_mul, mul_assoc]
  rw [hstate]
  have hlin : ∀ (F : Finset (Fin D × Fin (2 ^ k) → ABNBellLabel))
      (g : (Fin D × Fin (2 ^ k) → ABNBellLabel) → ABNVec (2 ^ k) D),
      (abnLambda ℓ u δ *ᵥ ∑ P ∈ F, g P) x = ∑ P ∈ F, (abnLambda ℓ u δ *ᵥ g P) x := by
    intro F g
    induction F using Finset.induction_on with
    | empty => simp
    | @insert P s hP ih =>
        rw [Finset.sum_insert hP, Matrix.mulVec_add, Pi.add_apply, ih, Finset.sum_insert hP]
  rw [hlin]
  unfold blockPartialState
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abnLambda_mulVec_bulkTerm]
  have hwt : blockPartialWeight δ S P * (if P (ℓ, u) = .bI then δ else 1) =
      blockPartialWeight δ (insert (ℓ, u) S) P := by
    unfold blockPartialWeight
    rw [mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (ℓ, u))]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (ℓ, u))]
    have hrest : (∏ loc ∈ Finset.univ.erase (ℓ, u),
        if loc ∈ S then δ else if P loc = .bI then 1 else δ) =
      (∏ loc ∈ Finset.univ.erase (ℓ, u),
        if loc ∈ insert (ℓ, u) S then δ else if P loc = .bI then 1 else δ) := by
      refine Finset.prod_congr rfl fun loc hloc => ?_
      have hne : loc ≠ (ℓ, u) := (Finset.mem_erase.mp hloc).1
      simp [hne]
    rw [hrest]
    simp only [hnot, Finset.mem_insert_self, ↓reduceIte]
    cases P (ℓ, u) <;> simp [mul_comm]
  have hcast : ((blockPartialWeight δ (insert (ℓ, u) S) P : ℝ) : ℂ) =
      ((blockPartialWeight δ S P : ℝ) : ℂ) * ((if P (ℓ, u) = .bI then δ else 1 : ℝ) : ℂ) := by
    rw [← hwt, Complex.ofReal_mul]
  rw [hcast]
  ring

/-! ## 5. Prefix/Suffix Circuit Decomposition and Frustration-Freeness of `abnHParent` -/

theorem abnGateUnitary_eq_one_of_U_eq_one {m : ℕ} {g : ABNTwoQubitGate m} (hU : g.U = 1) :
    abnGateUnitary g = 1 := by
  ext x y
  unfold abnGateUnitary
  rw [hU]
  by_cases hxy : x = y
  · subst hxy; simp [Matrix.one_apply]
  · simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, hxy, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; apply hxy
      funext w
      by_cases a : w = g.j₁
      · subst a; exact h2.1
      · by_cases b : w = g.j₂
        · subst b; exact h2.2
        · exact h1 w a b
    · rfl
    · rfl

theorem blockLayerUnitary_eq_one_of_gt {k : ℕ} (hk : 1 ≤ k) {ℓ : ℕ} (hgt : k < ℓ) :
    blockLayerUnitary k hk ℓ = 1 := by
  unfold blockLayerUnitary
  have hall := blockLayerGates_eq_id_of_gt hk hgt
  have hprod_one : ∀ L : List (ABNTwoQubitGate (2 ^ k)),
      (∀ g ∈ L, g.U = 1) → (L.map abnGateUnitary).prod = 1 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro hL
        rw [List.map_cons, List.prod_cons,
          abnGateUnitary_eq_one_of_U_eq_one (hL g List.mem_cons_self),
          ih (fun h hh => hL h (List.mem_cons_of_mem g hh)), mul_one]
  exact hprod_one _ hall

/-- Prefix circuit vector up to depth `t ≤ D` for a fixed `D`-layer Bell assignment `P`. -/
def blockPrefixVec (D k : ℕ) (hk : 1 ≤ k)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) :
    ∀ (t : ℕ), t ≤ D → (ABNOut (2 ^ k) → ℂ)
  | 0, _ => zeroOutKet (2 ^ k)
  | t + 1, ht =>
      blockLayerUnitary k hk t *ᵥ
        (bellPauliStringOp (fun u => P (⟨t, ht⟩, u)) *ᵥ
          blockPrefixVec D k hk P t (Nat.le_of_succ_le ht))

theorem blockPrefixVec_eq_blockBellCircuitVec (D k : ℕ) (hk : 1 ≤ k)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) :
    ∀ (t : ℕ) (ht : t ≤ D),
      blockPrefixVec D k hk P t ht =
        blockBellCircuitVec k hk t (fun (i, u) => P (⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩, u))
  | 0, _ => rfl
  | t + 1, ht => by
      unfold blockPrefixVec blockBellCircuitVec
      dsimp only
      rw [blockPrefixVec_eq_blockBellCircuitVec D k hk P t (Nat.le_of_succ_le ht)]
      rfl

theorem blockPrefixVec_congr (D k : ℕ) (hk : 1 ≤ k)
    {P Q : Fin D × Fin (2 ^ k) → ABNBellLabel} :
    ∀ (t : ℕ) (ht : t ≤ D),
      (∀ (ℓ : Fin D) (u : Fin (2 ^ k)), ℓ.1 < t → P (ℓ, u) = Q (ℓ, u)) →
      blockPrefixVec D k hk P t ht = blockPrefixVec D k hk Q t ht
  | 0, _, _ => rfl
  | t + 1, ht, hPQ => by
      unfold blockPrefixVec
      have hlayer : (fun u => P (⟨t, ht⟩, u)) = (fun u => Q (⟨t, ht⟩, u)) := by
        funext u; exact hPQ ⟨t, ht⟩ u (Nat.lt_succ_self t)
      rw [hlayer,
        blockPrefixVec_congr D k hk t (Nat.le_of_succ_le ht)
          (fun ℓ u hlt => hPQ ℓ u (Nat.lt_succ_of_lt hlt))]

/-- Suffix circuit unitary from layer `t` up to `D` for a fixed `D`-layer Bell assignment `P`. -/
def blockAfterLayerMat (D k : ℕ) (hk : 1 ≤ k)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) (t : ℕ) :
    Matrix (ABNOut (2 ^ k)) (ABNOut (2 ^ k)) ℂ :=
  if ht : t < D then
    blockAfterLayerMat D k hk P (t + 1) *
      (blockLayerUnitary k hk t * bellPauliStringOp (fun u => P (⟨t, ht⟩, u)))
  else 1
termination_by D - t

theorem blockAfterLayerMat_of_lt {D k : ℕ} (hk : 1 ≤ k)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) {t : ℕ} (ht : t < D) :
    blockAfterLayerMat D k hk P t =
      blockAfterLayerMat D k hk P (t + 1) *
        (blockLayerUnitary k hk t * bellPauliStringOp (fun u => P (⟨t, ht⟩, u))) := by
  rw [blockAfterLayerMat]; simp [ht]

theorem blockAfterLayerMat_of_not_lt {D k : ℕ} (hk : 1 ≤ k)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) {t : ℕ} (ht : ¬ (t < D)) :
    blockAfterLayerMat D k hk P t = 1 := by
  rw [blockAfterLayerMat]; simp [ht]

theorem blockAfterLayerMat_congr (D k : ℕ) (hk : 1 ≤ k)
    {P Q : Fin D × Fin (2 ^ k) → ABNBellLabel} (t : ℕ)
    (hPQ : ∀ (ℓ : Fin D) (u : Fin (2 ^ k)), t ≤ ℓ.1 → P (ℓ, u) = Q (ℓ, u)) :
    blockAfterLayerMat D k hk P t = blockAfterLayerMat D k hk Q t := by
  induction h : D - t generalizing t with
  | zero =>
      have hnlt : ¬ (t < D) := by omega
      rw [blockAfterLayerMat_of_not_lt hk P hnlt, blockAfterLayerMat_of_not_lt hk Q hnlt]
  | succ d ih =>
      have hlt : t < D := by omega
      rw [blockAfterLayerMat_of_lt hk P hlt, blockAfterLayerMat_of_lt hk Q hlt]
      have hlayer : (fun u => P (⟨t, hlt⟩, u)) = (fun u => Q (⟨t, hlt⟩, u)) := by
        funext u; exact hPQ ⟨t, hlt⟩ u (le_refl t)
      rw [hlayer, ih (t + 1) (fun ℓ u hle => hPQ ℓ u (by omega)) (by omega)]

theorem blockAfterLayerMat_mulVec_prefix (D k : ℕ) (hk : 1 ≤ k)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) :
    ∀ (t : ℕ) (ht : t ≤ D),
      blockAfterLayerMat D k hk P t *ᵥ blockPrefixVec D k hk P t ht =
        blockBellCircuitVec k hk D P := by
  intro t
  induction h : D - t generalizing t with
  | zero =>
      intro ht
      have hteq : t = D := by omega
      subst hteq
      rw [blockAfterLayerMat_of_not_lt hk P (by omega), Matrix.one_mulVec,
        blockPrefixVec_eq_blockBellCircuitVec]
  | succ d ih =>
      intro ht
      have hlt : t < D := by omega
      rw [blockAfterLayerMat_of_lt hk P hlt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact ih (t + 1) (by omega) hlt

/-- Split an `m`-qubit string `x` into its part outside `{j₁, j₂}` (`j₁ ≠ j₂`) and `(x j₁, x j₂)`. -/
def pairSplitEquiv {m : ℕ} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    ABNOut m ≃ ({xr : ABNOut m // zeroOnPair j₁ j₂ xr = xr} × (Fin 2 × Fin 2)) where
  toFun x := (⟨zeroOnPair j₁ j₂ x, zeroOnPair_idem j₁ j₂ x⟩, (x j₁, x j₂))
  invFun p := setOnPair j₁ j₂ p.1.1 p.2
  left_inv x := by
    funext w
    unfold setOnPair zeroOnPair
    by_cases h1 : w = j₁
    · subst h1; simp
    · by_cases h2 : w = j₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv p := by
    rcases p with ⟨⟨xr, hxr⟩, ⟨a₁, a₂⟩⟩
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
    · dsimp only; rw [zeroOnPair_setOnPair, hxr]
    · simp [setOnPair]
    · simp [setOnPair, Ne.symm hne]

/-- Product of Bell Paulis on wires outside `{j₁, j₂}`. -/
def bellPauliOutsidePair {m : ℕ} (j₁ j₂ : Fin m) (Q : Fin m → ABNBellLabel)
    (x z : ABNOut m) : ℂ :=
  ∏ v ∈ (Finset.univ.erase j₁).erase j₂,
    (Q v).pauliMat (zeroOnPair j₁ j₂ x v) (zeroOnPair j₁ j₂ z v)

theorem bellPauliStringOp_update_pair {m : ℕ} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (Q : Fin m → ABNBellLabel) (p₁ p₂ : ABNBellLabel) (x z : ABNOut m) :
    bellPauliStringOp (Function.update (Function.update Q j₁ p₁) j₂ p₂) x z =
      bellPauliOutsidePair j₁ j₂ Q x z *
        p₁.pauliMat (x j₁) (z j₁) * p₂.pauliMat (x j₂) (z j₂) := by
  unfold bellPauliStringOp bellPauliOutsidePair
  simp only [Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
  have hj2_mem : j₂ ∈ Finset.univ.erase j₁ :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j₂⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hj2_mem]
  have h1 : Function.update (Function.update Q j₁ p₁) j₂ p₂ j₁ = p₁ := by
    rw [Function.update_of_ne hne, Function.update_self]
  have h2 : Function.update (Function.update Q j₁ p₁) j₂ p₂ j₂ = p₂ :=
    Function.update_self j₂ p₂ (Function.update Q j₁ p₁)
  rw [h1, h2]
  have hrest :
      (∏ v ∈ (Finset.univ.erase j₁).erase j₂,
        (Function.update (Function.update Q j₁ p₁) j₂ p₂ v).pauliMat (x v) (z v)) =
      ∏ v ∈ (Finset.univ.erase j₁).erase j₂,
        (Q v).pauliMat (zeroOnPair j₁ j₂ x v) (zeroOnPair j₁ j₂ z v) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv2 : v ≠ j₂ := (Finset.mem_erase.mp hv).1
    have hv1 : v ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    simp [zeroOnPair, hv1, hv2, Function.update_of_ne]
  rw [hrest]
  ring

/-- Single-block initialization frustration-freeness:
`P1_u *ᵥ (abnLambda 0 u δ *ᵥ blockGroundState D k hk δ) = 0`. -/
theorem blockInTerm_mulVec_blockGroundState_eq_zero {D k : ℕ} (hD : 0 < D) (hk : 1 ≤ k)
    (u : Fin (2 ^ k)) (δ : ℝ) :
    let ℓ0 : Fin D := ⟨0, hD⟩
    let P1 : ABNMat (2 ^ k) D := Matrix.diagonal fun x => if x.1 (ℓ0, u, 0) = 1 then 1 else 0
    (P1 * abnLambda ℓ0 u δ) *ᵥ blockGroundState D k hk δ = 0 := by
  dsimp only
  set ℓ0 : Fin D := ⟨0, hD⟩
  set P1 : ABNMat (2 ^ k) D := Matrix.diagonal fun x => if x.1 (ℓ0, u, 0) = 1 then 1 else 0
  rw [← Matrix.mulVec_mulVec, ← blockPartialState_empty D k hk δ,
    abnLambda_mulVec_blockPartialState D k hk δ ∅ (Finset.notMem_empty _)]
  funext ⟨b, y⟩
  simp only [P1, Pi.zero_apply, Matrix.mulVec_diagonal]
  split_ifs with hb1
  · rw [one_mul]
    unfold blockPartialState
    rw [sum_bell_avg_update (ℓ0, u)]
    suffices hinner_zero : ∀ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
        (∑ p : ABNBellLabel,
          ((blockPartialWeight δ (insert (ℓ0, u) ∅) (Function.update P (ℓ0, u) p) : ℝ) : ℂ) *
            blockBulkBellVec (Function.update P (ℓ0, u) p) b *
            blockBellCircuitVec k hk D (Function.update P (ℓ0, u) p) y) = 0 by
      simp_rw [hinner_zero, Finset.sum_const_zero, mul_zero]
    intro P
    have hwt : ∀ p : ABNBellLabel,
        blockPartialWeight δ (insert (ℓ0, u) ∅) (Function.update P (ℓ0, u) p) =
          blockPartialWeight δ (insert (ℓ0, u) ∅) P :=
      fun p => blockPartialWeight_update_of_mem δ _ P (Finset.mem_insert_self _ _) p
    have hbulk : ∀ p : ABNBellLabel,
        blockBulkBellVec (Function.update P (ℓ0, u) p) b =
          (∏ loc ∈ Finset.univ.erase (ℓ0, u),
            (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
          p.vec (b (ℓ0, u, 0), b (ℓ0, u, 1)) := by
      intro p
      unfold blockBulkBellVec
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (ℓ0, u)),
        Function.update_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun loc hloc => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hloc).1]
    set M_after := blockAfterLayerMat D k hk P 1 * blockLayerUnitary k hk 0
    have hcirc : ∀ p : ABNBellLabel,
        blockBellCircuitVec k hk D (Function.update P (ℓ0, u) p) y =
          ∑ z : ABNOut (2 ^ k),
            M_after y z *
              ((∏ v ∈ Finset.univ.erase u, (P (ℓ0, v)).pauliMat (z v) 0) *
                p.pauliMat (z u) 0) := by
      intro p
      let Q := Function.update P (ℓ0, u) p
      rw [← blockAfterLayerMat_mulVec_prefix D k hk Q 0 (Nat.zero_le D),
        blockAfterLayerMat_of_lt hk Q hD]
      have hafter : blockAfterLayerMat D k hk Q 1 = blockAfterLayerMat D k hk P 1 := by
        refine blockAfterLayerMat_congr D k hk 1 fun ℓ v hle => ?_
        have hne : (ℓ, v) ≠ (ℓ0, u) := by
          intro h; have := congrArg (Fin.val ∘ Prod.fst) h; dsimp [ℓ0] at this; omega
        exact Function.update_of_ne hne p P
      have h0 : ⟨0, hD⟩ = ℓ0 := rfl
      rw [hafter, h0]
      have hmv :
          ((blockAfterLayerMat D k hk P 1 *
            (blockLayerUnitary k hk 0 * bellPauliStringOp fun v => Q (ℓ0, v))) *ᵥ
              blockPrefixVec D k hk Q 0 (Nat.zero_le D)) y =
          (M_after *ᵥ (bellPauliStringOp (fun v => Q (ℓ0, v)) *ᵥ zeroOutKet (2 ^ k))) y := by
        dsimp only [M_after, blockPrefixVec]
        rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [hmv]
      simp only [Matrix.mulVec, dotProduct, zeroOutKet]
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      rw [Finset.sum_eq_single (0 : ABNOut (2 ^ k))]
      · simp only [↓reduceIte, mul_one, bellPauliStringOp, Matrix.of_apply, Pi.zero_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), mul_comm]
        have hQu : Q (ℓ0, u) = p := Function.update_self (ℓ0, u) p P
        rw [hQu]
        congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        have hne : (ℓ0, v) ≠ (ℓ0, u) := fun h => (Finset.mem_erase.mp hv).1 (Prod.mk.inj h).2
        have hQv : Q (ℓ0, v) = P (ℓ0, v) := Function.update_of_ne hne p P
        rw [hQv]
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hwt, hbulk, hcirc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hfactor : ∀ p : ABNBellLabel,
        ((blockPartialWeight δ (insert (ℓ0, u) ∅) P : ℝ) : ℂ) *
          ((∏ loc ∈ Finset.univ.erase (ℓ0, u),
            (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
            p.vec (b (ℓ0, u, 0), b (ℓ0, u, 1))) *
          (M_after y z *
            ((∏ v ∈ Finset.univ.erase u, (P (ℓ0, v)).pauliMat (z v) 0) *
              p.pauliMat (z u) 0)) =
        (((blockPartialWeight δ (insert (ℓ0, u) ∅) P : ℝ) : ℂ) *
          (∏ loc ∈ Finset.univ.erase (ℓ0, u),
            (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
          M_after y z *
          (∏ v ∈ Finset.univ.erase u, (P (ℓ0, v)).pauliMat (z v) 0)) *
        (p.vec (b (ℓ0, u, 0), b (ℓ0, u, 1)) * p.pauliMat (z u) 0) := fun _ => by ring
    simp_rw [hfactor, ← Finset.mul_sum, ABNBellLabel.sum_vec_mul_pauliMat, hb1]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [h10]
  · ring

/-- Overwrite the 4 final-layer Choi coordinates `(b(ℓ, j₁, 1), b(ℓ, j₂, 1)) := ab` and
`(y j₁, y j₂) := ab`. -/
def setFinalChoi {m D : ℕ} (ℓ : Fin D) (g₀ : ABNTwoQubitGate m)
    (x : ABNSystem m D) (ab : Fin 2 × Fin 2) : ABNSystem m D :=
  (fun t =>
    if t = (ℓ, g₀.j₁, 1) then ab.1
    else if t = (ℓ, g₀.j₂, 1) then ab.2
    else x.1 t,
   setOnPair g₀.j₁ g₀.j₂ x.2 ab)

theorem sum_bell_avg_update2 {α : Type*} [Fintype α] [DecidableEq α]
    (loc₁ loc₂ : α) (f : (α → ABNBellLabel) → ℂ) :
    (∑ P : α → ABNBellLabel, f P) =
      (4⁻¹ : ℂ) ^ 2 * ∑ P : α → ABNBellLabel, ∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
        f (Function.update (Function.update P loc₁ p₁) loc₂ p₂) := by
  rw [sum_bell_avg_update loc₂ f, Finset.sum_comm]
  have hstep : ∀ p₂ : ABNBellLabel,
      (∑ P : α → ABNBellLabel, f (Function.update P loc₂ p₂)) =
      (4⁻¹ : ℂ) * ∑ P : α → ABNBellLabel, ∑ p₁ : ABNBellLabel,
        f (Function.update (Function.update P loc₁ p₁) loc₂ p₂) :=
    fun p₂ => sum_bell_avg_update loc₁ (fun Q => f (Function.update Q loc₂ p₂))
  simp_rw [hstep, ← Finset.mul_sum, ← mul_assoc]
  have hsq : (4⁻¹ : ℂ) * (4⁻¹ : ℂ) = (4⁻¹ : ℂ) ^ 2 := by ring
  rw [hsq]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_comm]

theorem sum_bell_avg_update4 {α : Type*} [Fintype α] [DecidableEq α]
    (loc₁ loc₂ loc₃ loc₄ : α) (f : (α → ABNBellLabel) → ℂ) :
    (∑ P : α → ABNBellLabel, f P) =
      (4⁻¹ : ℂ) ^ 4 * ∑ P : α → ABNBellLabel,
        ∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel, ∑ q₁ : ABNBellLabel, ∑ q₂ : ABNBellLabel,
          f (Function.update (Function.update (Function.update (Function.update P
            loc₁ p₁) loc₂ p₂) loc₃ q₁) loc₄ q₂) := by
  rw [sum_bell_avg_update2 loc₃ loc₄ f]
  have hcomm1 : (∑ P : α → ABNBellLabel, ∑ q₁ : ABNBellLabel, ∑ q₂ : ABNBellLabel,
      f (Function.update (Function.update P loc₃ q₁) loc₄ q₂)) =
    ∑ q₁ : ABNBellLabel, ∑ q₂ : ABNBellLabel, ∑ P : α → ABNBellLabel,
      f (Function.update (Function.update P loc₃ q₁) loc₄ q₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
  rw [hcomm1]
  have hstep : ∀ q₁ q₂ : ABNBellLabel,
      (∑ P : α → ABNBellLabel, f (Function.update (Function.update P loc₃ q₁) loc₄ q₂)) =
      (4⁻¹ : ℂ) ^ 2 * ∑ P : α → ABNBellLabel, ∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
        f (Function.update (Function.update (Function.update (Function.update P
          loc₁ p₁) loc₂ p₂) loc₃ q₁) loc₄ q₂) :=
    fun q₁ q₂ => sum_bell_avg_update2 loc₁ loc₂
      (fun Q => f (Function.update (Function.update Q loc₃ q₁) loc₄ q₂))
  simp_rw [hstep, ← Finset.mul_sum, ← mul_assoc]
  have hpow : (4⁻¹ : ℂ) ^ 2 * (4⁻¹ : ℂ) ^ 2 = (4⁻¹ : ℂ) ^ 4 := by ring
  rw [hpow]
  congr 1
  trans (∑ q₁ : ABNBellLabel, ∑ P : α → ABNBellLabel, ∑ q₂ : ABNBellLabel,
      ∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
        f (Function.update (Function.update (Function.update (Function.update P
          loc₁ p₁) loc₂ p₂) loc₃ q₁) loc₄ q₂))
  · refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  trans (∑ q₁ : ABNBellLabel, ∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel, ∑ q₂ : ABNBellLabel,
      f (Function.update (Function.update (Function.update (Function.update P
        loc₁ p₁) loc₂ p₂) loc₃ q₁) loc₄ q₂))
  · refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.sum_comm]

/-- **Final-Layer Choi Invariance on `Λ_2 *ᵥ blockGroundState`:**
When `k + 2 ≤ D` and `ℓ = ⟨D - 1, _⟩`, for any `g₀` with `g₀.U = 1`,
`abnFinalChoiProj ℓ g₀ *ᵥ (Λ_2 *ᵥ blockGroundState) = Λ_2 *ᵥ blockGroundState`,
hence `((1 - abnFinalChoiProj ℓ g₀) * Λ_2) *ᵥ blockGroundState = 0`. -/
theorem abnFinalChoiProj_mulVec_lambda2_blockGroundState {D k : ℕ}
    (hk : 1 ≤ k) (hkD : k + 2 ≤ D)
    (g₀ : ABNTwoQubitGate (2 ^ k)) (hU1 : g₀.U = 1) (δ : ℝ) :
    let ℓ : Fin D := ⟨D - 1, by omega⟩
    let Λ₂ := abnLambda ℓ g₀.j₁ δ * abnLambda ℓ g₀.j₂ δ
    abnFinalChoiProj ℓ g₀ *ᵥ (Λ₂ *ᵥ blockGroundState D k hk δ) =
      Λ₂ *ᵥ blockGroundState D k hk δ := by
  dsimp only
  set ℓ : Fin D := ⟨D - 1, by omega⟩
  set Λ₂ := abnLambda ℓ g₀.j₁ δ * abnLambda ℓ g₀.j₂ δ
  set Ψ₂ := Λ₂ *ᵥ blockGroundState D k hk δ
  have hne_loc : (ℓ, g₀.j₁) ≠ (ℓ, g₀.j₂) := fun h => g₀.hne (Prod.mk.inj h).2
  have hΨ₂_eq : Ψ₂ = blockPartialState D k hk δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} := by
    dsimp [Ψ₂, Λ₂]
    rw [← Matrix.mulVec_mulVec, ← blockPartialState_empty D k hk δ,
      abnLambda_mulVec_blockPartialState D k hk δ ∅ (Finset.notMem_empty _),
      abnLambda_mulVec_blockPartialState D k hk δ (insert (ℓ, g₀.j₂) ∅)
        (by simp only [Finset.mem_insert, Finset.notMem_empty, or_false]; exact hne_loc)]
    congr 1
  have hstructure : ∀ x : ABNSystem (2 ^ k) D,
      (¬ (x.1 (ℓ, g₀.j₁, 1) = x.2 g₀.j₁ ∧ x.1 (ℓ, g₀.j₂, 1) = x.2 g₀.j₂) → Ψ₂ x = 0) ∧
      (x.1 (ℓ, g₀.j₁, 1) = x.2 g₀.j₁ ∧ x.1 (ℓ, g₀.j₂, 1) = x.2 g₀.j₂ →
        ∀ ab : Fin 2 × Fin 2, Ψ₂ (setFinalChoi ℓ g₀ x ab) = Ψ₂ x) := by
    have hformula : ∀ x : ABNSystem (2 ^ k) D,
        Ψ₂ x =
          if x.1 (ℓ, g₀.j₁, 1) = x.2 g₀.j₁ ∧ x.1 (ℓ, g₀.j₂, 1) = x.2 g₀.j₂ then
            (4⁻¹ : ℂ) ^ 2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
              ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
                ((blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P : ℝ) : ℂ) *
                (∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
                  (P loc).vec (x.1 (loc.1, loc.2, 0), x.1 (loc.1, loc.2, 1))) *
                ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                  bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) x.2 zr.1 *
                  blockPrefixVec D k hk P (D - 1) (by omega)
                    (setOnPair g₀.j₁ g₀.j₂ zr.1 (x.1 (ℓ, g₀.j₁, 0), x.1 (ℓ, g₀.j₂, 0)))
          else 0 := by
      intro ⟨b, y⟩
      rw [hΨ₂_eq]
      unfold blockPartialState
      rw [sum_bell_avg_update2 (ℓ, g₀.j₁) (ℓ, g₀.j₂)]
      have hterm : ∀ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
          (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
            ((blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)}
              (Function.update (Function.update P (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂) : ℝ) : ℂ) *
            blockBulkBellVec
              (Function.update (Function.update P (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂) b *
            blockBellCircuitVec k hk D
              (Function.update (Function.update P (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂) y) =
          if b (ℓ, g₀.j₁, 1) = y g₀.j₁ ∧ b (ℓ, g₀.j₂, 1) = y g₀.j₂ then
            (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
              (((blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P : ℝ) : ℂ) *
                (∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
                  (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
                ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                  bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) y zr.1 *
                  blockPrefixVec D k hk P (D - 1) (by omega)
                    (setOnPair g₀.j₁ g₀.j₂ zr.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0))))
          else 0 := by
        intro P
        have hmem1 : (ℓ, g₀.j₁) ∈ ({(ℓ, g₀.j₁), (ℓ, g₀.j₂)} : Finset (Fin D × Fin (2 ^ k))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
        have hmem2 : (ℓ, g₀.j₂) ∈ ({(ℓ, g₀.j₁), (ℓ, g₀.j₂)} : Finset (Fin D × Fin (2 ^ k))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
        have hwt : ∀ p₁ p₂ : ABNBellLabel,
            blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)}
              (Function.update (Function.update P (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂) =
            blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P := by
          intro p₁ p₂
          rw [blockPartialWeight_update_of_mem δ _ _ hmem2,
            blockPartialWeight_update_of_mem δ _ _ hmem1]
        have hbulk : ∀ p₁ p₂ : ABNBellLabel,
            blockBulkBellVec
              (Function.update (Function.update P (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂) b =
            (∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
              (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
            p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
            p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1)) := by
          intro p₁ p₂
          unfold blockBulkBellVec
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (ℓ, g₀.j₁))]
          have hm2 : (ℓ, g₀.j₂) ∈ Finset.univ.erase (ℓ, g₀.j₁) :=
            Finset.mem_erase.mpr ⟨Ne.symm hne_loc, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase (ℓ, g₀.j₁)) _ hm2]
          have hu1 : Function.update (Function.update P (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂ (ℓ, g₀.j₁) = p₁ := by
            rw [Function.update_of_ne hne_loc, Function.update_self]
          have hu2 : Function.update (Function.update P (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂ (ℓ, g₀.j₂) = p₂ :=
            Function.update_self _ _ _
          rw [hu1, hu2]
          have hrest : (∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
              (Function.update (Function.update P (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂ loc).vec
                (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) =
              ∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
                (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1)) := by
            refine Finset.prod_congr rfl fun loc hloc => ?_
            have h2 := (Finset.mem_erase.mp hloc).1
            have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hloc).2).1
            rw [Function.update_of_ne h2, Function.update_of_ne h1]
          rw [hrest]; ring
        have hcirc : ∀ p₁ p₂ : ABNBellLabel,
            blockBellCircuitVec k hk D
              (Function.update (Function.update P (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂) y =
            ∑ z : ABNOut (2 ^ k),
              bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) y z *
                p₁.pauliMat (y g₀.j₁) (z g₀.j₁) * p₂.pauliMat (y g₀.j₂) (z g₀.j₂) *
                blockPrefixVec D k hk P (D - 1) (by omega) z := by
          intro p₁ p₂
          let Q := Function.update (Function.update P (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂
          have hltD : D - 1 < D := by omega
          rw [← blockAfterLayerMat_mulVec_prefix D k hk Q (D - 1) (by omega),
            blockAfterLayerMat_of_lt hk Q hltD,
            blockAfterLayerMat_of_not_lt hk Q (by omega), Matrix.one_mul,
            blockLayerUnitary_eq_one_of_gt hk (by omega), Matrix.one_mul]
          have hpre : blockPrefixVec D k hk Q (D - 1) (by omega) =
              blockPrefixVec D k hk P (D - 1) (by omega) := by
            refine blockPrefixVec_congr D k hk (D - 1) (by omega) fun l v hlt_l => ?_
            have hl1 : (l, v) ≠ (ℓ, g₀.j₁) := by
              intro h; have := congrArg (Fin.val ∘ Prod.fst) h; dsimp [ℓ] at this; omega
            have hl2 : (l, v) ≠ (ℓ, g₀.j₂) := by
              intro h; have := congrArg (Fin.val ∘ Prod.fst) h; dsimp [ℓ] at this; omega
            dsimp [Q]; rw [Function.update_of_ne hl2, Function.update_of_ne hl1]
          have hslice : (fun u => Q (⟨D - 1, hltD⟩, u)) =
              Function.update (Function.update (fun u => P (ℓ, u)) g₀.j₁ p₁) g₀.j₂ p₂ := by
            funext u
            have hℓ_eq : (⟨D - 1, hltD⟩ : Fin D) = ℓ := rfl
            rw [hℓ_eq]
            dsimp [Q]
            by_cases hu2 : u = g₀.j₂
            · subst hu2; simp only [Function.update_self]
            · by_cases hu1 : u = g₀.j₁
              · subst hu1
                rw [Function.update_of_ne (fun h => hu2 (Prod.mk.inj h).2), Function.update_self,
                  Function.update_of_ne hu2, Function.update_self]
              · have h1 : (ℓ, u) ≠ (ℓ, g₀.j₁) := fun h => hu1 (Prod.mk.inj h).2
                have h2 : (ℓ, u) ≠ (ℓ, g₀.j₂) := fun h => hu2 (Prod.mk.inj h).2
                rw [Function.update_of_ne h2, Function.update_of_ne h1,
                  Function.update_of_ne hu2, Function.update_of_ne hu1]
          rw [hpre, hslice]
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [bellPauliStringOp_update_pair g₀.hne]
        simp_rw [hwt, hbulk, hcirc, Finset.mul_sum]
        have hcomm_pz : ∀ (G : ABNBellLabel → ABNBellLabel → ABNOut (2 ^ k) → ℂ),
            (∑ p₁, ∑ p₂, ∑ z, G p₁ p₂ z) = ∑ z, ∑ p₁, ∑ p₂, G p₁ p₂ z := by
          intro G
          trans (∑ p₁, ∑ z, ∑ p₂, G p₁ p₂ z)
          · exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
          exact Finset.sum_comm
        rw [hcomm_pz]
        have hz_eval : ∀ z : ABNOut (2 ^ k),
            (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
              ((blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P : ℝ) : ℂ) *
                ((∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
                  (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
                  p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
                  p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1))) *
                (bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) y z *
                  p₁.pauliMat (y g₀.j₁) (z g₀.j₁) * p₂.pauliMat (y g₀.j₂) (z g₀.j₂) *
                  blockPrefixVec D k hk P (D - 1) (by omega) z)) =
            (((blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P : ℝ) : ℂ) *
              (∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
                (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
              bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) y z *
              blockPrefixVec D k hk P (D - 1) (by omega) z) *
            (if b (ℓ, g₀.j₁, 0) = z g₀.j₁ ∧ b (ℓ, g₀.j₁, 1) = y g₀.j₁ then
              ((Real.sqrt 2 : ℝ) : ℂ) else 0) *
            (if b (ℓ, g₀.j₂, 0) = z g₀.j₂ ∧ b (ℓ, g₀.j₂, 1) = y g₀.j₂ then
              ((Real.sqrt 2 : ℝ) : ℂ) else 0) := by
          intro z
          set C := ((blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P : ℝ) : ℂ) *
            (∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
              (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
            bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) y z *
            blockPrefixVec D k hk P (D - 1) (by omega) z
          have hring : ∀ p₁ p₂ : ABNBellLabel,
              ((blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P : ℝ) : ℂ) *
                ((∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
                  (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
                  p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
                  p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1))) *
                (bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) y z *
                  p₁.pauliMat (y g₀.j₁) (z g₀.j₁) * p₂.pauliMat (y g₀.j₂) (z g₀.j₂) *
                  blockPrefixVec D k hk P (D - 1) (by omega) z) =
              C * (p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) * p₁.pauliMat (y g₀.j₁) (z g₀.j₁)) *
                (p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1)) * p₂.pauliMat (y g₀.j₂) (z g₀.j₂)) := by
            intro p₁ p₂; dsimp [C]; ring
          simp_rw [hring, ← Finset.mul_sum, ABNBellLabel.sum_vec_mul_pauliMat]
          rw [← Finset.sum_mul, ← Finset.mul_sum, ABNBellLabel.sum_vec_mul_pauliMat]
        simp_rw [hz_eval]
        split_ifs with hmatch
        · rw [← Equiv.sum_comp (pairSplitEquiv g₀.hne).symm, Fintype.sum_prod_type]
          have hcoll : ∀ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
              (∑ ab : Fin 2 × Fin 2,
                (((blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P : ℝ) : ℂ) *
                  (∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
                    (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
                  bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) y
                    ((pairSplitEquiv g₀.hne).symm (zr, ab)) *
                  blockPrefixVec D k hk P (D - 1) (by omega)
                    ((pairSplitEquiv g₀.hne).symm (zr, ab))) *
                (if b (ℓ, g₀.j₁, 0) = ((pairSplitEquiv g₀.hne).symm (zr, ab)) g₀.j₁ ∧
                    b (ℓ, g₀.j₁, 1) = y g₀.j₁ then ((Real.sqrt 2 : ℝ) : ℂ) else 0) *
                (if b (ℓ, g₀.j₂, 0) = ((pairSplitEquiv g₀.hne).symm (zr, ab)) g₀.j₂ ∧
                    b (ℓ, g₀.j₂, 1) = y g₀.j₂ then ((Real.sqrt 2 : ℝ) : ℂ) else 0)) =
              (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
                (((blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P : ℝ) : ℂ) *
                  (∏ loc ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂),
                    (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
                  (bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) y zr.1 *
                    blockPrefixVec D k hk P (D - 1) (by omega)
                      (setOnPair g₀.j₁ g₀.j₂ zr.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0))))) := by
            intro zr
            rw [Finset.sum_eq_single (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0))]
            · have hs1 : ((pairSplitEquiv g₀.hne).symm (zr, (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))) g₀.j₁ =
                  b (ℓ, g₀.j₁, 0) := by simp [pairSplitEquiv, setOnPair]
              have hs2 : ((pairSplitEquiv g₀.hne).symm (zr, (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))) g₀.j₂ =
                  b (ℓ, g₀.j₂, 0) := by simp [pairSplitEquiv, setOnPair, Ne.symm g₀.hne]
              have hout_p : bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) y
                  ((pairSplitEquiv g₀.hne).symm (zr, (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))) =
                  bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) y zr.1 := by
                unfold bellPauliOutsidePair
                dsimp [pairSplitEquiv]
                rw [zeroOnPair_setOnPair, zr.2]
              rw [hs1, hs2, hout_p]
              simp only [hmatch.1, hmatch.2, and_self, ↓reduceIte]
              dsimp [pairSplitEquiv]; ring
            · intro ab _ hab
              have hs1 : ((pairSplitEquiv g₀.hne).symm (zr, ab)) g₀.j₁ = ab.1 := by
                simp [pairSplitEquiv, setOnPair]
              have hs2 : ((pairSplitEquiv g₀.hne).symm (zr, ab)) g₀.j₂ = ab.2 := by
                simp [pairSplitEquiv, setOnPair, Ne.symm g₀.hne]
              rw [hs1, hs2]
              by_cases c1 : b (ℓ, g₀.j₁, 0) = ab.1 ∧ b (ℓ, g₀.j₁, 1) = y g₀.j₁
              · by_cases c2 : b (ℓ, g₀.j₂, 0) = ab.2 ∧ b (ℓ, g₀.j₂, 1) = y g₀.j₂
                · exact absurd (Prod.ext c1.1.symm c2.1.symm) hab
                · rw [ite_false_of c2]; ring
              · rw [ite_false_of c1]; ring
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl fun zr _ => hcoll zr, ← Finset.mul_sum, ← Finset.mul_sum]
        · refine Finset.sum_eq_zero fun z _ => ?_
          by_cases c1 : b (ℓ, g₀.j₁, 0) = z g₀.j₁ ∧ b (ℓ, g₀.j₁, 1) = y g₀.j₁
          · by_cases c2 : b (ℓ, g₀.j₂, 0) = z g₀.j₂ ∧ b (ℓ, g₀.j₂, 1) = y g₀.j₂
            · exact absurd ⟨c1.2, c2.2⟩ hmatch
            · rw [ite_false_of c2]; ring
          · rw [ite_false_of c1]; ring
      simp_rw [hterm]
      split_ifs with hmatch
      · simp_rw [← Finset.mul_sum]; ring
      · simp only [Finset.sum_const_zero, mul_zero]
    intro x
    refine ⟨fun hnot => by rw [hformula x, ite_false_of hnot], fun hmatch ab => ?_⟩
    rw [hformula (setFinalChoi ℓ g₀ x ab), hformula x]
    have hne12_b : (ℓ, g₀.j₂, (1 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) := by
      intro h; exact g₀.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    have hsc_match : (setFinalChoi ℓ g₀ x ab).1 (ℓ, g₀.j₁, 1) = (setFinalChoi ℓ g₀ x ab).2 g₀.j₁ ∧
        (setFinalChoi ℓ g₀ x ab).1 (ℓ, g₀.j₂, 1) = (setFinalChoi ℓ g₀ x ab).2 g₀.j₂ := by
      unfold setFinalChoi setOnPair
      dsimp only
      simp only [↓reduceIte, hne12_b, Ne.symm g₀.hne, and_self]
    rw [ite_true_of hsc_match, ite_true_of hmatch]
    have h0_1 : (setFinalChoi ℓ g₀ x ab).1 (ℓ, g₀.j₁, 0) = x.1 (ℓ, g₀.j₁, 0) := by
      unfold setFinalChoi; dsimp only
      have h1 : (ℓ, g₀.j₁, (0 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) :=
        fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)
      have h2 : (ℓ, g₀.j₁, (0 : Fin 2)) ≠ (ℓ, g₀.j₂, 1) :=
        fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)
      rw [ite_false_of h1, ite_false_of h2]
    have h0_2 : (setFinalChoi ℓ g₀ x ab).1 (ℓ, g₀.j₂, 0) = x.1 (ℓ, g₀.j₂, 0) := by
      unfold setFinalChoi; dsimp only
      have h1 : (ℓ, g₀.j₂, (0 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) :=
        fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)
      have h2 : (ℓ, g₀.j₂, (0 : Fin 2)) ≠ (ℓ, g₀.j₂, 1) :=
        fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)
      rw [ite_false_of h1, ite_false_of h2]
    rw [h0_1, h0_2]
    congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun loc hloc => ?_
      have h2 : loc ≠ (ℓ, g₀.j₂) := (Finset.mem_erase.mp hloc).1
      have h1 : loc ≠ (ℓ, g₀.j₁) := (Finset.mem_erase.mp (Finset.mem_erase.mp hloc).2).1
      have hb0 : (setFinalChoi ℓ g₀ x ab).1 (loc.1, loc.2, 0) = x.1 (loc.1, loc.2, 0) := by
        unfold setFinalChoi; dsimp only
        have a : (loc.1, loc.2, (0 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) := fun h =>
          h1 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        have b : (loc.1, loc.2, (0 : Fin 2)) ≠ (ℓ, g₀.j₂, 1) := fun h =>
          h2 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        rw [ite_false_of a, ite_false_of b]
      have hb1 : (setFinalChoi ℓ g₀ x ab).1 (loc.1, loc.2, 1) = x.1 (loc.1, loc.2, 1) := by
        unfold setFinalChoi; dsimp only
        have a : (loc.1, loc.2, (1 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) := fun h =>
          h1 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        have b : (loc.1, loc.2, (1 : Fin 2)) ≠ (ℓ, g₀.j₂, 1) := fun h =>
          h2 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        rw [ite_false_of a, ite_false_of b]
      rw [hb0, hb1]
    · refine Finset.sum_congr rfl fun zr _ => ?_
      congr 1
      unfold bellPauliOutsidePair
      dsimp [setFinalChoi]
      rw [zeroOnPair_setOnPair]
  funext x
  simp only [Matrix.mulVec, dotProduct]
  by_cases hmatch : x.1 (ℓ, g₀.j₁, 1) = x.2 g₀.j₁ ∧ x.1 (ℓ, g₀.j₂, 1) = x.2 g₀.j₂
  · let S : Finset (ABNSystem (2 ^ k) D) := Finset.univ.image (setFinalChoi ℓ g₀ x)
    have hsub : (∑ x' : ABNSystem (2 ^ k) D, abnFinalChoiProj ℓ g₀ x x' * Ψ₂ x') =
        ∑ x' ∈ S, abnFinalChoiProj ℓ g₀ x x' * Ψ₂ x' := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x' _ hx' => ?_
      by_cases hm' : x'.1 (ℓ, g₀.j₁, 1) = x'.2 g₀.j₁ ∧ x'.1 (ℓ, g₀.j₂, 1) = x'.2 g₀.j₂
      · unfold abnFinalChoiProj
        rw [Matrix.of_apply]
        split_ifs with hc
        · exfalso; apply hx'
          rw [Finset.mem_image]
          refine ⟨(x'.2 g₀.j₁, x'.2 g₀.j₂), Finset.mem_univ _, ?_⟩
          refine Prod.ext ?_ ?_
          · funext t; unfold setFinalChoi; dsimp only
            split_ifs with h1 h2
            · subst h1; exact hm'.1.symm
            · subst h2; exact hm'.2.symm
            · exact hc.2 t.1 t.2.1 t.2.2 h1 h2
          · funext w; unfold setFinalChoi setOnPair; dsimp only
            split_ifs with h1 h2
            · subst h1; rfl
            · subst h2; rfl
            · exact hc.1 w h1 h2
        · ring
      · rw [(hstructure x').1 hm', mul_zero]
    rw [hsub]
    have hinj : ∀ ab₁ ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        ∀ ab₂ ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        setFinalChoi ℓ g₀ x ab₁ = setFinalChoi ℓ g₀ x ab₂ → ab₁ = ab₂ := by
      intro ab₁ _ ab₂ _ heq
      have h1 := congrFun (congrArg Prod.snd heq) g₀.j₁
      have h2 := congrFun (congrArg Prod.snd heq) g₀.j₂
      dsimp [setFinalChoi, setOnPair] at h1 h2
      simp only [↓reduceIte, Ne.symm g₀.hne] at h1 h2
      exact Prod.ext h1 h2
    rw [Finset.sum_image hinj]
    have hpt : ∀ ab : Fin 2 × Fin 2,
        abnFinalChoiProj ℓ g₀ x (setFinalChoi ℓ g₀ x ab) * Ψ₂ (setFinalChoi ℓ g₀ x ab) =
          (4⁻¹ : ℂ) * Ψ₂ x := by
      intro ab
      rw [(hstructure x).2 hmatch ab]
      congr 1
      unfold abnFinalChoiProj
      have hc : (∀ w : Fin (2 ^ k), w ≠ g₀.j₁ → w ≠ g₀.j₂ →
          x.2 w = (setFinalChoi ℓ g₀ x ab).2 w) ∧
          (∀ (l : Fin D) (w : Fin (2 ^ k)) (h : Fin 2),
            (l, w, h) ≠ (ℓ, g₀.j₁, 1) → (l, w, h) ≠ (ℓ, g₀.j₂, 1) →
            x.1 (l, w, h) = (setFinalChoi ℓ g₀ x ab).1 (l, w, h)) := by
        refine ⟨fun w a b => by unfold setFinalChoi setOnPair; dsimp only; rw [ite_false_of a, ite_false_of b],
                fun l w hb a b => by unfold setFinalChoi; dsimp only; rw [ite_false_of a, ite_false_of b]⟩
      have hne12_b : (ℓ, g₀.j₂, (1 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) := by
        intro h; exact g₀.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      have hm_ab : (setFinalChoi ℓ g₀ x ab).2 g₀.j₁ = (setFinalChoi ℓ g₀ x ab).1 (ℓ, g₀.j₁, 1) ∧
          (setFinalChoi ℓ g₀ x ab).2 g₀.j₂ = (setFinalChoi ℓ g₀ x ab).1 (ℓ, g₀.j₂, 1) := by
        unfold setFinalChoi setOnPair; dsimp only
        simp only [↓reduceIte, hne12_b, Ne.symm g₀.hne, and_self]
      rw [hU1, Matrix.of_apply, ite_true_of hc]
      have hm1 : (x.2 g₀.j₁, x.2 g₀.j₂) = (x.1 (ℓ, g₀.j₁, 1), x.1 (ℓ, g₀.j₂, 1)) :=
        Prod.ext hmatch.1.symm hmatch.2.symm
      have hm2 : ((setFinalChoi ℓ g₀ x ab).2 g₀.j₁, (setFinalChoi ℓ g₀ x ab).2 g₀.j₂) =
          ((setFinalChoi ℓ g₀ x ab).1 (ℓ, g₀.j₁, 1), (setFinalChoi ℓ g₀ x ab).1 (ℓ, g₀.j₂, 1)) :=
        Prod.ext hm_ab.1 hm_ab.2
      rw [hm1, hm2, Matrix.one_apply_eq, Matrix.one_apply_eq, star_one]
      ring
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  · rw [(hstructure x).1 hmatch]
    refine Finset.sum_eq_zero fun x' _ => ?_
    unfold abnFinalChoiProj
    rw [hU1, Matrix.of_apply]
    split_ifs with hc
    · have hne_p : (x.2 g₀.j₁, x.2 g₀.j₂) ≠ (x.1 (ℓ, g₀.j₁, 1), x.1 (ℓ, g₀.j₂, 1)) :=
        fun hp => hmatch ⟨(Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
      rw [Matrix.one_apply_ne hne_p]
      ring
    · ring

/-- Reusable 2-wire Bell-Pauli teleportation contraction:
summing `(p₁, p₂)` over `ABNBellLabel × ABNBellLabel` pins `(x j₁, x j₂) = (b₁, b₂)` and
replaces `(z j₁, z j₂)` inside `v z` by `(a₁, a₂)`. -/
theorem twoBell_pauli_contract {m : ℕ} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (Q : Fin m → ABNBellLabel) (a₁ b₁ a₂ b₂ : Fin 2)
    (x : ABNOut m) (v : ABNOut m → ℂ) :
    (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
      p₁.vec (a₁, b₁) * p₂.vec (a₂, b₂) *
        ∑ z : ABNOut m,
          bellPauliStringOp (Function.update (Function.update Q j₁ p₁) j₂ p₂) x z * v z) =
    if b₁ = x j₁ ∧ b₂ = x j₂ then
      2 * ∑ zr : {xr : ABNOut m // zeroOnPair j₁ j₂ xr = xr},
        bellPauliOutsidePair j₁ j₂ Q x zr.1 * v (setOnPair j₁ j₂ zr.1 (a₁, a₂))
    else 0 := by
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) = 2 := by
    norm_cast
    rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hstep : ∀ p₁ p₂ : ABNBellLabel,
      (∑ z : ABNOut m,
        bellPauliStringOp (Function.update (Function.update Q j₁ p₁) j₂ p₂) x z * v z) =
      ∑ z : ABNOut m,
        (bellPauliOutsidePair j₁ j₂ Q x z *
          p₁.pauliMat (x j₁) (z j₁) * p₂.pauliMat (x j₂) (z j₂) * v z) := by
    intro p₁ p₂
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [bellPauliStringOp_update_pair hne]
  simp_rw [hstep, Finset.mul_sum]
  have hcomm_pz : ∀ (G : ABNBellLabel → ABNBellLabel → ABNOut m → ℂ),
      (∑ p₁, ∑ p₂, ∑ z, G p₁ p₂ z) = ∑ z, ∑ p₁, ∑ p₂, G p₁ p₂ z := by
    intro G
    trans (∑ p₁, ∑ z, ∑ p₂, G p₁ p₂ z)
    · exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
    exact Finset.sum_comm
  rw [hcomm_pz]
  have hz_eval : ∀ z : ABNOut m,
      (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
        p₁.vec (a₁, b₁) * p₂.vec (a₂, b₂) *
          (bellPauliOutsidePair j₁ j₂ Q x z *
            p₁.pauliMat (x j₁) (z j₁) * p₂.pauliMat (x j₂) (z j₂) * v z)) =
      (bellPauliOutsidePair j₁ j₂ Q x z * v z) *
        (if a₁ = z j₁ ∧ b₁ = x j₁ then ((Real.sqrt 2 : ℝ) : ℂ) else 0) *
        (if a₂ = z j₂ ∧ b₂ = x j₂ then ((Real.sqrt 2 : ℝ) : ℂ) else 0) := by
    intro z
    have hring : ∀ p₁ p₂ : ABNBellLabel,
        p₁.vec (a₁, b₁) * p₂.vec (a₂, b₂) *
          (bellPauliOutsidePair j₁ j₂ Q x z *
            p₁.pauliMat (x j₁) (z j₁) * p₂.pauliMat (x j₂) (z j₂) * v z) =
        (bellPauliOutsidePair j₁ j₂ Q x z * v z) *
          (p₁.vec (a₁, b₁) * p₁.pauliMat (x j₁) (z j₁)) *
          (p₂.vec (a₂, b₂) * p₂.pauliMat (x j₂) (z j₂)) := fun _ _ => by ring
    simp_rw [hring, ← Finset.mul_sum, ABNBellLabel.sum_vec_mul_pauliMat]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ABNBellLabel.sum_vec_mul_pauliMat]
  simp_rw [hz_eval]
  split_ifs with hmatch
  · rw [← Equiv.sum_comp (pairSplitEquiv hne).symm, Fintype.sum_prod_type]
    have hcoll : ∀ zr : {xr : ABNOut m // zeroOnPair j₁ j₂ xr = xr},
        (∑ ab : Fin 2 × Fin 2,
          (bellPauliOutsidePair j₁ j₂ Q x ((pairSplitEquiv hne).symm (zr, ab)) *
            v ((pairSplitEquiv hne).symm (zr, ab))) *
          (if a₁ = ((pairSplitEquiv hne).symm (zr, ab)) j₁ ∧ b₁ = x j₁ then
            ((Real.sqrt 2 : ℝ) : ℂ) else 0) *
          (if a₂ = ((pairSplitEquiv hne).symm (zr, ab)) j₂ ∧ b₂ = x j₂ then
            ((Real.sqrt 2 : ℝ) : ℂ) else 0)) =
        2 * (bellPauliOutsidePair j₁ j₂ Q x zr.1 * v (setOnPair j₁ j₂ zr.1 (a₁, a₂))) := by
      intro zr
      rw [Finset.sum_eq_single (a₁, a₂)]
      · have hs1 : ((pairSplitEquiv hne).symm (zr, (a₁, a₂))) j₁ = a₁ := by
          simp [pairSplitEquiv, setOnPair]
        have hs2 : ((pairSplitEquiv hne).symm (zr, (a₁, a₂))) j₂ = a₂ := by
          simp [pairSplitEquiv, setOnPair, Ne.symm hne]
        have hout_p : bellPauliOutsidePair j₁ j₂ Q x ((pairSplitEquiv hne).symm (zr, (a₁, a₂))) =
            bellPauliOutsidePair j₁ j₂ Q x zr.1 := by
          unfold bellPauliOutsidePair; dsimp [pairSplitEquiv]; rw [zeroOnPair_setOnPair, zr.2]
        rw [hs1, hs2, hout_p]
        simp only [hmatch.1, hmatch.2, and_self, ↓reduceIte]
        dsimp [pairSplitEquiv]
        calc (bellPauliOutsidePair j₁ j₂ Q x zr.1 * v (setOnPair j₁ j₂ zr.1 (a₁, a₂))) *
              ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)
            = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
                (bellPauliOutsidePair j₁ j₂ Q x zr.1 * v (setOnPair j₁ j₂ zr.1 (a₁, a₂))) := by ring
          _ = 2 * (bellPauliOutsidePair j₁ j₂ Q x zr.1 * v (setOnPair j₁ j₂ zr.1 (a₁, a₂))) := by
                rw [hsq2]
      · intro ab _ hab
        have hs1 : ((pairSplitEquiv hne).symm (zr, ab)) j₁ = ab.1 := by
          simp [pairSplitEquiv, setOnPair]
        have hs2 : ((pairSplitEquiv hne).symm (zr, ab)) j₂ = ab.2 := by
          simp [pairSplitEquiv, setOnPair, Ne.symm hne]
        rw [hs1, hs2]
        by_cases c1 : a₁ = ab.1 ∧ b₁ = x j₁
        · by_cases c2 : a₂ = ab.2 ∧ b₂ = x j₂
          · exact absurd (Prod.ext c1.1.symm c2.1.symm) hab
          · rw [ite_false_of c2]; ring
        · rw [ite_false_of c1]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun zr _ => hcoll zr, ← Finset.mul_sum]
  · refine Finset.sum_eq_zero fun z _ => ?_
    by_cases c1 : a₁ = z j₁ ∧ b₁ = x j₁
    · by_cases c2 : a₂ = z j₂ ∧ b₂ = x j₂
      · exact absurd ⟨c1.2, c2.2⟩ hmatch
      · rw [ite_false_of c2]; ring
    · rw [ite_false_of c1]; ring

/-- Overwrite the 4 bulk Choi coordinates `(b(ℓ, j₁, 1), b(ℓ, j₂, 1)) := ca.2` and
`(b(ℓ', j₁, 0), b(ℓ', j₂, 0)) := ca.1`. -/
def setBulkChoi {m D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D) (g₀ : ABNTwoQubitGate m)
    (x : ABNSystem m D) (ca : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ABNSystem m D :=
  let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
  (fun t =>
    if t = (ℓ, g₀.j₁, 1) then ca.2.1
    else if t = (ℓ, g₀.j₂, 1) then ca.2.2
    else if t = (ℓ', g₀.j₁, 0) then ca.1.1
    else if t = (ℓ', g₀.j₂, 0) then ca.1.2
    else x.1 t, x.2)

private theorem sum_comm_4_3 {α β : Type*} [Fintype α] [Fintype β]
    (G : α → α → α → β → β → β → β → ℂ) :
    (∑ p₁, ∑ p₂, ∑ q₁, ∑ q₂, ∑ x', ∑ w, ∑ z, G x' w z p₁ p₂ q₁ q₂) =
      ∑ x', ∑ q₁, ∑ q₂, ∑ w, ∑ z, ∑ p₁, ∑ p₂, G x' w z p₁ p₂ q₁ q₂ := by
  trans (∑ p₁, ∑ p₂, ∑ q₁, ∑ x', ∑ q₂, ∑ w, ∑ z, G x' w z p₁ p₂ q₁ q₂)
  · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
      Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
  trans (∑ p₁, ∑ p₂, ∑ x', ∑ q₁, ∑ q₂, ∑ w, ∑ z, G x' w z p₁ p₂ q₁ q₂)
  · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => Finset.sum_comm
  trans (∑ p₁, ∑ x', ∑ p₂, ∑ q₁, ∑ q₂, ∑ w, ∑ z, G x' w z p₁ p₂ q₁ q₂)
  · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  trans (∑ p₁, ∑ q₁, ∑ p₂, ∑ q₂, ∑ w, ∑ z, G x' w z p₁ p₂ q₁ q₂)
  · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  trans (∑ p₁, ∑ q₂, ∑ p₂, ∑ w, ∑ z, G x' w z p₁ p₂ q₁ q₂)
  · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  trans (∑ p₁, ∑ w, ∑ p₂, ∑ z, G x' w z p₁ p₂ q₁ q₂)
  · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  trans (∑ p₁, ∑ z, ∑ p₂, G x' w z p₁ p₂ q₁ q₂)
  · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
  exact Finset.sum_comm

theorem setBulkChoi_fst_of_ne {m D : ℕ} (ℓ : Fin D) (hlt : ℓ.1 + 1 < D) (g₀ : ABNTwoQubitGate m)
    (x : ABNSystem m D) (ca : (Fin 2 × Fin 2) × (Fin 2 × Fin 2))
    (t : Fin D × Fin m × Fin 2)
    (h1 : t ≠ (ℓ, g₀.j₁, 1)) (h2 : t ≠ (ℓ, g₀.j₂, 1))
    (h3 : t ≠ (⟨ℓ.1 + 1, hlt⟩, g₀.j₁, 0)) (h4 : t ≠ (⟨ℓ.1 + 1, hlt⟩, g₀.j₂, 0)) :
    (setBulkChoi ℓ hlt g₀ x ca).1 t = x.1 t := by
  unfold setBulkChoi
  dsimp only
  rw [ite_false_of h1, ite_false_of h2, ite_false_of h3, ite_false_of h4]

/-- **Bulk Choi Invariance on `Λ_4 *ᵥ blockGroundState`:**
For any `ℓ` with `hlt : ℓ.1 + 1 < D` and any `g₀ ∈ blockLayerGates k hk ℓ.1`,
`abnBulkChoiProj ℓ hlt g₀ *ᵥ (Λ_4 *ᵥ blockGroundState) = Λ_4 *ᵥ blockGroundState`. -/
theorem abnBulkChoiProj_mulVec_lambda4_blockGroundState {D k : ℕ} (hk : 1 ≤ k)
    (ℓ : Fin D) (hlt : ℓ.1 + 1 < D)
    {g₀ : ABNTwoQubitGate (2 ^ k)} (hg₀ : g₀ ∈ blockLayerGates k hk ℓ.1) (δ : ℝ) :
    let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
    let Λ₄ := abnLambda ℓ g₀.j₁ δ * abnLambda ℓ g₀.j₂ δ *
      abnLambda ℓ' g₀.j₁ δ * abnLambda ℓ' g₀.j₂ δ
    abnBulkChoiProj ℓ hlt g₀ *ᵥ (Λ₄ *ᵥ blockGroundState D k hk δ) =
      Λ₄ *ᵥ blockGroundState D k hk δ := by
  dsimp only
  set ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
  set Λ₄ := abnLambda ℓ g₀.j₁ δ * abnLambda ℓ g₀.j₂ δ *
    abnLambda ℓ' g₀.j₁ δ * abnLambda ℓ' g₀.j₂ δ
  have hblk := isWirePartitionLayer_blockLayerGates k hk ℓ.1
  have hU : g₀.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := hblk.1 g₀ hg₀
  obtain ⟨R, _, hR_entry⟩ := isWirePartitionLayer_prod_factor hblk hg₀
  set Ψ₄ := Λ₄ *ᵥ blockGroundState D k hk δ
  have hll' : ℓ ≠ ℓ' := by intro h; have := congrArg Fin.val h; dsimp [ℓ'] at this; omega
  have hne12 : (ℓ, g₀.j₁) ≠ (ℓ, g₀.j₂) := fun h => g₀.hne (Prod.mk.inj h).2
  have hne34 : (ℓ', g₀.j₁) ≠ (ℓ', g₀.j₂) := fun h => g₀.hne (Prod.mk.inj h).2
  have hne13 : (ℓ', g₀.j₁) ≠ (ℓ, g₀.j₁) := fun h => hll' (Prod.mk.inj h).1.symm
  have hne14 : (ℓ', g₀.j₂) ≠ (ℓ, g₀.j₁) := fun h => hll' (Prod.mk.inj h).1.symm
  have hne23 : (ℓ', g₀.j₁) ≠ (ℓ, g₀.j₂) := fun h => hll' (Prod.mk.inj h).1.symm
  have hne24 : (ℓ', g₀.j₂) ≠ (ℓ, g₀.j₂) := fun h => hll' (Prod.mk.inj h).1.symm
  let S₄ : Finset (Fin D × Fin (2 ^ k)) :=
    insert (ℓ', g₀.j₂) (insert (ℓ', g₀.j₁) (insert (ℓ, g₀.j₂) (insert (ℓ, g₀.j₁) ∅)))
  have hΨ₄_eq : Ψ₄ = blockPartialState D k hk δ S₄ := by
    dsimp [Ψ₄, Λ₄, S₄]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    have hcomm : abnLambda ℓ g₀.j₁ δ *
        (abnLambda ℓ g₀.j₂ δ * (abnLambda ℓ' g₀.j₁ δ * abnLambda ℓ' g₀.j₂ δ)) =
        abnLambda ℓ' g₀.j₂ δ *
          (abnLambda ℓ' g₀.j₁ δ * (abnLambda ℓ g₀.j₂ δ * abnLambda ℓ g₀.j₁ δ)) := by
      have c12 := abnLambda_mul_comm_of_ne hne12 δ
      have c34 := abnLambda_mul_comm_of_ne hne34 δ
      have c13 := abnLambda_mul_comm_of_ne hne13.symm δ
      have c14 := abnLambda_mul_comm_of_ne hne14.symm δ
      have c23 := abnLambda_mul_comm_of_ne hne23.symm δ
      have c24 := abnLambda_mul_comm_of_ne hne24.symm δ
      calc abnLambda ℓ g₀.j₁ δ *
            (abnLambda ℓ g₀.j₂ δ * (abnLambda ℓ' g₀.j₁ δ * abnLambda ℓ' g₀.j₂ δ))
          = (abnLambda ℓ g₀.j₁ δ * abnLambda ℓ g₀.j₂ δ) *
              (abnLambda ℓ' g₀.j₁ δ * abnLambda ℓ' g₀.j₂ δ) := by simp only [Matrix.mul_assoc]
        _ = (abnLambda ℓ g₀.j₂ δ * abnLambda ℓ g₀.j₁ δ) *
              (abnLambda ℓ' g₀.j₂ δ * abnLambda ℓ' g₀.j₁ δ) := by rw [c12, c34]
        _ = abnLambda ℓ g₀.j₂ δ * (abnLambda ℓ g₀.j₁ δ * abnLambda ℓ' g₀.j₂ δ) *
              abnLambda ℓ' g₀.j₁ δ := by simp only [Matrix.mul_assoc]
        _ = (abnLambda ℓ g₀.j₂ δ * abnLambda ℓ' g₀.j₂ δ) *
              (abnLambda ℓ g₀.j₁ δ * abnLambda ℓ' g₀.j₁ δ) := by
              rw [c14]; simp only [Matrix.mul_assoc]
        _ = abnLambda ℓ' g₀.j₂ δ * (abnLambda ℓ g₀.j₂ δ * abnLambda ℓ' g₀.j₁ δ) *
              abnLambda ℓ g₀.j₁ δ := by rw [c24, c13]; simp only [Matrix.mul_assoc]
        _ = abnLambda ℓ' g₀.j₂ δ *
              (abnLambda ℓ' g₀.j₁ δ * (abnLambda ℓ g₀.j₂ δ * abnLambda ℓ g₀.j₁ δ)) := by
              rw [c23]; simp only [Matrix.mul_assoc]
    have hmul4 : (abnLambda ℓ g₀.j₁ δ *
        (abnLambda ℓ g₀.j₂ δ * (abnLambda ℓ' g₀.j₁ δ * abnLambda ℓ' g₀.j₂ δ))) *ᵥ
          blockGroundState D k hk δ =
        abnLambda ℓ g₀.j₁ δ *ᵥ (abnLambda ℓ g₀.j₂ δ *ᵥ
          (abnLambda ℓ' g₀.j₁ δ *ᵥ (abnLambda ℓ' g₀.j₂ δ *ᵥ blockGroundState D k hk δ))) := by
      simp only [Matrix.mulVec_mulVec]
    rw [← hmul4, hcomm]
    simp only [← Matrix.mulVec_mulVec]
    rw [← blockPartialState_empty D k hk δ,
      abnLambda_mulVec_blockPartialState D k hk δ ∅ (Finset.notMem_empty _),
      abnLambda_mulVec_blockPartialState D k hk δ (insert (ℓ, g₀.j₁) ∅)
        (by simp only [Finset.mem_insert, Finset.notMem_empty, or_false]; exact hne12.symm),
      abnLambda_mulVec_blockPartialState D k hk δ (insert (ℓ, g₀.j₂) (insert (ℓ, g₀.j₁) ∅))
        (by simp only [Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
            exact ⟨hne23, hne13⟩),
      abnLambda_mulVec_blockPartialState D k hk δ
        (insert (ℓ', g₀.j₁) (insert (ℓ, g₀.j₂) (insert (ℓ, g₀.j₁) ∅)))
        (by simp only [Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
            exact ⟨hne34.symm, hne24, hne14⟩)]
    congr 1
  let F_bulk : ABNSystem (2 ^ k) D → ℂ := fun x =>
    ((4⁻¹ : ℂ) ^ 4 * 4) *
      ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
        ((blockPartialWeight δ S₄ P : ℝ) : ℂ) *
        (∏ loc ∈ (((Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂)).erase
            (ℓ', g₀.j₁)).erase (ℓ', g₀.j₂),
          (P loc).vec (x.1 (loc.1, loc.2, 0), x.1 (loc.1, loc.2, 1))) *
        ∑ xr' : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
          (blockAfterLayerMat D k hk P (ℓ.1 + 2) * blockLayerUnitary k hk (ℓ.1 + 1)) x.2
            (setOnPair g₀.j₁ g₀.j₂ xr'.1 (x.1 (ℓ', g₀.j₁, 1), x.1 (ℓ', g₀.j₂, 1))) *
          ∑ wr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
            bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ', v)) xr'.1 wr.1 *
            ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
              R wr.1 zr.1 *
              ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 *
                blockPrefixVec D k hk P ℓ.1 (by omega)
                  (setOnPair g₀.j₁ g₀.j₂ ur.1 (x.1 (ℓ, g₀.j₁, 0), x.1 (ℓ, g₀.j₂, 0)))
  have hF_inv : ∀ (x : ABNSystem (2 ^ k) D) (ca : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)),
      F_bulk (setBulkChoi ℓ hlt g₀ x ca) = F_bulk x := by
    intro x ca
    dsimp [F_bulk]
    congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    have h_l1 : (setBulkChoi ℓ hlt g₀ x ca).1 (ℓ', g₀.j₁, 1) = x.1 (ℓ', g₀.j₁, 1) :=
      setBulkChoi_fst_of_ne ℓ hlt g₀ x ca (ℓ', g₀.j₁, 1)
        (fun h => hll' (Prod.mk.inj h).1.symm)
        (fun h => hll' (Prod.mk.inj h).1.symm)
        (fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))
        (fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))
    have h_l2 : (setBulkChoi ℓ hlt g₀ x ca).1 (ℓ', g₀.j₂, 1) = x.1 (ℓ', g₀.j₂, 1) :=
      setBulkChoi_fst_of_ne ℓ hlt g₀ x ca (ℓ', g₀.j₂, 1)
        (fun h => hll' (Prod.mk.inj h).1.symm)
        (fun h => hll' (Prod.mk.inj h).1.symm)
        (fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))
        (fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))
    have h_r1 : (setBulkChoi ℓ hlt g₀ x ca).1 (ℓ, g₀.j₁, 0) = x.1 (ℓ, g₀.j₁, 0) :=
      setBulkChoi_fst_of_ne ℓ hlt g₀ x ca (ℓ, g₀.j₁, 0)
        (fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))
        (fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))
        (fun h => hll' (Prod.mk.inj h).1)
        (fun h => hll' (Prod.mk.inj h).1)
    have h_r2 : (setBulkChoi ℓ hlt g₀ x ca).1 (ℓ, g₀.j₂, 0) = x.1 (ℓ, g₀.j₂, 0) :=
      setBulkChoi_fst_of_ne ℓ hlt g₀ x ca (ℓ, g₀.j₂, 0)
        (fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))
        (fun h => absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))
        (fun h => hll' (Prod.mk.inj h).1)
        (fun h => hll' (Prod.mk.inj h).1)
    have hy_eq : (setBulkChoi ℓ hlt g₀ x ca).2 = x.2 := rfl
    rw [h_l1, h_l2, h_r1, h_r2, hy_eq]
    congr 2
    refine Finset.prod_congr rfl fun loc hloc => ?_
    have d := (Finset.mem_erase.mp hloc).1
    have c := (Finset.mem_erase.mp (Finset.mem_erase.mp hloc).2).1
    have b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hloc).2).2).1
    have a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp hloc).2).2).2).1
    have mk_ne : ∀ hb : Fin 2,
        (loc.1, loc.2, hb) ≠ (ℓ, g₀.j₁, 1) ∧ (loc.1, loc.2, hb) ≠ (ℓ, g₀.j₂, 1) ∧
        (loc.1, loc.2, hb) ≠ (ℓ', g₀.j₁, 0) ∧ (loc.1, loc.2, hb) ≠ (ℓ', g₀.j₂, 0) := by
      intro hb
      refine ⟨fun h => a (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1),
              fun h => b (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1),
              fun h => c (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1),
              fun h => d (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)⟩
    have hb0 : (setBulkChoi ℓ hlt g₀ x ca).1 (loc.1, loc.2, 0) = x.1 (loc.1, loc.2, 0) :=
      setBulkChoi_fst_of_ne ℓ hlt g₀ x ca (loc.1, loc.2, 0)
        (mk_ne 0).1 (mk_ne 0).2.1 (mk_ne 0).2.2.1 (mk_ne 0).2.2.2
    have hb1 : (setBulkChoi ℓ hlt g₀ x ca).1 (loc.1, loc.2, 1) = x.1 (loc.1, loc.2, 1) :=
      setBulkChoi_fst_of_ne ℓ hlt g₀ x ca (loc.1, loc.2, 1)
        (mk_ne 1).1 (mk_ne 1).2.1 (mk_ne 1).2.2.1 (mk_ne 1).2.2.2
    rw [hb0, hb1]
  have hΨ₄_factor : ∀ x : ABNSystem (2 ^ k) D,
      Ψ₄ x = g₀.U (x.1 (ℓ', g₀.j₁, 0), x.1 (ℓ', g₀.j₂, 0))
                  (x.1 (ℓ, g₀.j₁, 1), x.1 (ℓ, g₀.j₂, 1)) * F_bulk x := by
    intro ⟨b, y⟩
    rw [hΨ₄_eq]
    unfold blockPartialState
    rw [sum_bell_avg_update4 (ℓ, g₀.j₁) (ℓ, g₀.j₂) (ℓ', g₀.j₁) (ℓ', g₀.j₂)]
    dsimp [F_bulk]
    rw [Finset.mul_sum]
    conv_rhs => rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    let upd4 := fun p₁ p₂ q₁ q₂ =>
      Function.update (Function.update (Function.update (Function.update P
        (ℓ, g₀.j₁) p₁) (ℓ, g₀.j₂) p₂) (ℓ', g₀.j₁) q₁) (ℓ', g₀.j₂) q₂
    have hm4 : (ℓ', g₀.j₂) ∈ S₄ := by simp only [S₄, Finset.mem_insert, true_or]
    have hm3 : (ℓ', g₀.j₁) ∈ S₄ := by simp only [S₄, Finset.mem_insert, true_or, or_true]
    have hm2 : (ℓ, g₀.j₂) ∈ S₄ := by simp only [S₄, Finset.mem_insert, true_or, or_true]
    have hm1 : (ℓ, g₀.j₁) ∈ S₄ := by simp only [S₄, Finset.mem_insert, true_or, or_true]
    have hwt : ∀ p₁ p₂ q₁ q₂, blockPartialWeight δ S₄ (upd4 p₁ p₂ q₁ q₂) =
        blockPartialWeight δ S₄ P := by
      intro p₁ p₂ q₁ q₂
      dsimp [upd4]
      rw [blockPartialWeight_update_of_mem δ S₄ _ hm4,
        blockPartialWeight_update_of_mem δ S₄ _ hm3,
        blockPartialWeight_update_of_mem δ S₄ _ hm2,
        blockPartialWeight_update_of_mem δ S₄ _ hm1]
    have hbulk4 : ∀ p₁ p₂ q₁ q₂,
        blockBulkBellVec (upd4 p₁ p₂ q₁ q₂) b =
        (∏ loc ∈ (((Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂)).erase
            (ℓ', g₀.j₁)).erase (ℓ', g₀.j₂),
          (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) *
        (p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
          p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1))) *
        (q₁.vec (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₁, 1)) *
          q₂.vec (b (ℓ', g₀.j₂, 0), b (ℓ', g₀.j₂, 1))) := by
      intro p₁ p₂ q₁ q₂
      unfold blockBulkBellVec
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (ℓ, g₀.j₁))]
      have e2 : (ℓ, g₀.j₂) ∈ Finset.univ.erase (ℓ, g₀.j₁) :=
        Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ e2]
      have e3 : (ℓ', g₀.j₁) ∈ (Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂) :=
        Finset.mem_erase.mpr ⟨hne23, Finset.mem_erase.mpr ⟨hne13, Finset.mem_univ _⟩⟩
      rw [← Finset.mul_prod_erase _ _ e3]
      have e4 : (ℓ', g₀.j₂) ∈ ((Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂)).erase (ℓ', g₀.j₁) :=
        Finset.mem_erase.mpr ⟨hne34.symm,
          Finset.mem_erase.mpr ⟨hne24, Finset.mem_erase.mpr ⟨hne14, Finset.mem_univ _⟩⟩⟩
      rw [← Finset.mul_prod_erase _ _ e4]
      have u1 : upd4 p₁ p₂ q₁ q₂ (ℓ, g₀.j₁) = p₁ := by
        dsimp [upd4]
        rw [Function.update_of_ne hne14.symm, Function.update_of_ne hne13.symm,
          Function.update_of_ne hne12, Function.update_self]
      have u2 : upd4 p₁ p₂ q₁ q₂ (ℓ, g₀.j₂) = p₂ := by
        dsimp [upd4]
        rw [Function.update_of_ne hne24.symm, Function.update_of_ne hne23.symm,
          Function.update_self]
      have u3 : upd4 p₁ p₂ q₁ q₂ (ℓ', g₀.j₁) = q₁ := by
        dsimp [upd4]
        rw [Function.update_of_ne hne34, Function.update_self]
      have u4 : upd4 p₁ p₂ q₁ q₂ (ℓ', g₀.j₂) = q₂ := by
        dsimp [upd4]; exact Function.update_self _ _ _
      rw [u1, u2, u3, u4]
      have hrest : (∏ loc ∈ (((Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂)).erase
            (ℓ', g₀.j₁)).erase (ℓ', g₀.j₂),
          (upd4 p₁ p₂ q₁ q₂ loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) =
        ∏ loc ∈ (((Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂)).erase
            (ℓ', g₀.j₁)).erase (ℓ', g₀.j₂),
          (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1)) := by
        refine Finset.prod_congr rfl fun loc hloc => ?_
        have d := (Finset.mem_erase.mp hloc).1
        have c := (Finset.mem_erase.mp (Finset.mem_erase.mp hloc).2).1
        have b' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hloc).2).2).1
        have a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp hloc).2).2).2).1
        dsimp [upd4]
        rw [Function.update_of_ne d, Function.update_of_ne c,
          Function.update_of_ne b', Function.update_of_ne a]
      rw [hrest]; ring
    let M_mat : Matrix (ABNOut (2 ^ k)) (ABNOut (2 ^ k)) ℂ :=
      blockAfterLayerMat D k hk P (ℓ.1 + 2) * blockLayerUnitary k hk (ℓ.1 + 1)
    let M_after : ABNOut (2 ^ k) → ABNOut (2 ^ k) → ℂ := fun a b => M_mat a b
    let R_fn : ABNOut (2 ^ k) → ABNOut (2 ^ k) → ℂ := fun a b => R a b
    set v_pre := blockPrefixVec D k hk P ℓ.1 (by omega)
    have hcirc4 : ∀ p₁ p₂ q₁ q₂,
        blockBellCircuitVec k hk D (upd4 p₁ p₂ q₁ q₂) y =
        ∑ x' : ABNOut (2 ^ k), M_after y x' *
          ∑ w : ABNOut (2 ^ k),
            bellPauliStringOp
              (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂) x' w *
            ∑ z : ABNOut (2 ^ k),
              blockLayerUnitary k hk ℓ.1 w z *
              ∑ u : ABNOut (2 ^ k),
                bellPauliStringOp
                  (Function.update (Function.update (fun v => P (ℓ, v)) g₀.j₁ p₁) g₀.j₂ p₂) z u *
                v_pre u := by
      intro p₁ p₂ q₁ q₂
      let Q := upd4 p₁ p₂ q₁ q₂
      have hlt0 : ℓ.1 < D := ℓ.2
      rw [← blockAfterLayerMat_mulVec_prefix D k hk Q ℓ.1 (by omega),
        blockAfterLayerMat_of_lt hk Q hlt0,
        blockAfterLayerMat_of_lt hk Q hlt]
      have hafter : blockAfterLayerMat D k hk Q (ℓ.1 + 2) =
          blockAfterLayerMat D k hk P (ℓ.1 + 2) := by
        refine blockAfterLayerMat_congr D k hk (ℓ.1 + 2) fun l v hle => ?_
        have a : (l, v) ≠ (ℓ, g₀.j₁) := by
          intro h; have := congrArg Fin.val (Prod.mk.inj h).1; omega
        have b' : (l, v) ≠ (ℓ, g₀.j₂) := by
          intro h; have := congrArg Fin.val (Prod.mk.inj h).1; omega
        have c : (l, v) ≠ (ℓ', g₀.j₁) := by
          intro h; have := congrArg Fin.val (Prod.mk.inj h).1; change l.1 = ℓ.1 + 1 at this; omega
        have d : (l, v) ≠ (ℓ', g₀.j₂) := by
          intro h; have := congrArg Fin.val (Prod.mk.inj h).1; change l.1 = ℓ.1 + 1 at this; omega
        dsimp [Q, upd4]
        rw [Function.update_of_ne d, Function.update_of_ne c,
          Function.update_of_ne b', Function.update_of_ne a]
      have hpre : blockPrefixVec D k hk Q ℓ.1 (by omega) = v_pre := by
        refine blockPrefixVec_congr D k hk ℓ.1 (by omega) fun l v hlt_l => ?_
        have a : (l, v) ≠ (ℓ, g₀.j₁) := by
          intro h; have := congrArg Fin.val (Prod.mk.inj h).1; omega
        have b' : (l, v) ≠ (ℓ, g₀.j₂) := by
          intro h; have := congrArg Fin.val (Prod.mk.inj h).1; omega
        have c : (l, v) ≠ (ℓ', g₀.j₁) := by
          intro h; have := congrArg Fin.val (Prod.mk.inj h).1; change l.1 = ℓ.1 + 1 at this; omega
        have d : (l, v) ≠ (ℓ', g₀.j₂) := by
          intro h; have := congrArg Fin.val (Prod.mk.inj h).1; change l.1 = ℓ.1 + 1 at this; omega
        dsimp [Q, upd4]
        rw [Function.update_of_ne d, Function.update_of_ne c,
          Function.update_of_ne b', Function.update_of_ne a]
      have hsl0 : (fun v => Q (⟨ℓ.1, hlt0⟩, v)) =
          Function.update (Function.update (fun v => P (ℓ, v)) g₀.j₁ p₁) g₀.j₂ p₂ := by
        funext v
        have heq_l : (⟨ℓ.1, hlt0⟩ : Fin D) = ℓ := Fin.ext rfl
        rw [heq_l]
        have n3 : (ℓ, v) ≠ (ℓ', g₀.j₁) := fun h => hll' (Prod.mk.inj h).1
        have n4 : (ℓ, v) ≠ (ℓ', g₀.j₂) := fun h => hll' (Prod.mk.inj h).1
        dsimp [Q, upd4]
        rw [Function.update_of_ne n4, Function.update_of_ne n3]
        by_cases hv2 : v = g₀.j₂
        · subst hv2; simp only [Function.update_self]
        · by_cases hv1 : v = g₀.j₁
          · subst hv1
            rw [Function.update_of_ne (fun h => hv2 (Prod.mk.inj h).2), Function.update_self,
              Function.update_of_ne hv2, Function.update_self]
          · have n1 : (ℓ, v) ≠ (ℓ, g₀.j₁) := fun h => hv1 (Prod.mk.inj h).2
            have n2 : (ℓ, v) ≠ (ℓ, g₀.j₂) := fun h => hv2 (Prod.mk.inj h).2
            rw [Function.update_of_ne n2, Function.update_of_ne n1,
              Function.update_of_ne hv2, Function.update_of_ne hv1]
      have hsl1 : (fun v => Q (⟨ℓ.1 + 1, hlt⟩, v)) =
          Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂ := by
        funext v
        have heq_l : (⟨ℓ.1 + 1, hlt⟩ : Fin D) = ℓ' := rfl
        rw [heq_l]; dsimp [Q, upd4]
        by_cases hv2 : v = g₀.j₂
        · subst hv2; simp only [Function.update_self]
        · by_cases hv1 : v = g₀.j₁
          · subst hv1
            rw [Function.update_of_ne (fun h => hv2 (Prod.mk.inj h).2), Function.update_self,
              Function.update_of_ne hv2, Function.update_self]
          · have n1 : (ℓ', v) ≠ (ℓ, g₀.j₁) := fun h => hll' (Prod.mk.inj h).1.symm
            have n2 : (ℓ', v) ≠ (ℓ, g₀.j₂) := fun h => hll' (Prod.mk.inj h).1.symm
            have n3 : (ℓ', v) ≠ (ℓ', g₀.j₁) := fun h => hv1 (Prod.mk.inj h).2
            have n4 : (ℓ', v) ≠ (ℓ', g₀.j₂) := fun h => hv2 (Prod.mk.inj h).2
            rw [Function.update_of_ne n4, Function.update_of_ne n3,
              Function.update_of_ne n2, Function.update_of_ne n1,
              Function.update_of_ne hv2, Function.update_of_ne hv1]
      have hM_assoc : blockAfterLayerMat D k hk P (ℓ.1 + 2) *
          (blockLayerUnitary k hk (ℓ.1 + 1) *
            bellPauliStringOp
              (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂)) =
          M_mat *
            bellPauliStringOp
              (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂) := by
        dsimp only [M_mat]
        rw [Matrix.mul_assoc]
      rw [hafter, hpre, hsl0, hsl1, hM_assoc]
      rw [← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec _ M_mat,
          ← Matrix.mulVec_mulVec _ (blockLayerUnitary k hk ℓ.1)]
      simp only [Matrix.mulVec, dotProduct]
      rfl
    set B_rest : ℂ := ((blockPartialWeight δ S₄ P : ℝ) : ℂ) *
      (∏ loc ∈ (((Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂)).erase
          (ℓ', g₀.j₁)).erase (ℓ', g₀.j₂),
        (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1)))
    have hpull4 :
        (4⁻¹ : ℂ) ^ 4 *
          (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel, ∑ q₁ : ABNBellLabel, ∑ q₂ : ABNBellLabel,
            (((blockPartialWeight δ S₄ (upd4 p₁ p₂ q₁ q₂) : ℝ) : ℂ) *
              blockBulkBellVec (upd4 p₁ p₂ q₁ q₂) b *
              blockBellCircuitVec k hk D (upd4 p₁ p₂ q₁ q₂) y)) =
        ((4⁻¹ : ℂ) ^ 4 * B_rest) *
          ∑ x' : ABNOut (2 ^ k), M_after y x' *
            (∑ q₁ : ABNBellLabel, ∑ q₂ : ABNBellLabel,
              q₁.vec (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₁, 1)) *
              q₂.vec (b (ℓ', g₀.j₂, 0), b (ℓ', g₀.j₂, 1)) *
              ∑ w : ABNOut (2 ^ k),
                bellPauliStringOp
                  (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂) x' w *
                (∑ z : ABNOut (2 ^ k), blockLayerUnitary k hk ℓ.1 w z *
                  (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
                    p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
                    p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1)) *
                    ∑ u : ABNOut (2 ^ k),
                      bellPauliStringOp
                        (Function.update (Function.update (fun v => P (ℓ, v)) g₀.j₁ p₁) g₀.j₂ p₂)
                        z u * v_pre u))) := by
      have hB_def : ((blockPartialWeight δ S₄ P : ℝ) : ℂ) *
          (∏ loc ∈ (((Finset.univ.erase (ℓ, g₀.j₁)).erase (ℓ, g₀.j₂)).erase
              (ℓ', g₀.j₁)).erase (ℓ', g₀.j₂),
            (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))) = B_rest := rfl
      have hterm_eq : ∀ (p₁ p₂ q₁ q₂ : ABNBellLabel),
          (((blockPartialWeight δ S₄ (upd4 p₁ p₂ q₁ q₂) : ℝ) : ℂ) *
            blockBulkBellVec (upd4 p₁ p₂ q₁ q₂) b *
            blockBellCircuitVec k hk D (upd4 p₁ p₂ q₁ q₂) y) =
          ∑ x', ∑ w, ∑ z,
            (B_rest * M_after y x' *
              (q₁.vec (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₁, 1)) *
                q₂.vec (b (ℓ', g₀.j₂, 0), b (ℓ', g₀.j₂, 1)) *
                bellPauliStringOp
                  (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂) x' w) *
              blockLayerUnitary k hk ℓ.1 w z) *
            (p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
              p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1)) *
              ∑ u, bellPauliStringOp
                (Function.update (Function.update (fun v => P (ℓ, v)) g₀.j₁ p₁) g₀.j₂ p₂) z u *
                v_pre u) := by
        intro p₁ p₂ q₁ q₂
        rw [hwt, hbulk4, hcirc4, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by dsimp only [B_rest]; ring
      rw [mul_assoc]
      congr 1
      have hsum_eq :
          (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel, ∑ q₁ : ABNBellLabel, ∑ q₂ : ABNBellLabel,
            (((blockPartialWeight δ S₄ (upd4 p₁ p₂ q₁ q₂) : ℝ) : ℂ) *
              blockBulkBellVec (upd4 p₁ p₂ q₁ q₂) b *
              blockBellCircuitVec k hk D (upd4 p₁ p₂ q₁ q₂) y)) =
          ∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel, ∑ q₁ : ABNBellLabel, ∑ q₂ : ABNBellLabel,
            ∑ x' : ABNOut (2 ^ k), ∑ w : ABNOut (2 ^ k), ∑ z : ABNOut (2 ^ k),
              (B_rest * M_after y x' *
                (q₁.vec (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₁, 1)) *
                  q₂.vec (b (ℓ', g₀.j₂, 0), b (ℓ', g₀.j₂, 1)) *
                  bellPauliStringOp
                    (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂) x' w) *
                blockLayerUnitary k hk ℓ.1 w z) *
              (p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
                p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1)) *
                ∑ u : ABNOut (2 ^ k),
                  bellPauliStringOp
                    (Function.update (Function.update (fun v => P (ℓ, v)) g₀.j₁ p₁) g₀.j₂ p₂) z u *
                  v_pre u) :=
        Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
          Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => hterm_eq p₁ p₂ q₁ q₂
      rw [hsum_eq, sum_comm_4_3]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      conv_rhs => rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      conv_rhs => rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      conv_rhs => rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      conv_rhs => rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => by ring
    dsimp only [upd4] at hpull4
    rw [hpull4]
    have hz_collapse : ∀ w : ABNOut (2 ^ k),
        (∑ z : ABNOut (2 ^ k),
          blockLayerUnitary k hk ℓ.1 w z *
            if b (ℓ, g₀.j₁, 1) = z g₀.j₁ ∧ b (ℓ, g₀.j₂, 1) = z g₀.j₂ then
              2 * ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) z ur.1 *
                v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))
            else 0) =
        2 * g₀.U (w g₀.j₁, w g₀.j₂) (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1)) *
          ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
            R_fn (zeroOnPair g₀.j₁ g₀.j₂ w) zr.1 *
            ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
              bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 *
              v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0))) := by
      intro w
      rw [← Equiv.sum_comp (pairSplitEquiv g₀.hne).symm, Fintype.sum_prod_type]
      have hcoll_z : ∀ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
          (∑ ab : Fin 2 × Fin 2,
            blockLayerUnitary k hk ℓ.1 w ((pairSplitEquiv g₀.hne).symm (zr, ab)) *
              if b (ℓ, g₀.j₁, 1) = ((pairSplitEquiv g₀.hne).symm (zr, ab)) g₀.j₁ ∧
                 b (ℓ, g₀.j₂, 1) = ((pairSplitEquiv g₀.hne).symm (zr, ab)) g₀.j₂ then
                2 * ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                  bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v))
                    ((pairSplitEquiv g₀.hne).symm (zr, ab)) ur.1 *
                  v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))
              else 0) =
          (2 * g₀.U (w g₀.j₁, w g₀.j₂) (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1))) *
            (R_fn (zeroOnPair g₀.j₁ g₀.j₂ w) zr.1 *
              ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 *
                v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))) := by
        intro zr
        rw [Finset.sum_eq_single (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1))]
        · unfold blockLayerUnitary
          rw [hR_entry]
          dsimp only [R_fn]
          have hs1 : ((pairSplitEquiv g₀.hne).symm (zr, (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1)))) g₀.j₁ =
              b (ℓ, g₀.j₁, 1) := by simp [pairSplitEquiv, setOnPair]
          have hs2 : ((pairSplitEquiv g₀.hne).symm (zr, (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1)))) g₀.j₂ =
              b (ℓ, g₀.j₂, 1) := by simp [pairSplitEquiv, setOnPair, Ne.symm g₀.hne]
          have hz0 : zeroOnPair g₀.j₁ g₀.j₂
              ((pairSplitEquiv g₀.hne).symm (zr, (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1)))) = zr.1 := by
            dsimp [pairSplitEquiv]; rw [zeroOnPair_setOnPair, zr.2]
          have hout_z : ∀ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
              bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v))
                ((pairSplitEquiv g₀.hne).symm (zr, (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1)))) ur.1 =
              bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 := by
            intro ur; unfold bellPauliOutsidePair; rw [hz0, zr.2]
          simp_rw [hs1, hs2, hz0, hout_z]
          simp only [and_self, ↓reduceIte]
          ring
        · intro ab _ hab
          have hs1 : ((pairSplitEquiv g₀.hne).symm (zr, ab)) g₀.j₁ = ab.1 := by
            simp [pairSplitEquiv, setOnPair]
          have hs2 : ((pairSplitEquiv g₀.hne).symm (zr, ab)) g₀.j₂ = ab.2 := by
            simp [pairSplitEquiv, setOnPair, Ne.symm g₀.hne]
          rw [hs1, hs2]
          split_ifs with c
          · exact absurd (Prod.ext c.1.symm c.2.symm) hab
          · ring
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun zr _ => hcoll_z zr, ← Finset.mul_sum]
    have h_x' : ∀ x' : ABNOut (2 ^ k),
        (∑ q₁ : ABNBellLabel, ∑ q₂ : ABNBellLabel,
          q₁.vec (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₁, 1)) *
          q₂.vec (b (ℓ', g₀.j₂, 0), b (ℓ', g₀.j₂, 1)) *
          ∑ w : ABNOut (2 ^ k),
            bellPauliStringOp
              (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂) x' w *
            (∑ z : ABNOut (2 ^ k), blockLayerUnitary k hk ℓ.1 w z *
              (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
                p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
                p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1)) *
                ∑ u : ABNOut (2 ^ k),
                  bellPauliStringOp
                    (Function.update (Function.update (fun v => P (ℓ, v)) g₀.j₁ p₁) g₀.j₂ p₂)
                    z u * v_pre u))) =
        if b (ℓ', g₀.j₁, 1) = x' g₀.j₁ ∧ b (ℓ', g₀.j₂, 1) = x' g₀.j₂ then
          2 * ∑ wr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
            bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ', v)) x' wr.1 *
            (2 * g₀.U (setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)) g₀.j₁,
                       setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)) g₀.j₂)
                      (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1)) *
              ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                R_fn (zeroOnPair g₀.j₁ g₀.j₂
                    (setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)))) zr.1 *
                ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                  bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 *
                  v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0))))
        else 0 := by
      intro x'
      have hstep1 : ∀ q₁ q₂ : ABNBellLabel,
          (∑ w : ABNOut (2 ^ k),
            bellPauliStringOp
              (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂) x' w *
            (∑ z : ABNOut (2 ^ k), blockLayerUnitary k hk ℓ.1 w z *
              (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
                p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
                p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1)) *
                ∑ u : ABNOut (2 ^ k),
                  bellPauliStringOp
                    (Function.update (Function.update (fun v => P (ℓ, v)) g₀.j₁ p₁) g₀.j₂ p₂)
                    z u * v_pre u))) =
          ∑ w : ABNOut (2 ^ k),
            bellPauliStringOp
              (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂) x' w *
            (2 * g₀.U (w g₀.j₁, w g₀.j₂) (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1)) *
              ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                R_fn (zeroOnPair g₀.j₁ g₀.j₂ w) zr.1 *
                ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                  bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 *
                  v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))) := by
        intro q₁ q₂
        refine Finset.sum_congr rfl fun w _ => ?_
        congr 1
        have hz_eq :
            (∑ z : ABNOut (2 ^ k), blockLayerUnitary k hk ℓ.1 w z *
              (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
                p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
                p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1)) *
                ∑ u : ABNOut (2 ^ k),
                  bellPauliStringOp
                    (Function.update (Function.update (fun v => P (ℓ, v)) g₀.j₁ p₁) g₀.j₂ p₂)
                    z u * v_pre u)) =
            ∑ z : ABNOut (2 ^ k),
              blockLayerUnitary k hk ℓ.1 w z *
                if b (ℓ, g₀.j₁, 1) = z g₀.j₁ ∧ b (ℓ, g₀.j₂, 1) = z g₀.j₂ then
                  2 * ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                    bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) z ur.1 *
                    v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))
                else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [twoBell_pauli_contract g₀.hne]
        rw [hz_eq]
        exact hz_collapse w
      have hq_eq : ∀ q₁ q₂ : ABNBellLabel,
          q₁.vec (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₁, 1)) *
            q₂.vec (b (ℓ', g₀.j₂, 0), b (ℓ', g₀.j₂, 1)) *
            (∑ w : ABNOut (2 ^ k),
              bellPauliStringOp
                (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂) x' w *
              (∑ z : ABNOut (2 ^ k), blockLayerUnitary k hk ℓ.1 w z *
                (∑ p₁ : ABNBellLabel, ∑ p₂ : ABNBellLabel,
                  p₁.vec (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₁, 1)) *
                  p₂.vec (b (ℓ, g₀.j₂, 0), b (ℓ, g₀.j₂, 1)) *
                  ∑ u : ABNOut (2 ^ k),
                    bellPauliStringOp
                      (Function.update (Function.update (fun v => P (ℓ, v)) g₀.j₁ p₁) g₀.j₂ p₂)
                      z u * v_pre u))) =
          q₁.vec (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₁, 1)) *
            q₂.vec (b (ℓ', g₀.j₂, 0), b (ℓ', g₀.j₂, 1)) *
            (∑ w : ABNOut (2 ^ k),
              bellPauliStringOp
                (Function.update (Function.update (fun v => P (ℓ', v)) g₀.j₁ q₁) g₀.j₂ q₂) x' w *
              (2 * g₀.U (w g₀.j₁, w g₀.j₂) (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1)) *
                ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                  R_fn (zeroOnPair g₀.j₁ g₀.j₂ w) zr.1 *
                  ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                    bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 *
                    v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0))))) :=
        fun q₁ q₂ => congrArg (_ * ·) (hstep1 q₁ q₂)
      rw [Finset.sum_congr (M := ℂ) rfl fun q₁ _ =>
        Finset.sum_congr (M := ℂ) rfl fun q₂ _ => hq_eq q₁ q₂]
      exact twoBell_pauli_contract g₀.hne (fun v => P (ℓ', v))
        (b (ℓ', g₀.j₁, 0)) (b (ℓ', g₀.j₁, 1)) (b (ℓ', g₀.j₂, 0)) (b (ℓ', g₀.j₂, 1)) x' _
    rw [Finset.sum_congr (M := ℂ) rfl fun x' _ => congrArg (M_after y x' * ·) (h_x' x')]
    rw [← Equiv.sum_comp (pairSplitEquiv g₀.hne).symm, Fintype.sum_prod_type]
    have hx_coll : ∀ xr' : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
        (∑ ab : Fin 2 × Fin 2,
          M_after y ((pairSplitEquiv g₀.hne).symm (xr', ab)) *
            if b (ℓ', g₀.j₁, 1) = ((pairSplitEquiv g₀.hne).symm (xr', ab)) g₀.j₁ ∧
               b (ℓ', g₀.j₂, 1) = ((pairSplitEquiv g₀.hne).symm (xr', ab)) g₀.j₂ then
              2 * ∑ wr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ', v))
                  ((pairSplitEquiv g₀.hne).symm (xr', ab)) wr.1 *
                (2 * g₀.U (setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)) g₀.j₁,
                           setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)) g₀.j₂)
                          (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1)) *
                  ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                    R_fn (zeroOnPair g₀.j₁ g₀.j₂
                        (setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)))) zr.1 *
                    ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                      bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 *
                      v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0))))
            else 0) =
        (4 * g₀.U (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)) (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1))) *
          (M_after y (setOnPair g₀.j₁ g₀.j₂ xr'.1 (b (ℓ', g₀.j₁, 1), b (ℓ', g₀.j₂, 1))) *
            ∑ wr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
              bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ', v)) xr'.1 wr.1 *
              ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                R_fn wr.1 zr.1 *
                ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                  bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 *
                  v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))) := by
      intro xr'
      rw [Finset.sum_eq_single (b (ℓ', g₀.j₁, 1), b (ℓ', g₀.j₂, 1))]
      · have hs1 : ((pairSplitEquiv g₀.hne).symm (xr', (b (ℓ', g₀.j₁, 1), b (ℓ', g₀.j₂, 1)))) g₀.j₁ =
            b (ℓ', g₀.j₁, 1) := by simp [pairSplitEquiv, setOnPair]
        have hs2 : ((pairSplitEquiv g₀.hne).symm (xr', (b (ℓ', g₀.j₁, 1), b (ℓ', g₀.j₂, 1)))) g₀.j₂ =
            b (ℓ', g₀.j₂, 1) := by simp [pairSplitEquiv, setOnPair, Ne.symm g₀.hne]
        have hx0 : zeroOnPair g₀.j₁ g₀.j₂
            ((pairSplitEquiv g₀.hne).symm (xr', (b (ℓ', g₀.j₁, 1), b (ℓ', g₀.j₂, 1)))) = xr'.1 := by
          dsimp [pairSplitEquiv]; rw [zeroOnPair_setOnPair, xr'.2]
        have hout_x : ∀ wr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
            bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ', v))
              ((pairSplitEquiv g₀.hne).symm (xr', (b (ℓ', g₀.j₁, 1), b (ℓ', g₀.j₂, 1)))) wr.1 =
            bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ', v)) xr'.1 wr.1 := by
          intro wr; unfold bellPauliOutsidePair; rw [hx0, xr'.2]
        have hw1 : ∀ wr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
            setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)) g₀.j₁ =
              b (ℓ', g₀.j₁, 0) := fun _ => by simp [setOnPair]
        have hw2 : ∀ wr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
            setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)) g₀.j₂ =
              b (ℓ', g₀.j₂, 0) := fun _ => by simp [setOnPair, Ne.symm g₀.hne]
        have hw0 : ∀ wr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
            zeroOnPair g₀.j₁ g₀.j₂
              (setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0))) = wr.1 :=
          fun wr => by rw [zeroOnPair_setOnPair, wr.2]
        rw [hs1, hs2, ite_true_of ⟨rfl, rfl⟩]
        have hwr_eq : ∀ wr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
            bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ', v))
              ((pairSplitEquiv g₀.hne).symm (xr', (b (ℓ', g₀.j₁, 1), b (ℓ', g₀.j₂, 1)))) wr.1 *
            (2 * g₀.U (setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)) g₀.j₁,
                       setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)) g₀.j₂)
                      (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1)) *
              ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                R_fn (zeroOnPair g₀.j₁ g₀.j₂
                    (setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)))) zr.1 *
                ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                  bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 *
                  v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))) =
            (2 * g₀.U (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)) (b (ℓ, g₀.j₁, 1), b (ℓ, g₀.j₂, 1))) *
              (bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ', v)) xr'.1 wr.1 *
                ∑ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                  R_fn wr.1 zr.1 *
                  ∑ ur : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
                    bellPauliOutsidePair g₀.j₁ g₀.j₂ (fun v => P (ℓ, v)) zr.1 ur.1 *
                    v_pre (setOnPair g₀.j₁ g₀.j₂ ur.1 (b (ℓ, g₀.j₁, 0), b (ℓ, g₀.j₂, 0)))) := by
          intro wr
          rw [hout_x wr, hw1 wr, hw2 wr]
          have hzr_eq : ∀ zr : {xr : ABNOut (2 ^ k) // zeroOnPair g₀.j₁ g₀.j₂ xr = xr},
              R_fn (zeroOnPair g₀.j₁ g₀.j₂
                (setOnPair g₀.j₁ g₀.j₂ wr.1 (b (ℓ', g₀.j₁, 0), b (ℓ', g₀.j₂, 0)))) zr.1 =
              R_fn wr.1 zr.1 := fun zr => by rw [hw0 wr]
          rw [Finset.sum_congr (M := ℂ) rfl fun zr _ => congrArg (· * _) (hzr_eq zr)]
          ring
        rw [Finset.sum_congr rfl fun wr _ => hwr_eq wr, ← Finset.mul_sum]
        dsimp [pairSplitEquiv]; ring
      · intro ab _ hab
        have hs1 : ((pairSplitEquiv g₀.hne).symm (xr', ab)) g₀.j₁ = ab.1 := by
          simp [pairSplitEquiv, setOnPair]
        have hs2 : ((pairSplitEquiv g₀.hne).symm (xr', ab)) g₀.j₂ = ab.2 := by
          simp [pairSplitEquiv, setOnPair, Ne.symm g₀.hne]
        rw [hs1, hs2]
        split_ifs with c
        · exact absurd (Prod.ext c.1.symm c.2.symm) hab
        · ring
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun xr' _ => hx_coll xr', ← Finset.mul_sum]
    dsimp only [B_rest, M_after, M_mat, R_fn, v_pre]
    ring
  funext x
  simp only [Matrix.mulVec, dotProduct]
  let S : Finset (ABNSystem (2 ^ k) D) := Finset.univ.image (setBulkChoi ℓ hlt g₀ x)
  have hsub : (∑ x' : ABNSystem (2 ^ k) D, abnBulkChoiProj ℓ hlt g₀ x x' * Ψ₄ x') =
      ∑ x' ∈ S, abnBulkChoiProj ℓ hlt g₀ x x' * Ψ₄ x' := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x' _ hx' => ?_
    unfold abnBulkChoiProj
    rw [Matrix.of_apply]
    split_ifs with hc
    · exfalso; apply hx'
      rw [Finset.mem_image]
      refine ⟨((x'.1 (ℓ', g₀.j₁, 0), x'.1 (ℓ', g₀.j₂, 0)),
               (x'.1 (ℓ, g₀.j₁, 1), x'.1 (ℓ, g₀.j₂, 1))), Finset.mem_univ _, ?_⟩
      refine Prod.ext ?_ hc.1
      funext t; unfold setBulkChoi; dsimp only
      split_ifs with h1 h2 h3 h4
      · subst h1; rfl
      · subst h2; rfl
      · subst h3; rfl
      · subst h4; rfl
      · exact hc.2 t.1 t.2.1 t.2.2 h1 h2 h3 h4
    · ring
  rw [hsub]
  have bne12 : (ℓ, g₀.j₂, (1 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) := by
    intro h; exact g₀.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  have bne_l1 : (ℓ', g₀.j₁, (0 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) := fun h => hll' (Prod.mk.inj h).1.symm
  have bne_l2 : (ℓ', g₀.j₁, (0 : Fin 2)) ≠ (ℓ, g₀.j₂, 1) := fun h => hll' (Prod.mk.inj h).1.symm
  have bne_r1 : (ℓ', g₀.j₂, (0 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) := fun h => hll' (Prod.mk.inj h).1.symm
  have bne_r2 : (ℓ', g₀.j₂, (0 : Fin 2)) ≠ (ℓ, g₀.j₂, 1) := fun h => hll' (Prod.mk.inj h).1.symm
  have bne34 : (ℓ', g₀.j₂, (0 : Fin 2)) ≠ (ℓ', g₀.j₁, 0) := by
    intro h; exact g₀.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  have hinj : ∀ ca₁ ∈ (Finset.univ : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))),
      ∀ ca₂ ∈ (Finset.univ : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))),
      setBulkChoi ℓ hlt g₀ x ca₁ = setBulkChoi ℓ hlt g₀ x ca₂ → ca₁ = ca₂ := by
    intro ca₁ _ ca₂ _ heq
    have a1 := congrFun (congrArg Prod.fst heq) (ℓ, g₀.j₁, 1)
    have a2 := congrFun (congrArg Prod.fst heq) (ℓ, g₀.j₂, 1)
    have c1 := congrFun (congrArg Prod.fst heq) (ℓ', g₀.j₁, 0)
    have c2 := congrFun (congrArg Prod.fst heq) (ℓ', g₀.j₂, 0)
    unfold setBulkChoi at a1 a2 c1 c2
    dsimp only at a1 a2 c1 c2
    rw [ite_true_of rfl, ite_true_of rfl] at a1
    rw [ite_false_of bne12, ite_true_of rfl, ite_false_of bne12, ite_true_of rfl] at a2
    rw [ite_false_of bne_l1, ite_false_of bne_l2, ite_true_of rfl, ite_false_of bne_l1, ite_false_of bne_l2, ite_true_of rfl] at c1
    rw [ite_false_of bne_r1, ite_false_of bne_r2, ite_false_of bne34, ite_true_of rfl,
        ite_false_of bne_r1, ite_false_of bne_r2, ite_false_of bne34, ite_true_of rfl] at c2
    exact Prod.ext (Prod.ext c1 c2) (Prod.ext a1 a2)
  rw [Finset.sum_image hinj]
  have hpt : ∀ ca : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      abnBulkChoiProj ℓ hlt g₀ x (setBulkChoi ℓ hlt g₀ x ca) *
        Ψ₄ (setBulkChoi ℓ hlt g₀ x ca) =
      (Ψ₄ x * (4⁻¹ : ℂ)) * (star (g₀.U ca.1 ca.2) * g₀.U ca.1 ca.2) := by
    intro ca
    rw [hΨ₄_factor (setBulkChoi ℓ hlt g₀ x ca), hF_inv x ca, hΨ₄_factor x]
    unfold abnBulkChoiProj
    have hc : x.2 = (setBulkChoi ℓ hlt g₀ x ca).2 ∧
        (∀ (l : Fin D) (w : Fin (2 ^ k)) (h : Fin 2),
          (l, w, h) ≠ (ℓ, g₀.j₁, 1) → (l, w, h) ≠ (ℓ, g₀.j₂, 1) →
          (l, w, h) ≠ (ℓ', g₀.j₁, 0) → (l, w, h) ≠ (ℓ', g₀.j₂, 0) →
          x.1 (l, w, h) = (setBulkChoi ℓ hlt g₀ x ca).1 (l, w, h)) :=
      ⟨rfl, fun l w hb a b c d => (setBulkChoi_fst_of_ne ℓ hlt g₀ x ca (l, w, hb) a b c d).symm⟩
    have v1 : (setBulkChoi ℓ hlt g₀ x ca).1 (ℓ, g₀.j₁, 1) = ca.2.1 := by
      unfold setBulkChoi; dsimp only; rw [ite_true_of rfl]
    have v2 : (setBulkChoi ℓ hlt g₀ x ca).1 (ℓ, g₀.j₂, 1) = ca.2.2 := by
      unfold setBulkChoi; dsimp only; rw [ite_false_of bne12, ite_true_of rfl]
    have v3 : (setBulkChoi ℓ hlt g₀ x ca).1 (ℓ', g₀.j₁, 0) = ca.1.1 := by
      unfold setBulkChoi; dsimp only; rw [ite_false_of bne_l1, ite_false_of bne_l2, ite_true_of rfl]
    have v4 : (setBulkChoi ℓ hlt g₀ x ca).1 (ℓ', g₀.j₂, 0) = ca.1.2 := by
      unfold setBulkChoi; dsimp only; rw [ite_false_of bne_r1, ite_false_of bne_r2, ite_false_of bne34, ite_true_of rfl]
    rw [Matrix.of_apply, ite_true_of hc, v1, v2, v3, v4]
    ring
  rw [Finset.sum_congr rfl fun ca _ => hpt ca, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type, sum_unitary_norm_sq_four hU]
  ring

theorem expVal_abnGatePropTerm_blockGroundState {D k : ℕ} (hk : 1 ≤ k) (hkD : k + 2 ≤ D)
    (ℓ : Fin D) {g₀ : ABNTwoQubitGate (2 ^ k)} (hg₀ : g₀ ∈ blockLayerGates k hk ℓ.1) (δ : ℝ) :
    expVal (abnGatePropTerm ℓ g₀ δ) (blockGroundState D k hk δ) = 0 := by
  have hU : g₀.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    (isWirePartitionLayer_blockLayerGates k hk ℓ.1).1 g₀ hg₀
  by_cases hlt : ℓ.1 + 1 < D
  · rw [abnGatePropTerm_of_lt_eq_sq ℓ hlt g₀ hU δ]
    apply expVal_conjTranspose_mul_self_eq_zero_of_mulVec_zero
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      abnBulkChoiProj_mulVec_lambda4_blockGroundState hk ℓ hlt hg₀ δ, sub_self]
  · have hgt : k < ℓ.1 := by have := ℓ.2; omega
    have hU1 : g₀.U = 1 := blockLayerGates_eq_id_of_gt hk hgt g₀ hg₀
    have hℓ_eq : ℓ = ⟨D - 1, by omega⟩ := Fin.ext (by dsimp; have := ℓ.2; omega)
    rw [abnGatePropTerm_of_not_lt_eq_sq ℓ hlt g₀ hU δ]
    apply expVal_conjTranspose_mul_self_eq_zero_of_mulVec_zero
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hℓ_eq,
      abnFinalChoiProj_mulVec_lambda2_blockGroundState hk hkD g₀ hU1 δ, sub_self]

theorem liftBlockMat_inTerm {k D : ℕ} (hD : 0 < D) (hkD : k ≤ D)
    (r₀ : Fin (2 ^ (D - k))) (u : Fin (2 ^ k)) (δ : ℝ) :
    let ℓ0 : Fin D := ⟨0, hD⟩
    let j := mkWire hkD r₀ u
    let P1 : ABNMat (2 ^ D) D := Matrix.diagonal fun x => if x.1 (ℓ0, j, 0) = 1 then 1 else 0
    let P1₀ : ABNMat (2 ^ k) D := Matrix.diagonal fun x => if x.1 (ℓ0, u, 0) = 1 then 1 else 0
    abnLambda ℓ0 j δ * P1 * abnLambda ℓ0 j δ =
      liftBlockMat hkD r₀ (abnLambda ℓ0 u δ * P1₀ * abnLambda ℓ0 u δ) := by
  dsimp only
  set ℓ0 : Fin D := ⟨0, hD⟩
  set j := mkWire hkD r₀ u
  set P1 : ABNMat (2 ^ D) D := Matrix.diagonal fun x => if x.1 (ℓ0, j, 0) = 1 then 1 else 0
  set P1₀ : ABNMat (2 ^ k) D := Matrix.diagonal fun x => if x.1 (ℓ0, u, 0) = 1 then 1 else 0
  have hP1 : P1 = liftBlockMat hkD r₀ P1₀ := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      have hval : (sysBlockEquiv hkD x r₀).1 (ℓ0, u, 0) = x.1 (ℓ0, j, 0) := rfl
      simp only [P1, P1₀, liftBlockMat, Matrix.of_apply, Matrix.diagonal_apply_eq,
        implies_true, ↓reduceIte, hval]
    · rw [show P1 x y = 0 from Matrix.diagonal_apply_ne _ hxy]
      unfold liftBlockMat
      rw [Matrix.of_apply]
      split_ifs with hc
      · have hne0 : sysBlockEquiv hkD x r₀ ≠ sysBlockEquiv hkD y r₀ := by
          intro heq0
          apply hxy
          apply (sysBlockEquiv hkD).injective
          funext r
          by_cases hr : r = r₀
          · subst hr; exact heq0
          · exact hc r hr
        exact (Matrix.diagonal_apply_ne _ hne0).symm
      · rfl
  rw [hP1, liftBlockMat_abnLambda, liftBlockMat_mul, liftBlockMat_mul]

/-- **Exact Frustration-Freeness of `abnHParent` on `abnGroundState`:**
When `k + 2 ≤ D`, `expVal (abnHParent hD (2^D) (abnTreeLayers D k hk1 hkD) δ) (abnGroundState D k hk1 hkD δ) = 0`. -/
theorem expVal_abnHParent_abnGroundState {D k : ℕ} (hD : 0 < D) (hk1 : 1 ≤ k)
    (hkD2 : k + 2 ≤ D) (δ : ℝ) :
    let hkD : k ≤ D := by omega
    expVal (abnHParent hD (2 ^ D) (abnTreeLayers D k hk1 hkD) δ)
      (abnGroundState D k hk1 hkD δ) = 0 := by
  dsimp only
  set hkD : k ≤ D := by omega
  unfold abnHParent
  rw [expVal_add]
  have hgs_prod : abnGroundState D k hk1 hkD δ =
      (fun x : ABNSystem (2 ^ D) D =>
        ∏ r : Fin (2 ^ (D - k)), blockGroundState D k hk1 δ (sysBlockEquiv hkD x r)) := rfl
  have hin : expVal (abnHIn hD (2 ^ D) δ) (abnGroundState D k hk1 hkD δ) = 0 := by
    unfold abnHIn
    rw [expVal_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [j.2, ↓reduceIte]
    let r₀ := wireBlock hkD j
    let u₀ := wireLocal k j
    have hj : j = mkWire hkD r₀ u₀ := (mkWire_block_local hkD j).symm
    rw [hj, liftBlockMat_inTerm hD hkD r₀ u₀ δ, hgs_prod,
      expVal_liftBlockMat_prod hkD r₀ _ _ (fun _ _ => isUnitVec_blockGroundState D k hk1 δ),
      abnInTerm_eq_sq]
    exact expVal_conjTranspose_mul_self_eq_zero_of_mulVec_zero _ _
      (blockInTerm_mulVec_blockGroundState_eq_zero hD hk1 u₀ δ)
  have hprop : expVal (∑ ℓ : Fin D,
      ((abnTreeLayers D k hk1 hkD ℓ).map fun g => abnGatePropTerm ℓ g δ).sum)
      (abnGroundState D k hk1 hkD δ) = 0 := by
    rw [expVal_sum]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [expVal_list_sum, List.map_map]
    have hzero_list : ∀ L : List (ABNTwoQubitGate (2 ^ D)),
        (∀ g ∈ L, g ∈ abnTreeLayers D k hk1 hkD ℓ) →
        (L.map fun g => expVal (abnGatePropTerm ℓ g δ) (abnGroundState D k hk1 hkD δ)).sum = 0 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro hL
          rw [List.map_cons, List.sum_cons,
            ih (fun h hh => hL h (List.mem_cons_of_mem g hh)), add_zero]
          obtain ⟨r₀, g₀, hg₀, rfl, _, _⟩ :=
            sameBlock_of_mem_abnTreeLayers hk1 hkD ℓ (hL g List.mem_cons_self)
          rw [liftBlockMat_abnGatePropTerm hkD r₀ ℓ g₀ δ, hgs_prod,
            expVal_liftBlockMat_prod hkD r₀ _ _
              (fun _ _ => isUnitVec_blockGroundState D k hk1 δ)]
          exact expVal_abnGatePropTerm_blockGroundState hk1 hkD2 ℓ hg₀ δ
    exact hzero_list _ (fun _ h => h)
  rw [hin, hprop, add_zero]

/-- **Universal Non-Negativity of `abnHParent`:**
For every state `ψ : ABNVec n D` and every unitary circuit `layers`,
`0 ≤ expVal (abnHParent hD a layers δ) ψ`. -/
theorem expVal_abnHParent_nonneg {n D : ℕ} (hD : 0 < D) (a : ℕ)
    (layers : Fin D → List (ABNTwoQubitGate n))
    (hunit : ∀ ℓ : Fin D, ∀ g ∈ layers ℓ, g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (δ : ℝ) (ψ : ABNVec n D) :
    0 ≤ expVal (abnHParent hD a layers δ) ψ := by
  unfold abnHParent
  rw [expVal_add]
  refine add_nonneg ?_ ?_
  · unfold abnHIn
    rw [expVal_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · rw [abnInTerm_eq_sq]
      exact expVal_conjTranspose_mul_self_nonneg _ ψ
    · rw [expVal_zero]
  · rw [expVal_sum]
    refine Finset.sum_nonneg fun ℓ _ => ?_
    rw [expVal_list_sum, List.map_map]
    have hnn_list : ∀ L : List (ABNTwoQubitGate n),
        (∀ g ∈ L, g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) →
        0 ≤ (L.map fun g => expVal (abnGatePropTerm ℓ g δ) ψ).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons g gs ih =>
          intro hL
          rw [List.map_cons, List.sum_cons]
          refine add_nonneg ?_ (ih fun h hh => hL h (List.mem_cons_of_mem g hh))
          by_cases hlt : ℓ.1 + 1 < D
          · rw [abnGatePropTerm_of_lt_eq_sq ℓ hlt g (hL g List.mem_cons_self) δ]
            exact expVal_conjTranspose_mul_self_nonneg _ ψ
          · rw [abnGatePropTerm_of_not_lt_eq_sq ℓ hlt g (hL g List.mem_cons_self) δ]
            exact expVal_conjTranspose_mul_self_nonneg _ ψ
    exact hnn_list (layers ℓ) (hunit ℓ)

end

end TruthMines.Results.ABN24SuperpolynomialBarrier
