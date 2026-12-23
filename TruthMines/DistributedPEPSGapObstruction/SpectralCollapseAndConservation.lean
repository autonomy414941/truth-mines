/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.DistributedPEPSGapObstruction.LiteralBoundaryObstruction

/-!
# Separable Bell-Vacuum Exponential Collapse and Universal Bell-Diagonal Conservation Law

Establishes the two unconditional structural spectral impossibility theorems for 2-local
distributed teleportation-PEPS gap-amplification parent Hamiltonians (Bafna, Nguyen, and Zhang,
*Gap Amplification for Local Hamiltonians with Combinatorial Soundness*, FOCS 2026,
`arXiv:2610.04952`, Section 2.6, Sections 8.2–8.4, Theorem 9.3, and Remark 9.4) formulated
directly on `TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.SpinOp`:

1. **`bnz_separable_vacuum_exponential_collapse` (Main Theorem A)**: For any 2-local distributed
   teleportation-PEPS Hamiltonian
   `H = (1 / 2|V|) ∑_v spinLift {v} h_v + (1 / 2|E|) ∑_e spinLift {u, v} h_e + (1 / |V|) ∑_v spinLift {v} h_{out,v}`
   whose vertex and edge terms are 1- and 2-locally consistent (`0 ≤ h ≤ 1`, covering both the
   commuting `A_η = I` construction and Remark 9.4's non-commuting friendly postselection
   `A_η = √(1 - η)|1⟩⟨1| + √η|0⟩⟨0|` on up to `M_max` measurement ancillas per vertex) with
   isotropic gray-box noise `δ ≥ 0` and minimum outgoing communication EPR count `k_min ≥ 1`, the
   completely unentangled Bell-vacuum product state `Ψ_vac = ⨂_{v ∈ V} ψ_{vac,v}` (`‖Ψ_vac‖² = 1`)
   satisfies zero output energy and global quantum Rayleigh energy
   `⟨Ψ_vac, H Ψ_vac⟩ ≤ 2^{-k_min} · η^{-2 M_max} · ((3 / 2) δ² + (8 / 9) δ⁴)`;
2. **`universal_bell_diagonal_fault_soundness_conservation` (Main Theorem B)**: For **every**
   nowhere-vanishing (possibly non-uniform, correlated, complex-weighted) Bell-diagonal family
   `L_v = ∑_F λ_{v,F} |Φ_F⟩⟨Φ_F|` (`λ_{v,0} = 1`) on any regular interaction graph `G = (V, E)`
   with gray-box fault probability `p_box(v) = (∑_{F ≠ 0} ‖λ_{v,F}‖²) / (1 + ∑_{F ≠ 0} ‖λ_{v,F}‖²)`,
   `⟨Ψ_vac, spinLift {v} h_v Ψ_vac⟩ ≤ p_box(v)`,
   `⟨Ψ_vac, spinLift {u, v} h_e Ψ_vac⟩ ≤ p_box(u) + p_box(v) - p_box(u) p_box(v)`, and
   `⟨Ψ_vac, H Ψ_vac⟩ ≤ (3 / 2) · (|V|⁻¹ ∑_{v ∈ V} p_box(v))`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder Classical
open Matrix TruthMines.Core TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.DistributedPEPSGapObstruction

noncomputable section

/-! ## Site-basis equivalences to `SpinSupport.WordOn` and friendly postselection `A_η` -/

section ReindexAndFriendlyPostselection

/-- Pull back a matrix across an index equivalence `e : α ≃ γ`. -/
def reindexOp {α γ : Type*} (e : α ≃ γ) (M : Matrix γ γ ℂ) : Matrix α α ℂ :=
  Matrix.of fun a₁ a₂ => M (e a₁) (e a₂)

theorem reindexOp_mulVec {α γ : Type*} [Fintype α] [Fintype γ]
    (e : α ≃ γ) (M : Matrix γ γ ℂ) (φ : γ → ℂ) (a : α) :
    (reindexOp e M *ᵥ (fun x => φ (e x))) a = (M *ᵥ φ) (e a) := by
  simp only [Matrix.mulVec, dotProduct, reindexOp, Matrix.of_apply]
  exact Equiv.sum_comp e (fun g => M (e a) g * φ g)

theorem vecInner_reindexOp {α γ : Type*} [Fintype α] [Fintype γ]
    (e : α ≃ γ) (M : Matrix γ γ ℂ) (ψ : γ → ℂ) :
    vecInner (fun x => ψ (e x)) (reindexOp e M *ᵥ (fun x => ψ (e x))) =
      vecInner ψ (M *ᵥ ψ) := by
  simp only [vecInner_apply, reindexOp_mulVec]
  exact Equiv.sum_comp e (fun g => star (ψ g) * (M *ᵥ ψ) g)

theorem vecNormSq_comp_equiv {α γ : Type*} [Fintype α] [Fintype γ]
    (e : α ≃ γ) (ψ : γ → ℂ) :
    vecNormSq (fun x => ψ (e x)) = vecNormSq ψ :=
  Equiv.sum_comp e (fun g => ‖ψ g‖ ^ 2)

theorem posSemidef_reindexOp {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ]
    (e : α ≃ γ) {M : Matrix γ γ ℂ} (hM : M.PosSemidef) :
    (reindexOp e M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a₁ a₂
    simp only [Matrix.conjTranspose_apply, reindexOp, Matrix.of_apply]
    have hH := congrFun (congrFun hM.isHermitian.eq (e a₁)) (e a₂)
    simpa [Matrix.conjTranspose_apply] using hH
  · intro x
    let y : γ → ℂ := fun g => x (e.symm g)
    have hx : x = fun a => y (e a) := by ext a; simp [y]
    rw [hx]
    change (0 : ℂ) ≤ vecInner (fun a => y (e a)) (reindexOp e M *ᵥ (fun a => y (e a)))
    rw [vecInner_reindexOp]
    exact hM.dotProduct_mulVec_nonneg y

theorem one_sub_reindexOp {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (e : α ≃ γ) (M : Matrix γ γ ℂ) :
    (1 : Matrix α α ℂ) - reindexOp e M = reindexOp e (1 - M) := by
  ext a₁ a₂
  simp only [Matrix.sub_apply, reindexOp, Matrix.of_apply, Matrix.one_apply, e.apply_eq_iff_eq]

/-- Canonical equivalence `WordOn d {v} ≃ Cfg v` given site equivalences `Cfg v ≃ Fin (d v)`. -/
def singletonWordEquiv {V : Type*} [DecidableEq V] {d : V → ℕ} {Cfg : V → Type*}
    (siteEquiv : ∀ v : V, Cfg v ≃ Fin (d v)) (v : V) :
    WordOn d ({v} : Finset V) ≃ Cfg v where
  toFun w := (siteEquiv v).symm (w ⟨v, Finset.mem_singleton_self v⟩)
  invFun c i := Fin.cast (congrArg d (Finset.mem_singleton.mp i.2).symm) (siteEquiv v c)
  left_inv w := by
    ext ⟨i, hi⟩
    have hiv : i = v := Finset.mem_singleton.mp hi
    subst hiv
    simp
  right_inv c := by simp

theorem productWordOn_singleton {V : Type*} [DecidableEq V] {d : V → ℕ} {Cfg : V → Type*}
    (siteEquiv : ∀ v : V, Cfg v ≃ Fin (d v))
    (ψ_cfg : ∀ v : V, Cfg v → ℂ) (v : V) (w : WordOn d ({v} : Finset V)) :
    productWordOn (fun u k => ψ_cfg u ((siteEquiv u).symm k)) ({v} : Finset V) w =
      ψ_cfg v (singletonWordEquiv siteEquiv v w) := by
  unfold productWordOn singletonWordEquiv
  have hsub : (∏ i : {i // i ∈ ({v} : Finset V)},
      ψ_cfg i.1 ((siteEquiv i.1).symm (w i))) =
      ψ_cfg v ((siteEquiv v).symm (w ⟨v, Finset.mem_singleton_self v⟩)) := by
    rw [Finset.prod_eq_single ⟨v, Finset.mem_singleton_self v⟩]
    · intro ⟨i, hi⟩ _ hne
      have hiv : i = v := Finset.mem_singleton.mp hi
      subst hiv
      exact absurd rfl hne
    · intro h; exact absurd (Finset.mem_univ _) h
  simpa using hsub

/-- Canonical equivalence `WordOn d {u, v} ≃ Cfg u × Cfg v` for `u ≠ v`. -/
def pairWordEquiv {V : Type*} [DecidableEq V] {d : V → ℕ} {Cfg : V → Type*}
    (siteEquiv : ∀ w : V, Cfg w ≃ Fin (d w)) {u v : V} (huv : u ≠ v) :
    WordOn d ({u, v} : Finset V) ≃ Cfg u × Cfg v where
  toFun w :=
    ((siteEquiv u).symm (w ⟨u, Finset.mem_insert_self u {v}⟩),
     (siteEquiv v).symm (w ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩))
  invFun p i :=
    if hiu : i.1 = u then
      Fin.cast (congrArg d hiu.symm) (siteEquiv u p.1)
    else
      have hiv : i.1 = v := by
        rcases Finset.mem_insert.mp i.2 with h1 | h2
        · exact absurd h1 hiu
        · exact Finset.mem_singleton.mp h2
      Fin.cast (congrArg d hiv.symm) (siteEquiv v p.2)
  left_inv w := by
    ext ⟨i, hi⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · simp
    · have hiv : i = v := Finset.mem_singleton.mp hi'
      subst hiv
      simp [huv.symm]
  right_inv := by
    rintro ⟨cu, cv⟩
    simp [huv.symm]

theorem productWordOn_pair {V : Type*} [DecidableEq V] {d : V → ℕ} {Cfg : V → Type*}
    (siteEquiv : ∀ w : V, Cfg w ≃ Fin (d w))
    (ψ_cfg : ∀ w : V, Cfg w → ℂ) {u v : V} (huv : u ≠ v)
    (w : WordOn d ({u, v} : Finset V)) :
    productWordOn (fun z k => ψ_cfg z ((siteEquiv z).symm k)) ({u, v} : Finset V) w =
      ψ_cfg u (pairWordEquiv siteEquiv huv w).1 *
        ψ_cfg v (pairWordEquiv siteEquiv huv w).2 := by
  unfold productWordOn pairWordEquiv
  let iu : {i // i ∈ ({u, v} : Finset V)} := ⟨u, Finset.mem_insert_self u {v}⟩
  let iv : {i // i ∈ ({u, v} : Finset V)} :=
    ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
  have hiuv : iu ≠ iv := fun h => huv (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset {i // i ∈ ({u, v} : Finset V)}) = {iu, iv} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, iu, iv]
    simpa using hi
  rw [huniv, Finset.prod_pair hiuv]
  rfl

/-- Single-qubit friendly postselection weight from `BNZ26` Section 8.4 Eq. (145):
`A_η = √(1 - η)|1⟩⟨1| + √η|0⟩⟨0|`. -/
def friendlyBitWeight (η : ℝ) (bit : Fin 2) : ℝ :=
  if bit = 0 then Real.sqrt η else Real.sqrt (1 - η)

/-- `M`-qubit tensor-product friendly postselection diagonal weight `(A_η^{\otimes M})_{m,m}`. -/
def friendlyMeasWeight (η : ℝ) {M : ℕ} (m : Fin M → Fin 2) : ℝ :=
  ∏ i : Fin M, friendlyBitWeight η (m i)

theorem friendlyMeasWeight_nonneg {η : ℝ} {M : ℕ}
    (hη : M = 0 ∨ (0 ≤ η ∧ η ≤ 1)) (m : Fin M → Fin 2) :
    0 ≤ friendlyMeasWeight η m := by
  rcases hη with rfl | ⟨h0, h1⟩
  · simp [friendlyMeasWeight]
  · refine Finset.prod_nonneg fun i _ => ?_
    unfold friendlyBitWeight
    split_ifs <;> exact Real.sqrt_nonneg _

theorem friendlyMeasWeight_le_one {η : ℝ} {M : ℕ}
    (hη : M = 0 ∨ (0 ≤ η ∧ η ≤ 1)) (m : Fin M → Fin 2) :
    friendlyMeasWeight η m ≤ 1 := by
  rcases hη with rfl | ⟨h0, h1⟩
  · simp [friendlyMeasWeight]
  · unfold friendlyMeasWeight
    have hbit : ∀ i : Fin M, 0 ≤ friendlyBitWeight η (m i) ∧ friendlyBitWeight η (m i) ≤ 1 := by
      intro i
      unfold friendlyBitWeight
      split_ifs
      · exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr h1⟩
      · exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (by linarith)⟩
    suffices hs : ∀ s : Finset (Fin M), (0 ≤ ∏ i ∈ s, friendlyBitWeight η (m i)) ∧
        (∏ i ∈ s, friendlyBitWeight η (m i)) ≤ 1 from (hs Finset.univ).2
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact ⟨mul_nonneg (hbit i).1 ih.1, by nlinarith [(hbit i).1, (hbit i).2, ih.1, ih.2]⟩

theorem friendlyMeasWeight_sq_le_one {η : ℝ} {M : ℕ}
    (hη : M = 0 ∨ (0 ≤ η ∧ η ≤ 1)) (m : Fin M → Fin 2) :
    friendlyMeasWeight η m ^ 2 ≤ 1 := by
  have h0 := friendlyMeasWeight_nonneg hη m
  have h1 := friendlyMeasWeight_le_one hη m
  nlinarith

theorem friendlyMeasWeight_zero_sq {η : ℝ} {M : ℕ}
    (hη : M = 0 ∨ 0 ≤ η) :
    friendlyMeasWeight η (0 : Fin M → Fin 2) ^ 2 = η ^ M := by
  rcases hη with rfl | h0
  · simp [friendlyMeasWeight]
  · unfold friendlyMeasWeight friendlyBitWeight
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm M 2, pow_mul, Real.sq_sqrt h0]

theorem friendlyMeasWeight_pos {η : ℝ} {M : ℕ}
    (hη : M = 0 ∨ (0 < η ∧ η < 1)) (m : Fin M → Fin 2) :
    0 < friendlyMeasWeight η m := by
  rcases hη with rfl | ⟨h0, h1⟩
  · simp [friendlyMeasWeight]
  · refine Finset.prod_pos fun i _ => ?_
    unfold friendlyBitWeight
    split_ifs
    · exact Real.sqrt_pos.mpr h0
    · exact Real.sqrt_pos.mpr (by linarith)

/-- Combined local vertex deformation operator `D_v = bellDiagLift lam` followed by diagonal
friendly postselection `A_η^{\otimes M}` on `M` measurement ancilla bits (`BNZ26` Section 8.4). -/
def deformVertexOp {s M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (lam : (Fin s → Fin 4) → ℂ) (η : ℝ) :
    Matrix ((Fin s → Fin 2 × Fin 2) × ((Fin M → Fin 2) × β))
           ((Fin s → Fin 2 × Fin 2) × ((Fin M → Fin 2) × β)) ℂ :=
  Matrix.diagonal (fun ⟨_, ⟨m, _⟩⟩ => ((friendlyMeasWeight η m : ℝ) : ℂ)) *
    bellDiagLift (s := s) (β := (Fin M → Fin 2) × β) lam

/-- Exact algebraic inverse proving `D_v ∈ GL` whenever `∀ F, lam F ≠ 0` and either `M = 0`
(commuting `A_η = I`) or `0 < η < 1` (Remark 9.4 friendly postselection). -/
theorem deformVertexOp_mul_inv {s M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    {lam : (Fin s → Fin 4) → ℂ} (hlam : ∀ F, lam F ≠ 0)
    {η : ℝ} (hη : M = 0 ∨ (0 < η ∧ η < 1)) :
    deformVertexOp (β := β) lam η *
      (bellDiagLift (s := s) (β := (Fin M → Fin 2) × β) (fun F => (lam F)⁻¹) *
        Matrix.diagonal (fun ⟨_, ⟨m, _⟩⟩ => (((friendlyMeasWeight η m)⁻¹ : ℝ) : ℂ))) = 1 := by
  unfold deformVertexOp
  have hmid :
      bellDiagLift (s := s) (β := (Fin M → Fin 2) × β) lam *
        (bellDiagLift (s := s) (β := (Fin M → Fin 2) × β) (fun F => (lam F)⁻¹) *
          Matrix.diagonal (fun ⟨_, ⟨m, _⟩⟩ => (((friendlyMeasWeight η m)⁻¹ : ℝ) : ℂ))) =
      Matrix.diagonal (fun ⟨_, ⟨m, _⟩⟩ => (((friendlyMeasWeight η m)⁻¹ : ℝ) : ℂ)) := by
    rw [← Matrix.mul_assoc, bellDiagLift_mul_inv hlam, Matrix.one_mul]
  rw [Matrix.mul_assoc, hmid, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun x : (Fin s → Fin 2 × Fin 2) × ((Fin M → Fin 2) × β) =>
      ((friendlyMeasWeight η x.2.1 : ℝ) : ℂ) *
        (((friendlyMeasWeight η x.2.1)⁻¹ : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
    funext ⟨_, ⟨m, _⟩⟩
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (friendlyMeasWeight_pos hη m)),
      Complex.ofReal_one]
  rw [hdiag, Matrix.diagonal_one]

theorem bellFiber_deformVertexOp_mulVec {s M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (lam : (Fin s → Fin 4) → ℂ) (η : ℝ)
    (Ψ : (Fin s → Fin 2 × Fin 2) × ((Fin M → Fin 2) × β) → ℂ)
    (F : Fin s → Fin 4) (mb : (Fin M → Fin 2) × β) :
    (∑ w : Fin s → Fin 2 × Fin 2,
      star (multiBellVec F w) * (deformVertexOp (β := β) lam η *ᵥ Ψ) (w, mb)) =
      ((friendlyMeasWeight η mb.1 : ℝ) : ℂ) * lam F *
        ∑ w : Fin s → Fin 2 × Fin 2, star (multiBellVec F w) * Ψ (w, mb) := by
  have hdiag : ∀ w : Fin s → Fin 2 × Fin 2,
      (deformVertexOp (β := β) lam η *ᵥ Ψ) (w, mb) =
        ((friendlyMeasWeight η mb.1 : ℝ) : ℂ) *
          (bellDiagLift (s := s) (β := (Fin M → Fin 2) × β) lam *ᵥ Ψ) (w, mb) := by
    intro w
    unfold deformVertexOp
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  simp_rw [hdiag]
  calc (∑ w, star (multiBellVec F w) *
          (((friendlyMeasWeight η mb.1 : ℝ) : ℂ) *
            (bellDiagLift (s := s) (β := (Fin M → Fin 2) × β) lam *ᵥ Ψ) (w, mb)))
      = ((friendlyMeasWeight η mb.1 : ℝ) : ℂ) *
          ∑ w, star (multiBellVec F w) *
            (bellDiagLift (s := s) (β := (Fin M → Fin 2) × β) lam *ᵥ Ψ) (w, mb) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
    _ = ((friendlyMeasWeight η mb.1 : ℝ) : ℂ) * lam F *
          ∑ w, star (multiBellVec F w) * Ψ (w, mb) := by
        rw [bellFiber_bellDiagLift_mulVec]
        ring

end ReindexAndFriendlyPostselection

/-! ## Single-vertex teleportation preimage weights and Rayleigh upper bounds -/

section VertexTeleportPreimage

/-- Monotone ratio helper `1 - A / (A + B) ≤ R / (1 + R) ≤ R` when `0 < A` and `0 ≤ B ≤ R * A`. -/
theorem one_sub_div_add_le {A B R : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B) (hR0 : 0 ≤ R)
    (hBR : B ≤ R * A) :
    1 - A / (A + B) ≤ R / (1 + R) ∧ R / (1 + R) ≤ R := by
  have hAB : 0 < A + B := by linarith
  have h1R : 0 < 1 + R := by linarith
  refine ⟨?_, ?_⟩
  · have hsub : 1 - A / (A + B) = B / (A + B) := by
      field_simp [ne_of_gt hAB]
      ring
    rw [hsub, div_le_div_iff₀ hAB h1R]
    nlinarith
  · rw [div_le_iff₀ h1R]
    nlinarith

/-- Canonical splitting `(Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α)`. -/
def splitFinAdd (a b : ℕ) (α : Type*) : (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) :=
  (Equiv.arrowCongr finSumFinEquiv (Equiv.refl α)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) α)

@[simp]
theorem splitFinAdd_zero (a b : ℕ) :
    splitFinAdd a b (Fin 4) 0 = (0, 0) :=
  rfl

theorem multiBellVec_split (a b : ℕ) (F : Fin (a + b) → Fin 4)
    (w : Fin (a + b) → Fin 2 × Fin 2) :
    multiBellVec F w =
      multiBellVec (splitFinAdd a b _ F).1 (splitFinAdd a b _ w).1 *
        multiBellVec (splitFinAdd a b _ F).2 (splitFinAdd a b _ w).2 := by
  unfold multiBellVec
  rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  rfl

theorem star_bellVec (a : Fin 4) (p : Fin 2 × Fin 2) :
    star (bellVec a p) = invSqrt2C * pauliEntry a p.1 p.2 := by
  unfold bellVec
  rw [star_mul', star_invSqrt2C]
  congr 1
  have h := congrFun (congrFun (pauliMatrix_conjTranspose a) p.1) p.2
  simpa [Matrix.conjTranspose_apply, pauliEntry] using h

theorem star_multiBellVec_pair {k : ℕ} (G : Fin k → Fin 4) (x z : Fin k → Fin 2) :
    star (multiBellVec G (fun j => (x j, z j))) =
      invSqrt2C ^ k * multiPauliKernel G x z := by
  unfold multiBellVec multiPauliKernel
  rw [star_prod]
  simp_rw [star_bellVec]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem norm_invSqrt2C_pow_sq (k : ℕ) :
    ‖invSqrt2C ^ k‖ ^ 2 = ((1 / 2 : ℝ) ^ k) := by
  have h1 : ‖invSqrt2C‖ ^ 2 = (1 / 2 : ℝ) := by
    have hc : (((‖invSqrt2C‖ ^ 2 : ℝ)) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← complex_star_mul_eq_norm_sq, star_invSqrt2C, invSqrt2C_mul_self]
      push_cast; rfl
    exact Complex.ofReal_injective hc
  rw [norm_pow, ← pow_mul, mul_comm k 2, pow_mul, h1]

theorem norm_half_pow_sq (s : ℕ) :
    ‖((1 / 2 : ℂ) ^ s)‖ ^ 2 = ((1 / 4 : ℝ) ^ s) := by
  rw [norm_pow]
  have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hn, ← pow_mul, mul_comm s 2, pow_mul]
  norm_num

/-- Canonical equivalence `(Fin k → α) × (Fin k → β) ≃ (Fin k → α × β)`. -/
def pairFunEquiv (k : ℕ) (α β : Type*) : (Fin k → α) × (Fin k → β) ≃ (Fin k → α × β) where
  toFun p j := (p.1 j, p.2 j)
  invFun f := (fun j => (f j).1, fun j => (f j).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pauliEntry_zero (a b : Fin 2) :
    pauliEntry 0 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauliEntry, pauliMatrix]

theorem multiPauliAct_zero {k : ℕ} (τ : (Fin k → Fin 2) → ℂ) (x : Fin k → Fin 2) :
    multiPauliAct 0 τ x = τ x := by
  unfold multiPauliAct multiPauliKernel
  simp only [Pi.zero_apply]
  have h0 : ∀ y : Fin k → Fin 2,
      (∏ j : Fin k, pauliEntry 0 (x j) (y j)) = if x = y then 1 else 0 := by
    intro y
    simp_rw [pauliEntry_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  simp_rw [h0]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem vecNormSq_star {α : Type*} [Fintype α] (τ : α → ℂ) :
    vecNormSq (fun a => star (τ a)) = vecNormSq τ := by
  unfold vecNormSq
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [norm_star]

/-- Local vertex configuration space `(s_int + k_out gray boxes) × (M measurement bits × β)`. -/
abbrev VertexCfg (s_int k_out M : ℕ) (β : Type*) :=
  (Fin (s_int + k_out) → Fin 2 × Fin 2) × ((Fin M → Fin 2) × β)

/-- Local Bell-vacuum state `|Φ_I⟩^{\otimes (s_int + k_out)} ⊗ |0^M, b₀⟩` at a single vertex. -/
def vertexVacVec {s_int k_out M : ℕ} {β : Type*} [DecidableEq β] (b₀ : β) :
    VertexCfg s_int k_out M β → ℂ :=
  fun p => if p.2.1 = 0 ∧ p.2.2 = b₀ then multiBellVec 0 p.1 else 0

theorem vecNormSq_vertexVacVec {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (b₀ : β) :
    vecNormSq (vertexVacVec (s_int := s_int) (k_out := k_out) (M := M) b₀) = 1 := by
  unfold vecNormSq vertexVacVec
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single ((0 : Fin M → Fin 2), b₀)]
  · simp only [and_self, ↓reduceIte]
    exact vecNormSq_multiBellVec 0
  · intro mb _ hne
    refine Finset.sum_eq_zero fun w _ => ?_
    have hnot : ¬(mb.1 = 0 ∧ mb.2 = b₀) := by
      rintro ⟨h1, h2⟩
      apply hne
      ext <;> simp [h1, h2]
    dsimp only
    split_ifs with h
    · exact absurd h hnot
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Local 1-vertex accepting teleportation preimage data (`im(Π_{v,0}) ∩ ker(h_{out,v})`). -/
structure VertexPreimageData (s_int k_out M : ℕ) (β : Type*) [Fintype β] [DecidableEq β] where
  b₀ : β
  ψ_int : (Fin s_int → Fin 4) → (((Fin M → Fin 2) × β) × (Fin k_out → Fin 2)) → ℂ
  hψ_norm : ∀ F_int, vecNormSq (ψ_int F_int) = 1
  τ_out : (Fin k_out → Fin 2) → ℂ
  hτ_norm : vecNormSq τ_out = 1
  hψ_zero : ∀ mb x, ψ_int 0 (mb, x) = (if mb.1 = 0 ∧ mb.2 = b₀ then 1 else 0) * τ_out x

/-- Unperturbed Choi/teleportation preimage vector `χ_{v,0}` (`‖χ_{v,0}‖² = 1`). -/
def vertexPreimageVec {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (W : VertexPreimageData s_int k_out M β) :
    VertexCfg s_int k_out M β → ℂ :=
  fun ⟨w, mb⟩ =>
    let sp := splitFinAdd s_int k_out (Fin 2 × Fin 2) w
    ((1 / 2 : ℂ) ^ s_int) *
      (∑ F_int : Fin s_int → Fin 4,
        multiBellVec F_int sp.1 * W.ψ_int F_int (mb, fun j => (sp.2 j).1)) *
      star (W.τ_out (fun j => (sp.2 j).2))

/-- Bell-fiber projection of `vertexPreimageVec W` onto `(F, mb)`. -/
def vertexBellFiber {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (W : VertexPreimageData s_int k_out M β)
    (F : Fin (s_int + k_out) → Fin 4) (mb : (Fin M → Fin 2) × β) : ℂ :=
  ∑ w : Fin (s_int + k_out) → Fin 2 × Fin 2,
    star (multiBellVec F w) * vertexPreimageVec W (w, mb)

/-- Total Bell-branch weight `w_F = ∑_{m, b} ‖⟨Φ_F, m, b | χ_{v,0}⟩‖²`. -/
def vertexBellWeight {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (W : VertexPreimageData s_int k_out M β)
    (F : Fin (s_int + k_out) → Fin 4) : ℝ :=
  ∑ mb : (Fin M → Fin 2) × β, ‖vertexBellFiber W F mb‖ ^ 2

theorem vertexBellFiber_eq {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (W : VertexPreimageData s_int k_out M β)
    (F : Fin (s_int + k_out) → Fin 4) (mb : (Fin M → Fin 2) × β) :
    vertexBellFiber W F mb =
      ((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) *
        ∑ x : Fin k_out → Fin 2,
          W.ψ_int (splitFinAdd s_int k_out (Fin 4) F).1 (mb, x) *
            multiPauliAct (splitFinAdd s_int k_out (Fin 4) F).2
              (fun z => star (W.τ_out z)) x := by
  let spF := splitFinAdd s_int k_out (Fin 4) F
  change vertexBellFiber W F mb =
      ((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) *
        ∑ x : Fin k_out → Fin 2,
          W.ψ_int spF.1 (mb, x) *
            multiPauliAct spF.2 (fun z => star (W.τ_out z)) x
  unfold vertexBellFiber vertexPreimageVec
  simp_rw [multiBellVec_split s_int k_out F]
  let ew := splitFinAdd s_int k_out (Fin 2 × Fin 2)
  rw [← Equiv.sum_comp ew.symm, Fintype.sum_prod_type]
  have hew : ∀ p : (Fin s_int → Fin 2 × Fin 2) × (Fin k_out → Fin 2 × Fin 2),
      splitFinAdd s_int k_out (Fin 2 × Fin 2) (ew.symm p) = p :=
    ew.apply_symm_apply
  simp_rw [hew]
  have hint : ∀ w_out : Fin k_out → Fin 2 × Fin 2,
      (∑ w_int : Fin s_int → Fin 2 × Fin 2,
        star (multiBellVec spF.1 w_int * multiBellVec spF.2 w_out) *
          (((1 / 2 : ℂ) ^ s_int) *
            (∑ G_int : Fin s_int → Fin 4,
              multiBellVec G_int w_int * W.ψ_int G_int (mb, fun j => (w_out j).1)) *
            star (W.τ_out (fun j => (w_out j).2)))) =
      ((1 / 2 : ℂ) ^ s_int) * star (multiBellVec spF.2 w_out) *
        W.ψ_int spF.1 (mb, fun j => (w_out j).1) * star (W.τ_out (fun j => (w_out j).2)) := by
    intro w_out
    have h1 : (∑ w_int : Fin s_int → Fin 2 × Fin 2,
          star (multiBellVec spF.1 w_int * multiBellVec spF.2 w_out) *
            (((1 / 2 : ℂ) ^ s_int) *
              (∑ G_int : Fin s_int → Fin 4,
                multiBellVec G_int w_int * W.ψ_int G_int (mb, fun j => (w_out j).1)) *
              star (W.τ_out (fun j => (w_out j).2)))) =
        ∑ G_int : Fin s_int → Fin 4,
          (((1 / 2 : ℂ) ^ s_int) * star (multiBellVec spF.2 w_out) *
            W.ψ_int G_int (mb, fun j => (w_out j).1) *
            star (W.τ_out (fun j => (w_out j).2))) *
          (∑ w_int : Fin s_int → Fin 2 × Fin 2,
            star (multiBellVec spF.1 w_int) * multiBellVec G_int w_int) := by
      calc _ = ∑ w_int, ∑ G_int,
            (((1 / 2 : ℂ) ^ s_int) * star (multiBellVec spF.2 w_out) *
              W.ψ_int G_int (mb, fun j => (w_out j).1) *
              star (W.τ_out (fun j => (w_out j).2))) *
            (star (multiBellVec spF.1 w_int) * multiBellVec G_int w_int) := by
            refine Finset.sum_congr rfl fun w_int _ => ?_
            rw [star_mul', Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun G_int _ => by ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun G_int _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    simp_rw [← vecInner_apply, vecInner_multiBellVec]
    rw [Finset.sum_eq_single spF.1]
    · simp
    · intro G_int _ hne
      split_ifs with h
      · exact absurd h.symm hne
      · ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_comm]
  have hsum_hint : (∑ w_out : Fin k_out → Fin 2 × Fin 2, ∑ w_int : Fin s_int → Fin 2 × Fin 2,
        star (multiBellVec spF.1 w_int * multiBellVec spF.2 w_out) *
          (((1 / 2 : ℂ) ^ s_int) *
            (∑ G_int : Fin s_int → Fin 4,
              multiBellVec G_int w_int * W.ψ_int G_int (mb, fun j => (w_out j).1)) *
            star (W.τ_out (fun j => (w_out j).2)))) =
      ∑ w_out : Fin k_out → Fin 2 × Fin 2,
        ((1 / 2 : ℂ) ^ s_int) * star (multiBellVec spF.2 w_out) *
          W.ψ_int spF.1 (mb, fun j => (w_out j).1) * star (W.τ_out (fun j => (w_out j).2)) :=
    Finset.sum_congr rfl fun w_out _ => hint w_out
  rw [hsum_hint]
  let ep := pairFunEquiv k_out (Fin 2) (Fin 2)
  rw [← Equiv.sum_comp ep, Fintype.sum_prod_type]
  have hep : ∀ x z : Fin k_out → Fin 2,
      (fun j => (ep (x, z) j).1) = x ∧ (fun j => (ep (x, z) j).2) = z ∧
        ep (x, z) = fun j => (x j, z j) := by
    intro x z; exact ⟨rfl, rfl, rfl⟩
  calc (∑ x : Fin k_out → Fin 2, ∑ z : Fin k_out → Fin 2,
          ((1 / 2 : ℂ) ^ s_int) * star (multiBellVec spF.2 (ep (x, z))) *
            W.ψ_int spF.1 (mb, fun j => (ep (x, z) j).1) *
            star (W.τ_out (fun j => (ep (x, z) j).2)))
      = ((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) *
          ∑ x : Fin k_out → Fin 2,
            W.ψ_int spF.1 (mb, x) *
              ∑ z : Fin k_out → Fin 2, multiPauliKernel spF.2 x z * star (W.τ_out z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        obtain ⟨h1, h2, h3⟩ := hep x z
        rw [h1, h2, h3, star_multiBellVec_pair]
        ring
    _ = ((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) *
          ∑ x : Fin k_out → Fin 2,
            W.ψ_int spF.1 (mb, x) *
              multiPauliAct spF.2 (fun z => star (W.τ_out z)) x := rfl

theorem vertexBellFiber_zero {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (W : VertexPreimageData s_int k_out M β) (mb : (Fin M → Fin 2) × β) :
    vertexBellFiber W 0 mb =
      if mb.1 = 0 ∧ mb.2 = W.b₀ then ((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) else 0 := by
  rw [vertexBellFiber_eq]
  simp only [splitFinAdd_zero, multiPauliAct_zero, W.hψ_zero]
  split_ifs with hmb
  · simp only [one_mul]
    have hnorm : (∑ x : Fin k_out → Fin 2, W.τ_out x * star (W.τ_out x)) = 1 := by
      have h1 : (∑ x : Fin k_out → Fin 2, W.τ_out x * star (W.τ_out x)) =
          vecInner W.τ_out W.τ_out := by
        rw [vecInner_apply]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [h1, vecInner_self_eq_vecNormSq, W.hτ_norm, Complex.ofReal_one]
    rw [hnorm, mul_one]
  · simp

theorem vertexBellWeight_zero {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (W : VertexPreimageData s_int k_out M β) :
    vertexBellWeight W 0 = ((1 / 4 : ℝ) ^ s_int) * ((1 / 2 : ℝ) ^ k_out) := by
  unfold vertexBellWeight
  simp_rw [vertexBellFiber_zero]
  rw [Finset.sum_eq_single ((0 : Fin M → Fin 2), W.b₀)]
  · simp only [and_self, ↓reduceIte, norm_mul, mul_pow, norm_half_pow_sq, norm_invSqrt2C_pow_sq]
  · intro mb _ hne
    have hnot : ¬(mb.1 = 0 ∧ mb.2 = W.b₀) := by
      rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
    split_ifs; simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

theorem vertexBellWeight_le_zero {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (W : VertexPreimageData s_int k_out M β) (F : Fin (s_int + k_out) → Fin 4) :
    vertexBellWeight W F ≤ vertexBellWeight W 0 := by
  rw [vertexBellWeight_zero]
  unfold vertexBellWeight
  simp_rw [vertexBellFiber_eq]
  let spF := splitFinAdd s_int k_out (Fin 4) F
  let φ : (Fin k_out → Fin 2) → ℂ :=
    fun x => star (multiPauliAct spF.2 (fun z => star (W.τ_out z)) x)
  have hφ_norm : vecNormSq φ = 1 := by
    rw [vecNormSq_star, vecNormSq_multiPauliAct, vecNormSq_star, W.hτ_norm]
  have hterm : ∀ mb : (Fin M → Fin 2) × β,
      ‖((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) *
        ∑ x : Fin k_out → Fin 2,
          W.ψ_int spF.1 (mb, x) * multiPauliAct spF.2 (fun z => star (W.τ_out z)) x‖ ^ 2 ≤
      (((1 / 4 : ℝ) ^ s_int) * ((1 / 2 : ℝ) ^ k_out)) *
        (∑ x : Fin k_out → Fin 2, ‖W.ψ_int spF.1 (mb, x)‖ ^ 2) := by
    intro mb
    rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_half_pow_sq, norm_invSqrt2C_pow_sq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcs := norm_vecInner_sq_le φ (fun x => W.ψ_int spF.1 (mb, x))
    rw [hφ_norm, one_mul] at hcs
    have heq : (∑ x : Fin k_out → Fin 2,
          W.ψ_int spF.1 (mb, x) * multiPauliAct spF.2 (fun z => star (W.τ_out z)) x) =
        vecInner φ (fun x => W.ψ_int spF.1 (mb, x)) := by
      rw [vecInner_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [φ, mul_comm]
    rw [heq]
    exact hcs
  calc (∑ mb : (Fin M → Fin 2) × β,
          ‖((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) *
            ∑ x, W.ψ_int spF.1 (mb, x) * multiPauliAct spF.2 (fun z => star (W.τ_out z)) x‖ ^ 2)
      ≤ ∑ mb : (Fin M → Fin 2) × β,
          (((1 / 4 : ℝ) ^ s_int) * ((1 / 2 : ℝ) ^ k_out)) *
            (∑ x : Fin k_out → Fin 2, ‖W.ψ_int spF.1 (mb, x)‖ ^ 2) :=
        Finset.sum_le_sum fun mb _ => hterm mb
    _ = (((1 / 4 : ℝ) ^ s_int) * ((1 / 2 : ℝ) ^ k_out)) * vecNormSq (W.ψ_int spF.1) := by
        rw [← Finset.mul_sum]
        congr 1
        exact (Fintype.sum_prod_type
          (fun p : ((Fin M → Fin 2) × β) × (Fin k_out → Fin 2) => ‖W.ψ_int spF.1 p‖ ^ 2)).symm
    _ = ((1 / 4 : ℝ) ^ s_int) * ((1 / 2 : ℝ) ^ k_out) := by
        rw [W.hψ_norm, mul_one]

theorem vecNormSq_vertexPreimageVec {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (W : VertexPreimageData s_int k_out M β) :
    vecNormSq (vertexPreimageVec W) = 1 := by
  have hc : ((vecNormSq (vertexPreimageVec W) : ℝ) : ℂ) = 1 := by
    rw [← vecInner_self_eq_vecNormSq, vecInner_apply, Fintype.sum_prod_type]
    let ew := splitFinAdd s_int k_out (Fin 2 × Fin 2)
    let ep := pairFunEquiv k_out (Fin 2) (Fin 2)
    have hw_sum : ∀ mb : (Fin M → Fin 2) × β,
        (∑ w : Fin (s_int + k_out) → Fin 2 × Fin 2,
          star (vertexPreimageVec W (w, mb)) * vertexPreimageVec W (w, mb)) =
        (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) *
          (∑ F_int : Fin s_int → Fin 4, ∑ x : Fin k_out → Fin 2,
            star (W.ψ_int F_int (mb, x)) * W.ψ_int F_int (mb, x)) := by
      intro mb
      unfold vertexPreimageVec
      rw [← Equiv.sum_comp ew.symm, Fintype.sum_prod_type]
      have hew : ∀ p : (Fin s_int → Fin 2 × Fin 2) × (Fin k_out → Fin 2 × Fin 2),
          splitFinAdd s_int k_out (Fin 2 × Fin 2) (ew.symm p) = p :=
        ew.apply_symm_apply
      simp_rw [hew]
      rw [Finset.sum_comm]
      have hout_split : ∀ w_out : Fin k_out → Fin 2 × Fin 2,
          (∑ w_int : Fin s_int → Fin 2 × Fin 2,
            star (((1 / 2 : ℂ) ^ s_int) *
              (∑ F₁, multiBellVec F₁ w_int * W.ψ_int F₁ (mb, fun j => (w_out j).1)) *
              star (W.τ_out (fun j => (w_out j).2))) *
            (((1 / 2 : ℂ) ^ s_int) *
              (∑ F₂, multiBellVec F₂ w_int * W.ψ_int F₂ (mb, fun j => (w_out j).1)) *
              star (W.τ_out (fun j => (w_out j).2)))) =
          (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) *
            (W.τ_out (fun j => (w_out j).2) * star (W.τ_out (fun j => (w_out j).2))) *
            (∑ F₁ : Fin s_int → Fin 4,
              star (W.ψ_int F₁ (mb, fun j => (w_out j).1)) *
                W.ψ_int F₁ (mb, fun j => (w_out j).1)) := by
        intro w_out
        have hhalf : star ((1 / 2 : ℂ) ^ s_int) * ((1 / 2 : ℂ) ^ s_int) =
            (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) := by
          rw [complex_star_mul_eq_norm_sq, norm_half_pow_sq]
        have horth : (∑ w_int : Fin s_int → Fin 2 × Fin 2,
              star (∑ F₁, multiBellVec F₁ w_int * W.ψ_int F₁ (mb, fun j => (w_out j).1)) *
                (∑ F₂, multiBellVec F₂ w_int * W.ψ_int F₂ (mb, fun j => (w_out j).1))) =
            ∑ F₁ : Fin s_int → Fin 4,
              star (W.ψ_int F₁ (mb, fun j => (w_out j).1)) *
                W.ψ_int F₁ (mb, fun j => (w_out j).1) := by
          calc _ = ∑ w_int, ∑ F₁, ∑ F₂,
                (star (W.ψ_int F₁ (mb, fun j => (w_out j).1)) *
                  W.ψ_int F₂ (mb, fun j => (w_out j).1)) *
                (star (multiBellVec F₁ w_int) * multiBellVec F₂ w_int) := by
                refine Finset.sum_congr rfl fun w_int _ => ?_
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun F₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun F₂ _ => by rw [star_mul']; ring
            _ = ∑ F₁, ∑ F₂,
                (star (W.ψ_int F₁ (mb, fun j => (w_out j).1)) *
                  W.ψ_int F₂ (mb, fun j => (w_out j).1)) *
                (∑ w_int, star (multiBellVec F₁ w_int) * multiBellVec F₂ w_int) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun F₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun F₂ _ => (Finset.mul_sum _ _ _).symm
            _ = _ := by
                refine Finset.sum_congr rfl fun F₁ _ => ?_
                simp_rw [← vecInner_apply, vecInner_multiBellVec]
                rw [Finset.sum_eq_single F₁]
                · simp only [↓reduceIte, mul_one]
                · intro F₂ _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
        calc _ = (star ((1 / 2 : ℂ) ^ s_int) * ((1 / 2 : ℂ) ^ s_int)) *
              (W.τ_out (fun j => (w_out j).2) * star (W.τ_out (fun j => (w_out j).2))) *
              (∑ w_int,
                star (∑ F₁, multiBellVec F₁ w_int * W.ψ_int F₁ (mb, fun j => (w_out j).1)) *
                  (∑ F₂, multiBellVec F₂ w_int * W.ψ_int F₂ (mb, fun j => (w_out j).1))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w_int _ => ?_
              rw [star_mul', star_mul', star_star]
              ring
          _ = _ := by rw [hhalf, horth]
      simp_rw [hout_split]
      rw [← Equiv.sum_comp ep, Fintype.sum_prod_type]
      have htau : (∑ z : Fin k_out → Fin 2, W.τ_out z * star (W.τ_out z)) = 1 := by
        have h1 : (∑ z : Fin k_out → Fin 2, W.τ_out z * star (W.τ_out z)) =
            vecInner W.τ_out W.τ_out := by
          rw [vecInner_apply]; exact Finset.sum_congr rfl fun z _ => mul_comm _ _
        rw [h1, vecInner_self_eq_vecNormSq, W.hτ_norm, Complex.ofReal_one]
      calc (∑ x : Fin k_out → Fin 2, ∑ z : Fin k_out → Fin 2,
              (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) *
                (W.τ_out (fun j => (ep (x, z) j).2) * star (W.τ_out (fun j => (ep (x, z) j).2))) *
                (∑ F₁, star (W.ψ_int F₁ (mb, fun j => (ep (x, z) j).1)) *
                  W.ψ_int F₁ (mb, fun j => (ep (x, z) j).1)))
          = (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) *
              (∑ x : Fin k_out → Fin 2, ∑ F₁, star (W.ψ_int F₁ (mb, x)) * W.ψ_int F₁ (mb, x)) *
              (∑ z : Fin k_out → Fin 2, W.τ_out z * star (W.τ_out z)) := by
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            change (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) * (W.τ_out z * star (W.τ_out z)) *
                (∑ F₁, star (W.ψ_int F₁ (mb, x)) * W.ψ_int F₁ (mb, x)) = _
            ring
        _ = _ := by
            rw [htau, mul_one, Finset.sum_comm]
    rw [Finset.sum_comm]
    simp_rw [hw_sum]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hpsi : ∀ F_int : Fin s_int → Fin 4,
        (∑ mb : (Fin M → Fin 2) × β, ∑ x : Fin k_out → Fin 2,
          star (W.ψ_int F_int (mb, x)) * W.ψ_int F_int (mb, x)) = 1 := by
      intro F_int
      have hpair : (∑ mb : (Fin M → Fin 2) × β, ∑ x : Fin k_out → Fin 2,
          star (W.ψ_int F_int (mb, x)) * W.ψ_int F_int (mb, x)) =
          vecInner (W.ψ_int F_int) (W.ψ_int F_int) := by
        rw [vecInner_apply]
        exact (Fintype.sum_prod_type (fun p : ((Fin M → Fin 2) × β) × (Fin k_out → Fin 2) =>
          star (W.ψ_int F_int p) * W.ψ_int F_int p)).symm
      rw [hpair, vecInner_self_eq_vecNormSq, W.hψ_norm F_int, Complex.ofReal_one]
    simp_rw [hpsi]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, mul_one]
    push_cast
    rw [← mul_pow]
    norm_num
  exact Complex.ofReal_injective (by simpa using hc)

theorem sum_vertexBellWeight_eq_one {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (W : VertexPreimageData s_int k_out M β) :
    (∑ F : Fin (s_int + k_out) → Fin 4, vertexBellWeight W F) = 1 := by
  unfold vertexBellWeight vertexBellFiber
  rw [sum_multiBell_fiber_normSq, vecNormSq_vertexPreimageVec]

/-- **Single-Vertex Universal Bell-Diagonal Rayleigh Bound.**
For any nowhere-vanishing Bell-diagonal operator `lam` (`lam 0 = 1`, `M = 0`) and any local vertex
contraction `0 ≤ h_v ≤ 1` annihilating `deformVertexOp lam 1 *ᵥ vertexPreimageVec W`,
`⟨ψ_vac, h_v ψ_vac⟩ ≤ S_v / (1 + S_v)` where `S_v = ∑_{F ≠ 0} ‖lam F‖²`. -/
theorem vertex_bell_diagonal_rayleigh_le {s_int k_out : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (W : VertexPreimageData s_int k_out 0 β)
    {lam : (Fin (s_int + k_out) → Fin 4) → ℂ} (hlam0 : lam 0 = 1)
    {h_v : Matrix (VertexCfg s_int k_out 0 β) (VertexCfg s_int k_out 0 β) ℂ}
    (hh : h_v.PosSemidef) (h1h : (1 - h_v).PosSemidef)
    (hker : h_v *ᵥ (deformVertexOp (β := β) lam 1 *ᵥ vertexPreimageVec W) = 0) :
    let S_v : ℝ := ∑ F ∈ Finset.univ.erase (0 : Fin (s_int + k_out) → Fin 4), ‖lam F‖ ^ 2
    0 ≤ (vecInner (vertexVacVec W.b₀) (h_v *ᵥ vertexVacVec W.b₀)).re ∧
      (vecInner (vertexVacVec W.b₀) (h_v *ᵥ vertexVacVec W.b₀)).re ≤ S_v / (1 + S_v) := by
  intro S_v
  let χ := deformVertexOp (β := β) lam 1 *ᵥ vertexPreimageVec W
  let A₀ : ℝ := vertexBellWeight W 0
  have hA₀_pos : 0 < A₀ := by
    change 0 < vertexBellWeight W 0
    rw [vertexBellWeight_zero]
    positivity
  let B : ℝ := ∑ F ∈ Finset.univ.erase (0 : Fin (s_int + k_out) → Fin 4),
      ‖lam F‖ ^ 2 * vertexBellWeight W F
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun F _ =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hχ_norm : vecNormSq χ = A₀ + B := by
    rw [← sum_multiBell_fiber_normSq χ]
    have hfib : ∀ F : Fin (s_int + k_out) → Fin 4,
        (∑ mb : (Fin 0 → Fin 2) × β,
          ‖∑ w, star (multiBellVec F w) * χ (w, mb)‖ ^ 2) =
        ‖lam F‖ ^ 2 * vertexBellWeight W F := by
      intro F
      unfold vertexBellWeight vertexBellFiber
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mb _ => ?_
      rw [bellFiber_deformVertexOp_mulVec]
      have hfm : friendlyMeasWeight 1 mb.1 = 1 := by simp [friendlyMeasWeight]
      rw [hfm, Complex.ofReal_one, one_mul, norm_mul, mul_pow]
    simp_rw [hfib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (s_int + k_out) → Fin 4))]
    simp [hlam0, A₀, B]
  have hχ_pos : 0 < vecNormSq χ := by linarith
  have hover : ‖vecInner χ (vertexVacVec W.b₀)‖ ^ 2 = A₀ := by
    rw [← vecInner_conj_symm, norm_star]
    have hval : vecInner (vertexVacVec W.b₀) χ =
        ((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) := by
      rw [vecInner_apply, Fintype.sum_prod_type, Finset.sum_comm]
      unfold vertexVacVec
      rw [Finset.sum_eq_single ((0 : Fin 0 → Fin 2), W.b₀)]
      · simp only [and_self, ↓reduceIte]
        rw [bellFiber_deformVertexOp_mulVec]
        have hfm : friendlyMeasWeight 1 (0 : Fin 0 → Fin 2) = 1 := by simp [friendlyMeasWeight]
        rw [hfm, Complex.ofReal_one, one_mul, hlam0, one_mul]
        change vertexBellFiber W 0 (0, W.b₀) = _
        rw [vertexBellFiber_zero]
        simp
      · intro mb _ hne
        have hnot : ¬(mb.1 = 0 ∧ mb.2 = W.b₀) := by
          rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
        refine Finset.sum_eq_zero fun w _ => ?_
        dsimp only
        split_ifs with h
        · exact absurd h hnot
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, norm_mul, mul_pow, norm_half_pow_sq, norm_invSqrt2C_pow_sq]
    exact (vertexBellWeight_zero W).symm
  obtain ⟨h0, hray⟩ := rayleigh_le_one_sub_overlap_of_mem_ker hh h1h
    (vecNormSq_vertexVacVec W.b₀) hχ_pos hker
  refine ⟨h0, ?_⟩
  rw [hover, hχ_norm] at hray
  have hS0 : 0 ≤ S_v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBS : B ≤ S_v * A₀ := by
    calc B ≤ ∑ F ∈ Finset.univ.erase 0, ‖lam F‖ ^ 2 * A₀ :=
          Finset.sum_le_sum fun F _ =>
            mul_le_mul_of_nonneg_left (vertexBellWeight_le_zero W F) (sq_nonneg _)
      _ = S_v * A₀ := (Finset.sum_mul _ _ _).symm
  exact hray.trans (one_sub_div_add_le hA₀_pos hB0 hS0 hBS).1

/-- Isotropic `BNZ26` gray-box spectrum `λ_0 = 1`, `λ_F = δ / √(4^s - 1)` for `F ≠ 0`. -/
def bnzIsotropicLam (s : ℕ) (δ : ℝ) (F : Fin s → Fin 4) : ℂ :=
  if F = 0 then 1 else ((δ / Real.sqrt ((4 : ℝ) ^ s - 1) : ℝ) : ℂ)

theorem bnzIsotropicLam_ne_zero {s : ℕ} {δ : ℝ} (hδ : 0 < δ) (F : Fin s → Fin 4) :
    bnzIsotropicLam s δ F ≠ 0 := by
  unfold bnzIsotropicLam
  by_cases hF : F = 0
  · simp [hF]
  · simp only [hF, ↓reduceIte, ne_eq, Complex.ofReal_eq_zero]
    by_cases hs : s = 0
    · subst hs
      exact absurd (Subsingleton.elim F 0) hF
    · have h4 : (1 : ℝ) < (4 : ℝ) ^ s := one_lt_pow₀ (by norm_num) hs
      exact ne_of_gt (div_pos hδ (Real.sqrt_pos.mpr (by linarith)))

/-- **Single-Vertex Isotropic `BNZ26` + Friendly Postselection Exponential Decay.**
For any `s_int + k_out ≥ 1`, `δ ≥ 0`, and either `M = 0` (`η = 1`) or `0 < η ≤ 1`, the local
Bell-vacuum vertex energy satisfies
`⟨ψ_vac, h_v ψ_vac⟩ ≤ (1 / 2) ^ k_out * (η⁻¹) ^ M * δ ^ 2`. -/
theorem vertex_bnz_isotropic_rayleigh_le {s_int k_out M : ℕ} {β : Type*}
    [Fintype β] [DecidableEq β]
    (hs : 1 ≤ s_int + k_out)
    (W : VertexPreimageData s_int k_out M β)
    {δ η : ℝ} (hη : (M = 0 ∧ η = 1) ∨ (0 < η ∧ η ≤ 1))
    {h_v : Matrix (VertexCfg s_int k_out M β) (VertexCfg s_int k_out M β) ℂ}
    (hh : h_v.PosSemidef) (h1h : (1 - h_v).PosSemidef)
    (hker : h_v *ᵥ (deformVertexOp (β := β) (bnzIsotropicLam (s_int + k_out) δ) η *ᵥ
      vertexPreimageVec W) = 0) :
    0 ≤ (vecInner (vertexVacVec W.b₀) (h_v *ᵥ vertexVacVec W.b₀)).re ∧
      (vecInner (vertexVacVec W.b₀) (h_v *ᵥ vertexVacVec W.b₀)).re ≤
        ((1 / 2 : ℝ) ^ k_out) * ((η⁻¹) ^ M) * (δ ^ 2) := by
  let s := s_int + k_out
  have h4_gt : (1 : ℝ) < (4 : ℝ) ^ s := one_lt_pow₀ (by norm_num) (by omega)
  have h4_sub_pos : (0 : ℝ) < (4 : ℝ) ^ s - 1 := by linarith
  have hη_pos : 0 < η := by rcases hη with ⟨_, rfl⟩ | ⟨h0, _⟩ <;> linarith
  have hη_w : M = 0 ∨ (0 ≤ η ∧ η ≤ 1) := by
    rcases hη with ⟨hM, _⟩ | ⟨h0, h1⟩
    · exact Or.inl hM
    · exact Or.inr ⟨le_of_lt h0, h1⟩
  have hη_w0 : M = 0 ∨ 0 ≤ η := by
    rcases hη_w with hM | ⟨h0, _⟩
    · exact Or.inl hM
    · exact Or.inr h0
  let lam := bnzIsotropicLam s δ
  let χ := deformVertexOp (β := β) lam η *ᵥ vertexPreimageVec W
  let w₀ : ℝ := vertexBellWeight W 0
  have hw₀_eq : w₀ = ((1 / 4 : ℝ) ^ s_int) * ((1 / 2 : ℝ) ^ k_out) := vertexBellWeight_zero W
  have hw₀_pos : 0 < w₀ := by rw [hw₀_eq]; positivity
  let A₀ : ℝ := (η ^ M) * w₀
  have hA₀_pos : 0 < A₀ := mul_pos (pow_pos hη_pos M) hw₀_pos
  let B : ℝ := ∑ F ∈ Finset.univ.erase (0 : Fin s → Fin 4),
      ∑ mb : (Fin M → Fin 2) × β,
        (friendlyMeasWeight η mb.1) ^ 2 * ‖lam F‖ ^ 2 * ‖vertexBellFiber W F mb‖ ^ 2
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hχ_norm : vecNormSq χ = A₀ + B := by
    rw [← sum_multiBell_fiber_normSq χ]
    have hfib : ∀ F : Fin s → Fin 4,
        (∑ mb : (Fin M → Fin 2) × β,
          ‖∑ w, star (multiBellVec F w) * χ (w, mb)‖ ^ 2) =
        ∑ mb : (Fin M → Fin 2) × β,
          (friendlyMeasWeight η mb.1) ^ 2 * ‖lam F‖ ^ 2 * ‖vertexBellFiber W F mb‖ ^ 2 := by
      intro F
      refine Finset.sum_congr rfl fun mb _ => ?_
      rw [bellFiber_deformVertexOp_mulVec, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (friendlyMeasWeight_nonneg hη_w mb.1)]
      change (friendlyMeasWeight η mb.1 * ‖lam F‖ * ‖vertexBellFiber W F mb‖) ^ 2 = _
      ring
    simp_rw [hfib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin s → Fin 4))]
    congr 1
    have h0term : (∑ mb : (Fin M → Fin 2) × β,
          (friendlyMeasWeight η mb.1) ^ 2 * ‖lam 0‖ ^ 2 * ‖vertexBellFiber W 0 mb‖ ^ 2) = A₀ := by
      have hlam0 : ‖lam 0‖ ^ 2 = 1 := by simp [lam, bnzIsotropicLam]
      simp_rw [hlam0, mul_one, vertexBellFiber_zero]
      rw [Finset.sum_eq_single ((0 : Fin M → Fin 2), W.b₀)]
      · simp only [and_self, ↓reduceIte, friendlyMeasWeight_zero_sq hη_w0,
          norm_mul, mul_pow, norm_half_pow_sq, norm_invSqrt2C_pow_sq]
        simp [A₀, hw₀_eq]
      · intro mb _ hne
        have hnot : ¬(mb.1 = 0 ∧ mb.2 = W.b₀) := by
          rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact h0term
  have hχ_pos : 0 < vecNormSq χ := by linarith
  have hover : ‖vecInner χ (vertexVacVec W.b₀)‖ ^ 2 = A₀ := by
    rw [← vecInner_conj_symm, norm_star]
    have hval : vecInner (vertexVacVec W.b₀) χ =
        ((friendlyMeasWeight η (0 : Fin M → Fin 2) : ℝ) : ℂ) *
          (((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out)) := by
      rw [vecInner_apply, Fintype.sum_prod_type, Finset.sum_comm]
      unfold vertexVacVec
      rw [Finset.sum_eq_single ((0 : Fin M → Fin 2), W.b₀)]
      · simp only [and_self, ↓reduceIte]
        rw [bellFiber_deformVertexOp_mulVec]
        have hlam0 : lam 0 = 1 := by simp [lam, bnzIsotropicLam]
        rw [hlam0, mul_one]
        change ((friendlyMeasWeight η 0 : ℝ) : ℂ) * vertexBellFiber W 0 (0, W.b₀) = _
        rw [vertexBellFiber_zero]
        simp
      · intro mb _ hne
        have hnot : ¬(mb.1 = 0 ∧ mb.2 = W.b₀) := by
          rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
        refine Finset.sum_eq_zero fun w _ => ?_
        dsimp only
        split_ifs with h
        · exact absurd h hnot
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (friendlyMeasWeight_nonneg hη_w 0),
      friendlyMeasWeight_zero_sq hη_w0, norm_mul, mul_pow,
      norm_half_pow_sq, norm_invSqrt2C_pow_sq]
    simp [A₀, hw₀_eq]
  obtain ⟨h0, hray⟩ := rayleigh_le_one_sub_overlap_of_mem_ker hh h1h
    (vecNormSq_vertexVacVec W.b₀) hχ_pos hker
  refine ⟨h0, ?_⟩
  rw [hover, hχ_norm] at hray
  let R : ℝ := ((1 / 2 : ℝ) ^ k_out) * ((η⁻¹) ^ M) * (δ ^ 2)
  have hR0 : 0 ≤ R := by positivity
  have hBR : B ≤ R * A₀ := by
    have hlam_sq : ∀ F ∈ Finset.univ.erase (0 : Fin s → Fin 4),
        ‖lam F‖ ^ 2 = δ ^ 2 / ((4 : ℝ) ^ s - 1) := by
      intro F hF
      have hne : F ≠ 0 := Finset.ne_of_mem_erase hF
      simp only [lam, bnzIsotropicLam, hne, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, div_pow, Real.sq_sqrt (le_of_lt h4_sub_pos)]
    have hB_le : B ≤ (δ ^ 2 / ((4 : ℝ) ^ s - 1)) * (1 - w₀) := by
      have h1 : B ≤ ∑ F ∈ Finset.univ.erase (0 : Fin s → Fin 4),
            (δ ^ 2 / ((4 : ℝ) ^ s - 1)) * vertexBellWeight W F := by
        refine Finset.sum_le_sum fun F hF => ?_
        unfold vertexBellWeight
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun mb _ => ?_
        rw [hlam_sq F hF]
        have hfw := friendlyMeasWeight_sq_le_one hη_w mb.1
        calc (friendlyMeasWeight η mb.1) ^ 2 * (δ ^ 2 / ((4 : ℝ) ^ s - 1)) *
                ‖vertexBellFiber W F mb‖ ^ 2
            ≤ 1 * (δ ^ 2 / ((4 : ℝ) ^ s - 1)) * ‖vertexBellFiber W F mb‖ ^ 2 := by
              gcongr
          _ = (δ ^ 2 / ((4 : ℝ) ^ s - 1)) * ‖vertexBellFiber W F mb‖ ^ 2 := by ring
      have hsum_erase : (∑ F ∈ Finset.univ.erase (0 : Fin s → Fin 4), vertexBellWeight W F) =
          1 - w₀ := by
        have htot := sum_vertexBellWeight_eq_one W
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin s → Fin 4))] at htot
        linarith
      calc B ≤ (δ ^ 2 / ((4 : ℝ) ^ s - 1)) *
              (∑ F ∈ Finset.univ.erase (0 : Fin s → Fin 4), vertexBellWeight W F) := by
            rw [← Finset.mul_sum] at h1
            exact h1
        _ = (δ ^ 2 / ((4 : ℝ) ^ s - 1)) * (1 - w₀) := by rw [hsum_erase]
    have hRA : R * A₀ = ((1 / 2 : ℝ) ^ k_out) * w₀ * (δ ^ 2) := by
      have hη_cancel : ((η⁻¹) ^ M) * (η ^ M) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hη_pos), one_pow]
      calc R * A₀ = ((1 / 2 : ℝ) ^ k_out) * (((η⁻¹) ^ M) * (η ^ M)) * w₀ * (δ ^ 2) := by ring
        _ = ((1 / 2 : ℝ) ^ k_out) * w₀ * (δ ^ 2) := by rw [hη_cancel]; ring
    have hw₀_4s : w₀ * ((4 : ℝ) ^ s) = (2 : ℝ) ^ k_out := by
      rw [hw₀_eq]
      change ((1 / 4 : ℝ) ^ s_int) * ((1 / 2 : ℝ) ^ k_out) * ((4 : ℝ) ^ (s_int + k_out)) = _
      rw [pow_add]
      calc ((1 / 4 : ℝ) ^ s_int) * ((1 / 2 : ℝ) ^ k_out) *
              (((4 : ℝ) ^ s_int) * ((4 : ℝ) ^ k_out))
          = (((1 / 4 : ℝ) * 4) ^ s_int) * (((1 / 2 : ℝ) * 4) ^ k_out) := by
            rw [mul_pow, mul_pow]; ring
        _ = (2 : ℝ) ^ k_out := by norm_num
    have hratio : (1 - w₀) / ((4 : ℝ) ^ s - 1) ≤ ((1 / 2 : ℝ) ^ k_out) * w₀ := by
      rw [div_le_iff₀ h4_sub_pos]
      have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k_out := one_le_pow₀ (by norm_num)
      have hprod : (((1 / 2 : ℝ) ^ k_out) * w₀) * ((4 : ℝ) ^ s - 1) =
          1 - ((1 / 2 : ℝ) ^ k_out) * w₀ := by
        have h12 : ((1 / 2 : ℝ) ^ k_out) * ((2 : ℝ) ^ k_out) = 1 := by
          rw [← mul_pow]; norm_num
        calc (((1 / 2 : ℝ) ^ k_out) * w₀) * ((4 : ℝ) ^ s - 1)
            = ((1 / 2 : ℝ) ^ k_out) * (w₀ * ((4 : ℝ) ^ s)) - ((1 / 2 : ℝ) ^ k_out) * w₀ := by
              ring
          _ = 1 - ((1 / 2 : ℝ) ^ k_out) * w₀ := by rw [hw₀_4s, h12]
      have hw₀_le : ((1 / 2 : ℝ) ^ k_out) * w₀ ≤ w₀ := by
        have h12_le : ((1 / 2 : ℝ) ^ k_out) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      linarith
    calc B ≤ (δ ^ 2) * ((1 - w₀) / ((4 : ℝ) ^ s - 1)) := by
          linarith [show (δ ^ 2 / ((4 : ℝ) ^ s - 1)) * (1 - w₀) =
            (δ ^ 2) * ((1 - w₀) / ((4 : ℝ) ^ s - 1)) by ring]
      _ ≤ (δ ^ 2) * (((1 / 2 : ℝ) ^ k_out) * w₀) :=
          mul_le_mul_of_nonneg_left hratio (sq_nonneg δ)
      _ = R * A₀ := by rw [hRA]; ring
  have h12 := one_sub_div_add_le hA₀_pos hB0 hR0 hBR
  exact hray.trans (h12.1.trans h12.2)

end VertexTeleportPreimage

/-! ## Two-vertex contracted edge preimage weights and Rayleigh upper bounds -/

section EdgeTeleportPreimage

/-- General wire-splitting equivalence `(ι → α) ≃ (Fin a → α) × (Fin b → α)` along `σ`. -/
def splitEquivFun {ι : Type*} (a b : ℕ) (σ : Fin a ⊕ Fin b ≃ ι) (α : Type*) :
    (ι → α) ≃ (Fin a → α) × (Fin b → α) :=
  (Equiv.arrowCongr σ (Equiv.refl α)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) α)

theorem multiPauliKernel_split {k : ℕ} (a b : ℕ) (σ : Fin a ⊕ Fin b ≃ Fin k)
    (G : Fin k → Fin 4) (x z : Fin k → Fin 2) :
    multiPauliKernel G x z =
      multiPauliKernel (splitEquivFun a b σ _ G).1
        (splitEquivFun a b σ _ x).1 (splitEquivFun a b σ _ z).1 *
      multiPauliKernel (splitEquivFun a b σ _ G).2
        (splitEquivFun a b σ _ x).2 (splitEquivFun a b σ _ z).2 := by
  unfold multiPauliKernel
  rw [← Equiv.prod_comp σ, Fintype.prod_sum_type]
  rfl

theorem pauliEntry_herm (a : Fin 4) (x y : Fin 2) :
    star (pauliEntry a x y) = pauliEntry a y x := by
  have h := congrFun (congrFun (pauliMatrix_conjTranspose a) y) x
  simpa [Matrix.conjTranspose_apply, pauliEntry] using h

theorem star_multiPauliKernel {k : ℕ} (G : Fin k → Fin 4) (x y : Fin k → Fin 2) :
    star (multiPauliKernel G x y) = multiPauliKernel G y x := by
  unfold multiPauliKernel
  rw [star_prod]
  simp_rw [pauliEntry_herm]

theorem sum_mul_multiPauliKernel_eq_star_act {k : ℕ} (G : Fin k → Fin 4)
    (α : (Fin k → Fin 2) → ℂ) (z : Fin k → Fin 2) :
    (∑ x : Fin k → Fin 2, α x * multiPauliKernel G x z) =
      star (multiPauliAct G (fun x => star (α x)) z) := by
  unfold multiPauliAct
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', star_star, star_multiPauliKernel]
  ring

/-- Tensor product of two local operators `D_u ⊗ D_v` on `Cfg_u × Cfg_v`. -/
def deformPairOp {α₁ α₂ : Type*} (D₁ : Matrix α₁ α₁ ℂ) (D₂ : Matrix α₂ α₂ ℂ) :
    Matrix (α₁ × α₂) (α₁ × α₂) ℂ :=
  Matrix.of fun p q => D₁ p.1 q.1 * D₂ p.2 q.2

theorem deformPairOp_mul {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (A₁ B₁ : Matrix α₁ α₁ ℂ) (A₂ B₂ : Matrix α₂ α₂ ℂ) :
    deformPairOp A₁ A₂ * deformPairOp B₁ B₂ = deformPairOp (A₁ * B₁) (A₂ * B₂) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, deformPairOp, Matrix.of_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ => by ring

theorem deformPairOp_one {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂] :
    deformPairOp (1 : Matrix α₁ α₁ ℂ) (1 : Matrix α₂ α₂ ℂ) = 1 := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [deformPairOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;> simp [h1, h2]

/-- Two-vertex Bell-vacuum product state `ψ_{vac,u} ⊗ ψ_{vac,v}`. -/
def edgeVacVec {s_int_u k_out_u M_u : ℕ} {β_u : Type*} [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type*} [DecidableEq β_v]
    (b₀_u : β_u) (b₀_v : β_v) :
    VertexCfg s_int_u k_out_u M_u β_u × VertexCfg s_int_v k_out_v M_v β_v → ℂ :=
  fun p => vertexVacVec b₀_u p.1 * vertexVacVec b₀_v p.2

theorem vecNormSq_edgeVacVec {s_int_u k_out_u M_u : ℕ} {β_u : Type*}
    [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type*} [Fintype β_v] [DecidableEq β_v]
    (b₀_u : β_u) (b₀_v : β_v) :
    vecNormSq (edgeVacVec (s_int_u := s_int_u) (k_out_u := k_out_u) (M_u := M_u)
      (s_int_v := s_int_v) (k_out_v := k_out_v) (M_v := M_v) b₀_u b₀_v) = 1 := by
  unfold vecNormSq edgeVacVec
  rw [Fintype.sum_prod_type]
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  change vecNormSq (vertexVacVec b₀_u) * vecNormSq (vertexVacVec b₀_v) = 1
  rw [vecNormSq_vertexVacVec, vecNormSq_vertexVacVec, mul_one]

/-- Double Bell-Parseval identity on `VertexCfg_u × VertexCfg_v`. -/
theorem sum_doubleBell_fiber_normSq {s_u s_v : ℕ} {γ_u γ_v : Type} [Fintype γ_u] [Fintype γ_v]
    (Ψ : ((Fin s_u → Fin 2 × Fin 2) × γ_u) × ((Fin s_v → Fin 2 × Fin 2) × γ_v) → ℂ) :
    (∑ F_u : Fin s_u → Fin 4, ∑ F_v : Fin s_v → Fin 4, ∑ g_u : γ_u, ∑ g_v : γ_v,
      ‖∑ w_u : Fin s_u → Fin 2 × Fin 2, ∑ w_v : Fin s_v → Fin 2 × Fin 2,
        star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
          Ψ ((w_u, g_u), (w_v, g_v))‖ ^ 2) = vecNormSq Ψ := by
  have h1 : ∀ F_u : Fin s_u → Fin 4, ∀ g_u : γ_u,
      (∑ F_v : Fin s_v → Fin 4, ∑ g_v : γ_v,
        ‖∑ w_v : Fin s_v → Fin 2 × Fin 2,
          star (multiBellVec F_v w_v) *
            (∑ w_u : Fin s_u → Fin 2 × Fin 2,
              star (multiBellVec F_u w_u) * Ψ ((w_u, g_u), (w_v, g_v)))‖ ^ 2) =
      ∑ w_v : Fin s_v → Fin 2 × Fin 2, ∑ g_v : γ_v,
        ‖∑ w_u : Fin s_u → Fin 2 × Fin 2,
          star (multiBellVec F_u w_u) * Ψ ((w_u, g_u), (w_v, g_v))‖ ^ 2 := by
    intro F_u g_u
    have hp := sum_multiBell_fiber_normSq (s := s_v) (β := γ_v)
      (fun ⟨w_v, g_v⟩ => ∑ w_u, star (multiBellVec F_u w_u) * Ψ ((w_u, g_u), (w_v, g_v)))
    rw [vecNormSq, Fintype.sum_prod_type] at hp
    exact hp
  have halign : ∀ F_u : Fin s_u → Fin 4, ∀ F_v : Fin s_v → Fin 4,
      ∀ g_u : γ_u, ∀ g_v : γ_v,
      (∑ w_u : Fin s_u → Fin 2 × Fin 2, ∑ w_v : Fin s_v → Fin 2 × Fin 2,
        star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
          Ψ ((w_u, g_u), (w_v, g_v))) =
      ∑ w_v : Fin s_v → Fin 2 × Fin 2,
        star (multiBellVec F_v w_v) *
          (∑ w_u : Fin s_u → Fin 2 × Fin 2,
            star (multiBellVec F_u w_u) * Ψ ((w_u, g_u), (w_v, g_v))) := by
    intro F_u F_v g_u g_v
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w_v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w_u _ => by ring
  simp_rw [halign]
  calc (∑ F_u, ∑ F_v, ∑ g_u, ∑ g_v,
          ‖∑ w_v, star (multiBellVec F_v w_v) *
            (∑ w_u, star (multiBellVec F_u w_u) * Ψ ((w_u, g_u), (w_v, g_v)))‖ ^ 2)
      = ∑ F_u, ∑ g_u, ∑ F_v, ∑ g_v,
          ‖∑ w_v, star (multiBellVec F_v w_v) *
            (∑ w_u, star (multiBellVec F_u w_u) * Ψ ((w_u, g_u), (w_v, g_v)))‖ ^ 2 :=
        Finset.sum_congr rfl fun F_u _ => Finset.sum_comm
    _ = ∑ F_u, ∑ g_u, ∑ w_v, ∑ g_v,
          ‖∑ w_u, star (multiBellVec F_u w_u) * Ψ ((w_u, g_u), (w_v, g_v))‖ ^ 2 :=
        Finset.sum_congr rfl fun F_u _ => Finset.sum_congr rfl fun g_u _ => h1 F_u g_u
    _ = ∑ F_u, ∑ p : γ_u × ((Fin s_v → Fin 2 × Fin 2) × γ_v),
          ‖∑ w_u, star (multiBellVec F_u w_u) * Ψ ((w_u, p.1), p.2)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun F_u _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g_u _ =>
          (Fintype.sum_prod_type (fun y : (Fin s_v → Fin 2 × Fin 2) × γ_v =>
            ‖∑ w_u, star (multiBellVec F_u w_u) * Ψ ((w_u, g_u), y)‖ ^ 2)).symm
    _ = vecNormSq Ψ := by
        let G : ((Fin s_u → Fin 2 × Fin 2) × (γ_u × ((Fin s_v → Fin 2 × Fin 2) × γ_v))) → ℂ :=
          fun p => Ψ ((p.1, p.2.1), p.2.2)
        have hp2 := sum_multiBell_fiber_normSq (s := s_u)
          (β := γ_u × ((Fin s_v → Fin 2 × Fin 2) × γ_v)) G
        change _ = vecNormSq G at hp2
        rw [hp2]
        unfold vecNormSq G
        rw [Fintype.sum_prod_type]
        refine (Finset.sum_congr rfl fun w_u _ => Fintype.sum_prod_type _).trans ?_
        exact (Fintype.sum_prod_type (fun cu : (Fin s_u → Fin 2 × Fin 2) × γ_u =>
          ∑ cv : (Fin s_v → Fin 2 × Fin 2) × γ_v, ‖Ψ (cu, cv)‖ ^ 2)).symm.trans
          (Fintype.sum_prod_type (fun p => ‖Ψ p‖ ^ 2)).symm

theorem doubleBellFiber_deformPairOp_mulVec
    {s_u M_u s_v M_v : ℕ} {β_u β_v : Type}
    [Fintype β_u] [DecidableEq β_u] [Fintype β_v] [DecidableEq β_v]
    (lam_u : (Fin s_u → Fin 4) → ℂ) (lam_v : (Fin s_v → Fin 4) → ℂ) (η : ℝ)
    (Ψ : (((Fin s_u → Fin 2 × Fin 2) × ((Fin M_u → Fin 2) × β_u)) ×
          ((Fin s_v → Fin 2 × Fin 2) × ((Fin M_v → Fin 2) × β_v))) → ℂ)
    (F_u : Fin s_u → Fin 4) (F_v : Fin s_v → Fin 4)
    (mb_u : (Fin M_u → Fin 2) × β_u) (mb_v : (Fin M_v → Fin 2) × β_v) :
    (∑ w_u : Fin s_u → Fin 2 × Fin 2, ∑ w_v : Fin s_v → Fin 2 × Fin 2,
      star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
        (deformPairOp (deformVertexOp (M := M_u) (β := β_u) lam_u η)
                      (deformVertexOp (M := M_v) (β := β_v) lam_v η) *ᵥ Ψ)
          ((w_u, mb_u), (w_v, mb_v))) =
    ((friendlyMeasWeight η mb_u.1 * friendlyMeasWeight η mb_v.1 : ℝ) : ℂ) *
      (lam_u F_u * lam_v F_v) *
      (∑ w_u : Fin s_u → Fin 2 × Fin 2, ∑ w_v : Fin s_v → Fin 2 × Fin 2,
        star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
          Ψ ((w_u, mb_u), (w_v, mb_v))) := by
  let D_u := deformVertexOp (M := M_u) (β := β_u) lam_u η
  let D_v := deformVertexOp (M := M_v) (β := β_v) lam_v η
  have hact : ∀ cu cv,
      (deformPairOp D_u D_v *ᵥ Ψ) (cu, cv) =
        (D_u *ᵥ (fun cu' => (D_v *ᵥ (fun cv' => Ψ (cu', cv'))) cv)) cu := by
    intro cu cv
    change ∑ p : ((Fin s_u → Fin 2 × Fin 2) × ((Fin M_u → Fin 2) × β_u)) ×
        ((Fin s_v → Fin 2 × Fin 2) × ((Fin M_v → Fin 2) × β_v)),
      (D_u cu p.1 * D_v cv p.2) * Ψ p = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun cu' _ => ?_
    change ∑ cv', (D_u cu cu' * D_v cv cv') * Ψ (cu', cv') =
      D_u cu cu' * ∑ cv', D_v cv cv' * Ψ (cu', cv')
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun cv' _ => by ring
  change (∑ w_u : Fin s_u → Fin 2 × Fin 2, ∑ w_v : Fin s_v → Fin 2 × Fin 2,
      star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
        (deformPairOp D_u D_v *ᵥ Ψ) ((w_u, mb_u), (w_v, mb_v))) = _
  simp_rw [hact]
  have hu : (∑ w_u : Fin s_u → Fin 2 × Fin 2, ∑ w_v : Fin s_v → Fin 2 × Fin 2,
        star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
          (D_u *ᵥ (fun cu' => (D_v *ᵥ (fun cv' => Ψ (cu', cv'))) (w_v, mb_v))) (w_u, mb_u)) =
      ∑ w_v : Fin s_v → Fin 2 × Fin 2,
        star (multiBellVec F_v w_v) *
          (((friendlyMeasWeight η mb_u.1 : ℝ) : ℂ) * lam_u F_u *
            ∑ w_u : Fin s_u → Fin 2 × Fin 2,
              star (multiBellVec F_u w_u) *
                (D_v *ᵥ (fun cv' => Ψ ((w_u, mb_u), cv'))) (w_v, mb_v)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w_v _ => ?_
    rw [← bellFiber_deformVertexOp_mulVec lam_u η
      (fun cu' => (D_v *ᵥ (fun cv' => Ψ (cu', cv'))) (w_v, mb_v)) F_u mb_u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w_u _ => by ring
  rw [hu]
  calc (∑ w_v, star (multiBellVec F_v w_v) *
          (((friendlyMeasWeight η mb_u.1 : ℝ) : ℂ) * lam_u F_u *
            ∑ w_u, star (multiBellVec F_u w_u) *
              (D_v *ᵥ (fun cv' => Ψ ((w_u, mb_u), cv'))) (w_v, mb_v)))
      = (((friendlyMeasWeight η mb_u.1 : ℝ) : ℂ) * lam_u F_u) *
          ∑ w_u, star (multiBellVec F_u w_u) *
            (∑ w_v, star (multiBellVec F_v w_v) *
              (D_v *ᵥ (fun cv' => Ψ ((w_u, mb_u), cv'))) (w_v, mb_v)) := by
        calc _ = ∑ w_v, ∑ w_u,
              (((friendlyMeasWeight η mb_u.1 : ℝ) : ℂ) * lam_u F_u) *
                (star (multiBellVec F_u w_u) *
                  (star (multiBellVec F_v w_v) *
                    (D_v *ᵥ (fun cv' => Ψ ((w_u, mb_u), cv'))) (w_v, mb_v))) := by
              refine Finset.sum_congr rfl fun w_v _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun w_u _ => by ring
          _ = _ := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun w_u _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
    _ = ((friendlyMeasWeight η mb_u.1 * friendlyMeasWeight η mb_v.1 : ℝ) : ℂ) *
          (lam_u F_u * lam_v F_v) *
          (∑ w_u, ∑ w_v, star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
            Ψ ((w_u, mb_u), (w_v, mb_v))) := by
        have hbv : ∀ w_u : Fin s_u → Fin 2 × Fin 2,
            (∑ w_v : Fin s_v → Fin 2 × Fin 2,
              star (multiBellVec F_v w_v) *
                (D_v *ᵥ (fun cv' => Ψ ((w_u, mb_u), cv'))) (w_v, mb_v)) =
            ((friendlyMeasWeight η mb_v.1 : ℝ) : ℂ) * lam_v F_v *
              ∑ w_v : Fin s_v → Fin 2 × Fin 2,
                star (multiBellVec F_v w_v) * Ψ ((w_u, mb_u), (w_v, mb_v)) :=
          fun w_u => bellFiber_deformVertexOp_mulVec lam_v η _ F_v mb_v
        simp_rw [hbv]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w_u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w_v _ => by ring

/-- Local 2-vertex accepting contracted edge preimage data (`im(Π_{u,v,e})`). -/
structure EdgePreimageData
    (s_int_u k_out_u M_u : ℕ) (β_u : Type) [Fintype β_u] [DecidableEq β_u]
    (s_int_v k_out_v M_v : ℕ) (β_v : Type) [Fintype β_v] [DecidableEq β_v] where
  b₀_u : β_u
  b₀_v : β_v
  k_ext_u : ℕ
  k_ext_v : ℕ
  r_e : ℕ
  σ_u : Fin k_ext_u ⊕ Fin r_e ≃ Fin k_out_u
  σ_v : Fin k_ext_v ⊕ Fin r_e ≃ Fin k_out_v
  ψ_int_u : (Fin s_int_u → Fin 4) → (((Fin M_u → Fin 2) × β_u) × (Fin k_out_u → Fin 2)) → ℂ
  hψ_u_norm : ∀ F, vecNormSq (ψ_int_u F) = 1
  ψ_int_v : (Fin s_int_v → Fin 4) → (((Fin M_v → Fin 2) × β_v) × (Fin k_out_v → Fin 2)) → ℂ
  hψ_v_norm : ∀ F, vecNormSq (ψ_int_v F) = 1
  τ_ext_u : (Fin k_ext_u → Fin 2) → ℂ
  hτ_ext_u : vecNormSq τ_ext_u = 1
  τ_ext_v : (Fin k_ext_v → Fin 2) → ℂ
  hτ_ext_v : vecNormSq τ_ext_v = 1
  τ_edge : (Fin r_e → Fin 2) → ℂ
  hτ_edge : vecNormSq τ_edge = 1
  hψ_u_zero : ∀ mb x, ψ_int_u 0 (mb, x) =
    (if mb.1 = 0 ∧ mb.2 = b₀_u then 1 else 0) *
      τ_ext_u (splitEquivFun k_ext_u r_e σ_u (Fin 2) x).1 *
      star (τ_edge (splitEquivFun k_ext_u r_e σ_u (Fin 2) x).2)
  hψ_v_zero : ∀ mb x, ψ_int_v 0 (mb, x) =
    (if mb.1 = 0 ∧ mb.2 = b₀_v then 1 else 0) *
      τ_ext_v (splitEquivFun k_ext_v r_e σ_v (Fin 2) x).1 *
      τ_edge (splitEquivFun k_ext_v r_e σ_v (Fin 2) x).2

theorem edge_r_le_k_out_u
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v) :
    E.r_e ≤ k_out_u ∧ E.r_e ≤ k_out_v := by
  have hu := Fintype.card_congr E.σ_u
  have hv := Fintype.card_congr E.σ_v
  simp only [Fintype.card_sum, Fintype.card_fin] at hu hv
  omega

/-- Outgoing boundary slice `τ_ext ⊗ δ_{z_e}` along wire decomposition `σ`. -/
def sliceTau {k_out : ℕ} (k_ext r_e : ℕ) (σ : Fin k_ext ⊕ Fin r_e ≃ Fin k_out)
    (τ_ext : (Fin k_ext → Fin 2) → ℂ) (z_e : Fin r_e → Fin 2) :
    (Fin k_out → Fin 2) → ℂ :=
  fun z =>
    let sp := splitEquivFun k_ext r_e σ (Fin 2) z
    if sp.2 = z_e then τ_ext sp.1 else 0

theorem vecInner_sliceTau {k_out : ℕ} (k_ext r_e : ℕ) (σ : Fin k_ext ⊕ Fin r_e ≃ Fin k_out)
    {τ_ext : (Fin k_ext → Fin 2) → ℂ} (hτ : vecNormSq τ_ext = 1)
    (z₁ z₂ : Fin r_e → Fin 2) :
    vecInner (sliceTau k_ext r_e σ τ_ext z₁) (sliceTau k_ext r_e σ τ_ext z₂) =
      if z₁ = z₂ then 1 else 0 := by
  rw [vecInner_apply]
  unfold sliceTau
  let es := splitEquivFun k_ext r_e σ (Fin 2)
  rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type]
  have hes : ∀ p : (Fin k_ext → Fin 2) × (Fin r_e → Fin 2),
      splitEquivFun k_ext r_e σ (Fin 2) (es.symm p) = p := es.apply_symm_apply
  simp_rw [hes]
  rw [Finset.sum_comm]
  by_cases hz : z₁ = z₂
  · subst hz
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single z₁]
    · simp only [↓reduceIte]
      rw [← vecInner_apply, vecInner_self_eq_vecNormSq, hτ, Complex.ofReal_one]
    · intro z _ hne
      refine Finset.sum_eq_zero fun x _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hz, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : z = z₁
    · subst h1; simp [hz]
    · simp [h1]

theorem vecNormSq_prod_split {k_out : ℕ} (k_ext r_e : ℕ) (σ : Fin k_ext ⊕ Fin r_e ≃ Fin k_out)
    {τ_ext : (Fin k_ext → Fin 2) → ℂ} (h₁ : vecNormSq τ_ext = 1)
    {τ_r : (Fin r_e → Fin 2) → ℂ} (h₂ : vecNormSq τ_r = 1) :
    vecNormSq (fun x : Fin k_out → Fin 2 =>
      τ_ext (splitEquivFun k_ext r_e σ (Fin 2) x).1 *
        τ_r (splitEquivFun k_ext r_e σ (Fin 2) x).2) = 1 := by
  unfold vecNormSq
  let es := splitEquivFun k_ext r_e σ (Fin 2)
  rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type]
  have hes : ∀ p : (Fin k_ext → Fin 2) × (Fin r_e → Fin 2),
      splitEquivFun k_ext r_e σ (Fin 2) (es.symm p) = p := es.apply_symm_apply
  simp_rw [hes, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  change vecNormSq τ_ext * vecNormSq τ_r = 1
  rw [h₁, h₂, mul_one]

/-- Underlying `u`-vertex preimage data induced by `E : EdgePreimageData`. -/
def EdgePreimageData.toVertexU
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v) :
    VertexPreimageData s_int_u k_out_u M_u β_u where
  b₀ := E.b₀_u
  ψ_int := E.ψ_int_u
  hψ_norm := E.hψ_u_norm
  τ_out x := E.τ_ext_u (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).1 *
    star (E.τ_edge (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).2)
  hτ_norm := vecNormSq_prod_split (τ_r := fun z => star (E.τ_edge z))
    E.k_ext_u E.r_e E.σ_u E.hτ_ext_u (by rw [vecNormSq_star, E.hτ_edge])
  hψ_zero mb x := by rw [E.hψ_u_zero]; ring

/-- Underlying `v`-vertex preimage data induced by `E : EdgePreimageData`. -/
def EdgePreimageData.toVertexV
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v) :
    VertexPreimageData s_int_v k_out_v M_v β_v where
  b₀ := E.b₀_v
  ψ_int := E.ψ_int_v
  hψ_norm := E.hψ_v_norm
  τ_out x := E.τ_ext_v (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).1 *
    E.τ_edge (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).2
  hτ_norm := vecNormSq_prod_split E.k_ext_v E.r_e E.σ_v E.hτ_ext_v E.hτ_edge
  hψ_zero mb x := by rw [E.hψ_v_zero]; ring

/-- Raw single-vertex teleportation state (parametrized without `hψ_zero` so slices reuse its
Bell-fiber and inner-product identities). -/
def rawVertexVec {s_int k_out M : ℕ} {β : Type*} [Fintype β]
    (ψ_int : (Fin s_int → Fin 4) → (((Fin M → Fin 2) × β) × (Fin k_out → Fin 2)) → ℂ)
    (τ_out : (Fin k_out → Fin 2) → ℂ) :
    VertexCfg s_int k_out M β → ℂ :=
  fun ⟨w, mb⟩ =>
    let sp := splitFinAdd s_int k_out (Fin 2 × Fin 2) w
    ((1 / 2 : ℂ) ^ s_int) *
      (∑ F_int : Fin s_int → Fin 4,
        multiBellVec F_int sp.1 * ψ_int F_int (mb, fun j => (sp.2 j).1)) *
      star (τ_out (fun j => (sp.2 j).2))

theorem rawVertexBellFiber_eq {s_int k_out M : ℕ} {β : Type*} [Fintype β]
    (ψ_int : (Fin s_int → Fin 4) → (((Fin M → Fin 2) × β) × (Fin k_out → Fin 2)) → ℂ)
    (τ_out : (Fin k_out → Fin 2) → ℂ)
    (F : Fin (s_int + k_out) → Fin 4) (mb : (Fin M → Fin 2) × β) :
    (∑ w : Fin (s_int + k_out) → Fin 2 × Fin 2,
      star (multiBellVec F w) * rawVertexVec ψ_int τ_out (w, mb)) =
    ((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) *
      ∑ x : Fin k_out → Fin 2,
        ψ_int (splitFinAdd s_int k_out (Fin 4) F).1 (mb, x) *
          multiPauliAct (splitFinAdd s_int k_out (Fin 4) F).2
            (fun z => star (τ_out z)) x := by
  let spF := splitFinAdd s_int k_out (Fin 4) F
  change (∑ w, star (multiBellVec F w) * rawVertexVec ψ_int τ_out (w, mb)) =
      ((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) *
        ∑ x : Fin k_out → Fin 2,
          ψ_int spF.1 (mb, x) * multiPauliAct spF.2 (fun z => star (τ_out z)) x
  unfold rawVertexVec
  simp_rw [multiBellVec_split s_int k_out F]
  let ew := splitFinAdd s_int k_out (Fin 2 × Fin 2)
  rw [← Equiv.sum_comp ew.symm, Fintype.sum_prod_type]
  have hew : ∀ p : (Fin s_int → Fin 2 × Fin 2) × (Fin k_out → Fin 2 × Fin 2),
      splitFinAdd s_int k_out (Fin 2 × Fin 2) (ew.symm p) = p := ew.apply_symm_apply
  simp_rw [hew]
  have hint : ∀ w_out : Fin k_out → Fin 2 × Fin 2,
      (∑ w_int : Fin s_int → Fin 2 × Fin 2,
        star (multiBellVec spF.1 w_int * multiBellVec spF.2 w_out) *
          (((1 / 2 : ℂ) ^ s_int) *
            (∑ G_int : Fin s_int → Fin 4,
              multiBellVec G_int w_int * ψ_int G_int (mb, fun j => (w_out j).1)) *
            star (τ_out (fun j => (w_out j).2)))) =
      ((1 / 2 : ℂ) ^ s_int) * star (multiBellVec spF.2 w_out) *
        ψ_int spF.1 (mb, fun j => (w_out j).1) * star (τ_out (fun j => (w_out j).2)) := by
    intro w_out
    have h1 : (∑ w_int : Fin s_int → Fin 2 × Fin 2,
          star (multiBellVec spF.1 w_int * multiBellVec spF.2 w_out) *
            (((1 / 2 : ℂ) ^ s_int) *
              (∑ G_int : Fin s_int → Fin 4,
                multiBellVec G_int w_int * ψ_int G_int (mb, fun j => (w_out j).1)) *
              star (τ_out (fun j => (w_out j).2)))) =
        ∑ G_int : Fin s_int → Fin 4,
          (((1 / 2 : ℂ) ^ s_int) * star (multiBellVec spF.2 w_out) *
            ψ_int G_int (mb, fun j => (w_out j).1) *
            star (τ_out (fun j => (w_out j).2))) *
          (∑ w_int : Fin s_int → Fin 2 × Fin 2,
            star (multiBellVec spF.1 w_int) * multiBellVec G_int w_int) := by
      calc _ = ∑ w_int, ∑ G_int,
            (((1 / 2 : ℂ) ^ s_int) * star (multiBellVec spF.2 w_out) *
              ψ_int G_int (mb, fun j => (w_out j).1) *
              star (τ_out (fun j => (w_out j).2))) *
            (star (multiBellVec spF.1 w_int) * multiBellVec G_int w_int) := by
            refine Finset.sum_congr rfl fun w_int _ => ?_
            rw [star_mul', Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun G_int _ => by ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun G_int _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    simp_rw [← vecInner_apply, vecInner_multiBellVec]
    rw [Finset.sum_eq_single spF.1]
    · simp
    · intro G_int _ hne; split_ifs with h; exact absurd h.symm hne; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_comm]
  have hsum_hint : (∑ w_out : Fin k_out → Fin 2 × Fin 2, ∑ w_int : Fin s_int → Fin 2 × Fin 2,
        star (multiBellVec spF.1 w_int * multiBellVec spF.2 w_out) *
          (((1 / 2 : ℂ) ^ s_int) *
            (∑ G_int : Fin s_int → Fin 4,
              multiBellVec G_int w_int * ψ_int G_int (mb, fun j => (w_out j).1)) *
            star (τ_out (fun j => (w_out j).2)))) =
      ∑ w_out : Fin k_out → Fin 2 × Fin 2,
        ((1 / 2 : ℂ) ^ s_int) * star (multiBellVec spF.2 w_out) *
          ψ_int spF.1 (mb, fun j => (w_out j).1) * star (τ_out (fun j => (w_out j).2)) :=
    Finset.sum_congr rfl fun w_out _ => hint w_out
  rw [hsum_hint]
  let ep := pairFunEquiv k_out (Fin 2) (Fin 2)
  rw [← Equiv.sum_comp ep, Fintype.sum_prod_type]
  have hep : ∀ x z : Fin k_out → Fin 2,
      (fun j => (ep (x, z) j).1) = x ∧ (fun j => (ep (x, z) j).2) = z ∧
        ep (x, z) = fun j => (x j, z j) := fun _ _ => ⟨rfl, rfl, rfl⟩
  calc (∑ x : Fin k_out → Fin 2, ∑ z : Fin k_out → Fin 2,
          ((1 / 2 : ℂ) ^ s_int) * star (multiBellVec spF.2 (ep (x, z))) *
            ψ_int spF.1 (mb, fun j => (ep (x, z) j).1) *
            star (τ_out (fun j => (ep (x, z) j).2)))
      = ((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) *
          ∑ x : Fin k_out → Fin 2,
            ψ_int spF.1 (mb, x) *
              ∑ z : Fin k_out → Fin 2, multiPauliKernel spF.2 x z * star (τ_out z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        obtain ⟨h1, h2, h3⟩ := hep x z
        rw [h1, h2, h3, star_multiBellVec_pair]
        ring
    _ = ((1 / 2 : ℂ) ^ s_int) * (invSqrt2C ^ k_out) *
          ∑ x : Fin k_out → Fin 2,
            ψ_int spF.1 (mb, x) * multiPauliAct spF.2 (fun z => star (τ_out z)) x := rfl

theorem vecInner_rawVertexVec {s_int k_out M : ℕ} {β : Type*} [Fintype β]
    {ψ_int : (Fin s_int → Fin 4) → (((Fin M → Fin 2) × β) × (Fin k_out → Fin 2)) → ℂ}
    (hψ : ∀ F_int, vecNormSq (ψ_int F_int) = 1)
    (τ₁ τ₂ : (Fin k_out → Fin 2) → ℂ) :
    vecInner (rawVertexVec ψ_int τ₁) (rawVertexVec ψ_int τ₂) = vecInner τ₂ τ₁ := by
  rw [vecInner_apply, Fintype.sum_prod_type]
  let ew := splitFinAdd s_int k_out (Fin 2 × Fin 2)
  let ep := pairFunEquiv k_out (Fin 2) (Fin 2)
  have hw_sum : ∀ mb : (Fin M → Fin 2) × β,
      (∑ w : Fin (s_int + k_out) → Fin 2 × Fin 2,
        star (rawVertexVec ψ_int τ₁ (w, mb)) * rawVertexVec ψ_int τ₂ (w, mb)) =
      (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) *
        (∑ F_int : Fin s_int → Fin 4, ∑ x : Fin k_out → Fin 2,
          star (ψ_int F_int (mb, x)) * ψ_int F_int (mb, x)) *
        vecInner τ₂ τ₁ := by
    intro mb
    unfold rawVertexVec
    rw [← Equiv.sum_comp ew.symm, Fintype.sum_prod_type]
    have hew : ∀ p : (Fin s_int → Fin 2 × Fin 2) × (Fin k_out → Fin 2 × Fin 2),
        splitFinAdd s_int k_out (Fin 2 × Fin 2) (ew.symm p) = p := ew.apply_symm_apply
    simp_rw [hew]
    rw [Finset.sum_comm]
    have hout_split : ∀ w_out : Fin k_out → Fin 2 × Fin 2,
        (∑ w_int : Fin s_int → Fin 2 × Fin 2,
          star (((1 / 2 : ℂ) ^ s_int) *
            (∑ F₁, multiBellVec F₁ w_int * ψ_int F₁ (mb, fun j => (w_out j).1)) *
            star (τ₁ (fun j => (w_out j).2))) *
          (((1 / 2 : ℂ) ^ s_int) *
            (∑ F₂, multiBellVec F₂ w_int * ψ_int F₂ (mb, fun j => (w_out j).1)) *
            star (τ₂ (fun j => (w_out j).2)))) =
        (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) *
          (τ₁ (fun j => (w_out j).2) * star (τ₂ (fun j => (w_out j).2))) *
          (∑ F₁ : Fin s_int → Fin 4,
            star (ψ_int F₁ (mb, fun j => (w_out j).1)) *
              ψ_int F₁ (mb, fun j => (w_out j).1)) := by
      intro w_out
      have hhalf : star ((1 / 2 : ℂ) ^ s_int) * ((1 / 2 : ℂ) ^ s_int) =
          (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) := by
        rw [complex_star_mul_eq_norm_sq, norm_half_pow_sq]
      have horth : (∑ w_int : Fin s_int → Fin 2 × Fin 2,
            star (∑ F₁, multiBellVec F₁ w_int * ψ_int F₁ (mb, fun j => (w_out j).1)) *
              (∑ F₂, multiBellVec F₂ w_int * ψ_int F₂ (mb, fun j => (w_out j).1))) =
          ∑ F₁ : Fin s_int → Fin 4,
            star (ψ_int F₁ (mb, fun j => (w_out j).1)) *
              ψ_int F₁ (mb, fun j => (w_out j).1) := by
        calc _ = ∑ w_int, ∑ F₁, ∑ F₂,
              (star (ψ_int F₁ (mb, fun j => (w_out j).1)) *
                ψ_int F₂ (mb, fun j => (w_out j).1)) *
              (star (multiBellVec F₁ w_int) * multiBellVec F₂ w_int) := by
              refine Finset.sum_congr rfl fun w_int _ => ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun F₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun F₂ _ => by rw [star_mul']; ring
          _ = ∑ F₁, ∑ F₂,
              (star (ψ_int F₁ (mb, fun j => (w_out j).1)) *
                ψ_int F₂ (mb, fun j => (w_out j).1)) *
              (∑ w_int, star (multiBellVec F₁ w_int) * multiBellVec F₂ w_int) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun F₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun F₂ _ => (Finset.mul_sum _ _ _).symm
          _ = _ := by
              refine Finset.sum_congr rfl fun F₁ _ => ?_
              simp_rw [← vecInner_apply, vecInner_multiBellVec]
              rw [Finset.sum_eq_single F₁]
              · simp
              · intro F₂ _ hne; split_ifs with h; exact absurd h.symm hne; ring
              · intro h; exact absurd (Finset.mem_univ _) h
      calc _ = (star ((1 / 2 : ℂ) ^ s_int) * ((1 / 2 : ℂ) ^ s_int)) *
            (τ₁ (fun j => (w_out j).2) * star (τ₂ (fun j => (w_out j).2))) *
            (∑ w_int,
              star (∑ F₁, multiBellVec F₁ w_int * ψ_int F₁ (mb, fun j => (w_out j).1)) *
                (∑ F₂, multiBellVec F₂ w_int * ψ_int F₂ (mb, fun j => (w_out j).1))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w_int _ => ?_
            rw [star_mul', star_mul', star_star]
            ring
        _ = _ := by rw [hhalf, horth]
    simp_rw [hout_split]
    rw [← Equiv.sum_comp ep, Fintype.sum_prod_type]
    have htau : (∑ z : Fin k_out → Fin 2, τ₁ z * star (τ₂ z)) = vecInner τ₂ τ₁ := by
      rw [vecInner_apply]; exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    calc (∑ x : Fin k_out → Fin 2, ∑ z : Fin k_out → Fin 2,
            (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) *
              (τ₁ (fun j => (ep (x, z) j).2) * star (τ₂ (fun j => (ep (x, z) j).2))) *
              (∑ F₁, star (ψ_int F₁ (mb, fun j => (ep (x, z) j).1)) *
                ψ_int F₁ (mb, fun j => (ep (x, z) j).1)))
        = (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) *
            (∑ x : Fin k_out → Fin 2, ∑ F₁, star (ψ_int F₁ (mb, x)) * ψ_int F₁ (mb, x)) *
            (∑ z : Fin k_out → Fin 2, τ₁ z * star (τ₂ z)) := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          change (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) * (τ₁ z * star (τ₂ z)) *
              (∑ F₁, star (ψ_int F₁ (mb, x)) * ψ_int F₁ (mb, x)) = _
          ring
      _ = _ := by rw [htau, Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [hw_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
  have hpsi : ∀ F_int : Fin s_int → Fin 4,
      (∑ mb : (Fin M → Fin 2) × β, ∑ x : Fin k_out → Fin 2,
        star (ψ_int F_int (mb, x)) * ψ_int F_int (mb, x)) = 1 := by
    intro F_int
    have hpair : (∑ mb : (Fin M → Fin 2) × β, ∑ x : Fin k_out → Fin 2,
        star (ψ_int F_int (mb, x)) * ψ_int F_int (mb, x)) =
        vecInner (ψ_int F_int) (ψ_int F_int) := by
      rw [vecInner_apply]
      exact (Fintype.sum_prod_type (fun p : ((Fin M → Fin 2) × β) × (Fin k_out → Fin 2) =>
        star (ψ_int F_int p) * ψ_int F_int p)).symm
    rw [hpair, vecInner_self_eq_vecNormSq, hψ F_int, Complex.ofReal_one]
  simp_rw [hpsi]
  have hcard : (((1 / 4 : ℝ) ^ s_int : ℝ) : ℂ) *
      (∑ _F_int : Fin s_int → Fin 4, (1 : ℂ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, mul_one]
    push_cast
    rw [← mul_pow]
    norm_num
  rw [hcard, one_mul]

/-- Single-vertex slice `χ_u(z_e)` on `u` with fixed classical edge wire `z_e : Fin r_e → Fin 2`. -/
def edgeSliceU
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v)
    (z_e : Fin E.r_e → Fin 2) :
    VertexCfg s_int_u k_out_u M_u β_u → ℂ :=
  rawVertexVec E.ψ_int_u (sliceTau E.k_ext_u E.r_e E.σ_u E.τ_ext_u z_e)

/-- Single-vertex slice `χ_v(z_e)` on `v` with fixed classical edge wire `z_e : Fin r_e → Fin 2`. -/
def edgeSliceV
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v)
    (z_e : Fin E.r_e → Fin 2) :
    VertexCfg s_int_v k_out_v M_v β_v → ℂ :=
  rawVertexVec E.ψ_int_v (sliceTau E.k_ext_v E.r_e E.σ_v E.τ_ext_v z_e)

/-- Contracted 2-vertex edge preimage `χ_{e,0} = invSqrt2C^{r_e} ∑_{z_e} χ_u(z_e) ⊗ χ_v(z_e)`
(contracting the `r_e` communication halves `(z_{e,u}, z_{e,v})` onto `|Φ_I⟩^{\otimes r_e}`). -/
def edgePreimageVec
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v) :
    VertexCfg s_int_u k_out_u M_u β_u × VertexCfg s_int_v k_out_v M_v β_v → ℂ :=
  fun ⟨cu, cv⟩ =>
    (invSqrt2C ^ E.r_e) * ∑ z_e : Fin E.r_e → Fin 2, edgeSliceU E z_e cu * edgeSliceV E z_e cv

/-- Double Bell-fiber projection of `edgePreimageVec E`. -/
def edgeBellFiber
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v)
    (F_u : Fin (s_int_u + k_out_u) → Fin 4) (F_v : Fin (s_int_v + k_out_v) → Fin 4)
    (mb_u : (Fin M_u → Fin 2) × β_u) (mb_v : (Fin M_v → Fin 2) × β_v) : ℂ :=
  ∑ w_u : Fin (s_int_u + k_out_u) → Fin 2 × Fin 2,
    ∑ w_v : Fin (s_int_v + k_out_v) → Fin 2 × Fin 2,
      star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
        edgePreimageVec E ((w_u, mb_u), (w_v, mb_v))

/-- Joint Bell-branch weight `w_e(F_u, F_v)` of `edgePreimageVec E`. -/
def edgeBellWeight
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v)
    (F_u : Fin (s_int_u + k_out_u) → Fin 4) (F_v : Fin (s_int_v + k_out_v) → Fin 4) : ℝ :=
  ∑ mb_u : (Fin M_u → Fin 2) × β_u, ∑ mb_v : (Fin M_v → Fin 2) × β_v,
    ‖edgeBellFiber E F_u F_v mb_u mb_v‖ ^ 2

theorem vecNormSq_edgePreimageVec
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v) :
    vecNormSq (edgePreimageVec E) = 1 := by
  have hc : ((vecNormSq (edgePreimageVec E) : ℝ) : ℂ) = 1 := by
    rw [← vecInner_self_eq_vecNormSq, vecInner_apply, Fintype.sum_prod_type]
    unfold edgePreimageVec
    have hcoeff : star (invSqrt2C ^ E.r_e) * (invSqrt2C ^ E.r_e) =
        (((1 / 2 : ℝ) ^ E.r_e : ℝ) : ℂ) := by
      rw [complex_star_mul_eq_norm_sq, norm_invSqrt2C_pow_sq]
    have hexp : (∑ cu, ∑ cv,
          star ((invSqrt2C ^ E.r_e) * ∑ z₁, edgeSliceU E z₁ cu * edgeSliceV E z₁ cv) *
            ((invSqrt2C ^ E.r_e) * ∑ z₂, edgeSliceU E z₂ cu * edgeSliceV E z₂ cv)) =
        (((1 / 2 : ℝ) ^ E.r_e : ℝ) : ℂ) *
          ∑ z₁ : Fin E.r_e → Fin 2, ∑ z₂ : Fin E.r_e → Fin 2,
            vecInner (edgeSliceU E z₁) (edgeSliceU E z₂) *
              vecInner (edgeSliceV E z₁) (edgeSliceV E z₂) := by
      calc _ = ∑ cu, ∑ cv, ∑ z₁, ∑ z₂,
            (star (invSqrt2C ^ E.r_e) * (invSqrt2C ^ E.r_e)) *
              (star (edgeSliceU E z₁ cu) * edgeSliceU E z₂ cu) *
              (star (edgeSliceV E z₁ cv) * edgeSliceV E z₂ cv) := by
            refine Finset.sum_congr rfl fun cu _ => Finset.sum_congr rfl fun cv _ => ?_
            have hmul :
                star ((invSqrt2C ^ E.r_e) * ∑ z₁, edgeSliceU E z₁ cu * edgeSliceV E z₁ cv) *
                  ((invSqrt2C ^ E.r_e) * ∑ z₂, edgeSliceU E z₂ cu * edgeSliceV E z₂ cv) =
                (star (invSqrt2C ^ E.r_e) * (invSqrt2C ^ E.r_e)) *
                  ((∑ z₁, star (edgeSliceU E z₁ cu) * star (edgeSliceV E z₁ cv)) *
                    (∑ z₂, edgeSliceU E z₂ cu * edgeSliceV E z₂ cv)) := by
              rw [star_mul', star_sum]
              have hs : (∑ z₁, star (edgeSliceU E z₁ cu * edgeSliceV E z₁ cv)) =
                  ∑ z₁, star (edgeSliceU E z₁ cu) * star (edgeSliceV E z₁ cv) :=
                Finset.sum_congr rfl fun _ _ => star_mul' _ _
              rw [hs]; ring
            rw [hmul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z₂ _ => by ring
        _ = ∑ z₁ : Fin E.r_e → Fin 2, ∑ cu, ∑ z₂ : Fin E.r_e → Fin 2, ∑ cv,
            (((1 / 2 : ℝ) ^ E.r_e : ℝ) : ℂ) *
              (star (edgeSliceU E z₁ cu) * edgeSliceU E z₂ cu) *
              (star (edgeSliceV E z₁ cv) * edgeSliceV E z₂ cv) := by
            simp_rw [hcoeff]
            calc _ = ∑ cu, ∑ z₁, ∑ z₂, ∑ cv,
                  (((1 / 2 : ℝ) ^ E.r_e : ℝ) : ℂ) *
                    (star (edgeSliceU E z₁ cu) * edgeSliceU E z₂ cu) *
                    (star (edgeSliceV E z₁ cv) * edgeSliceV E z₂ cv) := by
                  refine Finset.sum_congr rfl fun cu _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
        _ = ∑ z₁ : Fin E.r_e → Fin 2, ∑ z₂ : Fin E.r_e → Fin 2,
            (((1 / 2 : ℝ) ^ E.r_e : ℝ) : ℂ) *
              ((∑ cu, star (edgeSliceU E z₁ cu) * edgeSliceU E z₂ cu) *
                (∑ cv, star (edgeSliceV E z₁ cv) * edgeSliceV E z₂ cv)) := by
            refine Finset.sum_congr rfl fun z₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z₂ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun cu _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun cv _ => by ring
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z₂ _ => by simp_rw [vecInner_apply]
    rw [hexp]
    have horthU : ∀ z₁ z₂, vecInner (edgeSliceU E z₁) (edgeSliceU E z₂) =
        if z₂ = z₁ then 1 else 0 := by
      intro z₁ z₂
      unfold edgeSliceU
      rw [vecInner_rawVertexVec E.hψ_u_norm, vecInner_sliceTau _ _ _ E.hτ_ext_u]
    have horthV : ∀ z₁ z₂, vecInner (edgeSliceV E z₁) (edgeSliceV E z₂) =
        if z₂ = z₁ then 1 else 0 := by
      intro z₁ z₂
      unfold edgeSliceV
      rw [vecInner_rawVertexVec E.hψ_v_norm, vecInner_sliceTau _ _ _ E.hτ_ext_v]
    simp_rw [horthU, horthV]
    have hdiag : (∑ z₁ : Fin E.r_e → Fin 2, ∑ z₂ : Fin E.r_e → Fin 2,
          (if z₂ = z₁ then (1 : ℂ) else 0) * (if z₂ = z₁ then 1 else 0)) =
        ((2 : ℂ) ^ E.r_e) := by
      have h1 : ∀ z₁ : Fin E.r_e → Fin 2,
          (∑ z₂ : Fin E.r_e → Fin 2,
            (if z₂ = z₁ then (1 : ℂ) else 0) * (if z₂ = z₁ then 1 else 0)) = 1 := by
        intro z₁
        rw [Finset.sum_eq_single z₁]
        · simp
        · intro z₂ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      simp [Finset.card_univ, Fintype.card_pi]
    rw [hdiag]
    push_cast
    rw [← mul_pow]
    norm_num
  exact Complex.ofReal_injective (by simpa using hc)

theorem sum_edgeBellWeight_eq_one
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v) :
    (∑ F_u : Fin (s_int_u + k_out_u) → Fin 4,
      ∑ F_v : Fin (s_int_v + k_out_v) → Fin 4,
        edgeBellWeight E F_u F_v) = 1 := by
  unfold edgeBellWeight edgeBellFiber
  rw [sum_doubleBell_fiber_normSq, vecNormSq_edgePreimageVec]

theorem multiPauliAct_sliceTau {k_out : ℕ} (k_ext r_e : ℕ)
    (σ : Fin k_ext ⊕ Fin r_e ≃ Fin k_out)
    (τ_ext : (Fin k_ext → Fin 2) → ℂ) (z_e : Fin r_e → Fin 2)
    (G : Fin k_out → Fin 4) (x : Fin k_out → Fin 2) :
    multiPauliAct G (fun z => star (sliceTau k_ext r_e σ τ_ext z_e z)) x =
      multiPauliAct (splitEquivFun k_ext r_e σ (Fin 4) G).1
        (fun z₁ => star (τ_ext z₁)) (splitEquivFun k_ext r_e σ (Fin 2) x).1 *
      multiPauliKernel (splitEquivFun k_ext r_e σ (Fin 4) G).2
        (splitEquivFun k_ext r_e σ (Fin 2) x).2 z_e := by
  unfold multiPauliAct sliceTau
  simp_rw [multiPauliKernel_split k_ext r_e σ G x]
  let es := splitEquivFun k_ext r_e σ (Fin 2)
  rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type]
  have hes : ∀ p : (Fin k_ext → Fin 2) × (Fin r_e → Fin 2),
      splitEquivFun k_ext r_e σ (Fin 2) (es.symm p) = p := es.apply_symm_apply
  simp_rw [hes]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single z_e]
  · simp only [↓reduceIte]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => by ring
  · intro z₂ _ hne
    refine Finset.sum_eq_zero fun z₁ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-side edge Bell-fiber amplitude `A(mb, z_e)` before contracting `z_e`. -/
def edgeHalfAmp {s_int k_out M : ℕ} {β : Type*} [Fintype β]
    (k_ext r_e : ℕ) (σ : Fin k_ext ⊕ Fin r_e ≃ Fin k_out)
    (ψ_int : (Fin s_int → Fin 4) → (((Fin M → Fin 2) × β) × (Fin k_out → Fin 2)) → ℂ)
    (τ_ext : (Fin k_ext → Fin 2) → ℂ)
    (F : Fin (s_int + k_out) → Fin 4) (mb : (Fin M → Fin 2) × β)
    (z_e : Fin r_e → Fin 2) : ℂ :=
  let spF := splitFinAdd s_int k_out (Fin 4) F
  let spOut := splitEquivFun k_ext r_e σ (Fin 4) spF.2
  ∑ x : Fin k_out → Fin 2,
    ψ_int spF.1 (mb, x) *
      multiPauliAct spOut.1 (fun z₁ => star (τ_ext z₁))
        (splitEquivFun k_ext r_e σ (Fin 2) x).1 *
      multiPauliKernel spOut.2 (splitEquivFun k_ext r_e σ (Fin 2) x).2 z_e

theorem edgeBellFiber_eq
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v)
    (F_u : Fin (s_int_u + k_out_u) → Fin 4) (F_v : Fin (s_int_v + k_out_v) → Fin 4)
    (mb_u : (Fin M_u → Fin 2) × β_u) (mb_v : (Fin M_v → Fin 2) × β_v) :
    edgeBellFiber E F_u F_v mb_u mb_v =
      (invSqrt2C ^ E.r_e) *
        (((1 / 2 : ℂ) ^ s_int_u) * (invSqrt2C ^ k_out_u)) *
        (((1 / 2 : ℂ) ^ s_int_v) * (invSqrt2C ^ k_out_v)) *
        ∑ z_e : Fin E.r_e → Fin 2,
          edgeHalfAmp E.k_ext_u E.r_e E.σ_u E.ψ_int_u E.τ_ext_u F_u mb_u z_e *
            edgeHalfAmp E.k_ext_v E.r_e E.σ_v E.ψ_int_v E.τ_ext_v F_v mb_v z_e := by
  unfold edgeBellFiber edgePreimageVec
  have hswap : (∑ w_u, ∑ w_v,
        star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
          ((invSqrt2C ^ E.r_e) *
            ∑ z_e, edgeSliceU E z_e (w_u, mb_u) * edgeSliceV E z_e (w_v, mb_v))) =
      (invSqrt2C ^ E.r_e) * ∑ z_e : Fin E.r_e → Fin 2,
        (∑ w_u, star (multiBellVec F_u w_u) * edgeSliceU E z_e (w_u, mb_u)) *
          (∑ w_v, star (multiBellVec F_v w_v) * edgeSliceV E z_e (w_v, mb_v)) := by
    calc _ = ∑ w_u, ∑ z_e, ∑ w_v,
          (invSqrt2C ^ E.r_e) *
            (star (multiBellVec F_u w_u) * edgeSliceU E z_e (w_u, mb_u)) *
            (star (multiBellVec F_v w_v) * edgeSliceV E z_e (w_v, mb_v)) := by
          refine Finset.sum_congr rfl fun w_u _ => ?_
          calc _ = ∑ w_v, ∑ z_e,
                (invSqrt2C ^ E.r_e) *
                  (star (multiBellVec F_u w_u) * edgeSliceU E z_e (w_u, mb_u)) *
                  (star (multiBellVec F_v w_v) * edgeSliceV E z_e (w_v, mb_v)) := by
                refine Finset.sum_congr rfl fun w_v _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z_e _ => by ring
            _ = _ := Finset.sum_comm
      _ = (invSqrt2C ^ E.r_e) * ∑ z_e : Fin E.r_e → Fin 2,
            (∑ w_u, star (multiBellVec F_u w_u) * edgeSliceU E z_e (w_u, mb_u)) *
              (∑ w_v, star (multiBellVec F_v w_v) * edgeSliceV E z_e (w_v, mb_v)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z_e _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w_u _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w_v _ => by ring
  rw [hswap]
  unfold edgeSliceU edgeSliceV
  simp_rw [rawVertexBellFiber_eq, multiPauliAct_sliceTau]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z_e _ => ?_
  unfold edgeHalfAmp
  ring_nf

theorem sum_edgeHalfAmp_normSq_le_one {s_int k_out M : ℕ} {β : Type*} [Fintype β]
    (k_ext r_e : ℕ) (σ : Fin k_ext ⊕ Fin r_e ≃ Fin k_out)
    {ψ_int : (Fin s_int → Fin 4) → (((Fin M → Fin 2) × β) × (Fin k_out → Fin 2)) → ℂ}
    (hψ : ∀ F_int, vecNormSq (ψ_int F_int) = 1)
    {τ_ext : (Fin k_ext → Fin 2) → ℂ} (hτ : vecNormSq τ_ext = 1)
    (F : Fin (s_int + k_out) → Fin 4) :
    (∑ mb : (Fin M → Fin 2) × β, ∑ z_e : Fin r_e → Fin 2,
      ‖edgeHalfAmp k_ext r_e σ ψ_int τ_ext F mb z_e‖ ^ 2) ≤ 1 := by
  let spF := splitFinAdd s_int k_out (Fin 4) F
  let spOut := splitEquivFun k_ext r_e σ (Fin 4) spF.2
  let es := splitEquivFun k_ext r_e σ (Fin 2)
  let φ_ext : (Fin k_ext → Fin 2) → ℂ :=
    fun x₁ => star (multiPauliAct spOut.1 (fun z₁ => star (τ_ext z₁)) x₁)
  have hφ_norm : vecNormSq φ_ext = 1 := by
    rw [vecNormSq_star, vecNormSq_multiPauliAct, vecNormSq_star, hτ]
  let α : ((Fin M → Fin 2) × β) → (Fin r_e → Fin 2) → ℂ :=
    fun mb x₂ => ∑ x₁ : Fin k_ext → Fin 2,
      ψ_int spF.1 (mb, es.symm (x₁, x₂)) * star (φ_ext x₁)
  have hrew : ∀ mb z_e,
      edgeHalfAmp k_ext r_e σ ψ_int τ_ext F mb z_e =
        star (multiPauliAct spOut.2 (fun x₂ => star (α mb x₂)) z_e) := by
    intro mb z_e
    rw [← sum_mul_multiPauliKernel_eq_star_act]
    unfold edgeHalfAmp
    change (∑ x : Fin k_out → Fin 2,
        ψ_int spF.1 (mb, x) *
          multiPauliAct spOut.1 (fun z₁ => star (τ_ext z₁)) (es x).1 *
          multiPauliKernel spOut.2 (es x).2 z_e) = _
    rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    unfold α φ_ext
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => by rw [star_star]
  simp_rw [hrew]
  have hmb : ∀ mb : (Fin M → Fin 2) × β,
      (∑ z_e : Fin r_e → Fin 2,
        ‖star (multiPauliAct spOut.2 (fun x₂ => star (α mb x₂)) z_e)‖ ^ 2) ≤
      ∑ x : Fin k_out → Fin 2, ‖ψ_int spF.1 (mb, x)‖ ^ 2 := by
    intro mb
    have hunit : (∑ z_e : Fin r_e → Fin 2,
          ‖star (multiPauliAct spOut.2 (fun x₂ => star (α mb x₂)) z_e)‖ ^ 2) =
        ∑ x₂ : Fin r_e → Fin 2, ‖α mb x₂‖ ^ 2 := by
      change vecNormSq (fun z_e => star (multiPauliAct spOut.2 (fun x₂ => star (α mb x₂)) z_e)) =
        vecNormSq (α mb)
      rw [vecNormSq_star, vecNormSq_multiPauliAct, vecNormSq_star]
    rw [hunit]
    calc (∑ x₂ : Fin r_e → Fin 2, ‖α mb x₂‖ ^ 2)
        ≤ ∑ x₂ : Fin r_e → Fin 2, ∑ x₁ : Fin k_ext → Fin 2,
            ‖ψ_int spF.1 (mb, es.symm (x₁, x₂))‖ ^ 2 := by
          refine Finset.sum_le_sum fun x₂ _ => ?_
          have hcs := norm_vecInner_sq_le φ_ext (fun x₁ => ψ_int spF.1 (mb, es.symm (x₁, x₂)))
          rw [hφ_norm, one_mul] at hcs
          have heq : α mb x₂ = vecInner φ_ext (fun x₁ => ψ_int spF.1 (mb, es.symm (x₁, x₂))) := by
            unfold α; rw [vecInner_apply]
            exact Finset.sum_congr rfl fun x₁ _ => mul_comm _ _
          rw [heq]; exact hcs
      _ = ∑ x : Fin k_out → Fin 2, ‖ψ_int spF.1 (mb, x)‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact (Fintype.sum_prod_type (fun p : (Fin k_ext → Fin 2) × (Fin r_e → Fin 2) =>
            ‖ψ_int spF.1 (mb, es.symm p)‖ ^ 2)).symm.trans
            (Equiv.sum_comp es.symm (fun x => ‖ψ_int spF.1 (mb, x)‖ ^ 2))
  calc (∑ mb, ∑ z_e, ‖star (multiPauliAct spOut.2 (fun x₂ => star (α mb x₂)) z_e)‖ ^ 2)
      ≤ ∑ mb : (Fin M → Fin 2) × β, ∑ x : Fin k_out → Fin 2, ‖ψ_int spF.1 (mb, x)‖ ^ 2 :=
        Finset.sum_le_sum fun mb _ => hmb mb
    _ = vecNormSq (ψ_int spF.1) :=
        (Fintype.sum_prod_type (fun p : ((Fin M → Fin 2) × β) × (Fin k_out → Fin 2) =>
          ‖ψ_int spF.1 p‖ ^ 2)).symm
    _ = 1 := hψ spF.1

theorem edgeHalfAmp_zero {s_int k_out M : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (k_ext r_e : ℕ) (σ : Fin k_ext ⊕ Fin r_e ≃ Fin k_out) (b₀ : β)
    {ψ_int : (Fin s_int → Fin 4) → (((Fin M → Fin 2) × β) × (Fin k_out → Fin 2)) → ℂ}
    {τ_ext : (Fin k_ext → Fin 2) → ℂ} (hτ : vecNormSq τ_ext = 1)
    (msg : (Fin r_e → Fin 2) → ℂ)
    (hψ₀ : ∀ mb x, ψ_int 0 (mb, x) =
      (if mb.1 = 0 ∧ mb.2 = b₀ then 1 else 0) *
        τ_ext (splitEquivFun k_ext r_e σ (Fin 2) x).1 *
        msg (splitEquivFun k_ext r_e σ (Fin 2) x).2)
    (mb : (Fin M → Fin 2) × β) (z_e : Fin r_e → Fin 2) :
    edgeHalfAmp k_ext r_e σ ψ_int τ_ext 0 mb z_e =
      if mb.1 = 0 ∧ mb.2 = b₀ then msg z_e else 0 := by
  unfold edgeHalfAmp
  have hsp1 : (splitFinAdd s_int k_out (Fin 4) 0).1 = 0 := rfl
  have hsp21 : (splitEquivFun k_ext r_e σ (Fin 4) (splitFinAdd s_int k_out (Fin 4) 0).2).1 = 0 :=
    rfl
  have hsp22 : (splitEquivFun k_ext r_e σ (Fin 4) (splitFinAdd s_int k_out (Fin 4) 0).2).2 = 0 :=
    rfl
  dsimp only
  rw [hsp1, hsp21, hsp22]
  simp_rw [multiPauliAct_zero, hψ₀]
  let es := splitEquivFun k_ext r_e σ (Fin 2)
  rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type]
  have hes : ∀ p : (Fin k_ext → Fin 2) × (Fin r_e → Fin 2),
      splitEquivFun k_ext r_e σ (Fin 2) (es.symm p) = p := es.apply_symm_apply
  simp_rw [hes]
  have hker0 : ∀ x₂ : Fin r_e → Fin 2,
      multiPauliKernel 0 x₂ z_e = if x₂ = z_e then 1 else 0 := by
    intro x₂
    unfold multiPauliKernel
    simp only [Pi.zero_apply]
    simp_rw [pauliEntry_zero]
    by_cases hx : x₂ = z_e
    · subst hx; simp
    · simp only [hx, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  simp_rw [hker0]
  split_ifs with hmb
  · rw [Finset.sum_comm, Finset.sum_eq_single z_e]
    · simp only [↓reduceIte, one_mul, mul_one]
      have hnorm : (∑ x₁ : Fin k_ext → Fin 2, τ_ext x₁ * msg z_e * star (τ_ext x₁)) =
          msg z_e * vecInner τ_ext τ_ext := by
        rw [vecInner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ => by ring
      rw [hnorm, vecInner_self_eq_vecNormSq, hτ, Complex.ofReal_one, mul_one]
    · intro x₂ _ hne
      refine Finset.sum_eq_zero fun x₁ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp

theorem edgeBellFiber_zero
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v)
    (mb_u : (Fin M_u → Fin 2) × β_u) (mb_v : (Fin M_v → Fin 2) × β_v) :
    edgeBellFiber E 0 0 mb_u mb_v =
      if (mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u) ∧ (mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v) then
        (invSqrt2C ^ E.r_e) *
          (((1 / 2 : ℂ) ^ s_int_u) * (invSqrt2C ^ k_out_u)) *
          (((1 / 2 : ℂ) ^ s_int_v) * (invSqrt2C ^ k_out_v))
      else 0 := by
  rw [edgeBellFiber_eq]
  simp_rw [edgeHalfAmp_zero E.k_ext_u E.r_e E.σ_u E.b₀_u E.hτ_ext_u
      (fun z => star (E.τ_edge z)) E.hψ_u_zero mb_u,
    edgeHalfAmp_zero E.k_ext_v E.r_e E.σ_v E.b₀_v E.hτ_ext_v E.τ_edge E.hψ_v_zero mb_v]
  by_cases hu : mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u <;> by_cases hv : mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v
  · simp only [hu, hv, and_self, ↓reduceIte]
    have hmsg : (∑ z_e : Fin E.r_e → Fin 2, star (E.τ_edge z_e) * E.τ_edge z_e) = 1 := by
      rw [← vecInner_apply, vecInner_self_eq_vecNormSq, E.hτ_edge, Complex.ofReal_one]
    rw [hmsg, mul_one]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

theorem edgeBellWeight_zero
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v) :
    edgeBellWeight E 0 0 =
      ((1 / 4 : ℝ) ^ (s_int_u + s_int_v)) * ((1 / 2 : ℝ) ^ (k_out_u + k_out_v + E.r_e)) := by
  unfold edgeBellWeight
  simp_rw [edgeBellFiber_zero]
  rw [Finset.sum_eq_single ((0 : Fin M_u → Fin 2), E.b₀_u)]
  · rw [Finset.sum_eq_single ((0 : Fin M_v → Fin 2), E.b₀_v)]
    · simp only [and_self, ↓reduceIte, norm_mul, mul_pow, norm_half_pow_sq, norm_invSqrt2C_pow_sq]
      rw [pow_add, pow_add, pow_add]
      ring
    · intro mb_v _ hne
      have hnot : ¬(mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v) := by
        rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
      split_ifs with h
      · exact absurd h.2 hnot
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro mb_u _ hne
    have hnot : ¬(mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u) := by
      rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
    refine Finset.sum_eq_zero fun mb_v _ => ?_
    split_ifs with h
    · exact absurd h.1 hnot
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem edgeBellWeight_le_zero
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v)
    (F_u : Fin (s_int_u + k_out_u) → Fin 4) (F_v : Fin (s_int_v + k_out_v) → Fin 4) :
    edgeBellWeight E F_u F_v ≤ edgeBellWeight E 0 0 := by
  rw [edgeBellWeight_zero]
  unfold edgeBellWeight
  simp_rw [edgeBellFiber_eq]
  let c : ℂ := (invSqrt2C ^ E.r_e) *
      (((1 / 2 : ℂ) ^ s_int_u) * (invSqrt2C ^ k_out_u)) *
      (((1 / 2 : ℂ) ^ s_int_v) * (invSqrt2C ^ k_out_v))
  have hc_norm : ‖c‖ ^ 2 =
      ((1 / 4 : ℝ) ^ (s_int_u + s_int_v)) * ((1 / 2 : ℝ) ^ (k_out_u + k_out_v + E.r_e)) := by
    dsimp only [c]
    simp only [norm_mul, mul_pow, norm_half_pow_sq, norm_invSqrt2C_pow_sq]
    rw [pow_add, pow_add, pow_add]
    ring
  let Au := edgeHalfAmp E.k_ext_u E.r_e E.σ_u E.ψ_int_u E.τ_ext_u F_u
  let Av := edgeHalfAmp E.k_ext_v E.r_e E.σ_v E.ψ_int_v E.τ_ext_v F_v
  have hcs_pair : ∀ mb_u mb_v,
      ‖c * ∑ z_e, Au mb_u z_e * Av mb_v z_e‖ ^ 2 ≤
        ‖c‖ ^ 2 * ((∑ z_e, ‖Au mb_u z_e‖ ^ 2) * (∑ z_e, ‖Av mb_v z_e‖ ^ 2)) := by
    intro mb_u mb_v
    rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hcs := norm_vecInner_sq_le (fun z_e => star (Au mb_u z_e)) (Av mb_v)
    rw [vecNormSq_star] at hcs
    have heq : (∑ z_e, Au mb_u z_e * Av mb_v z_e) =
        vecInner (fun z_e => star (Au mb_u z_e)) (Av mb_v) := by
      rw [vecInner_apply]
      exact Finset.sum_congr rfl fun z_e _ => by rw [star_star]
    rw [heq]
    exact hcs
  calc (∑ mb_u, ∑ mb_v, ‖c * ∑ z_e, Au mb_u z_e * Av mb_v z_e‖ ^ 2)
      ≤ ∑ mb_u, ∑ mb_v,
          ‖c‖ ^ 2 * ((∑ z_e, ‖Au mb_u z_e‖ ^ 2) * (∑ z_e, ‖Av mb_v z_e‖ ^ 2)) :=
        Finset.sum_le_sum fun mb_u _ => Finset.sum_le_sum fun mb_v _ => hcs_pair mb_u mb_v
    _ = ‖c‖ ^ 2 * ((∑ mb_u, ∑ z_e, ‖Au mb_u z_e‖ ^ 2) *
          (∑ mb_v, ∑ z_e, ‖Av mb_v z_e‖ ^ 2)) := by
        have hprod : (∑ mb_u, ∑ z_e, ‖Au mb_u z_e‖ ^ 2) *
            (∑ mb_v, ∑ z_e, ‖Av mb_v z_e‖ ^ 2) =
            ∑ mb_u, ∑ mb_v, (∑ z_e, ‖Au mb_u z_e‖ ^ 2) * (∑ z_e, ‖Av mb_v z_e‖ ^ 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        rw [hprod, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ‖c‖ ^ 2 * (1 * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact mul_le_mul
          (sum_edgeHalfAmp_normSq_le_one E.k_ext_u E.r_e E.σ_u E.hψ_u_norm E.hτ_ext_u F_u)
          (sum_edgeHalfAmp_normSq_le_one E.k_ext_v E.r_e E.σ_v E.hψ_v_norm E.hτ_ext_v F_v)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by norm_num)
    _ = ((1 / 4 : ℝ) ^ (s_int_u + s_int_v)) * ((1 / 2 : ℝ) ^ (k_out_u + k_out_v + E.r_e)) := by
        rw [mul_one, mul_one, hc_norm]

theorem edgeBellFiber_right_zero
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v)
    (F_u : Fin (s_int_u + k_out_u) → Fin 4)
    (mb_u : (Fin M_u → Fin 2) × β_u) (mb_v : (Fin M_v → Fin 2) × β_v) :
    edgeBellFiber E F_u 0 mb_u mb_v =
      if mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v then
        (invSqrt2C ^ E.r_e) * (((1 / 2 : ℂ) ^ s_int_v) * (invSqrt2C ^ k_out_v)) *
          vertexBellFiber E.toVertexU F_u mb_u
      else 0 := by
  rw [edgeBellFiber_eq]
  simp_rw [edgeHalfAmp_zero E.k_ext_v E.r_e E.σ_v E.b₀_v E.hτ_ext_v E.τ_edge E.hψ_v_zero mb_v]
  split_ifs with hv
  · rw [vertexBellFiber_eq]
    have hproj_u : E.toVertexU.ψ_int = E.ψ_int_u ∧
        E.toVertexU.τ_out = (fun x => E.τ_ext_u (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).1 *
          star (E.τ_edge (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).2)) := ⟨rfl, rfl⟩
    rw [hproj_u.1, hproj_u.2]
    have hact_u : ∀ x : Fin k_out_u → Fin 2,
        multiPauliAct (splitFinAdd s_int_u k_out_u (Fin 4) F_u).2
          (fun z => star (E.τ_ext_u (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) z).1 *
            star (E.τ_edge (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) z).2))) x =
        ∑ z_e : Fin E.r_e → Fin 2,
          E.τ_edge z_e *
            multiPauliAct
              (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 4)
                (splitFinAdd s_int_u k_out_u (Fin 4) F_u).2).1
              (fun z₁ => star (E.τ_ext_u z₁))
              (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).1 *
            multiPauliKernel
              (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 4)
                (splitFinAdd s_int_u k_out_u (Fin 4) F_u).2).2
              (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).2 z_e := by
      intro x
      unfold multiPauliAct
      simp_rw [multiPauliKernel_split E.k_ext_u E.r_e E.σ_u
        (splitFinAdd s_int_u k_out_u (Fin 4) F_u).2 x]
      let es := splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2)
      rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type]
      have hes : ∀ p : (Fin E.k_ext_u → Fin 2) × (Fin E.r_e → Fin 2),
          splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) (es.symm p) = p := es.apply_symm_apply
      simp_rw [hes]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z_e _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => by rw [star_mul', star_star]; ring
    simp_rw [hact_u]
    unfold edgeHalfAmp
    dsimp only
    have hsum_swap :
        (∑ x : Fin k_out_u → Fin 2, E.ψ_int_u (splitFinAdd s_int_u k_out_u (Fin 4) F_u).1 (mb_u, x) *
          ∑ z_e : Fin E.r_e → Fin 2,
            E.τ_edge z_e *
              multiPauliAct
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 4)
                  (splitFinAdd s_int_u k_out_u (Fin 4) F_u).2).1
                (fun z₁ => star (E.τ_ext_u z₁))
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).1 *
              multiPauliKernel
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 4)
                  (splitFinAdd s_int_u k_out_u (Fin 4) F_u).2).2
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).2 z_e) =
        ∑ z_e : Fin E.r_e → Fin 2,
          (∑ x : Fin k_out_u → Fin 2,
            E.ψ_int_u (splitFinAdd s_int_u k_out_u (Fin 4) F_u).1 (mb_u, x) *
              multiPauliAct
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 4)
                  (splitFinAdd s_int_u k_out_u (Fin 4) F_u).2).1
                (fun z₁ => star (E.τ_ext_u z₁))
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).1 *
              multiPauliKernel
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 4)
                  (splitFinAdd s_int_u k_out_u (Fin 4) F_u).2).2
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).2 z_e) * E.τ_edge z_e := by
      calc _ = ∑ x, ∑ z_e,
            (E.ψ_int_u (splitFinAdd s_int_u k_out_u (Fin 4) F_u).1 (mb_u, x) *
              multiPauliAct
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 4)
                  (splitFinAdd s_int_u k_out_u (Fin 4) F_u).2).1
                (fun z₁ => star (E.τ_ext_u z₁))
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).1 *
              multiPauliKernel
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 4)
                  (splitFinAdd s_int_u k_out_u (Fin 4) F_u).2).2
                (splitEquivFun E.k_ext_u E.r_e E.σ_u (Fin 2) x).2 z_e) * E.τ_edge z_e := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z_e _ => by ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z_e _ => (Finset.sum_mul _ _ _).symm
    rw [hsum_swap]
    ring
  · simp

theorem edgeBellFiber_left_zero
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v)
    (F_v : Fin (s_int_v + k_out_v) → Fin 4)
    (mb_u : (Fin M_u → Fin 2) × β_u) (mb_v : (Fin M_v → Fin 2) × β_v) :
    edgeBellFiber E 0 F_v mb_u mb_v =
      if mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u then
        (invSqrt2C ^ E.r_e) * (((1 / 2 : ℂ) ^ s_int_u) * (invSqrt2C ^ k_out_u)) *
          vertexBellFiber E.toVertexV F_v mb_v
      else 0 := by
  rw [edgeBellFiber_eq]
  simp_rw [edgeHalfAmp_zero E.k_ext_u E.r_e E.σ_u E.b₀_u E.hτ_ext_u
      (fun z => star (E.τ_edge z)) E.hψ_u_zero mb_u]
  split_ifs with hu
  · rw [vertexBellFiber_eq]
    have hproj_v : E.toVertexV.ψ_int = E.ψ_int_v ∧
        E.toVertexV.τ_out = (fun x => E.τ_ext_v (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).1 *
          E.τ_edge (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).2) := ⟨rfl, rfl⟩
    rw [hproj_v.1, hproj_v.2]
    have hact_v : ∀ x : Fin k_out_v → Fin 2,
        multiPauliAct (splitFinAdd s_int_v k_out_v (Fin 4) F_v).2
          (fun z => star (E.τ_ext_v (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) z).1 *
            E.τ_edge (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) z).2)) x =
        ∑ z_e : Fin E.r_e → Fin 2,
          star (E.τ_edge z_e) *
            multiPauliAct
              (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 4)
                (splitFinAdd s_int_v k_out_v (Fin 4) F_v).2).1
              (fun z₁ => star (E.τ_ext_v z₁))
              (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).1 *
            multiPauliKernel
              (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 4)
                (splitFinAdd s_int_v k_out_v (Fin 4) F_v).2).2
              (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).2 z_e := by
      intro x
      unfold multiPauliAct
      simp_rw [multiPauliKernel_split E.k_ext_v E.r_e E.σ_v
        (splitFinAdd s_int_v k_out_v (Fin 4) F_v).2 x]
      let es := splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2)
      rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type]
      have hes : ∀ p : (Fin E.k_ext_v → Fin 2) × (Fin E.r_e → Fin 2),
          splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) (es.symm p) = p := es.apply_symm_apply
      simp_rw [hes]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z_e _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => by rw [star_mul']; ring
    simp_rw [hact_v]
    unfold edgeHalfAmp
    dsimp only
    have hsum_swap :
        (∑ x : Fin k_out_v → Fin 2, E.ψ_int_v (splitFinAdd s_int_v k_out_v (Fin 4) F_v).1 (mb_v, x) *
          ∑ z_e : Fin E.r_e → Fin 2,
            star (E.τ_edge z_e) *
              multiPauliAct
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 4)
                  (splitFinAdd s_int_v k_out_v (Fin 4) F_v).2).1
                (fun z₁ => star (E.τ_ext_v z₁))
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).1 *
              multiPauliKernel
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 4)
                  (splitFinAdd s_int_v k_out_v (Fin 4) F_v).2).2
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).2 z_e) =
        ∑ z_e : Fin E.r_e → Fin 2,
          star (E.τ_edge z_e) *
          (∑ x : Fin k_out_v → Fin 2,
            E.ψ_int_v (splitFinAdd s_int_v k_out_v (Fin 4) F_v).1 (mb_v, x) *
              multiPauliAct
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 4)
                  (splitFinAdd s_int_v k_out_v (Fin 4) F_v).2).1
                (fun z₁ => star (E.τ_ext_v z₁))
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).1 *
              multiPauliKernel
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 4)
                  (splitFinAdd s_int_v k_out_v (Fin 4) F_v).2).2
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).2 z_e) := by
      calc _ = ∑ x, ∑ z_e,
            star (E.τ_edge z_e) *
            (E.ψ_int_v (splitFinAdd s_int_v k_out_v (Fin 4) F_v).1 (mb_v, x) *
              multiPauliAct
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 4)
                  (splitFinAdd s_int_v k_out_v (Fin 4) F_v).2).1
                (fun z₁ => star (E.τ_ext_v z₁))
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).1 *
              multiPauliKernel
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 4)
                  (splitFinAdd s_int_v k_out_v (Fin 4) F_v).2).2
                (splitEquivFun E.k_ext_v E.r_e E.σ_v (Fin 2) x).2 z_e) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z_e _ => by ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z_e _ => (Finset.mul_sum _ _ _).symm
    rw [hsum_swap]
    ring
  · simp

theorem sum_edgeBellWeight_right_zero
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v) :
    (∑ F_u : Fin (s_int_u + k_out_u) → Fin 4, edgeBellWeight E F_u 0) =
      ((1 / 4 : ℝ) ^ s_int_v) * ((1 / 2 : ℝ) ^ (k_out_v + E.r_e)) := by
  have h1 : ∀ F_u, edgeBellWeight E F_u 0 =
      (((1 / 4 : ℝ) ^ s_int_v) * ((1 / 2 : ℝ) ^ (k_out_v + E.r_e))) *
        vertexBellWeight E.toVertexU F_u := by
    intro F_u
    unfold edgeBellWeight vertexBellWeight
    simp_rw [edgeBellFiber_right_zero]
    rw [Finset.sum_comm, Finset.sum_eq_single ((0 : Fin M_v → Fin 2), E.b₀_v)]
    · simp only [and_self, ↓reduceIte, norm_mul, mul_pow, norm_half_pow_sq, norm_invSqrt2C_pow_sq,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun mb_u _ => by rw [pow_add]; ring
    · intro mb_v _ hne
      have hnot : ¬(mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v) := by
        rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
      refine Finset.sum_eq_zero fun mb_u _ => ?_
      split_ifs; simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, ← Finset.mul_sum, sum_vertexBellWeight_eq_one, mul_one]

theorem sum_edgeBellWeight_left_zero
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v) :
    (∑ F_v : Fin (s_int_v + k_out_v) → Fin 4, edgeBellWeight E 0 F_v) =
      ((1 / 4 : ℝ) ^ s_int_u) * ((1 / 2 : ℝ) ^ (k_out_u + E.r_e)) := by
  have h1 : ∀ F_v, edgeBellWeight E 0 F_v =
      (((1 / 4 : ℝ) ^ s_int_u) * ((1 / 2 : ℝ) ^ (k_out_u + E.r_e))) *
        vertexBellWeight E.toVertexV F_v := by
    intro F_v
    unfold edgeBellWeight vertexBellWeight
    simp_rw [edgeBellFiber_left_zero]
    rw [Finset.sum_eq_single ((0 : Fin M_u → Fin 2), E.b₀_u)]
    · simp only [and_self, ↓reduceIte, norm_mul, mul_pow, norm_half_pow_sq, norm_invSqrt2C_pow_sq,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun mb_v _ => by rw [pow_add]; ring
    · intro mb_u _ hne
      have hnot : ¬(mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u) := by
        rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
      refine Finset.sum_eq_zero fun mb_v _ => ?_
      split_ifs; simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, ← Finset.mul_sum, sum_vertexBellWeight_eq_one, mul_one]

/-- **Two-Vertex Edge Universal Bell-Diagonal Rayleigh Bound.**
For any nowhere-vanishing Bell-diagonal operators `lam_u`, `lam_v` (`lam_u 0 = 1`, `lam_v 0 = 1`,
`M_u = M_v = 0`) and any local 2-vertex edge contraction `0 ≤ h_e ≤ 1` annihilating
`(L_u ⊗ L_v) *ᵥ edgePreimageVec E`,
`⟨ψ_{vac,u} ⊗ ψ_{vac,v}, h_e (ψ_{vac,u} ⊗ ψ_{vac,v})⟩ ≤ p_u + p_v - p_u p_v`
where `p_u = S_u / (1 + S_u)` and `p_v = S_v / (1 + S_v)`. -/
theorem edge_bell_diagonal_rayleigh_le
    {s_int_u k_out_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    (E : EdgePreimageData s_int_u k_out_u 0 β_u s_int_v k_out_v 0 β_v)
    {lam_u : (Fin (s_int_u + k_out_u) → Fin 4) → ℂ} (hlam_u : lam_u 0 = 1)
    {lam_v : (Fin (s_int_v + k_out_v) → Fin 4) → ℂ} (hlam_v : lam_v 0 = 1)
    {h_e : Matrix (VertexCfg s_int_u k_out_u 0 β_u × VertexCfg s_int_v k_out_v 0 β_v)
                  (VertexCfg s_int_u k_out_u 0 β_u × VertexCfg s_int_v k_out_v 0 β_v) ℂ}
    (hh : h_e.PosSemidef) (h1h : (1 - h_e).PosSemidef)
    (hker : h_e *ᵥ (deformPairOp (deformVertexOp (M := 0) (β := β_u) lam_u 1)
                                 (deformVertexOp (M := 0) (β := β_v) lam_v 1) *ᵥ
      edgePreimageVec E) = 0) :
    let S_u : ℝ := ∑ F ∈ Finset.univ.erase (0 : Fin (s_int_u + k_out_u) → Fin 4), ‖lam_u F‖ ^ 2
    let S_v : ℝ := ∑ F ∈ Finset.univ.erase (0 : Fin (s_int_v + k_out_v) → Fin 4), ‖lam_v F‖ ^ 2
    let p_u : ℝ := S_u / (1 + S_u)
    let p_v : ℝ := S_v / (1 + S_v)
    0 ≤ (vecInner (edgeVacVec E.b₀_u E.b₀_v) (h_e *ᵥ edgeVacVec E.b₀_u E.b₀_v)).re ∧
      (vecInner (edgeVacVec E.b₀_u E.b₀_v) (h_e *ᵥ edgeVacVec E.b₀_u E.b₀_v)).re ≤
        p_u + p_v - p_u * p_v := by
  intro S_u S_v p_u p_v
  let χ := deformPairOp (deformVertexOp (M := 0) (β := β_u) lam_u 1)
                        (deformVertexOp (M := 0) (β := β_v) lam_v 1) *ᵥ edgePreimageVec E
  let A₀ : ℝ := edgeBellWeight E 0 0
  have hA₀_pos : 0 < A₀ := by
    change 0 < edgeBellWeight E 0 0; rw [edgeBellWeight_zero]; positivity
  let idx0 : (Fin (s_int_u + k_out_u) → Fin 4) × (Fin (s_int_v + k_out_v) → Fin 4) := (0, 0)
  let B : ℝ := ∑ P ∈ Finset.univ.erase idx0,
      ‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2 * edgeBellWeight E P.1 P.2
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => by
    unfold edgeBellWeight; positivity
  have hχ_norm : vecNormSq χ = A₀ + B := by
    rw [← sum_doubleBell_fiber_normSq χ]
    have hfib : ∀ F_u F_v,
        (∑ mb_u : (Fin 0 → Fin 2) × β_u, ∑ mb_v : (Fin 0 → Fin 2) × β_v,
          ‖∑ w_u, ∑ w_v, star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
            χ ((w_u, mb_u), (w_v, mb_v))‖ ^ 2) =
        ‖lam_u F_u‖ ^ 2 * ‖lam_v F_v‖ ^ 2 * edgeBellWeight E F_u F_v := by
      intro F_u F_v
      unfold edgeBellWeight edgeBellFiber
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mb_u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mb_v _ => ?_
      rw [doubleBellFiber_deformPairOp_mulVec]
      have hfm : friendlyMeasWeight 1 mb_u.1 * friendlyMeasWeight 1 mb_v.1 = 1 := by
        simp [friendlyMeasWeight]
      rw [hfm, Complex.ofReal_one, one_mul, norm_mul, norm_mul, mul_pow, mul_pow]
    simp_rw [hfib]
    rw [← Fintype.sum_prod_type (fun P : (Fin (s_int_u + k_out_u) → Fin 4) ×
      (Fin (s_int_v + k_out_v) → Fin 4) =>
        ‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2 * edgeBellWeight E P.1 P.2)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
    simp [idx0, hlam_u, hlam_v, A₀, B]
  have hχ_pos : 0 < vecNormSq χ := by linarith
  have hover : ‖vecInner χ (edgeVacVec E.b₀_u E.b₀_v)‖ ^ 2 = A₀ := by
    rw [← vecInner_conj_symm, norm_star]
    have hval : vecInner (edgeVacVec E.b₀_u E.b₀_v) χ =
        (invSqrt2C ^ E.r_e) *
          (((1 / 2 : ℂ) ^ s_int_u) * (invSqrt2C ^ k_out_u)) *
          (((1 / 2 : ℂ) ^ s_int_v) * (invSqrt2C ^ k_out_v)) := by
      rw [vecInner_apply, Fintype.sum_prod_type]
      have hprod_uv : (∑ cu : VertexCfg s_int_u k_out_u 0 β_u,
            ∑ cv : VertexCfg s_int_v k_out_v 0 β_v,
              star (edgeVacVec E.b₀_u E.b₀_v (cu, cv)) * χ (cu, cv)) =
          ∑ w_u, ∑ mb_u : (Fin 0 → Fin 2) × β_u,
            ∑ w_v, ∑ mb_v : (Fin 0 → Fin 2) × β_v,
              star ((if mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u then multiBellVec 0 w_u else 0) *
                (if mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v then multiBellVec 0 w_v else 0)) *
              χ ((w_u, mb_u), (w_v, mb_v)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w_u _ => Finset.sum_congr rfl fun mb_u _ => ?_
        rw [Fintype.sum_prod_type]
        rfl
      rw [hprod_uv]
      have hswap : (∑ w_u, ∑ mb_u : (Fin 0 → Fin 2) × β_u,
            ∑ w_v, ∑ mb_v : (Fin 0 → Fin 2) × β_v,
              star ((if mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u then multiBellVec 0 w_u else 0) *
                (if mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v then multiBellVec 0 w_v else 0)) *
              χ ((w_u, mb_u), (w_v, mb_v))) =
          ∑ mb_u : (Fin 0 → Fin 2) × β_u, ∑ mb_v : (Fin 0 → Fin 2) × β_v,
            ∑ w_u, ∑ w_v,
              star ((if mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u then multiBellVec 0 w_u else 0) *
                (if mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v then multiBellVec 0 w_v else 0)) *
              χ ((w_u, mb_u), (w_v, mb_v)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun mb_u _ => ?_
        calc _ = ∑ w_u, ∑ mb_v, ∑ w_v, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap, Finset.sum_eq_single ((0 : Fin 0 → Fin 2), E.b₀_u)]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ((0 : Fin 0 → Fin 2), E.b₀_v)]
        · simp only [and_self, ↓reduceIte]
          have hord : (∑ w_u, ∑ w_v,
                star (multiBellVec 0 w_u * multiBellVec 0 w_v) *
                  χ ((w_u, (0, E.b₀_u)), (w_v, (0, E.b₀_v)))) =
              ∑ w_u, ∑ w_v,
                star (multiBellVec 0 w_u) * star (multiBellVec 0 w_v) *
                  χ ((w_u, (0, E.b₀_u)), (w_v, (0, E.b₀_v))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              rw [star_mul']
          rw [hord, doubleBellFiber_deformPairOp_mulVec]
          have hfm : friendlyMeasWeight 1 (0 : Fin 0 → Fin 2) = 1 := by simp [friendlyMeasWeight]
          rw [hfm, mul_one, Complex.ofReal_one, one_mul, hlam_u, hlam_v, mul_one, one_mul]
          change edgeBellFiber E 0 0 (0, E.b₀_u) (0, E.b₀_v) = _
          rw [edgeBellFiber_zero]
          simp
        · intro mb_v _ hne
          have hnot : ¬(mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v) := by
            rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          split_ifs; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro mb_u _ hne
        have hnot : ¬(mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u) := by
          rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun w_u _ =>
          Finset.sum_eq_zero fun _ _ => ?_
        have h0 : (if mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u then multiBellVec 0 w_u else 0) = 0 := by
          split_ifs; rfl
        rw [h0, zero_mul, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval]
    simp only [norm_mul, mul_pow, norm_half_pow_sq, norm_invSqrt2C_pow_sq]
    dsimp only [A₀]
    rw [edgeBellWeight_zero, pow_add, pow_add, pow_add]
    ring
  obtain ⟨h0, hray⟩ := rayleigh_le_one_sub_overlap_of_mem_ker hh h1h
    (vecNormSq_edgeVacVec E.b₀_u E.b₀_v) hχ_pos hker
  refine ⟨h0, ?_⟩
  rw [hover, hχ_norm] at hray
  let R : ℝ := S_u + S_v + S_u * S_v
  have hSu0 : 0 ≤ S_u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSv0 : 0 ≤ S_v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR0 : 0 ≤ R := by positivity
  have hBR : B ≤ R * A₀ := by
    have hprod_sum : (∑ P ∈ Finset.univ.erase idx0, ‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2) = R := by
      have htot : (∑ P : (Fin (s_int_u + k_out_u) → Fin 4) ×
            (Fin (s_int_v + k_out_v) → Fin 4), ‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2) =
          (1 + S_u) * (1 + S_v) := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        have hu1 : (∑ F_u, ‖lam_u F_u‖ ^ 2) = 1 + S_u := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (s_int_u + k_out_u) → Fin 4))]
          simp [hlam_u, S_u]
        have hv1 : (∑ F_v, ‖lam_v F_v‖ ^ 2) = 1 + S_v := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (s_int_v + k_out_v) → Fin 4))]
          simp [hlam_v, S_v]
        rw [hu1, hv1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)] at htot
      have h00 : ‖lam_u idx0.1‖ ^ 2 * ‖lam_v idx0.2‖ ^ 2 = 1 := by
        simp [idx0, hlam_u, hlam_v]
      rw [h00] at htot
      dsimp only [R]
      linarith
    calc B ≤ ∑ P ∈ Finset.univ.erase idx0, (‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2) * A₀ :=
          Finset.sum_le_sum fun P _ =>
            mul_le_mul_of_nonneg_left (edgeBellWeight_le_zero E P.1 P.2) (by positivity)
      _ = R * A₀ := by rw [← Finset.sum_mul, hprod_sum]
  have h1 := (one_sub_div_add_le hA₀_pos hB0 hR0 hBR).1
  have hident : R / (1 + R) = p_u + p_v - p_u * p_v := by
    dsimp only [R, p_u, p_v]
    have h1u : 0 < 1 + S_u := by linarith
    have h1v : 0 < 1 + S_v := by linarith
    have h1R : 1 + (S_u + S_v + S_u * S_v) = (1 + S_u) * (1 + S_v) := by ring
    rw [h1R]
    field_simp [ne_of_gt h1u, ne_of_gt h1v]
    ring
  rw [hident] at h1
  exact hray.trans h1

/-- **Two-Vertex Edge Isotropic `BNZ26` + Friendly Postselection Exponential Decay.**
For `s_u, s_v ≥ 1`, `k_min ≤ k_out_u`, `k_min ≤ k_out_v`, and `M_u, M_v ≤ M_max`, the local
Bell-vacuum edge energy satisfies
`⟨ψ_{vac,u} ⊗ ψ_{vac,v}, h_e (ψ_{vac,u} ⊗ ψ_{vac,v})⟩ ≤ (1 / 2)^k_min * (η⁻¹)^(2 M_max) * (2 δ² + (16 / 9) δ⁴)`. -/
theorem edge_bnz_isotropic_rayleigh_le
    {s_int_u k_out_u M_u : ℕ} {β_u : Type} [Fintype β_u] [DecidableEq β_u]
    {s_int_v k_out_v M_v : ℕ} {β_v : Type} [Fintype β_v] [DecidableEq β_v]
    {k_min M_max : ℕ}
    (hs_u : 1 ≤ s_int_u + k_out_u) (hs_v : 1 ≤ s_int_v + k_out_v)
    (hk_u : k_min ≤ k_out_u) (hk_v : k_min ≤ k_out_v)
    (hM_u : M_u ≤ M_max) (hM_v : M_v ≤ M_max)
    (E : EdgePreimageData s_int_u k_out_u M_u β_u s_int_v k_out_v M_v β_v)
    {δ η : ℝ} (hη : (M_max = 0 ∧ η = 1) ∨ (0 < η ∧ η ≤ 1))
    {h_e : Matrix (VertexCfg s_int_u k_out_u M_u β_u × VertexCfg s_int_v k_out_v M_v β_v)
                  (VertexCfg s_int_u k_out_u M_u β_u × VertexCfg s_int_v k_out_v M_v β_v) ℂ}
    (hh : h_e.PosSemidef) (h1h : (1 - h_e).PosSemidef)
    (hker : h_e *ᵥ (deformPairOp
        (deformVertexOp (M := M_u) (β := β_u) (bnzIsotropicLam (s_int_u + k_out_u) δ) η)
        (deformVertexOp (M := M_v) (β := β_v) (bnzIsotropicLam (s_int_v + k_out_v) δ) η) *ᵥ
      edgePreimageVec E) = 0) :
    0 ≤ (vecInner (edgeVacVec E.b₀_u E.b₀_v) (h_e *ᵥ edgeVacVec E.b₀_u E.b₀_v)).re ∧
      (vecInner (edgeVacVec E.b₀_u E.b₀_v) (h_e *ᵥ edgeVacVec E.b₀_u E.b₀_v)).re ≤
        ((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) * (2 * δ ^ 2 + (16 / 9 : ℝ) * δ ^ 4) := by
  let s_u := s_int_u + k_out_u
  let s_v := s_int_v + k_out_v
  have h4u_ge : (4 : ℝ) ≤ (4 : ℝ) ^ s_u := by
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (4 : ℝ) ^ s_u := pow_le_pow_right₀ (by norm_num) hs_u
  have h4v_ge : (4 : ℝ) ≤ (4 : ℝ) ^ s_v := by
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (4 : ℝ) ^ s_v := pow_le_pow_right₀ (by norm_num) hs_v
  have h4u_pos : (0 : ℝ) < (4 : ℝ) ^ s_u - 1 := by linarith
  have h4v_pos : (0 : ℝ) < (4 : ℝ) ^ s_v - 1 := by linarith
  have hη_pos : 0 < η := by rcases hη with ⟨_, rfl⟩ | ⟨h0, _⟩ <;> linarith
  have hη_le1 : η ≤ 1 := by rcases hη with ⟨_, rfl⟩ | ⟨_, h1⟩ <;> linarith
  have hη_inv_ge1 : 1 ≤ η⁻¹ := one_le_inv₀ hη_pos |>.mpr hη_le1
  have hη_wu : M_u = 0 ∨ (0 ≤ η ∧ η ≤ 1) := by
    rcases hη with ⟨hM, _⟩ | ⟨h0, h1⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨le_of_lt h0, h1⟩
  have hη_wv : M_v = 0 ∨ (0 ≤ η ∧ η ≤ 1) := by
    rcases hη with ⟨hM, _⟩ | ⟨h0, h1⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨le_of_lt h0, h1⟩
  have hη_wu0 : M_u = 0 ∨ 0 ≤ η := hη_wu.imp id And.left
  have hη_wv0 : M_v = 0 ∨ 0 ≤ η := hη_wv.imp id And.left
  let lam_u := bnzIsotropicLam s_u δ
  let lam_v := bnzIsotropicLam s_v δ
  let χ := deformPairOp (deformVertexOp (M := M_u) (β := β_u) lam_u η)
                        (deformVertexOp (M := M_v) (β := β_v) lam_v η) *ᵥ edgePreimageVec E
  let w₀ : ℝ := edgeBellWeight E 0 0
  have hw₀_eq : w₀ = ((1 / 4 : ℝ) ^ (s_int_u + s_int_v)) *
      ((1 / 2 : ℝ) ^ (k_out_u + k_out_v + E.r_e)) := edgeBellWeight_zero E
  have hw₀_pos : 0 < w₀ := by rw [hw₀_eq]; positivity
  let A₀ : ℝ := (η ^ (M_u + M_v)) * w₀
  have hA₀_pos : 0 < A₀ := mul_pos (pow_pos hη_pos _) hw₀_pos
  let idx0 : (Fin s_u → Fin 4) × (Fin s_v → Fin 4) := (0, 0)
  let termWeight : (Fin s_u → Fin 4) × (Fin s_v → Fin 4) → ℝ := fun P =>
      ∑ mb_u : (Fin M_u → Fin 2) × β_u, ∑ mb_v : (Fin M_v → Fin 2) × β_v,
        (friendlyMeasWeight η mb_u.1 * friendlyMeasWeight η mb_v.1) ^ 2 *
          (‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2) *
          ‖edgeBellFiber E P.1 P.2 mb_u mb_v‖ ^ 2
  let B : ℝ := ∑ P ∈ Finset.univ.erase idx0, termWeight P
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hχ_norm : vecNormSq χ = A₀ + B := by
    rw [← sum_doubleBell_fiber_normSq χ]
    have hfib : ∀ F_u F_v,
        (∑ mb_u : (Fin M_u → Fin 2) × β_u, ∑ mb_v : (Fin M_v → Fin 2) × β_v,
          ‖∑ w_u, ∑ w_v, star (multiBellVec F_u w_u) * star (multiBellVec F_v w_v) *
            χ ((w_u, mb_u), (w_v, mb_v))‖ ^ 2) = termWeight (F_u, F_v) := by
      intro F_u F_v
      refine Finset.sum_congr rfl fun mb_u _ => Finset.sum_congr rfl fun mb_v _ => ?_
      rw [doubleBellFiber_deformPairOp_mulVec, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (friendlyMeasWeight_nonneg hη_wu mb_u.1)
          (friendlyMeasWeight_nonneg hη_wv mb_v.1)), norm_mul]
      change ((friendlyMeasWeight η mb_u.1 * friendlyMeasWeight η mb_v.1) *
        (‖lam_u F_u‖ * ‖lam_v F_v‖) * ‖edgeBellFiber E F_u F_v mb_u mb_v‖) ^ 2 = _
      ring
    simp_rw [hfib]
    rw [← Fintype.sum_prod_type termWeight]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
    congr 1
    dsimp only [termWeight, idx0]
    have hlam0u : ‖lam_u 0‖ ^ 2 = 1 := by simp [lam_u, bnzIsotropicLam]
    have hlam0v : ‖lam_v 0‖ ^ 2 = 1 := by simp [lam_v, bnzIsotropicLam]
    simp_rw [hlam0u, hlam0v, mul_one, edgeBellFiber_zero]
    rw [Finset.sum_eq_single ((0 : Fin M_u → Fin 2), E.b₀_u)]
    · rw [Finset.sum_eq_single ((0 : Fin M_v → Fin 2), E.b₀_v)]
      · simp only [and_self, ↓reduceIte, mul_pow,
          friendlyMeasWeight_zero_sq hη_wu0, friendlyMeasWeight_zero_sq hη_wv0,
          norm_mul, norm_half_pow_sq, norm_invSqrt2C_pow_sq]
        simp only [A₀, hw₀_eq, pow_add]
        ring
      · intro mb_v _ hne
        have hnot : ¬(mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v) := by
          rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
        split_ifs with h
        · exact absurd h.2 hnot
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro mb_u _ hne
      have hnot : ¬(mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u) := by
        rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
      refine Finset.sum_eq_zero fun mb_v _ => ?_
      split_ifs with h
      · exact absurd h.1 hnot
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hχ_pos : 0 < vecNormSq χ := by linarith
  have hover : ‖vecInner χ (edgeVacVec E.b₀_u E.b₀_v)‖ ^ 2 = A₀ := by
    rw [← vecInner_conj_symm, norm_star]
    have hval : vecInner (edgeVacVec E.b₀_u E.b₀_v) χ =
        ((friendlyMeasWeight η (0 : Fin M_u → Fin 2) *
          friendlyMeasWeight η (0 : Fin M_v → Fin 2) : ℝ) : ℂ) *
          ((invSqrt2C ^ E.r_e) *
            (((1 / 2 : ℂ) ^ s_int_u) * (invSqrt2C ^ k_out_u)) *
            (((1 / 2 : ℂ) ^ s_int_v) * (invSqrt2C ^ k_out_v))) := by
      rw [vecInner_apply, Fintype.sum_prod_type]
      have hprod_uv : (∑ cu : VertexCfg s_int_u k_out_u M_u β_u,
            ∑ cv : VertexCfg s_int_v k_out_v M_v β_v,
              star (edgeVacVec E.b₀_u E.b₀_v (cu, cv)) * χ (cu, cv)) =
          ∑ w_u, ∑ mb_u : (Fin M_u → Fin 2) × β_u,
            ∑ w_v, ∑ mb_v : (Fin M_v → Fin 2) × β_v,
              star ((if mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u then multiBellVec 0 w_u else 0) *
                (if mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v then multiBellVec 0 w_v else 0)) *
              χ ((w_u, mb_u), (w_v, mb_v)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w_u _ => Finset.sum_congr rfl fun mb_u _ => ?_
        rw [Fintype.sum_prod_type]
        rfl
      rw [hprod_uv]
      have hswap : (∑ w_u, ∑ mb_u : (Fin M_u → Fin 2) × β_u,
            ∑ w_v, ∑ mb_v : (Fin M_v → Fin 2) × β_v,
              star ((if mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u then multiBellVec 0 w_u else 0) *
                (if mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v then multiBellVec 0 w_v else 0)) *
              χ ((w_u, mb_u), (w_v, mb_v))) =
          ∑ mb_u : (Fin M_u → Fin 2) × β_u, ∑ mb_v : (Fin M_v → Fin 2) × β_v,
            ∑ w_u, ∑ w_v,
              star ((if mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u then multiBellVec 0 w_u else 0) *
                (if mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v then multiBellVec 0 w_v else 0)) *
              χ ((w_u, mb_u), (w_v, mb_v)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun mb_u _ => ?_
        calc _ = ∑ w_u, ∑ mb_v, ∑ w_v, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap, Finset.sum_eq_single ((0 : Fin M_u → Fin 2), E.b₀_u)]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ((0 : Fin M_v → Fin 2), E.b₀_v)]
        · simp only [and_self, ↓reduceIte]
          have hord : (∑ w_u, ∑ w_v,
                star (multiBellVec 0 w_u * multiBellVec 0 w_v) *
                  χ ((w_u, (0, E.b₀_u)), (w_v, (0, E.b₀_v)))) =
              ∑ w_u, ∑ w_v,
                star (multiBellVec 0 w_u) * star (multiBellVec 0 w_v) *
                  χ ((w_u, (0, E.b₀_u)), (w_v, (0, E.b₀_v))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              rw [star_mul']
          rw [hord, doubleBellFiber_deformPairOp_mulVec]
          have hlam0u : lam_u 0 = 1 := by simp [lam_u, bnzIsotropicLam]
          have hlam0v : lam_v 0 = 1 := by simp [lam_v, bnzIsotropicLam]
          rw [hlam0u, hlam0v, mul_one, mul_one]
          change ((friendlyMeasWeight η 0 * friendlyMeasWeight η 0 : ℝ) : ℂ) *
            edgeBellFiber E 0 0 (0, E.b₀_u) (0, E.b₀_v) = _
          rw [edgeBellFiber_zero]
          simp
        · intro mb_v _ hne
          have hnot : ¬(mb_v.1 = 0 ∧ mb_v.2 = E.b₀_v) := by
            rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          split_ifs; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro mb_u _ hne
        have hnot : ¬(mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u) := by
          rintro ⟨h1, h2⟩; apply hne; ext <;> simp [h1, h2]
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun w_u _ =>
          Finset.sum_eq_zero fun _ _ => ?_
        have h0 : (if mb_u.1 = 0 ∧ mb_u.2 = E.b₀_u then multiBellVec 0 w_u else 0) = 0 := by
          split_ifs; rfl
        rw [h0, zero_mul, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (friendlyMeasWeight_nonneg hη_wu 0)
        (friendlyMeasWeight_nonneg hη_wv 0)), mul_pow,
      friendlyMeasWeight_zero_sq hη_wu0, friendlyMeasWeight_zero_sq hη_wv0]
    simp only [norm_mul, mul_pow, norm_half_pow_sq, norm_invSqrt2C_pow_sq, A₀, hw₀_eq, pow_add]
    ring
  obtain ⟨h0, hray⟩ := rayleigh_le_one_sub_overlap_of_mem_ker hh h1h
    (vecNormSq_edgeVacVec E.b₀_u E.b₀_v) hχ_pos hker
  refine ⟨h0, ?_⟩
  rw [hover, hχ_norm] at hray
  let R : ℝ := ((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) * (2 * δ ^ 2 + (16 / 9 : ℝ) * δ ^ 4)
  have hR0 : 0 ≤ R := by positivity
  have hBR : B ≤ R * A₀ := by
    have htw_le : ∀ P : (Fin s_u → Fin 4) × (Fin s_v → Fin 4),
        termWeight P ≤ (‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2) * edgeBellWeight E P.1 P.2 := by
      intro P
      unfold termWeight edgeBellWeight
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun mb_u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun mb_v _ => ?_
      have hfw : (friendlyMeasWeight η mb_u.1 * friendlyMeasWeight η mb_v.1) ^ 2 ≤ 1 := by
        rw [mul_pow]
        have h1 := friendlyMeasWeight_sq_le_one hη_wu mb_u.1
        have h2 := friendlyMeasWeight_sq_le_one hη_wv mb_v.1
        have h10 : 0 ≤ friendlyMeasWeight η mb_u.1 ^ 2 := sq_nonneg _
        have h20 : 0 ≤ friendlyMeasWeight η mb_v.1 ^ 2 := sq_nonneg _
        nlinarith
      calc (friendlyMeasWeight η mb_u.1 * friendlyMeasWeight η mb_v.1) ^ 2 *
              (‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2) * ‖edgeBellFiber E P.1 P.2 mb_u mb_v‖ ^ 2
          ≤ 1 * (‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2) *
              ‖edgeBellFiber E P.1 P.2 mb_u mb_v‖ ^ 2 := by gcongr
        _ = (‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2) *
              ‖edgeBellFiber E P.1 P.2 mb_u mb_v‖ ^ 2 := by ring
    have hlam_u_sq : ∀ F_u ≠ (0 : Fin s_u → Fin 4),
        ‖lam_u F_u‖ ^ 2 = δ ^ 2 / ((4 : ℝ) ^ s_u - 1) := by
      intro F_u hne
      simp [lam_u, bnzIsotropicLam, hne, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (le_of_lt h4u_pos)]
    have hlam_v_sq : ∀ F_v ≠ (0 : Fin s_v → Fin 4),
        ‖lam_v F_v‖ ^ 2 = δ ^ 2 / ((4 : ℝ) ^ s_v - 1) := by
      intro F_v hne
      simp [lam_v, bnzIsotropicLam, hne, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (le_of_lt h4v_pos)]
    have hlam_u0 : ‖lam_u 0‖ ^ 2 = 1 := by simp [lam_u, bnzIsotropicLam]
    have hlam_v0 : ‖lam_v 0‖ ^ 2 = 1 := by simp [lam_v, bnzIsotropicLam]
    have hB_split : B ≤
        (∑ F_u ∈ Finset.univ.erase (0 : Fin s_u → Fin 4),
          (δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * edgeBellWeight E F_u 0) +
        (∑ F_v ∈ Finset.univ.erase (0 : Fin s_v → Fin 4),
          (δ ^ 2 / ((4 : ℝ) ^ s_v - 1)) * edgeBellWeight E 0 F_v) +
        (∑ F_u ∈ Finset.univ.erase (0 : Fin s_u → Fin 4),
          ∑ F_v ∈ Finset.univ.erase (0 : Fin s_v → Fin 4),
            ((δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * (δ ^ 2 / ((4 : ℝ) ^ s_v - 1))) *
              edgeBellWeight E F_u F_v) := by
      have h1 : B ≤ ∑ P ∈ Finset.univ.erase idx0,
            (‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2) * edgeBellWeight E P.1 P.2 :=
        Finset.sum_le_sum fun P _ => htw_le P
      have htot : (∑ P : (Fin s_u → Fin 4) × (Fin s_v → Fin 4),
            (‖lam_u P.1‖ ^ 2 * ‖lam_v P.2‖ ^ 2) * edgeBellWeight E P.1 P.2) =
          w₀ +
          (∑ F_u ∈ Finset.univ.erase 0, (δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * edgeBellWeight E F_u 0) +
          (∑ F_v ∈ Finset.univ.erase 0, (δ ^ 2 / ((4 : ℝ) ^ s_v - 1)) * edgeBellWeight E 0 F_v) +
          (∑ F_u ∈ Finset.univ.erase 0, ∑ F_v ∈ Finset.univ.erase 0,
            ((δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * (δ ^ 2 / ((4 : ℝ) ^ s_v - 1))) *
              edgeBellWeight E F_u F_v) := by
        rw [Fintype.sum_prod_type,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin s_u → Fin 4))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin s_v → Fin 4))]
        have h_er_u : (∑ x ∈ Finset.univ.erase (0 : Fin s_u → Fin 4),
              ∑ y : Fin s_v → Fin 4,
                (‖lam_u x‖ ^ 2 * ‖lam_v y‖ ^ 2) * edgeBellWeight E x y) =
            (∑ F_u ∈ Finset.univ.erase 0,
              (δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * edgeBellWeight E F_u 0) +
            (∑ F_u ∈ Finset.univ.erase 0, ∑ F_v ∈ Finset.univ.erase 0,
              ((δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * (δ ^ 2 / ((4 : ℝ) ^ s_v - 1))) *
                edgeBellWeight E F_u F_v) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun F_u hFu => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin s_v → Fin 4))]
          rw [hlam_u_sq F_u (Finset.ne_of_mem_erase hFu), hlam_v0, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun F_v hFv => ?_
          rw [hlam_v_sq F_v (Finset.ne_of_mem_erase hFv)]
        have h_0_v : (∑ F_v ∈ Finset.univ.erase (0 : Fin s_v → Fin 4),
              (‖lam_u 0‖ ^ 2 * ‖lam_v F_v‖ ^ 2) * edgeBellWeight E 0 F_v) =
            ∑ F_v ∈ Finset.univ.erase 0,
              (δ ^ 2 / ((4 : ℝ) ^ s_v - 1)) * edgeBellWeight E 0 F_v := by
          refine Finset.sum_congr rfl fun F_v hFv => ?_
          rw [hlam_u0, one_mul, hlam_v_sq F_v (Finset.ne_of_mem_erase hFv)]
        rw [h_er_u, h_0_v, hlam_u0, hlam_v0, mul_one, one_mul]
        dsimp only [w₀]
        ring
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)] at htot
      have h00 : (‖lam_u idx0.1‖ ^ 2 * ‖lam_v idx0.2‖ ^ 2) * edgeBellWeight E idx0.1 idx0.2 =
          w₀ := by simp [idx0, hlam_u0, hlam_v0, w₀]
      rw [h00] at htot
      linarith
    have h12_ku : ((1 / 2 : ℝ) ^ k_out_u) ≤ ((1 / 2 : ℝ) ^ k_min) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_u
    have h12_kv : ((1 / 2 : ℝ) ^ k_out_v) ≤ ((1 / 2 : ℝ) ^ k_min) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_v
    have hterm_u : (∑ F_u ∈ Finset.univ.erase (0 : Fin s_u → Fin 4),
          (δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * edgeBellWeight E F_u 0) ≤
        ((1 / 2 : ℝ) ^ k_min) * w₀ * δ ^ 2 := by
      rw [← Finset.mul_sum]
      have hsum_u : (∑ F_u ∈ Finset.univ.erase (0 : Fin s_u → Fin 4), edgeBellWeight E F_u 0) =
          ((4 : ℝ) ^ s_u * ((1 / 2 : ℝ) ^ k_out_u) - 1) * w₀ := by
        have hm := sum_edgeBellWeight_right_zero E
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin s_u → Fin 4))] at hm
        have hrel : ((1 / 4 : ℝ) ^ s_int_v) * ((1 / 2 : ℝ) ^ (k_out_v + E.r_e)) =
            ((4 : ℝ) ^ s_u * ((1 / 2 : ℝ) ^ k_out_u)) * w₀ := by
          rw [hw₀_eq]
          change ((1 / 4 : ℝ) ^ s_int_v) * ((1 / 2 : ℝ) ^ (k_out_v + E.r_e)) =
            ((4 : ℝ) ^ (s_int_u + k_out_u) * ((1 / 2 : ℝ) ^ k_out_u)) *
              (((1 / 4 : ℝ) ^ (s_int_u + s_int_v)) * ((1 / 2 : ℝ) ^ (k_out_u + k_out_v + E.r_e)))
          rw [pow_add (4 : ℝ) s_int_u k_out_u, pow_add (1 / 4 : ℝ) s_int_u s_int_v,
              pow_add (1 / 2 : ℝ) (k_out_u + k_out_v) E.r_e,
              pow_add (1 / 2 : ℝ) k_out_u k_out_v,
              pow_add (1 / 2 : ℝ) k_out_v E.r_e]
          have h4_cancel : ((4 : ℝ) ^ s_int_u) * ((1 / 4 : ℝ) ^ s_int_u) = 1 := by
            rw [← mul_pow]; norm_num
          have h2_cancel : ((4 : ℝ) ^ k_out_u) * ((1 / 2 : ℝ) ^ k_out_u) *
              ((1 / 2 : ℝ) ^ k_out_u) = 1 := by
            rw [← mul_pow, ← mul_pow]; norm_num
          calc ((1 / 4 : ℝ) ^ s_int_v) * (((1 / 2 : ℝ) ^ k_out_v) * ((1 / 2 : ℝ) ^ E.r_e))
              = (((4 : ℝ) ^ s_int_u) * ((1 / 4 : ℝ) ^ s_int_u)) *
                (((4 : ℝ) ^ k_out_u) * ((1 / 2 : ℝ) ^ k_out_u) * ((1 / 2 : ℝ) ^ k_out_u)) *
                (((1 / 4 : ℝ) ^ s_int_v) * (((1 / 2 : ℝ) ^ k_out_v) * ((1 / 2 : ℝ) ^ E.r_e))) := by
                rw [h4_cancel, h2_cancel]; ring
            _ = _ := by ring
        change w₀ + _ = _ at hm
        linarith
      rw [hsum_u]
      have hrat : ((4 : ℝ) ^ s_u * ((1 / 2 : ℝ) ^ k_out_u) - 1) / ((4 : ℝ) ^ s_u - 1) ≤
          (1 / 2 : ℝ) ^ k_out_u := by
        rw [div_le_iff₀ h4u_pos]
        have hle1 : ((1 / 2 : ℝ) ^ k_out_u) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      calc (δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * (((4 : ℝ) ^ s_u * ((1 / 2 : ℝ) ^ k_out_u) - 1) * w₀)
          = (δ ^ 2 * w₀) * (((4 : ℝ) ^ s_u * ((1 / 2 : ℝ) ^ k_out_u) - 1) / ((4 : ℝ) ^ s_u - 1)) := by
            ring
        _ ≤ (δ ^ 2 * w₀) * ((1 / 2 : ℝ) ^ k_out_u) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ ≤ (δ ^ 2 * w₀) * ((1 / 2 : ℝ) ^ k_min) :=
            mul_le_mul_of_nonneg_left h12_ku (by positivity)
        _ = ((1 / 2 : ℝ) ^ k_min) * w₀ * δ ^ 2 := by ring
    have hterm_v : (∑ F_v ∈ Finset.univ.erase (0 : Fin s_v → Fin 4),
          (δ ^ 2 / ((4 : ℝ) ^ s_v - 1)) * edgeBellWeight E 0 F_v) ≤
        ((1 / 2 : ℝ) ^ k_min) * w₀ * δ ^ 2 := by
      rw [← Finset.mul_sum]
      have hsum_v : (∑ F_v ∈ Finset.univ.erase (0 : Fin s_v → Fin 4), edgeBellWeight E 0 F_v) =
          ((4 : ℝ) ^ s_v * ((1 / 2 : ℝ) ^ k_out_v) - 1) * w₀ := by
        have hm := sum_edgeBellWeight_left_zero E
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin s_v → Fin 4))] at hm
        have hrel : ((1 / 4 : ℝ) ^ s_int_u) * ((1 / 2 : ℝ) ^ (k_out_u + E.r_e)) =
            ((4 : ℝ) ^ s_v * ((1 / 2 : ℝ) ^ k_out_v)) * w₀ := by
          rw [hw₀_eq]
          change ((1 / 4 : ℝ) ^ s_int_u) * ((1 / 2 : ℝ) ^ (k_out_u + E.r_e)) =
            ((4 : ℝ) ^ (s_int_v + k_out_v) * ((1 / 2 : ℝ) ^ k_out_v)) *
              (((1 / 4 : ℝ) ^ (s_int_u + s_int_v)) * ((1 / 2 : ℝ) ^ (k_out_u + k_out_v + E.r_e)))
          rw [pow_add (4 : ℝ) s_int_v k_out_v, pow_add (1 / 4 : ℝ) s_int_u s_int_v,
              pow_add (1 / 2 : ℝ) (k_out_u + k_out_v) E.r_e,
              pow_add (1 / 2 : ℝ) k_out_u k_out_v,
              pow_add (1 / 2 : ℝ) k_out_u E.r_e]
          have h4_cancel : ((4 : ℝ) ^ s_int_v) * ((1 / 4 : ℝ) ^ s_int_v) = 1 := by
            rw [← mul_pow]; norm_num
          have h2_cancel : ((4 : ℝ) ^ k_out_v) * ((1 / 2 : ℝ) ^ k_out_v) *
              ((1 / 2 : ℝ) ^ k_out_v) = 1 := by
            rw [← mul_pow, ← mul_pow]; norm_num
          calc ((1 / 4 : ℝ) ^ s_int_u) * (((1 / 2 : ℝ) ^ k_out_u) * ((1 / 2 : ℝ) ^ E.r_e))
              = (((4 : ℝ) ^ s_int_v) * ((1 / 4 : ℝ) ^ s_int_v)) *
                (((4 : ℝ) ^ k_out_v) * ((1 / 2 : ℝ) ^ k_out_v) * ((1 / 2 : ℝ) ^ k_out_v)) *
                (((1 / 4 : ℝ) ^ s_int_u) * (((1 / 2 : ℝ) ^ k_out_u) * ((1 / 2 : ℝ) ^ E.r_e))) := by
                rw [h4_cancel, h2_cancel]; ring
            _ = _ := by ring
        change w₀ + _ = _ at hm
        linarith
      rw [hsum_v]
      have hrat : ((4 : ℝ) ^ s_v * ((1 / 2 : ℝ) ^ k_out_v) - 1) / ((4 : ℝ) ^ s_v - 1) ≤
          (1 / 2 : ℝ) ^ k_out_v := by
        rw [div_le_iff₀ h4v_pos]
        have hle1 : ((1 / 2 : ℝ) ^ k_out_v) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      calc (δ ^ 2 / ((4 : ℝ) ^ s_v - 1)) * (((4 : ℝ) ^ s_v * ((1 / 2 : ℝ) ^ k_out_v) - 1) * w₀)
          = (δ ^ 2 * w₀) * (((4 : ℝ) ^ s_v * ((1 / 2 : ℝ) ^ k_out_v) - 1) / ((4 : ℝ) ^ s_v - 1)) := by
            ring
        _ ≤ (δ ^ 2 * w₀) * ((1 / 2 : ℝ) ^ k_out_v) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ ≤ (δ ^ 2 * w₀) * ((1 / 2 : ℝ) ^ k_min) :=
            mul_le_mul_of_nonneg_left h12_kv (by positivity)
        _ = ((1 / 2 : ℝ) ^ k_min) * w₀ * δ ^ 2 := by ring
    have hterm_uv : (∑ F_u ∈ Finset.univ.erase (0 : Fin s_u → Fin 4),
          ∑ F_v ∈ Finset.univ.erase (0 : Fin s_v → Fin 4),
            ((δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * (δ ^ 2 / ((4 : ℝ) ^ s_v - 1))) *
              edgeBellWeight E F_u F_v) ≤
        ((1 / 2 : ℝ) ^ k_min) * w₀ * ((16 / 9 : ℝ) * δ ^ 4) := by
      have hsum_le1 : (∑ F_u ∈ Finset.univ.erase (0 : Fin s_u → Fin 4),
            ∑ F_v ∈ Finset.univ.erase (0 : Fin s_v → Fin 4), edgeBellWeight E F_u F_v) ≤ 1 := by
        calc _ ≤ ∑ F_u : Fin s_u → Fin 4,
                ∑ F_v ∈ Finset.univ.erase (0 : Fin s_v → Fin 4), edgeBellWeight E F_u F_v :=
              Finset.sum_le_univ_sum_of_nonneg fun _ =>
                Finset.sum_nonneg fun _ _ =>
                  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          _ ≤ ∑ F_u : Fin s_u → Fin 4, ∑ F_v : Fin s_v → Fin 4, edgeBellWeight E F_u F_v :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_univ_sum_of_nonneg fun _ =>
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          _ = 1 := sum_edgeBellWeight_eq_one E
      have hpull : (∑ F_u ∈ Finset.univ.erase (0 : Fin s_u → Fin 4),
            ∑ F_v ∈ Finset.univ.erase (0 : Fin s_v → Fin 4),
              ((δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * (δ ^ 2 / ((4 : ℝ) ^ s_v - 1))) *
                edgeBellWeight E F_u F_v) =
          ((δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * (δ ^ 2 / ((4 : ℝ) ^ s_v - 1))) *
            (∑ F_u ∈ Finset.univ.erase (0 : Fin s_u → Fin 4),
              ∑ F_v ∈ Finset.univ.erase (0 : Fin s_v → Fin 4), edgeBellWeight E F_u F_v) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [hpull]
      have hw₀_4uv : (1 : ℝ) ≤ ((4 : ℝ) ^ s_u * (4 : ℝ) ^ s_v) * ((1 / 2 : ℝ) ^ k_min) * w₀ := by
        let r := E.r_e
        have hr_le_kv : r ≤ k_out_v := (edge_r_le_k_out_u E).2
        have h1 : ((4 : ℝ) ^ s_u * (4 : ℝ) ^ s_v) * ((1 / 2 : ℝ) ^ k_out_u) * w₀ =
            (2 : ℝ) ^ (k_out_v - r) := by
          rw [hw₀_eq]
          change ((4 : ℝ) ^ (s_int_u + k_out_u) * (4 : ℝ) ^ (s_int_v + k_out_v)) *
              ((1 / 2 : ℝ) ^ k_out_u) *
              (((1 / 4 : ℝ) ^ (s_int_u + s_int_v)) *
                ((1 / 2 : ℝ) ^ (k_out_u + k_out_v + r))) = _
          have h4_kv : (4 : ℝ) ^ k_out_v = ((4 : ℝ) ^ (k_out_v - r)) * ((4 : ℝ) ^ r) := by
            rw [← pow_add, Nat.sub_add_cancel hr_le_kv]
          have h2_kv : (1 / 2 : ℝ) ^ k_out_v =
              ((1 / 2 : ℝ) ^ (k_out_v - r)) * ((1 / 2 : ℝ) ^ r) := by
            rw [← pow_add, Nat.sub_add_cancel hr_le_kv]
          rw [pow_add (4 : ℝ) s_int_u k_out_u, pow_add (4 : ℝ) s_int_v k_out_v,
              pow_add (1 / 4 : ℝ) s_int_u s_int_v,
              pow_add (1 / 2 : ℝ) (k_out_u + k_out_v) r,
              pow_add (1 / 2 : ℝ) k_out_u k_out_v, h4_kv, h2_kv]
          have hc1 : ((4 : ℝ) ^ s_int_u) * ((1 / 4 : ℝ) ^ s_int_u) = 1 := by
            rw [← mul_pow]; norm_num
          have hc2 : ((4 : ℝ) ^ s_int_v) * ((1 / 4 : ℝ) ^ s_int_v) = 1 := by
            rw [← mul_pow]; norm_num
          have hc3 : ((4 : ℝ) ^ k_out_u) * ((1 / 2 : ℝ) ^ k_out_u) * ((1 / 2 : ℝ) ^ k_out_u) = 1 := by
            rw [← mul_pow, ← mul_pow]; norm_num
          have hc4 : ((4 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r) = 1 := by
            rw [← mul_pow, ← mul_pow]; norm_num
          have hc5 : ((4 : ℝ) ^ (k_out_v - r)) * ((1 / 2 : ℝ) ^ (k_out_v - r)) =
              (2 : ℝ) ^ (k_out_v - r) := by
            rw [← mul_pow]; norm_num
          calc _ = (((4 : ℝ) ^ s_int_u) * ((1 / 4 : ℝ) ^ s_int_u)) *
                (((4 : ℝ) ^ s_int_v) * ((1 / 4 : ℝ) ^ s_int_v)) *
                (((4 : ℝ) ^ k_out_u) * ((1 / 2 : ℝ) ^ k_out_u) * ((1 / 2 : ℝ) ^ k_out_u)) *
                (((4 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r)) *
                (((4 : ℝ) ^ (k_out_v - r)) * ((1 / 2 : ℝ) ^ (k_out_v - r))) := by ring
            _ = (2 : ℝ) ^ (k_out_v - r) := by rw [hc1, hc2, hc3, hc4, hc5]; ring
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k_out_v - E.r_e) := one_le_pow₀ (by norm_num)
        calc (1 : ℝ) ≤ ((4 : ℝ) ^ s_u * (4 : ℝ) ^ s_v) * ((1 / 2 : ℝ) ^ k_out_u) * w₀ := by
              linarith
          _ ≤ ((4 : ℝ) ^ s_u * (4 : ℝ) ^ s_v) * ((1 / 2 : ℝ) ^ k_min) * w₀ := by gcongr
      have h4u_frac : (1 : ℝ) / ((4 : ℝ) ^ s_u - 1) ≤ (4 / 3 : ℝ) / ((4 : ℝ) ^ s_u) := by
        rw [div_le_div_iff₀ h4u_pos (by positivity)]
        linarith
      have h4v_frac : (1 : ℝ) / ((4 : ℝ) ^ s_v - 1) ≤ (4 / 3 : ℝ) / ((4 : ℝ) ^ s_v) := by
        rw [div_le_div_iff₀ h4v_pos (by positivity)]
        linarith
      have hprod_frac : (1 / ((4 : ℝ) ^ s_u - 1)) * (1 / ((4 : ℝ) ^ s_v - 1)) ≤
          (16 / 9 : ℝ) * (((1 / 2 : ℝ) ^ k_min) * w₀) := by
        calc (1 / ((4 : ℝ) ^ s_u - 1)) * (1 / ((4 : ℝ) ^ s_v - 1))
            ≤ ((4 / 3 : ℝ) / ((4 : ℝ) ^ s_u)) * ((4 / 3 : ℝ) / ((4 : ℝ) ^ s_v)) :=
              mul_le_mul h4u_frac h4v_frac (by positivity) (by positivity)
          _ = ((16 / 9 : ℝ) / ((4 : ℝ) ^ s_u * (4 : ℝ) ^ s_v)) * 1 := by ring
          _ ≤ ((16 / 9 : ℝ) / ((4 : ℝ) ^ s_u * (4 : ℝ) ^ s_v)) *
                (((4 : ℝ) ^ s_u * (4 : ℝ) ^ s_v) * ((1 / 2 : ℝ) ^ k_min) * w₀) :=
              mul_le_mul_of_nonneg_left hw₀_4uv (by positivity)
          _ = (16 / 9 : ℝ) * (((1 / 2 : ℝ) ^ k_min) * w₀) := by
              have h4nz : (4 : ℝ) ^ s_u * (4 : ℝ) ^ s_v ≠ 0 := by positivity
              field_simp [h4nz]
      calc ((δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * (δ ^ 2 / ((4 : ℝ) ^ s_v - 1))) *
              (∑ F_u ∈ Finset.univ.erase 0, ∑ F_v ∈ Finset.univ.erase 0, edgeBellWeight E F_u F_v)
          ≤ ((δ ^ 2 / ((4 : ℝ) ^ s_u - 1)) * (δ ^ 2 / ((4 : ℝ) ^ s_v - 1))) * 1 :=
            mul_le_mul_of_nonneg_left hsum_le1 (by positivity)
        _ = (δ ^ 4) * ((1 / ((4 : ℝ) ^ s_u - 1)) * (1 / ((4 : ℝ) ^ s_v - 1))) := by ring
        _ ≤ (δ ^ 4) * ((16 / 9 : ℝ) * (((1 / 2 : ℝ) ^ k_min) * w₀)) :=
            mul_le_mul_of_nonneg_left hprod_frac (by positivity)
        _ = ((1 / 2 : ℝ) ^ k_min) * w₀ * ((16 / 9 : ℝ) * δ ^ 4) := by ring
    have hη_scale : (1 : ℝ) ≤ ((η⁻¹) ^ (2 * M_max)) * (η ^ (M_u + M_v)) := by
      have hM_le : M_u + M_v ≤ 2 * M_max := by omega
      have hcancel : ((η⁻¹) ^ (M_u + M_v)) * (η ^ (M_u + M_v)) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hη_pos), one_pow]
      have hpow_le : ((η⁻¹) ^ (M_u + M_v)) ≤ ((η⁻¹) ^ (2 * M_max)) :=
        pow_le_pow_right₀ hη_inv_ge1 hM_le
      calc (1 : ℝ) = ((η⁻¹) ^ (M_u + M_v)) * (η ^ (M_u + M_v)) := hcancel.symm
        _ ≤ ((η⁻¹) ^ (2 * M_max)) * (η ^ (M_u + M_v)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
    calc B ≤ ((1 / 2 : ℝ) ^ k_min) * w₀ * (2 * δ ^ 2 + (16 / 9 : ℝ) * δ ^ 4) * 1 := by
          linarith [hB_split, hterm_u, hterm_v, hterm_uv]
      _ ≤ ((1 / 2 : ℝ) ^ k_min) * w₀ * (2 * δ ^ 2 + (16 / 9 : ℝ) * δ ^ 4) *
            (((η⁻¹) ^ (2 * M_max)) * (η ^ (M_u + M_v))) :=
          mul_le_mul_of_nonneg_left hη_scale (by positivity)
      _ = R * A₀ := by dsimp only [R, A₀]; ring
  have h12 := one_sub_div_add_le hA₀_pos hB0 hR0 hBR
  exact hray.trans (h12.1.trans h12.2)

end EdgeTeleportPreimage

/-! ## Global 2-Local Distributed PEPS Hamiltonians on `TruthMines.Core` `SpinOp` -/

section GlobalDistributedHamiltonianTheorems

theorem posSemidef_add_op {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A + B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg x) (hB.dotProduct_mulVec_nonneg x)

theorem posSemidef_real_smul_op {α : Type*} [Fintype α] [DecidableEq α]
    {c : ℝ} (hc : 0 ≤ c) {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    (((c : ℝ) : ℂ) • A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · change (((c : ℝ) : ℂ) • A)ᴴ = ((c : ℝ) : ℂ) • A
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.isHermitian.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hc0 : (0 : ℂ) ≤ ((c : ℝ) : ℂ) := Complex.le_def.mpr ⟨hc, rfl⟩
    exact mul_nonneg hc0 (hA.dotProduct_mulVec_nonneg x)

theorem posSemidef_finset_sum_op {α ι : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (A : ι → Matrix α α ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨Matrix.isHermitian_zero, fun x => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact posSemidef_add_op (hA i (Finset.mem_insert_self i s))
      (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

/-- Global 2-local distributed teleportation-PEPS Hamiltonian data on `SpinOp d`
(`BNZ26` Section 2.6, Sections 8.2–8.4, and Remark 9.4), parameterized by the per-vertex
postselection measurement-ancilla counts `M_meas : V → ℕ`. -/
structure DistributedPEPSModel (V E_idx : Type)
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E_idx] [DecidableEq E_idx] [Nonempty E_idx]
    (M_meas : V → ℕ) where
  ep_u : E_idx → V
  ep_v : E_idx → V
  ep_ne : ∀ e : E_idx, ep_u e ≠ ep_v e
  s_int : V → ℕ
  k_out : V → ℕ
  β : V → Type
  instFintypeβ : ∀ v : V, Fintype (β v)
  instDecEqβ : ∀ v : V, DecidableEq (β v)
  b₀ : ∀ v : V, β v
  d : V → ℕ
  siteEquiv : ∀ v : V, VertexCfg (s_int v) (k_out v) (M_meas v) (β v) ≃ Fin (d v)
  h_v_raw : ∀ v : V,
    Matrix (VertexCfg (s_int v) (k_out v) (M_meas v) (β v))
           (VertexCfg (s_int v) (k_out v) (M_meas v) (β v)) ℂ
  h_v_psd : ∀ v : V, (h_v_raw v).PosSemidef
  h_v_le_one : ∀ v : V, (1 - h_v_raw v).PosSemidef
  h_e_raw : ∀ e : E_idx,
    Matrix (VertexCfg (s_int (ep_u e)) (k_out (ep_u e)) (M_meas (ep_u e)) (β (ep_u e)) ×
            VertexCfg (s_int (ep_v e)) (k_out (ep_v e)) (M_meas (ep_v e)) (β (ep_v e)))
           (VertexCfg (s_int (ep_u e)) (k_out (ep_u e)) (M_meas (ep_u e)) (β (ep_u e)) ×
            VertexCfg (s_int (ep_v e)) (k_out (ep_v e)) (M_meas (ep_v e)) (β (ep_v e))) ℂ
  h_e_psd : ∀ e : E_idx, (h_e_raw e).PosSemidef
  h_e_le_one : ∀ e : E_idx, (1 - h_e_raw e).PosSemidef
  h_out_raw : ∀ v : V,
    Matrix (VertexCfg (s_int v) (k_out v) (M_meas v) (β v))
           (VertexCfg (s_int v) (k_out v) (M_meas v) (β v)) ℂ
  h_out_psd : ∀ v : V, (h_out_raw v).PosSemidef
  h_out_accept : ∀ v : V,
    @Matrix.mulVec _ _ _ (by letI := instFintypeβ v; infer_instance) _
      (h_out_raw v) (@vertexVacVec (s_int v) (k_out v) (M_meas v) (β v) (instDecEqβ v) (b₀ v)) = 0

attribute [instance] DistributedPEPSModel.instFintypeβ DistributedPEPSModel.instDecEqβ

namespace DistributedPEPSModel

variable {V E_idx : Type}
  [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype E_idx] [DecidableEq E_idx] [Nonempty E_idx]
  {M_meas : V → ℕ}
  (M : DistributedPEPSModel V E_idx M_meas)

/-- 1-local vertex check `spinLift {v} h_v` on `SpinOp M.d`. -/
def vertexSpinTerm (v : V) : SpinOp M.d :=
  spinLift ({v} : Finset V) (reindexOp (singletonWordEquiv M.siteEquiv v) (M.h_v_raw v))

/-- 2-local edge check `spinLift {u, v} h_e` on `SpinOp M.d`. -/
def edgeSpinTerm (e : E_idx) : SpinOp M.d :=
  spinLift ({M.ep_u e, M.ep_v e} : Finset V)
    (reindexOp (pairWordEquiv M.siteEquiv (M.ep_ne e)) (M.h_e_raw e))

/-- 1-local protocol output check `spinLift {v} h_{out,v}` on `SpinOp M.d`. -/
def outputSpinTerm (v : V) : SpinOp M.d :=
  spinLift ({v} : Finset V) (reindexOp (singletonWordEquiv M.siteEquiv v) (M.h_out_raw v))

/-- Global 2-local parent + output Hamiltonian `H = H_TN + 𝔼_v h_{out,v}` (`BNZ26` Section 2.6 &
Eq. (115)). -/
def hamiltonian : SpinOp M.d :=
  (((1 : ℝ) / (2 * (Fintype.card V : ℝ)) : ℝ) : ℂ) • (∑ v : V, M.vertexSpinTerm v) +
    (((1 : ℝ) / (2 * (Fintype.card E_idx : ℝ)) : ℝ) : ℂ) • (∑ e : E_idx, M.edgeSpinTerm e) +
    (((1 : ℝ) / (Fintype.card V : ℝ) : ℝ) : ℂ) • (∑ v : V, M.outputSpinTerm v)

/-- Unentangled global Bell-vacuum product state `Ψ_vac = ⨂_{v ∈ V} ψ_{vac,v}` (`‖Ψ_vac‖² = 1`). -/
def vacSpinVec : SpinWord M.d → ℂ :=
  productSpinVec (fun v k => vertexVacVec (M.b₀ v) ((M.siteEquiv v).symm k))

theorem supportedOn_vertexSpinTerm (v : V) :
    SupportedOn ({v} : Finset V) (M.vertexSpinTerm v) :=
  ⟨_, rfl⟩

theorem supportedOn_edgeSpinTerm (e : E_idx) :
    SupportedOn ({M.ep_u e, M.ep_v e} : Finset V) (M.edgeSpinTerm e) :=
  ⟨_, rfl⟩

theorem supportedOn_outputSpinTerm (v : V) :
    SupportedOn ({v} : Finset V) (M.outputSpinTerm v) :=
  ⟨_, rfl⟩

theorem posSemidef_hamiltonian : M.hamiltonian.PosSemidef := by
  unfold hamiltonian
  refine posSemidef_add_op (posSemidef_add_op ?_ ?_) ?_
  · refine posSemidef_real_smul_op (by positivity) ?_
    exact posSemidef_finset_sum_op _ _ fun v _ =>
      posSemidef_spinLift (posSemidef_reindexOp _ (M.h_v_psd v))
  · refine posSemidef_real_smul_op (by positivity) ?_
    exact posSemidef_finset_sum_op _ _ fun e _ =>
      posSemidef_spinLift (posSemidef_reindexOp _ (M.h_e_psd e))
  · refine posSemidef_real_smul_op (by positivity) ?_
    exact posSemidef_finset_sum_op _ _ fun v _ =>
      posSemidef_spinLift (posSemidef_reindexOp _ (M.h_out_psd v))

theorem vecNormSq_vacSpinVec : vecNormSq M.vacSpinVec = 1 := by
  apply vecNormSq_productSpinVec_eq_one
  intro v
  rw [vecNormSq_comp_equiv (M.siteEquiv v).symm]
  exact vecNormSq_vertexVacVec (M.b₀ v)

theorem vac_site_norm (v : V) :
    vecNormSq (fun k => vertexVacVec (M.b₀ v) ((M.siteEquiv v).symm k)) = 1 := by
  rw [vecNormSq_comp_equiv (M.siteEquiv v).symm]
  exact vecNormSq_vertexVacVec (M.b₀ v)

theorem vecInner_vertexSpinTerm_vacSpinVec (v : V) :
    vecInner M.vacSpinVec (M.vertexSpinTerm v *ᵥ M.vacSpinVec) =
      vecInner (vertexVacVec (M.b₀ v)) (M.h_v_raw v *ᵥ vertexVacVec (M.b₀ v)) := by
  unfold vacSpinVec vertexSpinTerm
  rw [vecInner_spinLift_productSpinVec M.vac_site_norm]
  have hp : productWordOn (fun u k => vertexVacVec (M.b₀ u) ((M.siteEquiv u).symm k))
      ({v} : Finset V) =
      fun w => vertexVacVec (M.b₀ v) (singletonWordEquiv M.siteEquiv v w) := by
    ext w; exact productWordOn_singleton M.siteEquiv (fun u => vertexVacVec (M.b₀ u)) v w
  rw [hp, vecInner_reindexOp]

theorem vecInner_outputSpinTerm_vacSpinVec (v : V) :
    vecInner M.vacSpinVec (M.outputSpinTerm v *ᵥ M.vacSpinVec) = 0 := by
  unfold vacSpinVec outputSpinTerm
  rw [vecInner_spinLift_productSpinVec M.vac_site_norm]
  have hp : productWordOn (fun u k => vertexVacVec (M.b₀ u) ((M.siteEquiv u).symm k))
      ({v} : Finset V) =
      fun w => vertexVacVec (M.b₀ v) (singletonWordEquiv M.siteEquiv v w) := by
    ext w; exact productWordOn_singleton M.siteEquiv (fun u => vertexVacVec (M.b₀ u)) v w
  rw [hp, vecInner_reindexOp, M.h_out_accept v]
  simp [vecInner]

theorem vecInner_edgeSpinTerm_vacSpinVec (e : E_idx) :
    vecInner M.vacSpinVec (M.edgeSpinTerm e *ᵥ M.vacSpinVec) =
      vecInner (edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))
        (M.h_e_raw e *ᵥ edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e))) := by
  unfold vacSpinVec edgeSpinTerm
  rw [vecInner_spinLift_productSpinVec M.vac_site_norm]
  have hp : productWordOn (fun u k => vertexVacVec (M.b₀ u) ((M.siteEquiv u).symm k))
      ({M.ep_u e, M.ep_v e} : Finset V) =
      fun w => edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e))
        (pairWordEquiv M.siteEquiv (M.ep_ne e) w) := by
    ext w
    exact productWordOn_pair M.siteEquiv (fun u => vertexVacVec (M.b₀ u)) (M.ep_ne e) w
  rw [hp, vecInner_reindexOp]

theorem vecInner_hamiltonian_vacSpinVec_re :
    (vecInner M.vacSpinVec (M.hamiltonian *ᵥ M.vacSpinVec)).re =
      ((1 : ℝ) / (2 * (Fintype.card V : ℝ))) *
        (∑ v : V, (vecInner (vertexVacVec (M.b₀ v)) (M.h_v_raw v *ᵥ vertexVacVec (M.b₀ v))).re) +
      ((1 : ℝ) / (2 * (Fintype.card E_idx : ℝ))) *
        (∑ e : E_idx,
          (vecInner (edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))
            (M.h_e_raw e *ᵥ edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))).re) := by
  have hlin_sum : ∀ {ι : Type} (s : Finset ι) (A : ι → SpinOp M.d),
      vecInner M.vacSpinVec ((∑ i ∈ s, A i) *ᵥ M.vacSpinVec) =
        ∑ i ∈ s, vecInner M.vacSpinVec (A i *ᵥ M.vacSpinVec) := by
    intro ι s A
    induction s using Finset.induction_on with
    | empty => simp [vecInner]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Matrix.add_mulVec, vecInner_add_right, ih, Finset.sum_insert hi]
  unfold hamiltonian
  rw [Matrix.add_mulVec, Matrix.add_mulVec, vecInner_add_right, vecInner_add_right,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    vecInner_smul_right, vecInner_smul_right, vecInner_smul_right,
    hlin_sum (Finset.univ : Finset V),
    hlin_sum (Finset.univ : Finset E_idx),
    hlin_sum (Finset.univ : Finset V)]
  simp_rw [M.vecInner_vertexSpinTerm_vacSpinVec, M.vecInner_edgeSpinTerm_vacSpinVec,
    M.vecInner_outputSpinTerm_vacSpinVec]
  simp only [Finset.sum_const_zero, mul_zero, add_zero, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℂ),
      (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, ih]
  rw [hre_sum (Finset.univ : Finset V), hre_sum (Finset.univ : Finset E_idx)]

end DistributedPEPSModel

/-- **Main Theorem A: Separable Bell-Vacuum Exponential Spectral Collapse for `BNZ26`
Distributed Teleportation-PEPS Parent Hamiltonians (Commuting & Remark 9.4 Friendly Postselection).**

For any 2-local distributed teleportation-PEPS Hamiltonian `M.hamiltonian` on `SpinOp M.d` whose
vertex and edge checks are 1- and 2-locally consistent (`W_v` at each vertex `v`, `W_e` at each
edge `e`) with minimum outgoing communication EPR count `k_min` (`1 ≤ k_min ≤ M.k_out v`),
maximum postselection ancilla count `M_max` (`M_meas v ≤ M_max`), isotropic gray-box weight `δ`,
and either `M_max = 0, η = 1` (commuting `A_η = I`) or `0 < η ≤ 1` (Remark 9.4 friendly
postselection), the unentangled product state `M.vacSpinVec` (`‖M.vacSpinVec‖² = 1`) achieves zero
output energy and global quantum Rayleigh energy
`⟨Ψ_vac, H Ψ_vac⟩ ≤ (1 / 2)^k_min · (η⁻¹)^(2 M_max) · ((3 / 2) δ² + (8 / 9) δ⁴)`. -/
theorem bnz_separable_vacuum_exponential_collapse
    {V E_idx : Type}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E_idx] [DecidableEq E_idx] [Nonempty E_idx]
    {M_meas : V → ℕ}
    (M : DistributedPEPSModel V E_idx M_meas)
    {k_min M_max : ℕ} (hk_pos : 1 ≤ k_min)
    (hk_min : ∀ v : V, k_min ≤ M.k_out v)
    (hM_max : ∀ v : V, M_meas v ≤ M_max)
    {δ η : ℝ} (hη : (M_max = 0 ∧ η = 1) ∨ (0 < η ∧ η ≤ 1))
    (W_v : ∀ v : V, VertexPreimageData (M.s_int v) (M.k_out v) (M_meas v) (M.β v))
    (hWv_b₀ : ∀ v : V, (W_v v).b₀ = M.b₀ v)
    (hWv_ker : ∀ v : V,
      M.h_v_raw v *ᵥ
        (deformVertexOp (M := M_meas v) (β := M.β v)
          (bnzIsotropicLam (M.s_int v + M.k_out v) δ) η *ᵥ
          vertexPreimageVec (W_v v)) = 0)
    (W_e : ∀ e : E_idx,
      EdgePreimageData
        (M.s_int (M.ep_u e)) (M.k_out (M.ep_u e)) (M_meas (M.ep_u e)) (M.β (M.ep_u e))
        (M.s_int (M.ep_v e)) (M.k_out (M.ep_v e)) (M_meas (M.ep_v e)) (M.β (M.ep_v e)))
    (hWe_b₀ : ∀ e : E_idx,
      (W_e e).b₀_u = M.b₀ (M.ep_u e) ∧ (W_e e).b₀_v = M.b₀ (M.ep_v e))
    (hWe_ker : ∀ e : E_idx,
      M.h_e_raw e *ᵥ
        (deformPairOp
          (deformVertexOp (M := M_meas (M.ep_u e)) (β := M.β (M.ep_u e))
            (bnzIsotropicLam (M.s_int (M.ep_u e) + M.k_out (M.ep_u e)) δ) η)
          (deformVertexOp (M := M_meas (M.ep_v e)) (β := M.β (M.ep_v e))
            (bnzIsotropicLam (M.s_int (M.ep_v e) + M.k_out (M.ep_v e)) δ) η) *ᵥ
          edgePreimageVec (W_e e)) = 0) :
    M.hamiltonian.PosSemidef ∧
      vecNormSq M.vacSpinVec = 1 ∧
      (∀ v : V, vecInner M.vacSpinVec (M.outputSpinTerm v *ᵥ M.vacSpinVec) = 0) ∧
      0 ≤ (vecInner M.vacSpinVec (M.hamiltonian *ᵥ M.vacSpinVec)).re ∧
      (vecInner M.vacSpinVec (M.hamiltonian *ᵥ M.vacSpinVec)).re ≤
        ((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) *
          ((3 / 2 : ℝ) * δ ^ 2 + (8 / 9 : ℝ) * δ ^ 4) := by
  have hη_pos : 0 < η := by rcases hη with ⟨_, rfl⟩ | ⟨h0, _⟩ <;> linarith
  have hη_le1 : η ≤ 1 := by rcases hη with ⟨_, rfl⟩ | ⟨_, h1⟩ <;> linarith
  have hη_inv_ge1 : 1 ≤ η⁻¹ := one_le_inv₀ hη_pos |>.mpr hη_le1
  have hs_ge1 : ∀ v : V, 1 ≤ M.s_int v + M.k_out v := fun v =>
    le_trans hk_pos (le_trans (hk_min v) (Nat.le_add_left _ _))
  have hv_bound : ∀ v : V,
      (vecInner (vertexVacVec (M.b₀ v)) (M.h_v_raw v *ᵥ vertexVacVec (M.b₀ v))).re ≤
        ((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) * δ ^ 2 := by
    intro v
    have hη_v : (M_meas v = 0 ∧ η = 1) ∨ (0 < η ∧ η ≤ 1) := by
      rcases hη with ⟨hM0, h1⟩ | hpos
      · exact Or.inl ⟨Nat.eq_zero_of_le_zero (hM0 ▸ hM_max v), h1⟩
      · exact Or.inr hpos
    have h1 := (vertex_bnz_isotropic_rayleigh_le (hs_ge1 v) (W_v v) hη_v
      (M.h_v_psd v) (M.h_v_le_one v) (hWv_ker v)).2
    rw [hWv_b₀ v] at h1
    have hpow_k : ((1 / 2 : ℝ) ^ M.k_out v) ≤ ((1 / 2 : ℝ) ^ k_min) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hk_min v)
    have hpow_η : ((η⁻¹) ^ M_meas v) ≤ ((η⁻¹) ^ (2 * M_max)) :=
      pow_le_pow_right₀ hη_inv_ge1 (by have := hM_max v; omega)
    calc (vecInner (vertexVacVec (M.b₀ v)) (M.h_v_raw v *ᵥ vertexVacVec (M.b₀ v))).re
        ≤ ((1 / 2 : ℝ) ^ M.k_out v) * ((η⁻¹) ^ M_meas v) * δ ^ 2 := h1
      _ ≤ ((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) * δ ^ 2 := by
          have hm : ((1 / 2 : ℝ) ^ M.k_out v) * ((η⁻¹) ^ M_meas v) ≤
              ((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) :=
            mul_le_mul hpow_k hpow_η (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hm (sq_nonneg δ)
  have he_bound : ∀ e : E_idx,
      (vecInner (edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))
        (M.h_e_raw e *ᵥ edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))).re ≤
        ((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) *
          (2 * δ ^ 2 + (16 / 9 : ℝ) * δ ^ 4) := by
    intro e
    have h1 := (edge_bnz_isotropic_rayleigh_le
      (hs_ge1 (M.ep_u e)) (hs_ge1 (M.ep_v e))
      (hk_min (M.ep_u e)) (hk_min (M.ep_v e))
      (hM_max (M.ep_u e)) (hM_max (M.ep_v e))
      (W_e e) hη (M.h_e_psd e) (M.h_e_le_one e) (hWe_ker e)).2
    rw [(hWe_b₀ e).1, (hWe_b₀ e).2] at h1
    exact h1
  have hpsd := M.posSemidef_hamiltonian
  have hnonneg : 0 ≤ (vecInner M.vacSpinVec (M.hamiltonian *ᵥ M.vacSpinVec)).re :=
    (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg M.vacSpinVec)).1
  refine ⟨hpsd, M.vecNormSq_vacSpinVec, M.vecInner_outputSpinTerm_vacSpinVec, hnonneg, ?_⟩
  rw [M.vecInner_hamiltonian_vacSpinVec_re]
  have hcardV : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardE : (0 : ℝ) < (Fintype.card E_idx : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsumV : (∑ v : V,
        (vecInner (vertexVacVec (M.b₀ v)) (M.h_v_raw v *ᵥ vertexVacVec (M.b₀ v))).re) ≤
      (Fintype.card V : ℝ) * (((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) * δ ^ 2) := by
    calc _ ≤ ∑ _v : V, (((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) * δ ^ 2) :=
          Finset.sum_le_sum fun v _ => hv_bound v
      _ = _ := by simp [Finset.card_univ]
  have hsumE : (∑ e : E_idx,
        (vecInner (edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))
          (M.h_e_raw e *ᵥ edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))).re) ≤
      (Fintype.card E_idx : ℝ) *
        (((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) *
          (2 * δ ^ 2 + (16 / 9 : ℝ) * δ ^ 4)) := by
    calc _ ≤ ∑ _e : E_idx, (((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) *
              (2 * δ ^ 2 + (16 / 9 : ℝ) * δ ^ 4)) :=
          Finset.sum_le_sum fun e _ => he_bound e
      _ = _ := by simp [Finset.card_univ]
  have havgV : ((1 : ℝ) / (2 * (Fintype.card V : ℝ))) *
      (∑ v : V, (vecInner (vertexVacVec (M.b₀ v)) (M.h_v_raw v *ᵥ vertexVacVec (M.b₀ v))).re) ≤
      (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) * δ ^ 2) := by
    calc _ ≤ ((1 : ℝ) / (2 * (Fintype.card V : ℝ))) *
            ((Fintype.card V : ℝ) * (((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsumV (by positivity)
      _ = (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) * δ ^ 2) := by
          field_simp [ne_of_gt hcardV]
  have havgE : ((1 : ℝ) / (2 * (Fintype.card E_idx : ℝ))) *
      (∑ e : E_idx,
        (vecInner (edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))
          (M.h_e_raw e *ᵥ edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))).re) ≤
      (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) *
        (2 * δ ^ 2 + (16 / 9 : ℝ) * δ ^ 4)) := by
    calc _ ≤ ((1 : ℝ) / (2 * (Fintype.card E_idx : ℝ))) *
            ((Fintype.card E_idx : ℝ) * (((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) *
              (2 * δ ^ 2 + (16 / 9 : ℝ) * δ ^ 4))) :=
          mul_le_mul_of_nonneg_left hsumE (by positivity)
      _ = (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ k_min) * ((η⁻¹) ^ (2 * M_max)) *
            (2 * δ ^ 2 + (16 / 9 : ℝ) * δ ^ 4)) := by
          field_simp [ne_of_gt hcardE]
  linarith

/-- **Main Theorem B: Universal Bell-Diagonal Fault-to-Soundness Conservation Law.**

For **every** nowhere-vanishing (possibly non-uniform, correlated, complex-weighted) Bell-diagonal
deformation family `lam v` (`lam v 0 = 1`) on any `D`-regular interaction graph `(V, E_idx)`
(`∑_{e ∈ E} (f(u_e) + f(v_e)) = D ∑_{v ∈ V} f(v)`), let `p_box v = S_v / (1 + S_v)`
(`S_v = ∑_{F ≠ 0} ‖lam v F‖²`) be the gray-box fault probability at vertex `v`. Then the
unentangled Bell-vacuum product state `M.vacSpinVec` (`‖M.vacSpinVec‖² = 1`) satisfies:
- `⟨Ψ_vac, vertexSpinTerm v *ᵥ Ψ_vac⟩ ≤ p_box v` for every `v ∈ V`,
- `⟨Ψ_vac, edgeSpinTerm e *ᵥ Ψ_vac⟩ ≤ p_box u_e + p_box v_e - p_box u_e · p_box v_e` for every `e`,
- `⟨Ψ_vac, outputSpinTerm v *ᵥ Ψ_vac⟩ = 0` for every `v ∈ V`, and
- `⟨Ψ_vac, H *ᵥ Ψ_vac⟩ ≤ (3 / 2) · ((∑_{v ∈ V} p_box v) / |V|)`. -/
theorem universal_bell_diagonal_fault_soundness_conservation
    {V E_idx : Type}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E_idx] [DecidableEq E_idx] [Nonempty E_idx]
    (M : DistributedPEPSModel V E_idx (fun _ => 0))
    {D : ℕ}
    (hreg : ∀ f : V → ℝ, (∑ e : E_idx, (f (M.ep_u e) + f (M.ep_v e))) = (D : ℝ) * ∑ v : V, f v)
    (lam : ∀ v : V, (Fin (M.s_int v + M.k_out v) → Fin 4) → ℂ)
    (hlam0 : ∀ v : V, lam v 0 = 1)
    (W_v : ∀ v : V, VertexPreimageData (M.s_int v) (M.k_out v) 0 (M.β v))
    (hWv_b₀ : ∀ v : V, (W_v v).b₀ = M.b₀ v)
    (hWv_ker : ∀ v : V,
      M.h_v_raw v *ᵥ
        (deformVertexOp (M := 0) (β := M.β v) (lam v) 1 *ᵥ vertexPreimageVec (W_v v)) = 0)
    (W_e : ∀ e : E_idx,
      EdgePreimageData
        (M.s_int (M.ep_u e)) (M.k_out (M.ep_u e)) 0 (M.β (M.ep_u e))
        (M.s_int (M.ep_v e)) (M.k_out (M.ep_v e)) 0 (M.β (M.ep_v e)))
    (hWe_b₀ : ∀ e : E_idx,
      (W_e e).b₀_u = M.b₀ (M.ep_u e) ∧ (W_e e).b₀_v = M.b₀ (M.ep_v e))
    (hWe_ker : ∀ e : E_idx,
      M.h_e_raw e *ᵥ
        (deformPairOp
          (deformVertexOp (M := 0) (β := M.β (M.ep_u e)) (lam (M.ep_u e)) 1)
          (deformVertexOp (M := 0) (β := M.β (M.ep_v e)) (lam (M.ep_v e)) 1) *ᵥ
          edgePreimageVec (W_e e)) = 0) :
    let S : V → ℝ := fun v =>
      ∑ F ∈ Finset.univ.erase (0 : Fin (M.s_int v + M.k_out v) → Fin 4), ‖lam v F‖ ^ 2
    let p_box : V → ℝ := fun v => S v / (1 + S v)
    (∀ v : V, (vecInner M.vacSpinVec (M.vertexSpinTerm v *ᵥ M.vacSpinVec)).re ≤ p_box v) ∧
      (∀ e : E_idx,
        (vecInner M.vacSpinVec (M.edgeSpinTerm e *ᵥ M.vacSpinVec)).re ≤
          p_box (M.ep_u e) + p_box (M.ep_v e) - p_box (M.ep_u e) * p_box (M.ep_v e)) ∧
      (∀ v : V, vecInner M.vacSpinVec (M.outputSpinTerm v *ᵥ M.vacSpinVec) = 0) ∧
      0 ≤ (vecInner M.vacSpinVec (M.hamiltonian *ᵥ M.vacSpinVec)).re ∧
      (vecInner M.vacSpinVec (M.hamiltonian *ᵥ M.vacSpinVec)).re ≤
        (3 / 2 : ℝ) * ((∑ v : V, p_box v) / (Fintype.card V : ℝ)) := by
  intro S p_box
  have hv_le : ∀ v : V,
      (vecInner (vertexVacVec (M.b₀ v)) (M.h_v_raw v *ᵥ vertexVacVec (M.b₀ v))).re ≤ p_box v := by
    intro v
    have h1 := (vertex_bell_diagonal_rayleigh_le (W_v v) (hlam0 v)
      (M.h_v_psd v) (M.h_v_le_one v) (hWv_ker v)).2
    rw [hWv_b₀ v] at h1
    exact h1
  have he_le : ∀ e : E_idx,
      (vecInner (edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))
        (M.h_e_raw e *ᵥ edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))).re ≤
        p_box (M.ep_u e) + p_box (M.ep_v e) - p_box (M.ep_u e) * p_box (M.ep_v e) := by
    intro e
    have h1 := (edge_bell_diagonal_rayleigh_le (W_e e)
      (hlam0 (M.ep_u e)) (hlam0 (M.ep_v e))
      (M.h_e_psd e) (M.h_e_le_one e) (hWe_ker e)).2
    rw [(hWe_b₀ e).1, (hWe_b₀ e).2] at h1
    exact h1
  have hp_nonneg : ∀ v : V, 0 ≤ p_box v := fun v => by
    dsimp only [p_box, S]
    have hS0 : 0 ≤ ∑ F ∈ Finset.univ.erase (0 : Fin (M.s_int v + M.k_out v) → Fin 4),
        ‖lam v F‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hv_spin : ∀ v : V,
      (vecInner M.vacSpinVec (M.vertexSpinTerm v *ᵥ M.vacSpinVec)).re ≤ p_box v := by
    intro v
    rw [M.vecInner_vertexSpinTerm_vacSpinVec]
    exact hv_le v
  have he_spin : ∀ e : E_idx,
      (vecInner M.vacSpinVec (M.edgeSpinTerm e *ᵥ M.vacSpinVec)).re ≤
        p_box (M.ep_u e) + p_box (M.ep_v e) - p_box (M.ep_u e) * p_box (M.ep_v e) := by
    intro e
    rw [M.vecInner_edgeSpinTerm_vacSpinVec]
    exact he_le e
  have hpsd := M.posSemidef_hamiltonian
  have hnonneg : 0 ≤ (vecInner M.vacSpinVec (M.hamiltonian *ᵥ M.vacSpinVec)).re :=
    (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg M.vacSpinVec)).1
  refine ⟨hv_spin, he_spin, M.vecInner_outputSpinTerm_vacSpinVec, hnonneg, ?_⟩
  rw [M.vecInner_hamiltonian_vacSpinVec_re]
  have hcardV : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardE : (0 : ℝ) < (Fintype.card E_idx : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hreg_card : 2 * (Fintype.card E_idx : ℝ) = (D : ℝ) * (Fintype.card V : ℝ) := by
    have h1 := hreg (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    by_contra hD0
    have hD_eq : (D : ℝ) = 0 := le_antisymm (not_lt.mp hD0) (Nat.cast_nonneg D)
    rw [hD_eq, zero_mul] at hreg_card
    linarith
  have hsumV : (∑ v : V,
        (vecInner (vertexVacVec (M.b₀ v)) (M.h_v_raw v *ᵥ vertexVacVec (M.b₀ v))).re) ≤
      ∑ v : V, p_box v := Finset.sum_le_sum fun v _ => hv_le v
  have hsumE : (∑ e : E_idx,
        (vecInner (edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))
          (M.h_e_raw e *ᵥ edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))).re) ≤
      (D : ℝ) * ∑ v : V, p_box v := by
    calc _ ≤ ∑ e : E_idx, (p_box (M.ep_u e) + p_box (M.ep_v e)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hprod0 : 0 ≤ p_box (M.ep_u e) * p_box (M.ep_v e) :=
            mul_nonneg (hp_nonneg _) (hp_nonneg _)
          linarith [he_le e]
      _ = (D : ℝ) * ∑ v : V, p_box v := hreg p_box
  have hpart1 : ((1 : ℝ) / (2 * (Fintype.card V : ℝ))) *
      (∑ v : V, (vecInner (vertexVacVec (M.b₀ v)) (M.h_v_raw v *ᵥ vertexVacVec (M.b₀ v))).re) ≤
      (1 / 2 : ℝ) * ((∑ v : V, p_box v) / (Fintype.card V : ℝ)) := by
    calc _ ≤ ((1 : ℝ) / (2 * (Fintype.card V : ℝ))) * (∑ v : V, p_box v) :=
          mul_le_mul_of_nonneg_left hsumV (by positivity)
      _ = (1 / 2 : ℝ) * ((∑ v : V, p_box v) / (Fintype.card V : ℝ)) := by ring
  have hpart2 : ((1 : ℝ) / (2 * (Fintype.card E_idx : ℝ))) *
      (∑ e : E_idx,
        (vecInner (edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))
          (M.h_e_raw e *ᵥ edgeVacVec (M.b₀ (M.ep_u e)) (M.b₀ (M.ep_v e)))).re) ≤
      ((∑ v : V, p_box v) / (Fintype.card V : ℝ)) := by
    calc _ ≤ ((1 : ℝ) / (2 * (Fintype.card E_idx : ℝ))) * ((D : ℝ) * ∑ v : V, p_box v) :=
          mul_le_mul_of_nonneg_left hsumE (by positivity)
      _ = ((1 : ℝ) / ((D : ℝ) * (Fintype.card V : ℝ))) * ((D : ℝ) * ∑ v : V, p_box v) := by
          rw [hreg_card]
      _ = (∑ v : V, p_box v) / (Fintype.card V : ℝ) := by
          field_simp [ne_of_gt hD_pos, ne_of_gt hcardV]
  linarith

end GlobalDistributedHamiltonianTheorems

end
end TruthMines.DistributedPEPSGapObstruction
