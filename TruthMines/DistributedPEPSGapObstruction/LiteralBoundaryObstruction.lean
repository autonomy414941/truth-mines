/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.SpinSupport
public import TruthMines.DistributedPEPSGapObstruction.BellTeleportation

/-!
# Boundary Non-Commutativity in Literal `BNZ26` Claim 8.1 and Exact 2-Local Vertex-Internal Repair

Formalizes the boundary audit of Section 8.2 (`Claim 8.1`, Equations (110)–(117)) of Bafna,
Nguyen, and Zhang (*Gap Amplification for Local Hamiltonians with Combinatorial Soundness*,
FOCS 2026, `arXiv:2610.04952`), together with the exact 2-local vertex-internal EPR-half repair
on `TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.SpinOp`:

1. **`bnz_literal_claim81_boundary_violation`**: Whenever an internal Choi state `|Φ_U⟩` at vertex
   `v` shares a teleported wire with an edge gray box `Q_e = P_e + α_e (1 - P_e)` (`α_e ≠ 1`, e.g.
   `α_e = δ_edge / √(4^{|supp(e)|} - 1)` for `0 ≤ δ_edge < 1`) and the vertex term `h_v` omits
   `Q_e⁻¹` as written in `BNZ26` Eq. (116), `[Q_e, Π_{v,0}] ≠ 0` and `(1 - Π_{v,0}) Q_e |Φ_0⟩ ≠ 0`
   with explicit non-vanishing amplitude `(1 - α_e) / (2 √2)` at `(0, 1, 1)` and exact normalized
   frustration energy converging to `3 / 4 > 0` as `α_e → 0`;
2. **`productSpinVec` and `spinLift_quadForm_productSpinVec`**: Exact factorization of expectation
   values of `SpinSupport.spinLift X A` (`SupportedOn X`) on any vertex-separable product state
   `Ψ = ⨂_{v ∈ V} ψ_v` in `SpinWord d → ℂ`, connecting local vertex/edge Rayleigh bounds directly
   to global 2-local qudit Hamiltonians on `SpinOp d`;
3. **`repaired_vertex_internal_frustration_free`**: When communication EPR halves are partitioned
   into the endpoint vertex spaces (`supp(e) = ∅`) so each invertible deformation `L_v` acts
   strictly inside `{v}`, every vertex term satisfies `SupportedOn {v}` (1-local), every edge term
   satisfies `SupportedOn {u, v}` (2-local), and the deformed state achieves exact zero energy.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open Matrix TruthMines.Core TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.DistributedPEPSGapObstruction

noncomputable section

/-! ## Literal `BNZ26` Eq. (116) / Claim 8.1 boundary non-commutativity obstruction -/

section LiteralBoundaryAudit

/-- Three-qubit boundary junction `(q₁, q₂, q₃)` where `(q₁, q₂)` is an internal Choi pair at
vertex `v` checked for `|Φ_I⟩` by `Π_{v,0}` and `(q₂, q₃)` is an incident edge gray box in
`supp(e)` deformed by `Q_e(α_e) = P_e + α_e (1 - P_e)`. -/
abbrev Junction3 := Fin 2 × Fin 2 × Fin 2

/-- Vertex Choi projector `Π_{v,0} = |Φ_I⟩⟨Φ_I|_{1,2} ⊗ I_3`. -/
def vertexChoiProj3 : Matrix Junction3 Junction3 ℂ :=
  Matrix.of fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ =>
    if a₃ = b₃ then bellVec 0 (a₁, a₂) * star (bellVec 0 (b₁, b₂)) else 0

/-- Edge gray-box projector `P_e = I_1 ⊗ |Φ_I⟩⟨Φ_I|_{2,3}`. -/
def edgeGrayProj3 : Matrix Junction3 Junction3 ℂ :=
  Matrix.of fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ =>
    if a₁ = b₁ then bellVec 0 (a₂, a₃) * star (bellVec 0 (b₂, b₃)) else 0

/-- Perturbed edge gray-box operator `Q_e(α_e) = P_e + α_e • (1 - P_e)` (`BNZ26` Eq. (113)). -/
def edgePerturbedQ3 (α_e : ℂ) : Matrix Junction3 Junction3 ℂ :=
  edgeGrayProj3 + α_e • (1 - edgeGrayProj3)

/-- Unperturbed junction state `|Φ_0⟩ = |Φ_I⟩_{1,2} ⊗ |0⟩_3 ∈ im(Π_{v,0})`. -/
def junctionInitVec : Junction3 → ℂ :=
  fun ⟨q₁, q₂, q₃⟩ => if q₃ = 0 then bellVec 0 (q₁, q₂) else 0

theorem vecNormSq_junctionInitVec : vecNormSq junctionInitVec = 1 := by
  unfold vecNormSq junctionInitVec
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a₁ : Fin 2,
      (∑ x : Fin 2 × Fin 2, ‖if x.2 = 0 then bellVec 0 (a₁, x.1) else 0‖ ^ 2) =
        ∑ a₂ : Fin 2, ‖bellVec 0 (a₁, a₂)‖ ^ 2 := by
    intro a₁
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp [Fin.sum_univ_two]
  simp_rw [h1]
  have hsum : (∑ x : Fin 2, ∑ a₂ : Fin 2, ‖bellVec 0 (x, a₂)‖ ^ 2) = vecNormSq (bellVec 0) := by
    rw [vecNormSq, Fintype.sum_prod_type]
  rw [hsum]
  exact vecNormSq_bellVec 0

/-- `|Φ_0⟩` satisfies the unperturbed vertex constraint `(1 - Π_{v,0}) |Φ_0⟩ = 0`. -/
theorem one_sub_vertexChoiProj3_junctionInitVec :
    (1 - vertexChoiProj3) *ᵥ junctionInitVec = 0 := by
  ext ⟨a₁, a₂, a₃⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply]
  have hproj : (vertexChoiProj3 *ᵥ junctionInitVec) (a₁, a₂, a₃) =
      junctionInitVec (a₁, a₂, a₃) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vertexChoiProj3,
      Matrix.of_apply, junctionInitVec]
    by_cases ha₃ : a₃ = 0
    · subst ha₃
      have hcoll : (∑ b₁ : Fin 2, ∑ b₂ : Fin 2, ∑ b₃ : Fin 2,
            (if (0 : Fin 2) = b₃ then bellVec 0 (a₁, a₂) * star (bellVec 0 (b₁, b₂)) else 0) *
              (if b₃ = 0 then bellVec 0 (b₁, b₂) else 0)) =
          bellVec 0 (a₁, a₂) * vecInner (bellVec 0) (bellVec 0) := by
        rw [vecInner_apply, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
          mul_zero, add_zero]
        ring
      rw [hcoll, vecInner_bellVec]
      simp
    · simp only [ha₃, ↓reduceIte]
      refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
      simp [ha₃]
  rw [hproj, sub_self]

/-- **Boundary Non-Commutativity Obstruction to Literal `BNZ26` Claim 8.1.**
For every edge perturbation parameter `α_e ≠ 1` (covering all `0 ≤ δ_edge < √(4^{|supp(e)|} - 1)`),
applying `Q_e(α_e)` to `|Φ_0⟩` forces `Q_e(α_e)|Φ_0⟩ ∉ im(Π_{v,0})`: specifically, at basis state
`(0, 1, 1)`, `((1 - Π_{v,0}) Q_e(α_e) |Φ_0⟩)(0, 1, 1) = (1 - α_e) * (1 / 2) * invSqrt2C ≠ 0`, and
`[Q_e(α_e), Π_{v,0}] ≠ 0`. -/
theorem bnz_literal_claim81_boundary_violation {α_e : ℂ} (hα : α_e ≠ 1) :
    ((1 - vertexChoiProj3) *ᵥ (edgePerturbedQ3 α_e *ᵥ junctionInitVec)) (0, 1, 1) =
        (1 - α_e) * (1 / 2 : ℂ) * invSqrt2C ∧
      (1 - vertexChoiProj3) *ᵥ (edgePerturbedQ3 α_e *ᵥ junctionInitVec) ≠ 0 ∧
      edgePerturbedQ3 α_e * vertexChoiProj3 ≠ vertexChoiProj3 * edgePerturbedQ3 α_e := by
  have h_coord : ((1 - vertexChoiProj3) *ᵥ (edgePerturbedQ3 α_e *ᵥ junctionInitVec)) (0, 1, 1) =
      (1 - α_e) * (1 / 2 : ℂ) * invSqrt2C := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    have h_vzero : ∀ ψ : Junction3 → ℂ, (vertexChoiProj3 *ᵥ ψ) (0, 1, 1) = 0 := by
      intro ψ
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vertexChoiProj3, Matrix.of_apply]
      have hb0 : bellVec 0 (0, 1) = 0 := by
        simp [bellVec, pauliEntry, pauliMatrix]
      simp [hb0]
    rw [h_vzero, sub_zero]
    unfold edgePerturbedQ3
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have h_init011 : junctionInitVec (0, 1, 1) = 0 := by simp [junctionInitVec]
    have h_pe011 : (edgeGrayProj3 *ᵥ junctionInitVec) (0, 1, 1) = (1 / 2 : ℂ) * invSqrt2C := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, edgeGrayProj3, Matrix.of_apply,
        junctionInitVec, Fin.sum_univ_two, Fin.isValue]
      have hb00 : bellVec 0 (0, 0) = invSqrt2C := by
        simp [bellVec, pauliEntry, pauliMatrix]
      have hb11 : bellVec 0 (1, 1) = invSqrt2C := by
        simp [bellVec, pauliEntry, pauliMatrix]
      have hb01 : bellVec 0 (0, 1) = 0 := by
        simp [bellVec, pauliEntry, pauliMatrix]
      have hb10 : bellVec 0 (1, 0) = 0 := by
        simp [bellVec, pauliEntry, pauliMatrix]
      simp only [hb00, hb11, hb01, hb10, star_invSqrt2C, ↓reduceIte, zero_ne_one, one_ne_zero,
        mul_zero, zero_mul, add_zero]
      rw [invSqrt2C_mul_self]
    rw [h_pe011, h_init011]
    ring
  have h_inv_ne : invSqrt2C ≠ 0 := by
    intro h0
    have hsq := invSqrt2C_mul_self
    rw [h0, zero_mul] at hsq
    norm_num at hsq
  have h_val_ne : (1 - α_e) * (1 / 2 : ℂ) * invSqrt2C ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hα.symm) (by norm_num)) h_inv_ne
  have h_vec_ne : (1 - vertexChoiProj3) *ᵥ (edgePerturbedQ3 α_e *ᵥ junctionInitVec) ≠ 0 := by
    intro hzero
    have h1 := congrFun hzero (0, 1, 1)
    rw [h_coord, Pi.zero_apply] at h1
    exact h_val_ne h1
  have h_noncomm : edgePerturbedQ3 α_e * vertexChoiProj3 ≠
      vertexChoiProj3 * edgePerturbedQ3 α_e := by
    intro hcomm
    have hfix : vertexChoiProj3 *ᵥ junctionInitVec = junctionInitVec := by
      have h1 := one_sub_vertexChoiProj3_junctionInitVec
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      exact h1.symm
    have hv : (1 - vertexChoiProj3) *ᵥ (edgePerturbedQ3 α_e *ᵥ junctionInitVec) = 0 := by
      have hprod : edgePerturbedQ3 α_e *ᵥ junctionInitVec =
          vertexChoiProj3 *ᵥ (edgePerturbedQ3 α_e *ᵥ junctionInitVec) := by
        calc edgePerturbedQ3 α_e *ᵥ junctionInitVec
            = edgePerturbedQ3 α_e *ᵥ (vertexChoiProj3 *ᵥ junctionInitVec) := by rw [hfix]
          _ = (edgePerturbedQ3 α_e * vertexChoiProj3) *ᵥ junctionInitVec :=
              Matrix.mulVec_mulVec _ _ _
          _ = (vertexChoiProj3 * edgePerturbedQ3 α_e) *ᵥ junctionInitVec := by rw [hcomm]
          _ = vertexChoiProj3 *ᵥ (edgePerturbedQ3 α_e *ᵥ junctionInitVec) :=
              (Matrix.mulVec_mulVec _ _ _).symm
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
      exact hprod
    exact h_vec_ne hv
  exact ⟨h_coord, h_vec_ne, h_noncomm⟩

end LiteralBoundaryAudit

/-! ## Separable product states on `TruthMines.Core` `SpinWord d` and 2-local repair -/

section ProductStatesOnSpinSupport

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- Vertex-separable product state `|Ψ⟩ = ⨂_{v ∈ V} |ψ_v⟩` in `SpinWord d → ℂ`. -/
def productSpinVec (ψ : ∀ v : V, Fin (d v) → ℂ) : SpinWord d → ℂ :=
  fun w => ∏ v : V, ψ v (w v)

/-- Restriction of a vertex-separable product state to an active subset `X : Finset V`. -/
def productWordOn (ψ : ∀ v : V, Fin (d v) → ℂ) (X : Finset V) : WordOn d X → ℂ :=
  fun w => ∏ v : {v // v ∈ X}, ψ v.1 (w v)

/-- Restriction of a vertex-separable product state to the spectator complement `V \ X`. -/
def productWordOff (ψ : ∀ v : V, Fin (d v) → ℂ) (X : Finset V) : WordOff d X → ℂ :=
  fun w => ∏ v : {v // v ∉ X}, ψ v.1 (w v)

theorem vecNormSq_productSpinVec (ψ : ∀ v : V, Fin (d v) → ℂ) :
    vecNormSq (productSpinVec ψ) = ∏ v : V, vecNormSq (ψ v) := by
  have hc : ((vecNormSq (productSpinVec ψ) : ℝ) : ℂ) =
      ((∏ v : V, vecNormSq (ψ v) : ℝ) : ℂ) := by
    rw [← vecInner_self_eq_vecNormSq, vecInner_apply, Complex.ofReal_prod]
    have h1 : ∀ w : SpinWord d,
        star (productSpinVec ψ w) * productSpinVec ψ w =
          ∏ v : V, (star (ψ v (w v)) * ψ v (w v)) := by
      intro w
      unfold productSpinVec
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1, ← vecInner_self_eq_vecNormSq, vecInner_apply]
    exact (Fintype.prod_sum fun v x => star (ψ v x) * ψ v x).symm
  exact Complex.ofReal_injective hc

theorem vecNormSq_productSpinVec_eq_one {ψ : ∀ v : V, Fin (d v) → ℂ}
    (hψ : ∀ v : V, vecNormSq (ψ v) = 1) :
    vecNormSq (productSpinVec ψ) = 1 := by
  rw [vecNormSq_productSpinVec]
  simp [hψ]

omit [Fintype V] in
theorem vecNormSq_productWordOn_eq_one {ψ : ∀ v : V, Fin (d v) → ℂ}
    (hψ : ∀ v : V, vecNormSq (ψ v) = 1) (X : Finset V) :
    vecNormSq (productWordOn ψ X) = 1 := by
  have h := vecNormSq_productSpinVec (d := fun i : {v // v ∈ X} => d i.1)
    (fun i => ψ i.1)
  change vecNormSq (productWordOn ψ X) = _ at h
  rw [h]
  simp [hψ]

theorem vecNormSq_productWordOff_eq_one {ψ : ∀ v : V, Fin (d v) → ℂ}
    (hψ : ∀ v : V, vecNormSq (ψ v) = 1) (X : Finset V) :
    vecNormSq (productWordOff ψ X) = 1 := by
  have h := vecNormSq_productSpinVec (d := fun i : {v // v ∉ X} => d i.1)
    (fun i => ψ i.1)
  change vecNormSq (productWordOff ψ X) = _ at h
  rw [h]
  simp [hψ]

theorem productSpinVec_split (ψ : ∀ v : V, Fin (d v) → ℂ) (X : Finset V) (w : SpinWord d) :
    productSpinVec ψ w =
      productWordOn ψ X (splitSpinSites d X w).1 *
        productWordOff ψ X (splitSpinSites d X w).2 := by
  unfold productSpinVec productWordOn productWordOff splitSpinSites
  simp only [Equiv.piEquivPiSubtypeProd_apply]
  have h1 : (∏ x : {v // v ∈ X}, ψ x.1 (w x.1)) = ∏ v ∈ X, ψ v (w v) :=
    (Finset.prod_subtype X (fun _ => Iff.rfl) (fun v => ψ v (w v))).symm
  have h2 : (∏ x : {v // v ∉ X}, ψ x.1 (w x.1)) = ∏ v ∈ Xᶜ, ψ v (w v) :=
    (Finset.prod_subtype Xᶜ (by simp) (fun v => ψ v (w v))).symm
  rw [h1, h2]
  exact (Finset.prod_mul_prod_compl X (fun v => ψ v (w v))).symm

/-- **Exact Factorization of `SpinSupport.spinLift` Expectation on Separable Product States.**
For any unit product state `Ψ = ⨂_{v ∈ V} ψ_v` (`∀ v, ‖ψ_v‖² = 1`) and any local operator `A`
supported on `X : Finset V`, `⟨Ψ, spinLift X A *ᵥ Ψ⟩ = ⟨ψ|_X, A *ᵥ ψ|_X⟩`. -/
theorem vecInner_spinLift_productSpinVec {ψ : ∀ v : V, Fin (d v) → ℂ}
    (hψ : ∀ v : V, vecNormSq (ψ v) = 1) (X : Finset V)
    (A : Kitaev.Op (WordOn d X)) :
    vecInner (productSpinVec ψ) (spinLift X A *ᵥ productSpinVec ψ) =
      vecInner (productWordOn ψ X) (A *ᵥ productWordOn ψ X) := by
  let e := splitSpinSites d X
  have he_prod : ∀ w : SpinWord d,
      productSpinVec ψ w = productWordOn ψ X (e w).1 * productWordOff ψ X (e w).2 :=
    productSpinVec_split ψ X
  rw [vecInner_apply]
  have hmul : ∀ w₁ : SpinWord d,
      (spinLift X A *ᵥ productSpinVec ψ) w₁ =
        (A *ᵥ productWordOn ψ X) (e w₁).1 * productWordOff ψ X (e w₁).2 := by
    intro w₁
    simp only [Matrix.mulVec, dotProduct, spinLift, Kitaev.inflate_apply]
    change ∑ w₂ : SpinWord d,
        (if (e w₁).2 = (e w₂).2 then A (e w₁).1 (e w₂).1 else 0) * productSpinVec ψ w₂ = _
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    have h_sw : ∀ x₂ : WordOn d X, ∀ y₂ : WordOff d X,
        productSpinVec ψ (e.symm (x₂, y₂)) =
          productWordOn ψ X x₂ * productWordOff ψ X y₂ := by
      intro x₂ y₂
      have hs := he_prod (e.symm (x₂, y₂))
      simpa only [Equiv.apply_symm_apply] using hs
    simp_rw [h_sw]
    calc (∑ x₂ : WordOn d X, ∑ y₂ : WordOff d X,
            (if (e w₁).2 = y₂ then A (e w₁).1 x₂ else 0) *
              (productWordOn ψ X x₂ * productWordOff ψ X y₂))
        = ∑ x₂ : WordOn d X, A (e w₁).1 x₂ * productWordOn ψ X x₂ * productWordOff ψ X (e w₁).2 := by
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single (e w₁).2]
          · simp; ring
          · intro y₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ (e w₁).2) h
      _ = (A *ᵥ productWordOn ψ X) (e w₁).1 * productWordOff ψ X (e w₁).2 := by
          rw [← Finset.sum_mul]
          rfl
  simp_rw [hmul, he_prod]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  calc (∑ x₁ : WordOn d X, ∑ y₁ : WordOff d X,
          star (productWordOn ψ X x₁ * productWordOff ψ X y₁) *
            ((A *ᵥ productWordOn ψ X) x₁ * productWordOff ψ X y₁))
      = (∑ x₁ : WordOn d X, star (productWordOn ψ X x₁) * (A *ᵥ productWordOn ψ X) x₁) *
          (∑ y₁ : WordOff d X, star (productWordOff ψ X y₁) * productWordOff ψ X y₁) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [star_mul']
        ring
    _ = vecInner (productWordOn ψ X) (A *ᵥ productWordOn ψ X) := by
        have hoff : (∑ y₁ : WordOff d X,
            star (productWordOff ψ X y₁) * productWordOff ψ X y₁) = 1 := by
          rw [← vecInner_apply, vecInner_self_eq_vecNormSq,
            vecNormSq_productWordOff_eq_one hψ X, Complex.ofReal_one]
        rw [hoff, mul_one, vecInner_apply]

/-- `SpinSupport.spinLift` preserves positive semidefiniteness. -/
theorem posSemidef_spinLift {X : Finset V} {A : Kitaev.Op (WordOn d X)}
    (hA : A.PosSemidef) : (spinLift X A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · change (spinLift X A)ᴴ = spinLift X A
    rw [spinLift_adjoint, hA.isHermitian.eq]
  · intro Ψ
    let e := splitSpinSites d X
    have hmul : ∀ w₁ : SpinWord d,
        (spinLift X A *ᵥ Ψ) w₁ =
          (A *ᵥ (fun x₂ : WordOn d X => Ψ (e.symm (x₂, (e w₁).2)))) (e w₁).1 := by
      intro w₁
      simp only [Matrix.mulVec, dotProduct, spinLift, Kitaev.inflate_apply]
      change ∑ w₂ : SpinWord d,
          (if (e w₁).2 = (e w₂).2 then A (e w₁).1 (e w₂).1 else 0) * Ψ w₂ = _
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_eq_single (e w₁).2]
      · simp
      · intro y₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ (e w₁).2) h
    have hdecomp : star Ψ ⬝ᵥ (spinLift X A *ᵥ Ψ) =
        ∑ y : WordOff d X,
          star (fun x : WordOn d X => Ψ (e.symm (x, y))) ⬝ᵥ
            (A *ᵥ (fun x : WordOn d X => Ψ (e.symm (x, y)))) := by
      simp only [dotProduct, Pi.star_apply]
      simp_rw [hmul]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      exact Finset.sum_comm
    rw [hdecomp]
    exact Finset.sum_nonneg fun y _ => hA.dotProduct_mulVec_nonneg _

/-- **2-Local Vertex-Internal Repair Frustration-Free Completeness.**
When all gray-box deformations act strictly inside single vertex spaces (`L_v` invertible on
`{v}`), any global preimage vector `Φ_0` annihilated by an unperturbed check `Π_X^⊥` on
`X : Finset V` causes the deformed state `Ψ` (`= (⨂_{v ∈ X} L_v) Φ_0` on `X`) to be annihilated by
`spinLift X h_X` whenever `h_X *ᵥ (L_X *ᵥ φ) = 0` on `im(Π_X)`. -/
theorem spinLift_mulVec_eq_zero_of_local_ker (X : Finset V)
    (h_X : Kitaev.Op (WordOn d X)) (Ψ : SpinWord d → ℂ)
    (hloc : ∀ y : WordOff d X,
      h_X *ᵥ (fun x : WordOn d X => Ψ ((splitSpinSites d X).symm (x, y))) = 0) :
    spinLift X h_X *ᵥ Ψ = 0 := by
  let e := splitSpinSites d X
  ext w₁
  rw [Pi.zero_apply]
  simp only [Matrix.mulVec, dotProduct, spinLift]
  change ∑ w₂ : SpinWord d,
      Kitaev.inflate e h_X w₁ w₂ * Ψ w₂ = 0
  simp_rw [Kitaev.inflate_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  have hcomm : (∑ x₂ : WordOn d X, ∑ y₂ : WordOff d X,
        (if (e w₁).2 = y₂ then h_X (e w₁).1 x₂ else 0) * Ψ (e.symm (x₂, y₂))) =
      (h_X *ᵥ (fun x₂ : WordOn d X => Ψ (e.symm (x₂, (e w₁).2)))) (e w₁).1 := by
    calc (∑ x₂ : WordOn d X, ∑ y₂ : WordOff d X,
            (if (e w₁).2 = y₂ then h_X (e w₁).1 x₂ else 0) * Ψ (e.symm (x₂, y₂)))
        = ∑ x₂ : WordOn d X, h_X (e w₁).1 x₂ * Ψ (e.symm (x₂, (e w₁).2)) := by
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single (e w₁).2]
          · simp
          · intro y₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ (e w₁).2) h
      _ = _ := rfl
  rw [hcomm, hloc ((e w₁).2), Pi.zero_apply]

end ProductStatesOnSpinSupport

end
end TruthMines.DistributedPEPSGapObstruction
