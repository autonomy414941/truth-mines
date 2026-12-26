module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TruthMines.Results.MagicHierarchyGaugedCollapse.UnitarySynthesis

/-!
# Clean-Ancilla `A_1^QC` and Depth-1 `A_2^CQ(1)` Collapses for Characteristic-2 Gauged States

Machine-checked proofs of the two characteristic-2 Magic Hierarchy state-preparation
theorems specified in `Statement.lean`:

1. `charTwoGaugedCleanA1QC_proof : Claim.charTwoGaugedCleanA1QC`
2. `charTwoGaugedCleanA2CQDepthOne_proof : Claim.charTwoGaugedCleanA2CQDepthOne`
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MagicHierarchyGaugedCollapse

open Matrix
open scoped BigOperators

/-! ## 1. Diagonal `mulVec` and Parallel `r`-Wire Hadamard Layer -/

theorem diagonal_mulVec_apply {α : Type} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (ψ : α → ℂ) (x : α) :
    (Matrix.diagonal d *ᵥ ψ) x = d x * ψ x := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [Matrix.diagonal_apply_ne _ hyx.symm]
  · intro h; exact (h (Finset.mem_univ x)).elim

/-- Parallel Hadamard layer `H^{⊗ r}` on `Fin r`. -/
def hadamardAll (r : ℕ) : Op (Fin r) :=
  ((List.finRange r).map fun i => singleH i).prod

theorem supportedOn_univ {ι : Type} [Fintype ι] [DecidableEq ι] (U : Op ι) :
    SupportedOn Finset.univ U := by
  refine ⟨Matrix.of fun x y =>
    U (fun i => x ⟨i, Finset.mem_univ i⟩) (fun i => y ⟨i, Finset.mem_univ i⟩), ?_⟩
  intro x y
  simp

theorem isShallowCircuit_hadamardAll (r : ℕ) :
    IsShallowCircuit 1 (hadamardAll r) := by
  dsimp [hadamardAll, singleH]
  refine isShallowCircuit_list_parallel 1 (List.finRange r)
    (fun _ => Fin 1) (fun i => singleWireEmb i) (fun _ => hadamard1) ?_ ?_
  · refine (List.nodup_finRange r).pairwise_of_forall_ne fun i _ j _ hij => ?_
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
    exact hij heq.symm
  · intro _ _
    exact IsShallowCircuit.of_isTwoQubitLayer
      (isTwoQubitLayer_of_supportedOn Finset.univ (by simp) hadamard1_mem_unitaryGroup
        (supportedOn_univ hadamard1))

theorem isCliffordUnitary_hadamardAll (r : ℕ) :
    IsCliffordUnitary (hadamardAll r) := by
  dsimp [hadamardAll]
  refine IsCliffordUnitary.list_prod fun C hC => ?_
  rcases List.mem_map.mp hC with ⟨i, _, rfl⟩
  exact isCliffordUnitary_singleH i

theorem hadamardAll_mulVec_zeroState (r : ℕ) :
    hadamardAll r *ᵥ zeroState (Fin r) =
      fun _ : Bits (Fin r) => (((Real.sqrt 2 : ℂ) ^ r)⁻¹) := by
  let partialState (S : Finset (Fin r)) : State (Fin r) :=
    fun u => if ∀ j ∉ S, u j = 0 then (((Real.sqrt 2 : ℂ) ^ S.card)⁻¹) else 0
  have hstep : ∀ (l : List (Fin r)), l.Nodup →
      ((l.map fun i => singleH i).prod *ᵥ zeroState (Fin r)) = partialState l.toFinset := by
    intro l
    induction l with
    | nil =>
        intro _
        ext u
        simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec, List.toFinset_nil]
        dsimp [partialState, zeroState]
        simp only [pow_zero, inv_one]
        have hiff : (u = 0) ↔ (∀ j ∉ (∅ : Finset (Fin r)), u j = 0) :=
          ⟨fun h j _ => congrFun h j, fun h => funext fun j => h j (Finset.notMem_empty j)⟩
        by_cases hu : u = 0
        · rw [ite_eq_left hu, ite_eq_left (hiff.mp hu)]
        · rw [ite_eq_right hu, ite_eq_right (mt hiff.mpr hu)]
    | cons i rest ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨hi_not, hrest_nd⟩
        rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih hrest_nd]
        set S := rest.toFinset
        have hi_not_S : i ∉ S := by simpa [S] using hi_not
        ext u
        dsimp [singleH]
        rw [embedOp_mulVec]
        let e : Fin 2 ≃ Bits (Fin 1) :=
          { toFun := fun b _ => b
            invFun := fun z => z 0
            left_inv := fun _ => rfl
            right_inv := fun z => funext fun k => by rw [Subsingleton.elim k 0] }
        rw [← Equiv.sum_comp e, Fin.sum_univ_two]
        have hpatch : ∀ b : Fin 2,
            patchBits (singleWireEmb i) u (e b) = Function.update u i b := by
          intro b
          refine funext fun j => ?_
          by_cases hji : j = i
          · subst hji
            have h1 := patchBits_embed (singleWireEmb j) u (e b) 0
            have hs0 : singleWireEmb j 0 = j := rfl
            rw [hs0] at h1
            simpa [e] using h1
          · have hnot : j ∉ Finset.univ.image (singleWireEmb i) := by
              have hs0 : singleWireEmb i 0 = i := rfl
              simp [hs0, hji]
            rw [patchBits_outside _ _ _ hnot, Function.update_of_ne hji]
        rw [hpatch 0, hpatch 1]
        have h1_zero : partialState S (Function.update u i 1) = 0 := by
          dsimp [partialState]
          refine ite_eq_right fun hc => ?_
          have := hc i hi_not_S
          simp at this
        rw [h1_zero, mul_zero, add_zero]
        have hhad0 : hadamard1 (u ∘ singleWireEmb i) (e 0) = ((Real.sqrt 2 : ℂ)⁻¹) := by
          dsimp [hadamard1, e]
          simp
        rw [hhad0]
        have hS' : (i :: rest).toFinset = insert i S := by simp [S]
        rw [hS']
        dsimp [partialState]
        by_cases hall : ∀ j ∉ insert i S, u j = 0
        · have hall0 : ∀ j ∉ S, Function.update u i 0 j = 0 := by
            intro j hjS
            by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji]
              exact hall j (by simp [Finset.mem_insert, hji, hjS])
          rw [ite_eq_left hall0, ite_eq_left hall, Finset.card_insert_of_notMem hi_not_S,
            pow_succ', _root_.mul_inv_rev, mul_comm ((Real.sqrt 2 : ℂ)⁻¹)]
        · have hnot0 : ¬ ∀ j ∉ S, Function.update u i 0 j = 0 := by
            intro hc
            apply hall
            intro j hj_ins
            have hji : j ≠ i := fun h => hj_ins (h ▸ Finset.mem_insert_self i S)
            have hjS : j ∉ S := fun h => hj_ins (Finset.mem_insert_of_mem h)
            have := hc j hjS
            rwa [Function.update_of_ne hji] at this
          rw [ite_eq_right hnot0, ite_eq_right hall, mul_zero]
  have hfin := hstep (List.finRange r) (List.nodup_finRange r)
  have huniv : (List.finRange r).toFinset = (Finset.univ : Finset (Fin r)) := by
    ext j; simp
  change ((List.finRange r).map fun i => singleH i).prod *ᵥ zeroState (Fin r) = _
  rw [hfin]
  ext u
  dsimp [partialState]
  rw [huniv]
  simp

/-! ## 2. Clean-Ancilla Subspace Transfer Clifford -/

/-- `ZMod 2`-linear sheer `(x, u) ↦ (x + T u, u)` on `(Fin n ⊕ Fin r) → ZMod 2`. -/
def addTEquiv {r n : ℕ} (T : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ((Fin n ⊕ Fin r) → ZMod 2) ≃ₗ[ZMod 2] ((Fin n ⊕ Fin r) → ZMod 2) where
  toFun v := Sum.elim ((v ∘ Sum.inl) + T (v ∘ Sum.inr)) (v ∘ Sum.inr)
  invFun v := Sum.elim ((v ∘ Sum.inl) + T (v ∘ Sum.inr)) (v ∘ Sum.inr)
  map_add' v₁ v₂ := by
    ext w
    cases w with
    | inl i =>
        change (v₁ (Sum.inl i) + v₂ (Sum.inl i)) + T ((v₁ ∘ Sum.inr) + (v₂ ∘ Sum.inr)) i =
          (v₁ (Sum.inl i) + T (v₁ ∘ Sum.inr) i) + (v₂ (Sum.inl i) + T (v₂ ∘ Sum.inr) i)
        rw [map_add, Pi.add_apply]
        ring
    | inr j => rfl
  map_smul' c v := by
    ext w
    cases w with
    | inl i =>
        change c * v (Sum.inl i) + T (c • (v ∘ Sum.inr)) i =
          c * (v (Sum.inl i) + T (v ∘ Sum.inr) i)
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        ring
    | inr j => rfl
  left_inv v := by
    ext w
    cases w with
    | inl i =>
        change (v (Sum.inl i) + T (v ∘ Sum.inr) i) + T (v ∘ Sum.inr) i = v (Sum.inl i)
        have hadd : (v (Sum.inl i) + T (v ∘ Sum.inr) i) + T (v ∘ Sum.inr) i =
            v (Sum.inl i) + (T (v ∘ Sum.inr) i + T (v ∘ Sum.inr) i) := by ring
        rw [hadd]
        have h2 : T (v ∘ Sum.inr) i + T (v ∘ Sum.inr) i = 0 := by
          rcases zmod2_eq_zero_or_one (T (v ∘ Sum.inr) i) with h0 | h1
          · rw [h0]; decide
          · rw [h1]; decide
        rw [h2, add_zero]
    | inr j => rfl
  right_inv v := by
    ext w
    cases w with
    | inl i =>
        change (v (Sum.inl i) + T (v ∘ Sum.inr) i) + T (v ∘ Sum.inr) i = v (Sum.inl i)
        have hadd : (v (Sum.inl i) + T (v ∘ Sum.inr) i) + T (v ∘ Sum.inr) i =
            v (Sum.inl i) + (T (v ∘ Sum.inr) i + T (v ∘ Sum.inr) i) := by ring
        rw [hadd]
        have h2 : T (v ∘ Sum.inr) i + T (v ∘ Sum.inr) i = 0 := by
          rcases zmod2_eq_zero_or_one (T (v ∘ Sum.inr) i) with h0 | h1
          · rw [h0]; decide
          · rw [h1]; decide
        rw [h2, add_zero]
    | inr j => rfl

/-- `ZMod 2`-linear sheer `(x, u) ↦ (x, u + R x)` on `(Fin n ⊕ Fin r) → ZMod 2`. -/
def addREquiv {r n : ℕ} (R : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) :
    ((Fin n ⊕ Fin r) → ZMod 2) ≃ₗ[ZMod 2] ((Fin n ⊕ Fin r) → ZMod 2) where
  toFun v := Sum.elim (v ∘ Sum.inl) ((v ∘ Sum.inr) + R (v ∘ Sum.inl))
  invFun v := Sum.elim (v ∘ Sum.inl) ((v ∘ Sum.inr) + R (v ∘ Sum.inl))
  map_add' v₁ v₂ := by
    ext w
    cases w with
    | inl i => rfl
    | inr j =>
        change (v₁ (Sum.inr j) + v₂ (Sum.inr j)) + R ((v₁ ∘ Sum.inl) + (v₂ ∘ Sum.inl)) j =
          (v₁ (Sum.inr j) + R (v₁ ∘ Sum.inl) j) + (v₂ (Sum.inr j) + R (v₂ ∘ Sum.inl) j)
        rw [map_add, Pi.add_apply]
        ring
  map_smul' c v := by
    ext w
    cases w with
    | inl i => rfl
    | inr j =>
        change c * v (Sum.inr j) + R (c • (v ∘ Sum.inl)) j =
          c * (v (Sum.inr j) + R (v ∘ Sum.inl) j)
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        ring
  left_inv v := by
    ext w
    cases w with
    | inl i => rfl
    | inr j =>
        change (v (Sum.inr j) + R (v ∘ Sum.inl) j) + R (v ∘ Sum.inl) j = v (Sum.inr j)
        have hadd : (v (Sum.inr j) + R (v ∘ Sum.inl) j) + R (v ∘ Sum.inl) j =
            v (Sum.inr j) + (R (v ∘ Sum.inl) j + R (v ∘ Sum.inl) j) := by ring
        rw [hadd]
        have h2 : R (v ∘ Sum.inl) j + R (v ∘ Sum.inl) j = 0 := by
          rcases zmod2_eq_zero_or_one (R (v ∘ Sum.inl) j) with h0 | h1
          · rw [h0]; decide
          · rw [h1]; decide
        rw [h2, add_zero]
  right_inv v := by
    ext w
    cases w with
    | inl i => rfl
    | inr j =>
        change (v (Sum.inr j) + R (v ∘ Sum.inl) j) + R (v ∘ Sum.inl) j = v (Sum.inr j)
        have hadd : (v (Sum.inr j) + R (v ∘ Sum.inl) j) + R (v ∘ Sum.inl) j =
            v (Sum.inr j) + (R (v ∘ Sum.inl) j + R (v ∘ Sum.inl) j) := by ring
        rw [hadd]
        have h2 : R (v ∘ Sum.inl) j + R (v ∘ Sum.inl) j = 0 := by
          rcases zmod2_eq_zero_or_one (R (v ∘ Sum.inl) j) with h0 | h1
          · rw [h0]; decide
          · rw [h1]; decide
        rw [h2, add_zero]

theorem exists_transferClifford {r n : ℕ}
    (T : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (hT : Function.Injective T) :
    ∃ L : ((Fin n ⊕ Fin r) → ZMod 2) ≃ₗ[ZMod 2] ((Fin n ⊕ Fin r) → ZMod 2),
      ∀ Φ : (Fin r → ZMod 2) → ℝ,
        linearPermOp L *ᵥ
          tensorState (zeroState (Fin n))
            (fun b : Bits (Fin r) =>
              (((Real.sqrt 2 : ℂ) ^ r)⁻¹) *
                Complex.exp (Complex.I * (Φ (bitsEquivZMod2 (Fin r) b) : ℂ))) =
        tensorState (charTwoGaugedState T Φ) (zeroState (Fin r)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr hT
  rcases LinearMap.exists_leftInverse_of_injective T hker with ⟨R, hRT⟩
  let L := (addTEquiv T).trans (addREquiv R)
  refine ⟨L, fun Φ => ?_⟩
  ext w
  rw [linearPermOp_mulVec]
  dsimp [tensorState, zeroState, charTwoGaugedState]
  set x : Bits (Fin n) := w ∘ Sum.inl
  set y : Bits (Fin r) := w ∘ Sum.inr
  set vx : Fin n → ZMod 2 := bitsEquivZMod2 (Fin n) x
  set vy : Fin r → ZMod 2 := bitsEquivZMod2 (Fin r) y
  set pre := (bitsEquivZMod2 (Fin n ⊕ Fin r)).symm (L.symm (bitsEquivZMod2 (Fin n ⊕ Fin r) w))
  have hpre_zmod : bitsEquivZMod2 (Fin n ⊕ Fin r) pre = L.symm (bitsEquivZMod2 (Fin n ⊕ Fin r) w) :=
    (bitsEquivZMod2 (Fin n ⊕ Fin r)).apply_symm_apply _
  have hpre_L : bitsEquivZMod2 (Fin n) (pre ∘ Sum.inl) = vx + T (vy + R vx) := by
    ext i
    exact congrFun hpre_zmod (Sum.inl i)
  have hpre_R : bitsEquivZMod2 (Fin r) (pre ∘ Sum.inr) = vy + R vx := by
    ext j
    exact congrFun hpre_zmod (Sum.inr j)
  by_cases hy0 : y = 0
  · rw [ite_eq_left hy0, mul_one]
    have hvy0 : vy = 0 := by simp [vy, hy0]
    by_cases hpre0 : pre ∘ Sum.inl = 0
    · rw [ite_eq_left hpre0, one_mul]
      have hvx_eq : vx = T (R vx) := by
        have h0 : bitsEquivZMod2 (Fin n) (pre ∘ Sum.inl) = 0 := by simp [hpre0]
        rw [hpre_L, hvy0, zero_add] at h0
        exact (zmod2_vec_add_eq_zero_iff.mp h0).symm
      rw [hpre_R, hvy0, zero_add]
      congr 1
      symm
      rw [Finset.sum_eq_single (R vx)]
      · have hTu : zmod2VecToBits (T (R vx)) = x := by
          rw [← hvx_eq, ← bitsEquivZMod2_symm_eq_zmod2VecToBits]
          exact (bitsEquivZMod2 (Fin n)).symm_apply_apply x
        rw [ite_eq_left hTu]
      · intro u _ hu
        have hne : zmod2VecToBits (T u) ≠ x := by
          intro hc
          apply hu
          have h1 : T u = vx := by
            dsimp [vx]
            rw [← hc, ← bitsEquivZMod2_symm_eq_zmod2VecToBits]
            exact ((bitsEquivZMod2 (Fin n)).apply_symm_apply (T u)).symm
          have h2 : R (T u) = R vx := congrArg R h1
          have h3 : R (T u) = u := LinearMap.congr_fun hRT u
          exact h3.symm.trans h2
        rw [ite_eq_right hne]
      · intro h; exact (h (Finset.mem_univ (R vx))).elim
    · rw [ite_eq_right hpre0, zero_mul]
      symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
      refine ite_eq_right fun hc => hpre0 ?_
      have hvx_Tu : vx = T u := by
        dsimp [vx]
        rw [← hc, ← bitsEquivZMod2_symm_eq_zmod2VecToBits,
          (bitsEquivZMod2 (Fin n)).apply_symm_apply]
      have hRTu : R (T u) = u := LinearMap.congr_fun hRT u
      have h0 : bitsEquivZMod2 (Fin n) (pre ∘ Sum.inl) = 0 := by
        rw [hpre_L, hvy0, zero_add, hvx_Tu, hRTu]
        exact zmod2_vec_add_eq_zero_iff.mpr rfl
      exact (bitsEquivZMod2 (Fin n)).injective (h0.trans (bitsEquivZMod2_zero (Fin n)).symm)
  · rw [ite_eq_right hy0, mul_zero]
    have hpre_ne0 : pre ∘ Sum.inl ≠ 0 := by
      intro hc
      apply hy0
      have h0 : bitsEquivZMod2 (Fin n) (pre ∘ Sum.inl) = 0 := by simp [hc]
      rw [hpre_L] at h0
      have hvx_eq : vx = T (vy + R vx) := (zmod2_vec_add_eq_zero_iff.mp h0).symm
      have hR_eq : R vx = R (T (vy + R vx)) := congrArg R hvx_eq
      have hRT_v : R (T (vy + R vx)) = vy + R vx := LinearMap.congr_fun hRT (vy + R vx)
      rw [hRT_v] at hR_eq
      have hvy0 : vy = 0 := by linear_combination -hR_eq
      exact (bitsEquivZMod2 (Fin r)).injective (hvy0.trans (bitsEquivZMod2_zero (Fin r)).symm)
    rw [ite_eq_right hpre_ne0, zero_mul]

/-! ## 3. Headline Claim 1: Constant-Depth Clean-Ancilla `A_1^QC` Collapse -/

theorem charTwoGaugedCleanA1QC_proof : Claim.charTwoGaugedCleanA1QC := by
  intro k_Φ Δ_Φ
  refine ⟨(k_Φ * Δ_Φ + 1) * diagDepth k_Φ + 1 + 1, ?_⟩
  intro r n T hT m_Φ edges angles hcard hdeg
  rcases exists_transferClifford T hT with ⟨L, hL⟩
  let F_empty : Finset (Fin m_Φ) := Finset.univ.filter fun e : Fin m_Φ => edges e = ∅
  let F_ne : Finset (Fin m_Φ) := Finset.univ.filter fun e : Fin m_Φ => (edges e).Nonempty
  let θ₀ : ℝ := ∑ e ∈ F_empty, angles e
  let D_empty : Op (Fin r) := Complex.exp (Complex.I * (θ₀ : ℂ)) • (1 : Op (Fin r))
  have hD_empty_circ : IsShallowCircuit 1 D_empty :=
    IsShallowCircuit.of_isTwoQubitLayer (isTwoQubitLayer_globalPhase θ₀)
  let localDiag (e : Fin m_Φ) : Op (edges e) :=
    Matrix.diagonal fun b : Bits (edges e) =>
      Complex.exp (Complex.I *
        ((if ∀ j : edges e, bitToZMod2 (b j) = 1 then angles e else 0 : ℝ) : ℂ))
  let fullDiagVal (e : Fin m_Φ) (b : Bits (Fin r)) : ℂ :=
    Complex.exp (Complex.I *
      ((if ∀ i ∈ edges e, bitsEquivZMod2 (Fin r) b i = 1 then angles e else 0 : ℝ) : ℂ))
  have hlocal_embed : ∀ e ∈ F_ne,
      Matrix.diagonal (fullDiagVal e) = embedOp (subtypeEmb (edges e)) (localDiag e) := by
    intro e _
    ext x y
    rw [embedOp_apply, image_univ_subtypeEmb]
    by_cases hxy : x = y
    · subst hxy
      have hcond : ∀ i ∉ edges e, x i = x i := fun _ _ => rfl
      rw [ite_eq_left hcond]
      dsimp [fullDiagVal, localDiag]
      simp only [Matrix.diagonal_apply_eq]
      have hiff : (∀ i ∈ edges e, bitsEquivZMod2 (Fin r) x i = 1) ↔
          (∀ j : edges e, bitToZMod2 ((x ∘ subtypeEmb (edges e)) j) = 1) :=
        ⟨fun h j => h j.val j.property, fun h i hi => h ⟨i, hi⟩⟩
      by_cases hc : ∀ i ∈ edges e, bitsEquivZMod2 (Fin r) x i = 1
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
    · rw [Matrix.diagonal_apply_ne _ hxy]
      by_cases h : ∀ i ∉ edges e, x i = y i
      · rw [ite_eq_left h]
        have hne_sub : (x ∘ subtypeEmb (edges e)) ≠ (y ∘ subtypeEmb (edges e)) := by
          intro hc
          apply hxy
          refine funext fun i => ?_
          by_cases hi : i ∈ edges e
          · exact congrFun hc ⟨i, hi⟩
          · exact h i hi
        exact (Matrix.diagonal_apply_ne _ hne_sub).symm
      · rw [ite_eq_right h]
  have hlocal_circ : ∀ e ∈ F_ne, IsShallowCircuit (diagDepth k_Φ) (localDiag e) := by
    intro e _
    have hc : Fintype.card (edges e) ≤ k_Φ := by
      rw [Fintype.card_coe]; exact hcard e
    exact isShallowCircuit_diagonal_of_card_le hc _
  have hconflict : ∀ e ∈ F_ne,
      (F_ne.filter fun e' => e' ≠ e ∧
        ¬ Disjoint (Finset.univ.image (subtypeEmb (edges e)))
                   (Finset.univ.image (subtypeEmb (edges e')))).card ≤ k_Φ * Δ_Φ := by
    intro e _
    have hsub :
        (F_ne.filter fun e' => e' ≠ e ∧
          ¬ Disjoint (Finset.univ.image (subtypeEmb (edges e)))
                     (Finset.univ.image (subtypeEmb (edges e')))) ⊆
        (edges e).biUnion fun i => Finset.univ.filter fun e' : Fin m_Φ => i ∈ edges e' := by
      intro e' he'
      rw [Finset.mem_filter] at he'
      have hnd := he'.2.2
      rw [image_univ_subtypeEmb, image_univ_subtypeEmb, Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨i, hi, hi'⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩⟩
    calc
      (F_ne.filter _).card
          ≤ ((edges e).biUnion fun i => Finset.univ.filter fun e' : Fin m_Φ => i ∈ edges e').card :=
            Finset.card_le_card hsub
      _ ≤ ∑ i ∈ edges e, (Finset.univ.filter fun e' : Fin m_Φ => i ∈ edges e').card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ edges e, Δ_Φ := Finset.sum_le_sum fun i _ => hdeg i
      _ = (edges e).card * Δ_Φ := by simp
      _ ≤ k_Φ * Δ_Φ := Nat.mul_le_mul_right Δ_Φ (hcard e)
  let D_ne : Op (Fin r) := Matrix.diagonal fun b => ∏ e ∈ F_ne, fullDiagVal e b
  have hD_ne_circ : IsShallowCircuit ((k_Φ * Δ_Φ + 1) * diagDepth k_Φ) D_ne :=
    isShallowCircuit_colored_diagonal F_ne (k_Φ * Δ_Φ) (diagDepth k_Φ)
      (fun e => edges e) (fun e => subtypeEmb (edges e)) localDiag fullDiagVal
      hconflict hlocal_embed hlocal_circ
  let Q_r : Op (Fin r) := D_ne * D_empty * hadamardAll r
  have hQ_r_circ : IsShallowCircuit ((k_Φ * Δ_Φ + 1) * diagDepth k_Φ + 1 + 1) Q_r :=
    (hD_ne_circ.mul hD_empty_circ).mul (isShallowCircuit_hadamardAll r)
  let Q₁ : Op (Fin n ⊕ Fin r) := embedOp Function.Embedding.inr Q_r
  let C₁ : Op (Fin n ⊕ Fin r) := linearPermOp L
  refine ⟨Q₁, C₁, isShallowCircuit_embedOp Function.Embedding.inr hQ_r_circ,
    isCliffordUnitary_linearPermOp L, ?_⟩
  rw [← Matrix.mulVec_mulVec, ← tensorState_zeroState (Fin n) (Fin r),
    embedOp_inr_mulVec_tensorState]
  have hQr_state :
      Q_r *ᵥ zeroState (Fin r) =
        fun b : Bits (Fin r) =>
          (((Real.sqrt 2 : ℂ) ^ r)⁻¹) *
            Complex.exp (Complex.I *
              (charTwoHypergraphPhase edges angles (bitsEquivZMod2 (Fin r) b) : ℂ)) := by
    dsimp [Q_r]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hadamardAll_mulVec_zeroState]
    ext b
    dsimp [D_ne, D_empty]
    rw [diagonal_mulVec_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hprod_exp : ∀ (F : Finset (Fin m_Φ)) (g : Fin m_Φ → ℝ),
        (∏ e ∈ F, Complex.exp (Complex.I * (g e : ℂ))) =
          Complex.exp (Complex.I * ((∑ e ∈ F, g e : ℝ) : ℂ)) := by
      intro F g
      induction F using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
          rw [Finset.prod_cons, ih, Finset.sum_cons, ← Complex.exp_add]
          congr 1; push_cast; ring
    dsimp [fullDiagVal]
    rw [hprod_exp]
    have hsplit_sum :
        (∑ e ∈ F_ne, if ∀ i ∈ edges e, bitsEquivZMod2 (Fin r) b i = 1 then angles e else 0) + θ₀ =
          charTwoHypergraphPhase edges angles (bitsEquivZMod2 (Fin r) b) := by
      dsimp [charTwoHypergraphPhase, θ₀]
      have hdisj : Disjoint F_ne F_empty := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rw [Finset.mem_filter] at he₁ he₂
        exact he₁.2.ne_empty he₂.2
      have hunion : F_ne ∪ F_empty = (Finset.univ : Finset (Fin m_Φ)) := by
        ext e
        simp only [F_ne, F_empty, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : edges e = ∅
        · exact ⟨fun _ => trivial, fun _ => Or.inr h⟩
        · exact ⟨fun _ => trivial, fun _ => Or.inl (Finset.nonempty_iff_ne_empty.mpr h)⟩
      have hempty_eq :
          (∑ e ∈ F_empty, angles e) =
            ∑ e ∈ F_empty, if ∀ i ∈ edges e, bitsEquivZMod2 (Fin r) b i = 1 then angles e else 0 := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he0 : edges e = ∅ := (Finset.mem_filter.mp he).2
        simp [he0]
      rw [hempty_eq, ← Finset.sum_union hdisj, hunion]
    calc
      Complex.exp (Complex.I *
          ((∑ e ∈ F_ne, if ∀ i ∈ edges e, bitsEquivZMod2 (Fin r) b i = 1 then angles e else 0 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (θ₀ : ℂ)) * (((Real.sqrt 2 : ℂ) ^ r)⁻¹))
          = (((Real.sqrt 2 : ℂ) ^ r)⁻¹) *
              (Complex.exp (Complex.I *
                ((∑ e ∈ F_ne, if ∀ i ∈ edges e, bitsEquivZMod2 (Fin r) b i = 1 then angles e else 0 : ℝ) : ℂ)) *
               Complex.exp (Complex.I * (θ₀ : ℂ))) := by ring
      _ = (((Real.sqrt 2 : ℂ) ^ r)⁻¹) *
            Complex.exp (Complex.I *
              (charTwoHypergraphPhase edges angles (bitsEquivZMod2 (Fin r) b) : ℂ)) := by
            rw [← Complex.exp_add, ← hsplit_sum]
            congr 2; push_cast; ring
  rw [hQr_state]
  exact hL (charTwoHypergraphPhase edges angles)

/-! ## 4. Headline Claim 2: Exact Depth-1 Clean-Ancilla `A_2^CQ(1)` Collapse -/

/-- Involutive `CNOT` Walsh-parity fanout `(x, u, w) ↦ (x, u, fun s => w s + ⟨s, u⟩)`
on `(Fin n ⊕ WalshAncilla r) → ZMod 2`. -/
def walshFanoutEquiv (r n : ℕ) :
    ((Fin n ⊕ WalshAncilla r) → ZMod 2) ≃ₗ[ZMod 2]
      ((Fin n ⊕ WalshAncilla r) → ZMod 2) where
  toFun v :=
    Sum.elim (v ∘ Sum.inl)
      (Sum.elim (fun i => v (Sum.inr (Sum.inl i)))
        (fun s => v (Sum.inr (Sum.inr s)) + ∑ i : Fin r, s i * v (Sum.inr (Sum.inl i))))
  invFun v :=
    Sum.elim (v ∘ Sum.inl)
      (Sum.elim (fun i => v (Sum.inr (Sum.inl i)))
        (fun s => v (Sum.inr (Sum.inr s)) + ∑ i : Fin r, s i * v (Sum.inr (Sum.inl i))))
  map_add' v₁ v₂ := by
    ext w
    rcases w with i | (j | s)
    · rfl
    · rfl
    · simp only [Sum.elim_inr, Pi.add_apply]
      have hsum :
          (∑ i : Fin r, s i * (v₁ (Sum.inr (Sum.inl i)) + v₂ (Sum.inr (Sum.inl i)))) =
            (∑ i : Fin r, s i * v₁ (Sum.inr (Sum.inl i))) +
              (∑ i : Fin r, s i * v₂ (Sum.inr (Sum.inl i))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]; ring
  map_smul' c v := by
    ext w
    rcases w with i | (j | s)
    · rfl
    · rfl
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hsum :
          (∑ i : Fin r, s i * (c * v (Sum.inr (Sum.inl i)))) =
            c * (∑ i : Fin r, s i * v (Sum.inr (Sum.inl i))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]; ring
  left_inv v := by
    ext w
    rcases w with i | (j | s)
    · rfl
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl]
      set p := ∑ i : Fin r, s i * v (Sum.inr (Sum.inl i))
      have hadd : (v (Sum.inr (Sum.inr s)) + p) + p = v (Sum.inr (Sum.inr s)) + (p + p) := by ring
      rw [hadd]
      have hp : p + p = 0 := by
        rcases zmod2_eq_zero_or_one p with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide
      rw [hp, add_zero]
  right_inv v := by
    ext w
    rcases w with i | (j | s)
    · rfl
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl]
      set p := ∑ i : Fin r, s i * v (Sum.inr (Sum.inl i))
      have hadd : (v (Sum.inr (Sum.inr s)) + p) + p = v (Sum.inr (Sum.inr s)) + (p + p) := by ring
      rw [hadd]
      have hp : p + p = 0 := by
        rcases zmod2_eq_zero_or_one p with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide
      rw [hp, add_zero]

/-- Extension of an `(Fin n ⊕ Fin r)` `ZMod 2`-linear automorphism to `Fin n ⊕ WalshAncilla r`
acting as the identity on the `2^r` Walsh parity wires. -/
def liftTransferToWalsh {r n : ℕ}
    (L : ((Fin n ⊕ Fin r) → ZMod 2) ≃ₗ[ZMod 2] ((Fin n ⊕ Fin r) → ZMod 2)) :
    ((Fin n ⊕ WalshAncilla r) → ZMod 2) ≃ₗ[ZMod 2]
      ((Fin n ⊕ WalshAncilla r) → ZMod 2) where
  toFun v :=
    let vNR : (Fin n ⊕ Fin r) → ZMod 2 :=
      Sum.elim (v ∘ Sum.inl) (fun j => v (Sum.inr (Sum.inl j)))
    Sum.elim (L vNR ∘ Sum.inl)
      (Sum.elim (L vNR ∘ Sum.inr) (fun s => v (Sum.inr (Sum.inr s))))
  invFun v :=
    let vNR : (Fin n ⊕ Fin r) → ZMod 2 :=
      Sum.elim (v ∘ Sum.inl) (fun j => v (Sum.inr (Sum.inl j)))
    Sum.elim (L.symm vNR ∘ Sum.inl)
      (Sum.elim (L.symm vNR ∘ Sum.inr) (fun s => v (Sum.inr (Sum.inr s))))
  map_add' v₁ v₂ := by
    have hsplit :
        (Sum.elim ((v₁ + v₂) ∘ Sum.inl) (fun j => (v₁ + v₂) (Sum.inr (Sum.inl j))) :
          (Fin n ⊕ Fin r) → ZMod 2) =
        Sum.elim (v₁ ∘ Sum.inl) (fun j => v₁ (Sum.inr (Sum.inl j))) +
          Sum.elim (v₂ ∘ Sum.inl) (fun j => v₂ (Sum.inr (Sum.inl j))) := by
      ext z; cases z <;> rfl
    ext w
    rcases w with i | (j | s)
    · change L (Sum.elim ((v₁ + v₂) ∘ Sum.inl) (fun j => (v₁ + v₂) (Sum.inr (Sum.inl j)))) (Sum.inl i) = _
      rw [hsplit, map_add]; rfl
    · change L (Sum.elim ((v₁ + v₂) ∘ Sum.inl) (fun j => (v₁ + v₂) (Sum.inr (Sum.inl j)))) (Sum.inr j) = _
      rw [hsplit, map_add]; rfl
    · rfl
  map_smul' c v := by
    have hsplit :
        (Sum.elim ((c • v) ∘ Sum.inl) (fun j => (c • v) (Sum.inr (Sum.inl j))) :
          (Fin n ⊕ Fin r) → ZMod 2) =
        c • Sum.elim (v ∘ Sum.inl) (fun j => v (Sum.inr (Sum.inl j))) := by
      ext z; cases z <;> rfl
    ext w
    rcases w with i | (j | s)
    · change L (Sum.elim ((c • v) ∘ Sum.inl) (fun j => (c • v) (Sum.inr (Sum.inl j)))) (Sum.inl i) = _
      rw [hsplit, map_smul]; rfl
    · change L (Sum.elim ((c • v) ∘ Sum.inl) (fun j => (c • v) (Sum.inr (Sum.inl j)))) (Sum.inr j) = _
      rw [hsplit, map_smul]; rfl
    · rfl
  left_inv v := by
    set vNR : (Fin n ⊕ Fin r) → ZMod 2 :=
      Sum.elim (v ∘ Sum.inl) (fun j => v (Sum.inr (Sum.inl j)))
    have hrec : Sum.elim (L vNR ∘ Sum.inl) (fun j => L vNR (Sum.inr j)) = L vNR := by
      ext z; cases z <;> rfl
    ext w
    rcases w with i | (j | s)
    · change L.symm (Sum.elim (L vNR ∘ Sum.inl) (fun j => L vNR (Sum.inr j))) (Sum.inl i) = _
      rw [hrec, L.symm_apply_apply]; rfl
    · change L.symm (Sum.elim (L vNR ∘ Sum.inl) (fun j => L vNR (Sum.inr j))) (Sum.inr j) = _
      rw [hrec, L.symm_apply_apply]; rfl
    · rfl
  right_inv v := by
    set vNR : (Fin n ⊕ Fin r) → ZMod 2 :=
      Sum.elim (v ∘ Sum.inl) (fun j => v (Sum.inr (Sum.inl j)))
    have hrec : Sum.elim (L.symm vNR ∘ Sum.inl) (fun j => L.symm vNR (Sum.inr j)) = L.symm vNR := by
      ext z; cases z <;> rfl
    ext w
    rcases w with i | (j | s)
    · change L (Sum.elim (L.symm vNR ∘ Sum.inl) (fun j => L.symm vNR (Sum.inr j))) (Sum.inl i) = _
      rw [hrec, L.apply_symm_apply]; rfl
    · change L (Sum.elim (L.symm vNR ∘ Sum.inl) (fun j => L.symm vNR (Sum.inr j))) (Sum.inr j) = _
      rw [hrec, L.apply_symm_apply]; rfl
    · rfl

theorem charTwoGaugedCleanA2CQDepthOne_proof : Claim.charTwoGaugedCleanA2CQDepthOne := by
  intro r n T hT Φ
  rcases exists_transferClifford T hT with ⟨L, hL⟩
  let uEmb : Fin r ↪ (Fin n ⊕ WalshAncilla r) :=
    Function.Embedding.inl.trans Function.Embedding.inr
  let H_U : Op (Fin n ⊕ WalshAncilla r) := embedOp uEmb (hadamardAll r)
  let F_op : Op (Fin n ⊕ WalshAncilla r) := linearPermOp (walshFanoutEquiv r n)
  let C₀ : Op (Fin n ⊕ WalshAncilla r) := F_op * H_U
  have hC₀_cliff : IsCliffordUnitary C₀ :=
    (isCliffordUnitary_linearPermOp _).mul
      (isCliffordUnitary_embedOp uEmb (isCliffordUnitary_hadamardAll r))
  let slist : List (Fin r → ZMod 2) := (Finset.univ : Finset (Fin r → ZMod 2)).toList
  let wWire (s : Fin r → ZMod 2) : Fin n ⊕ WalshAncilla r := Sum.inr (Sum.inr s)
  let Q₁ : Op (Fin n ⊕ WalshAncilla r) :=
    (slist.map fun s => singleRZ (wWire s) (walshCoeff Φ s)).prod
  have hQ₁_circ : IsShallowCircuit 1 Q₁ := by
    dsimp [Q₁, singleRZ]
    refine isShallowCircuit_list_parallel 1 slist
      (fun _ => Fin 1) (fun s => singleWireEmb (wWire s)) (fun s => rz1 (walshCoeff Φ s)) ?_ ?_
    · refine (Finset.nodup_toList _).pairwise_of_forall_ne fun s₁ _ s₂ _ hs => ?_
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨_, _, heq⟩
      have hs1 : singleWireEmb (wWire s₁) 0 = wWire s₁ := rfl
      have hs2 : singleWireEmb (wWire s₂) 0 = wWire s₂ := rfl
      dsimp [wWire] at heq hs1 hs2
      exact hs (Sum.inr.inj (Sum.inr.inj heq)).symm
    · intro s _
      exact IsShallowCircuit.of_isTwoQubitLayer
        (isTwoQubitLayer_of_supportedOn Finset.univ (by simp) (rz1_mem_unitaryGroup _)
          (supportedOn_univ (rz1 (walshCoeff Φ s))))
  have hQ₁_diag :
      Q₁ = Matrix.diagonal fun w : Bits (Fin n ⊕ WalshAncilla r) =>
        Complex.exp (Complex.I *
          ((∑ s : Fin r → ZMod 2,
            if w (wWire s) = 0 then walshCoeff Φ s else -walshCoeff Φ s : ℝ) : ℂ)) := by
    dsimp [Q₁]
    have hmap :
        (slist.map fun s => singleRZ (wWire s) (walshCoeff Φ s)) =
          slist.map fun s =>
            Matrix.diagonal fun w : Bits (Fin n ⊕ WalshAncilla r) =>
              Complex.exp (Complex.I *
                ((if w (wWire s) = 0 then walshCoeff Φ s else -walshCoeff Φ s : ℝ) : ℂ)) := by
      refine List.map_congr_left fun s _ => singleRZ_eq_diagonal (wWire s) (walshCoeff Φ s)
    rw [hmap, matrix_diagonal_list_prod]
    congr 1
    ext w
    have hexp_list : ∀ l : List (Fin r → ZMod 2),
        (l.map fun s =>
          Complex.exp (Complex.I *
            ((if w (wWire s) = 0 then walshCoeff Φ s else -walshCoeff Φ s : ℝ) : ℂ))).prod =
        Complex.exp (Complex.I *
          (((l.map fun s =>
            if w (wWire s) = 0 then walshCoeff Φ s else -walshCoeff Φ s).sum : ℝ) : ℂ)) := by
      intro l
      induction l with
      | nil => simp
      | cons s rest ih =>
          rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, ← Complex.exp_add]
          congr 1; push_cast; ring
    rw [hexp_list]
    congr 2
    congr 1
    dsimp [slist]
    exact Finset.sum_map_toList Finset.univ
      (fun s => if w (wWire s) = 0 then walshCoeff Φ s else -walshCoeff Φ s)
  let L_W := liftTransferToWalsh L
  let C₁ : Op (Fin n ⊕ WalshAncilla r) := linearPermOp L_W * F_op
  have hC₁_cliff : IsCliffordUnitary C₁ :=
    (isCliffordUnitary_linearPermOp L_W).mul (isCliffordUnitary_linearPermOp _)
  refine ⟨C₀, Q₁, C₁, hC₀_cliff, hQ₁_circ, hC₁_cliff, ?_⟩
  -- Step 1: Evaluate `H_U *ᵥ zeroState`
  have hHU_state :
      H_U *ᵥ zeroState (Fin n ⊕ WalshAncilla r) =
        tensorState (zeroState (Fin n))
          (tensorState (fun _ : Bits (Fin r) => (((Real.sqrt 2 : ℂ) ^ r)⁻¹))
            (zeroState (Fin r → ZMod 2))) := by
    dsimp [H_U, uEmb]
    rw [← embedOp_embedOp, ← tensorState_zeroState (Fin n) (WalshAncilla r),
      ← tensorState_zeroState (Fin r) (Fin r → ZMod 2),
      embedOp_inr_mulVec_tensorState, embedOp_inl_mulVec_tensorState,
      hadamardAll_mulVec_zeroState]
  -- Step 2: Evaluate `F_op *ᵥ (Q₁ *ᵥ (F_op *ᵥ (H_U *ᵥ zeroState)))`
  let φ_state : State (Fin r) := fun b : Bits (Fin r) =>
    (((Real.sqrt 2 : ℂ) ^ r)⁻¹) *
      Complex.exp (Complex.I * (Φ (bitsEquivZMod2 (Fin r) b) : ℂ))
  have hFQFH_state :
      F_op *ᵥ (Q₁ *ᵥ (F_op *ᵥ (H_U *ᵥ zeroState (Fin n ⊕ WalshAncilla r)))) =
        tensorState (zeroState (Fin n))
          (tensorState φ_state (zeroState (Fin r → ZMod 2))) := by
    have hF_symm : (walshFanoutEquiv r n).symm = walshFanoutEquiv r n := rfl
    ext w
    dsimp [F_op]
    rw [linearPermOp_mulVec, hQ₁_diag, diagonal_mulVec_apply, linearPermOp_mulVec,
      hF_symm, hHU_state]
    set w' := (bitsEquivZMod2 (Fin n ⊕ WalshAncilla r)).symm
      ((walshFanoutEquiv r n) (bitsEquivZMod2 (Fin n ⊕ WalshAncilla r) w))
    have hw'_inv :
        (bitsEquivZMod2 (Fin n ⊕ WalshAncilla r)).symm
          ((walshFanoutEquiv r n) (bitsEquivZMod2 (Fin n ⊕ WalshAncilla r) w')) = w := by
      dsimp [w']
      rw [(bitsEquivZMod2 _).apply_symm_apply]
      have hinv : (walshFanoutEquiv r n) ((walshFanoutEquiv r n) (bitsEquivZMod2 _ w)) =
          bitsEquivZMod2 _ w :=
        (walshFanoutEquiv r n).left_inv (bitsEquivZMod2 _ w)
      rw [hinv, (bitsEquivZMod2 _).symm_apply_apply]
    rw [hw'_inv]
    dsimp [tensorState, zeroState, φ_state]
    by_cases hx0 : w ∘ Sum.inl = 0
    · rw [ite_eq_left hx0, one_mul, one_mul]
      by_cases hw0 : (w ∘ Sum.inr) ∘ Sum.inr = 0
      · rw [ite_eq_left hw0, mul_one, mul_one]
        set u : Fin r → ZMod 2 := bitsEquivZMod2 (Fin r) ((w ∘ Sum.inr) ∘ Sum.inl)
        have hw'_wire : ∀ s : Fin r → ZMod 2,
            (w' (wWire s) = 0) ↔ (∑ i : Fin r, s i * u i = 0) := by
          intro s
          have hbit0 : ∀ b : Fin 2, b = 0 ↔ bitToZMod2 b = 0 := by
            intro b; fin_cases b <;> decide
          rw [hbit0]
          have hz := congrFun
            ((bitsEquivZMod2 (Fin n ⊕ WalshAncilla r)).apply_symm_apply
              ((walshFanoutEquiv r n) (bitsEquivZMod2 (Fin n ⊕ WalshAncilla r) w)))
            (wWire s)
          change bitsEquivZMod2 (Fin n ⊕ WalshAncilla r) w' (wWire s) = 0 ↔ _
          rw [hz]
          have hws0 : bitsEquivZMod2 (Fin n ⊕ WalshAncilla r) w (Sum.inr (Sum.inr s)) = 0 := by
            have : w (Sum.inr (Sum.inr s)) = 0 := congrFun hw0 s
            simp [bitsEquivZMod2, this]
          dsimp [walshFanoutEquiv, wWire]
          rw [hws0, zero_add]
          rfl
        have hsum_eq :
            (∑ s : Fin r → ZMod 2,
              if w' (wWire s) = 0 then walshCoeff Φ s else -walshCoeff Φ s) = Φ u := by
          calc
            (∑ s : Fin r → ZMod 2,
              if w' (wWire s) = 0 then walshCoeff Φ s else -walshCoeff Φ s)
                = ∑ s : Fin r → ZMod 2, walshSign s u * walshCoeff Φ s := by
                  refine Finset.sum_congr rfl fun s _ => ?_
                  dsimp [walshSign]
                  by_cases hp : ∑ i : Fin r, s i * u i = 0
                  · rw [ite_eq_left ((hw'_wire s).mpr hp), ite_eq_left hp, one_mul]
                  · rw [ite_eq_right (mt (hw'_wire s).mp hp), ite_eq_right hp, neg_one_mul]
            _ = Φ u := walsh_inversion Φ u
        rw [hsum_eq]
        ring
      · rw [ite_eq_right hw0]; ring
    · rw [ite_eq_right hx0]; ring
  -- Step 3: Apply `linearPermOp L_W`
  have hfinal :
      (C₁ * Q₁ * C₀) *ᵥ zeroState (Fin n ⊕ WalshAncilla r) =
        linearPermOp L_W *ᵥ
          (F_op *ᵥ (Q₁ *ᵥ (F_op *ᵥ (H_U *ᵥ zeroState (Fin n ⊕ WalshAncilla r))))) := by
    dsimp [C₁, C₀]
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hfinal, hFQFH_state]
  ext w
  rw [linearPermOp_mulVec]
  set preW := (bitsEquivZMod2 (Fin n ⊕ WalshAncilla r)).symm
    (L_W.symm (bitsEquivZMod2 (Fin n ⊕ WalshAncilla r) w))
  let wNR : Bits (Fin n ⊕ Fin r) := Sum.elim (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)
  set preNR := (bitsEquivZMod2 (Fin n ⊕ Fin r)).symm
    (L.symm (bitsEquivZMod2 (Fin n ⊕ Fin r) wNR))
  have hpreW : bitsEquivZMod2 (Fin n ⊕ WalshAncilla r) preW =
      L_W.symm (bitsEquivZMod2 (Fin n ⊕ WalshAncilla r) w) :=
    (bitsEquivZMod2 (Fin n ⊕ WalshAncilla r)).apply_symm_apply _
  have hpreNR : bitsEquivZMod2 (Fin n ⊕ Fin r) preNR =
      L.symm (bitsEquivZMod2 (Fin n ⊕ Fin r) wNR) :=
    (bitsEquivZMod2 (Fin n ⊕ Fin r)).apply_symm_apply _
  have hveq :
      Sum.elim (bitsEquivZMod2 (Fin n ⊕ WalshAncilla r) w ∘ Sum.inl)
        (fun j => bitsEquivZMod2 (Fin n ⊕ WalshAncilla r) w (Sum.inr (Sum.inl j))) =
      bitsEquivZMod2 (Fin n ⊕ Fin r) wNR := by
    ext z; cases z <;> rfl
  have h_inl : preW ∘ Sum.inl = preNR ∘ Sum.inl := by
    apply (bitsEquivZMod2 (Fin n)).injective
    ext i
    have h1 := congrFun hpreW (Sum.inl i)
    have h2 := congrFun hpreNR (Sum.inl i)
    change bitToZMod2 (preW (Sum.inl i)) =
      L.symm (Sum.elim (bitsEquivZMod2 _ w ∘ Sum.inl)
        (fun j => bitsEquivZMod2 _ w (Sum.inr (Sum.inl j)))) (Sum.inl i) at h1
    rw [hveq] at h1
    exact h1.trans h2.symm
  have h_inr_inl : (preW ∘ Sum.inr) ∘ Sum.inl = preNR ∘ Sum.inr := by
    apply (bitsEquivZMod2 (Fin r)).injective
    ext j
    have h1 := congrFun hpreW (Sum.inr (Sum.inl j))
    have h2 := congrFun hpreNR (Sum.inr j)
    change bitToZMod2 (preW (Sum.inr (Sum.inl j))) =
      L.symm (Sum.elim (bitsEquivZMod2 _ w ∘ Sum.inl)
        (fun k => bitsEquivZMod2 _ w (Sum.inr (Sum.inl k)))) (Sum.inr j) at h1
    rw [hveq] at h1
    exact h1.trans h2.symm
  have h_inr_inr : (preW ∘ Sum.inr) ∘ Sum.inr = (w ∘ Sum.inr) ∘ Sum.inr := by
    apply (bitsEquivZMod2 (Fin r → ZMod 2)).injective
    ext s
    exact congrFun hpreW (Sum.inr (Sum.inr s))
  have hL_at := congrFun (hL Φ) wNR
  rw [linearPermOp_mulVec] at hL_at
  dsimp [tensorState] at hL_at ⊢
  rw [h_inl, h_inr_inl, h_inr_inr, ← mul_assoc, hL_at]
  dsimp [wNR]
  have hzero_walsh :
      zeroState (Fin r) ((w ∘ Sum.inr) ∘ Sum.inl) *
        zeroState (Fin r → ZMod 2) ((w ∘ Sum.inr) ∘ Sum.inr) =
      zeroState (WalshAncilla r) (w ∘ Sum.inr) := by
    have := congrFun (tensorState_zeroState (Fin r) (Fin r → ZMod 2)) (w ∘ Sum.inr)
    exact this
  rw [mul_assoc, hzero_walsh]

end TruthMines.Results.MagicHierarchyGaugedCollapse
