module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ConcatGlobalEvolution

/-!
# Coherent Branch-Lightcone Soundness and Matched-Rate Adversarial NO Rejection

Proves the Hamiltonian-free and Definition 4.2 noisy output-soundness guarantees of
`ftConcatVerifierLayersL false D L` across arbitrary entangled quantum witnesses
`ABNInitValid (ftConcatAncCount D L) ξ`:
1. Closed fault-free subsystem tensor factorization (`splitTensor`), transferring noiseless
   `22L + 6`-layer single-block evolution to any fault-free intra-block branch cone
   `localBranchCone L br` without restricting witness entanglement or faults outside the cone;
2. Exact rejection expectation `expVal (abnOutBlockMajReject (ftConcatRepWire hqD)) v = 1` for every
   unit vector `v` in `ABN24PerBlockAdvSubspace` (`≤ (3^L - 1) / 2` spacetime Pauli faults per block
   across all `D + 1` timesteps and arbitrary entangled witnesses); and
3. Strict `> 9 / 10` rejection on both `abnOutSingleBitReject` and `abnOutBlockMajReject` together
   with `traceDistance (abnOutputState hΨ) ρ > 9 / 10` for every Definition 4.2 `ε`-noisy mixed
   state `ρ` whenever `ε * (ftConcatM L : ℝ) ≤ 1 / 40` (including `(400 * (δ D)^2 * D)`-noisy mixed
   states in the matched-rate regime `400 * (δ D)^2 * D ≤ (1 / 40) / M(D)`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Support Subspaces, `BitAtWire` Invariance, and Diagonal Expectation Bounds -/

/-- `ℂ`-linear subspace of vectors `v : ι → ℂ` supported within `{y : ι | P y}`. -/
def supportSubmodule {ι : Type*} (P : ι → Prop) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ y : ι, ¬ P y → v y = 0}
  add_mem' ha hb y hy := by simp [ha y hy, hb y hy]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv y hy := by simp [hv y hy]

theorem expVal_diagonal_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (v : ι → ℂ) :
    expVal (Matrix.diagonal fun y => ((d y : ℝ) : ℂ)) v =
      ∑ y : ι, d y * ‖v y‖ ^ 2 := by
  unfold expVal
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hmul : star (v y) * (((d y : ℝ) : ℂ) * v y) =
      ((d y : ℝ) : ℂ) * (star (v y) * v y) := by ring
  rw [hmul, complex_star_mul_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem expVal_diagonal_ge_of_support {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Prop} {d : ι → ℝ} {c : ℝ}
    (hd : ∀ y : ι, P y → c ≤ d y)
    {v : ι → ℂ} (hv_unit : IsUnitVec v) (hv_supp : v ∈ supportSubmodule P) :
    c ≤ expVal (Matrix.diagonal fun y => ((d y : ℝ) : ℂ)) v := by
  rw [expVal_diagonal_eq]
  have hpt : ∀ y : ι, c * ‖v y‖ ^ 2 ≤ d y * ‖v y‖ ^ 2 := by
    intro y
    by_cases hy : P y
    · exact mul_le_mul_of_nonneg_right (hd y hy) (sq_nonneg _)
    · have hv0 : v y = 0 := hv_supp y hy
      simp [hv0]
  calc
    c = c * 1 := (mul_one c).symm
    _ = c * ∑ y : ι, ‖v y‖ ^ 2 := by rw [hv_unit]
    _ = ∑ y : ι, c * ‖v y‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ y : ι, d y * ‖v y‖ ^ 2 := Finset.sum_le_sum fun y _ => hpt y

theorem expVal_diagonal_eq_of_support_const {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Prop} {d : ι → ℝ} {c : ℝ}
    (hd : ∀ y : ι, P y → d y = c)
    {v : ι → ℂ} (hv_unit : IsUnitVec v) (hv_supp : v ∈ supportSubmodule P) :
    expVal (Matrix.diagonal fun y => ((d y : ℝ) : ℂ)) v = c := by
  rw [expVal_diagonal_eq]
  have hpt : ∀ y : ι, d y * ‖v y‖ ^ 2 = c * ‖v y‖ ^ 2 := by
    intro y
    by_cases hy : P y
    · rw [hd y hy]
    · have hv0 : v y = 0 := hv_supp y hy
      simp [hv0]
  simp_rw [hpt, ← Finset.mul_sum]
  rw [hv_unit, mul_one]

theorem matExpVal_pureVec_eq_expVal {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : Hᴴ = H) {ψ : ι → ℂ} (hψ : IsUnitVec ψ) :
    matExpVal H (DensityMatrix.pureVec hψ) = expVal H ψ := by
  unfold matExpVal expVal
  have hhs : Matrix.trace (H * (DensityMatrix.pureVec hψ).mat) =
      hsInner H (DensityMatrix.pureVec hψ).mat := by
    unfold hsInner
    rw [hH]
  rw [hhs, hsInner_pureVec_of_conjTranspose_eq hH hψ]

/-- Single-wire computational-basis support predicate: `v` vanishes wherever wire `w₀` ≠ `val`. -/
def BitAtWire {m : ℕ} (w₀ : Fin m) (val : Fin 2) (v : ABNOut m → ℂ) : Prop :=
  ∀ y : ABNOut m, y w₀ ≠ val → v y = 0

theorem bitAtWire_abnBasisKet {m : ℕ} {w₀ : Fin m} {val : Fin 2} {x : ABNOut m}
    (hx : x w₀ = val) :
    BitAtWire w₀ val (abnBasisKet x) := by
  intro y hy
  unfold abnBasisKet
  have hne : y ≠ x := fun h => hy (h ▸ hx)
  simp [hne]

theorem bitAtWire_pauliStringOp {m : ℕ} {w₀ : Fin m} {val : Fin 2}
    {P : Fin m → SinglePauli} (hI : P w₀ = SinglePauli.I)
    {v : ABNOut m → ℂ} (hv : BitAtWire w₀ val v) :
    BitAtWire w₀ val (pauliStringOp P *ᵥ v) := by
  intro y hy
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x w₀ = val
  · have hne : y w₀ ≠ x w₀ := by rw [hx]; exact hy
    have h0 : pauliStringOp P y x = 0 := by
      unfold pauliStringOp
      rw [Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
      rw [hI]
      rcases fin2_eq_zero_or_one (y w₀) with hy0 | hy1 <;>
        rcases fin2_eq_zero_or_one (x w₀) with hx0 | hx1
      · exact absurd (hy0.trans hx0.symm) hne
      · rw [hy0, hx1]; rfl
      · rw [hy1, hx0]; rfl
      · exact absurd (hy1.trans hx1.symm) hne
    rw [h0, zero_mul]
  · rw [hv x hx, mul_zero]

theorem bitAtWire_abnGateUnitary {m : ℕ} {w₀ : Fin m} {val : Fin 2}
    {g : ABNTwoQubitGate m} (hg : (w₀ ≠ g.j₁ ∧ w₀ ≠ g.j₂) ∨ g.U = 1)
    {v : ABNOut m → ℂ} (hv : BitAtWire w₀ val v) :
    BitAtWire w₀ val (abnGateUnitary g *ᵥ v) := by
  rcases hg with ⟨h1, h2⟩ | hU1
  · intro y hy
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x w₀ = val
    · have hne : y w₀ ≠ x w₀ := by rw [hx]; exact hy
      have hnot : ¬ (∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → y w = x w) :=
        fun hall => hne (hall w₀ h1 h2)
      unfold abnGateUnitary
      rw [Matrix.of_apply]
      simp [hnot]
    · rw [hv x hx, mul_zero]
  · rw [abnGateUnitary_eq_one_of_U_eq_one hU1, Matrix.one_mulVec]
    exact hv

theorem bitAtWire_abnLayerUnitary {m : ℕ} {w₀ : Fin m} {val : Fin 2} :
    ∀ {L : List (ABNTwoQubitGate m)},
      (∀ g ∈ L, (w₀ ≠ g.j₁ ∧ w₀ ≠ g.j₂) ∨ g.U = 1) →
      ∀ {v : ABNOut m → ℂ}, BitAtWire w₀ val v →
        BitAtWire w₀ val (abnLayerUnitary L *ᵥ v)
  | [], _, _, hv => by
      unfold abnLayerUnitary
      simpa using hv
  | g :: gs, hL, v, hv => by
      unfold abnLayerUnitary
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      exact bitAtWire_abnGateUnitary (hL g List.mem_cons_self)
        (bitAtWire_abnLayerUnitary (fun h hh => hL h (List.mem_cons_of_mem g hh)) hv)

/-- Counting lemma for pairwise-disjoint wire sets across space-time timesteps:
at most `∑ ℓ, (F ℓ).card` indices `a : α` have a wire of `S a` hit at some timestep `ℓ`. -/
theorem card_hit_disjoint_sets_le {α ι β : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (S : α → Finset β) (hdisj : ∀ a₁ a₂ : α, a₁ ≠ a₂ → Disjoint (S a₁) (S a₂))
    (F : ι → Finset β)
    [DecidablePred fun a : α => ∃ ℓ : ι, ∃ w ∈ S a, w ∈ F ℓ] :
    (Finset.univ.filter fun a : α => ∃ ℓ : ι, ∃ w ∈ S a, w ∈ F ℓ).card ≤
      ∑ ℓ : ι, (F ℓ).card := by
  let Bad := Finset.univ.filter fun a : α => ∃ ℓ : ι, ∃ w ∈ S a, w ∈ F ℓ
  have h1 : Bad.card ≤ ∑ a ∈ Bad, ∑ ℓ : ι, (S a ∩ F ℓ).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun a ha => ?_
    have hex : ∃ ℓ : ι, ∃ w ∈ S a, w ∈ F ℓ := (Finset.mem_filter.1 ha).2
    rcases hex with ⟨ℓ₀, w₀, hwS, hwF⟩
    have hpos : 1 ≤ (S a ∩ F ℓ₀).card :=
      Finset.card_pos.2 ⟨w₀, Finset.mem_inter.2 ⟨hwS, hwF⟩⟩
    exact le_trans hpos
      (Finset.single_le_sum (f := fun ℓ => (S a ∩ F ℓ).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ₀))
  rw [Finset.sum_comm] at h1
  refine le_trans h1 (Finset.sum_le_sum fun ℓ _ => ?_)
  have hbi : (∑ a ∈ Bad, (S a ∩ F ℓ).card) = (Bad.biUnion fun a => S a ∩ F ℓ).card := by
    symm
    refine Finset.card_biUnion fun a₁ _ a₂ _ hne => ?_
    exact Disjoint.mono inf_le_left inf_le_left (hdisj a₁ a₂ hne)
  rw [hbi]
  refine Finset.card_le_card fun w hw => ?_
  rcases Finset.mem_biUnion.1 hw with ⟨a, _, hwa⟩
  exact (Finset.mem_inter.1 hwa).2

/-! ## 2. `noisyPrefixApply` and Closed-Subsystem `splitTensor` Noiseless Transfer -/

/-- `ℕ`-indexed sequential noisy circuit evolution `E_t W_{t-1} ... E_1 W_0 E_0 |ξ⟩`. -/
def noisyPrefixApply {m : ℕ} (layersNat : ℕ → List (ABNTwoQubitGate m))
    (ENat : ℕ → (Fin m → SinglePauli)) (ξ : ABNOut m → ℂ) : ℕ → (ABNOut m → ℂ)
  | 0 => pauliStringOp (ENat 0) *ᵥ ξ
  | t + 1 =>
      pauliStringOp (ENat (t + 1)) *ᵥ
        (abnLayerUnitary (layersNat t) *ᵥ noisyPrefixApply layersNat ENat ξ t)

theorem abnNoisyCircuitApply_eq_noisyPrefixApply {m D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate m))
    (E : Fin (D + 1) → (Fin m → SinglePauli))
    (layersNat : ℕ → List (ABNTwoQubitGate m))
    (ENat : ℕ → (Fin m → SinglePauli))
    (hL : ∀ ℓ : Fin D, layersNat ℓ.1 = layers ℓ)
    (hE : ∀ ℓ : Fin (D + 1), ENat ℓ.1 = E ℓ)
    (ξ : ABNOut m → ℂ) :
    abnNoisyCircuitApply D layers E ξ = noisyPrefixApply layersNat ENat ξ D := by
  have hgen : ∀ (d : ℕ) (hd : d ≤ D),
      abnNoisyCircuitApply d
          (fun i : Fin d => layers ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩)
          (fun i : Fin (d + 1) => E ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hd)⟩)
          ξ =
        noisyPrefixApply layersNat ENat ξ d := by
    intro d
    induction d with
    | zero =>
        intro hd
        unfold abnNoisyCircuitApply noisyPrefixApply
        dsimp only
        have he0 : E ⟨(0 : Fin 1).1, Nat.lt_of_lt_of_le (0 : Fin 1).2 (Nat.succ_le_succ hd)⟩ =
            ENat 0 := (hE ⟨0, Nat.zero_lt_succ D⟩).symm
        rw [he0]
    | succ d ih =>
        intro hd
        unfold abnNoisyCircuitApply noisyPrefixApply
        dsimp only
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hd)]
        have hl : layers ⟨d, Nat.lt_of_succ_le hd⟩ = layersNat d :=
          (hL ⟨d, Nat.lt_of_succ_le hd⟩).symm
        have he : E ⟨d + 1, Nat.succ_lt_succ (Nat.lt_of_succ_le hd)⟩ = ENat (d + 1) :=
          (hE ⟨d + 1, Nat.succ_lt_succ (Nat.lt_of_succ_le hd)⟩).symm
        rw [hl, he, abnLayerUnitary]
  simpa using hgen D (le_refl D)

theorem abnNoisyCircuitApply_smul {m : ℕ} :
    ∀ (d : ℕ) (layers : Fin d → List (ABNTwoQubitGate m))
      (E : Fin (d + 1) → (Fin m → SinglePauli)) (c : ℂ) (ξ : ABNOut m → ℂ),
      abnNoisyCircuitApply d layers E (c • ξ) = c • abnNoisyCircuitApply d layers E ξ
  | 0, _, E, c, ξ => by unfold abnNoisyCircuitApply; rw [Matrix.mulVec_smul]
  | d + 1, layers, E, c, ξ => by
      unfold abnNoisyCircuitApply
      dsimp only
      rw [abnNoisyCircuitApply_smul d _ _ c ξ, Matrix.mulVec_smul, Matrix.mulVec_smul]

theorem abnNoisyCircuitApply_add {m : ℕ} :
    ∀ (d : ℕ) (layers : Fin d → List (ABNTwoQubitGate m))
      (E : Fin (d + 1) → (Fin m → SinglePauli)) (ξ₁ ξ₂ : ABNOut m → ℂ),
      abnNoisyCircuitApply d layers E (ξ₁ + ξ₂) =
        abnNoisyCircuitApply d layers E ξ₁ + abnNoisyCircuitApply d layers E ξ₂
  | 0, _, E, ξ₁, ξ₂ => by unfold abnNoisyCircuitApply; rw [Matrix.mulVec_add]
  | d + 1, layers, E, ξ₁, ξ₂ => by
      unfold abnNoisyCircuitApply
      dsimp only
      rw [abnNoisyCircuitApply_add d _ _ ξ₁ ξ₂, Matrix.mulVec_add, Matrix.mulVec_add]

theorem abnNoisyCircuitApply_sum {m : ℕ} {α : Type*} (d : ℕ)
    (layers : Fin d → List (ABNTwoQubitGate m))
    (E : Fin (d + 1) → (Fin m → SinglePauli))
    (S : Finset α) (f : α → (ABNOut m → ℂ)) :
    abnNoisyCircuitApply d layers E (∑ a ∈ S, f a) =
      ∑ a ∈ S, abnNoisyCircuitApply d layers E (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa using abnNoisyCircuitApply_smul d layers E 0 (0 : ABNOut m → ℂ)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, abnNoisyCircuitApply_add, ih, Finset.sum_insert ha]

theorem noisyPrefixApply_all_I {m D : ℕ}
    (layers : Fin D → List (ABNTwoQubitGate m))
    (layersNat : ℕ → List (ABNTwoQubitGate m))
    (hL : ∀ (t : ℕ) (ht : t < D), layersNat t = layers ⟨t, ht⟩)
    (ENat : ℕ → (Fin m → SinglePauli))
    (ξ : ABNOut m → ℂ) :
    ∀ (t : ℕ), t ≤ D →
      (∀ s ≤ t, ENat s = fun _ => SinglePauli.I) →
      noisyPrefixApply layersNat ENat ξ t = abnCircuitRangeApply layers 0 t ξ
  | 0, _, hI => by
      unfold noisyPrefixApply abnCircuitRangeApply
      rw [hI 0 (le_refl 0), pauliStringOp_I, Matrix.one_mulVec]
  | t + 1, hle, hI => by
      have hlt : t < D := Nat.lt_of_succ_le hle
      have h0lt : 0 + t < D := by omega
      unfold noisyPrefixApply
      rw [abnCircuitRangeApply.eq_2]
      simp only [h0lt, ↓reduceDIte]
      rw [noisyPrefixApply_all_I layers layersNat hL ENat ξ t hlt.le
        (fun s hs => hI s (Nat.le_succ_of_le hs)),
        hI (t + 1) (le_refl _), pauliStringOp_I, Matrix.one_mulVec, hL t hlt]
      have hfin : (⟨t, hlt⟩ : Fin D) = ⟨0 + t, h0lt⟩ := Fin.ext (Nat.zero_add t).symm
      rw [hfin]

/-- Projection of `x : ABNOut m` onto wire subset `S` with reference bits `x₀` outside `S`. -/
def projToSet {m : ℕ} (S : Finset (Fin m)) (x₀ x : ABNOut m) : ABNOut m :=
  fun u => if u ∈ S then x u else x₀ u

/-- Projection of `x : ABNOut m` onto `Sᶜ` with reference bits `x₀` inside `S`. -/
def projComplSet {m : ℕ} (S : Finset (Fin m)) (x₀ x : ABNOut m) : ABNOut m :=
  fun u => if u ∈ S then x₀ u else x u

/-- Subsystem product state `(α ∘ projToSet S x₀) · (β ∘ projComplSet S x₀)`. -/
def splitTensor {m : ℕ} (S : Finset (Fin m)) (x₀ : ABNOut m)
    (α β : ABNOut m → ℂ) : ABNOut m → ℂ :=
  fun x => α (projToSet S x₀ x) * β (projComplSet S x₀ x)

theorem splitTensor_compl {m : ℕ} (S : Finset (Fin m)) (x₀ : ABNOut m)
    (α β : ABNOut m → ℂ) :
    splitTensor S x₀ α β = splitTensor Sᶜ x₀ β α := by
  funext x
  unfold splitTensor
  have h1 : projToSet Sᶜ x₀ x = projComplSet S x₀ x := by
    funext u; unfold projToSet projComplSet; simp [Finset.mem_compl]
  have h2 : projComplSet Sᶜ x₀ x = projToSet S x₀ x := by
    funext u; unfold projToSet projComplSet; simp [Finset.mem_compl]
  rw [h1, h2, mul_comm]

theorem abnBasisKet_eq_splitTensor {m : ℕ} (S : Finset (Fin m)) (x₀ : ABNOut m) :
    abnBasisKet x₀ = splitTensor S x₀ (abnBasisKet x₀) (abnBasisKet x₀) := by
  funext x
  unfold splitTensor abnBasisKet
  by_cases hx : x = x₀
  · subst hx
    have h1 : projToSet S x x = x := by funext u; unfold projToSet; split_ifs <;> rfl
    have h2 : projComplSet S x x = x := by funext u; unfold projComplSet; split_ifs <;> rfl
    simp [h1, h2]
  · simp only [hx, ↓reduceIte]
    have hne : projToSet S x₀ x ≠ x₀ ∨ projComplSet S x₀ x ≠ x₀ := by
      by_contra hall; push Not at hall
      apply hx; funext u
      by_cases hu : u ∈ S
      · have h := congrFun hall.1 u; simp [projToSet, hu] at h; exact h
      · have h := congrFun hall.2 u; simp [projComplSet, hu] at h; exact h
    rcases hne with h1 | h2
    · simp [h1]
    · simp [h2]

theorem abnGateUnitary_mulVec_4sum {m : ℕ} (g : ABNTwoQubitGate m)
    (φ : ABNOut m → ℂ) (z : ABNOut m) :
    (abnGateUnitary g *ᵥ φ) z =
      ∑ ab : Fin 2 × Fin 2, g.U (z g.j₁, z g.j₂) ab * φ (setOnPair g.j₁ g.j₂ z ab) := by
  rw [Matrix.mulVec, dotProduct]
  let pairSet : Finset (ABNOut m) := Finset.univ.image (setOnPair g.j₁ g.j₂ z)
  have hsub : (∑ y : ABNOut m, abnGateUnitary g z y * φ y) =
      ∑ y ∈ pairSet, abnGateUnitary g z y * φ y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hnot : ¬ (∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → z w = y w) := by
      intro hall; apply hy
      refine Finset.mem_image.2 ⟨(y g.j₁, y g.j₂), Finset.mem_univ _, ?_⟩
      funext w; unfold setOnPair
      by_cases h1 : w = g.j₁
      · subst h1; simp
      · by_cases h2 : w = g.j₂
        · subst h2; simp [h1]
        · simp [h1, h2, hall w h1 h2]
    unfold abnGateUnitary
    rw [Matrix.of_apply]; simp [hnot]
  have hinj : Function.Injective (setOnPair g.j₁ g.j₂ z) := by
    intro ⟨a₁, a₂⟩ ⟨c₁, c₂⟩ heq
    have h1 := congrFun heq g.j₁
    have h2 := congrFun heq g.j₂
    simp only [setOnPair, ↓reduceIte, g.hne.symm] at h1 h2
    exact Prod.ext h1 h2
  rw [hsub, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  refine Finset.sum_congr rfl fun ab _ => ?_
  have hout : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → z w = setOnPair g.j₁ g.j₂ z ab w := by
    intro w h1 h2; simp [setOnPair, h1, h2]
  have hj1 : setOnPair g.j₁ g.j₂ z ab g.j₁ = ab.1 := by simp [setOnPair]
  have hj2 : setOnPair g.j₁ g.j₂ z ab g.j₂ = ab.2 := by simp [setOnPair, g.hne.symm]
  congr 1
  unfold abnGateUnitary
  rw [Matrix.of_apply]
  split_ifs
  rw [hj1, hj2]

theorem abnGateUnitary_mulVec_splitTensor_in {m : ℕ} (S : Finset (Fin m)) (x₀ : ABNOut m)
    {g : ABNTwoQubitGate m} (hg1 : g.j₁ ∈ S) (hg2 : g.j₂ ∈ S)
    (α β : ABNOut m → ℂ) :
    abnGateUnitary g *ᵥ splitTensor S x₀ α β =
      splitTensor S x₀ (abnGateUnitary g *ᵥ α) β := by
  funext x
  rw [abnGateUnitary_mulVec_4sum]
  unfold splitTensor
  rw [abnGateUnitary_mulVec_4sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab _ => ?_
  have hp1 : projToSet S x₀ x g.j₁ = x g.j₁ := by simp [projToSet, hg1]
  have hp2 : projToSet S x₀ x g.j₂ = x g.j₂ := by simp [projToSet, hg2]
  have hS : projToSet S x₀ (setOnPair g.j₁ g.j₂ x ab) =
      setOnPair g.j₁ g.j₂ (projToSet S x₀ x) ab := by
    funext u; unfold projToSet setOnPair
    by_cases h1 : u = g.j₁
    · subst h1; simp [hg1]
    · by_cases h2 : u = g.j₂
      · subst h2; simp [h1, hg2]
      · simp [h1, h2]
  have hC : projComplSet S x₀ (setOnPair g.j₁ g.j₂ x ab) = projComplSet S x₀ x := by
    funext u; unfold projComplSet setOnPair
    by_cases hu : u ∈ S
    · simp [hu]
    · have h1 : u ≠ g.j₁ := fun h => hu (h ▸ hg1)
      have h2 : u ≠ g.j₂ := fun h => hu (h ▸ hg2)
      simp [hu, h1, h2]
  rw [hp1, hp2, hS, hC]
  ring

theorem abnGateUnitary_mulVec_splitTensor_out {m : ℕ} (S : Finset (Fin m)) (x₀ : ABNOut m)
    {g : ABNTwoQubitGate m} (hg1 : g.j₁ ∉ S) (hg2 : g.j₂ ∉ S)
    (α β : ABNOut m → ℂ) :
    abnGateUnitary g *ᵥ splitTensor S x₀ α β =
      splitTensor S x₀ α (abnGateUnitary g *ᵥ β) := by
  rw [splitTensor_compl S,
    abnGateUnitary_mulVec_splitTensor_in Sᶜ x₀ (Finset.mem_compl.2 hg1)
      (Finset.mem_compl.2 hg2) β α,
    ← splitTensor_compl S]

/-- Sublist of gates in `L` acting strictly inside `S` (`g.U ≠ 1` optional; filters `j₁, j₂ ∈ S`). -/
def filterLayerIn {m : ℕ} (S : Finset (Fin m)) (L : List (ABNTwoQubitGate m)) :
    List (ABNTwoQubitGate m) :=
  L.filter fun g => decide (g.j₁ ∈ S ∧ g.j₂ ∈ S)

/-- Sublist of gates in `L` acting strictly outside `S` (`j₁, j₂ ∉ S`). -/
def filterLayerOut {m : ℕ} (S : Finset (Fin m)) (L : List (ABNTwoQubitGate m)) :
    List (ABNTwoQubitGate m) :=
  L.filter fun g => decide (g.j₁ ∉ S ∧ g.j₂ ∉ S)

theorem abnLayerUnitary_mulVec_splitTensor {m : ℕ} (S : Finset (Fin m)) (x₀ : ABNOut m) :
    ∀ (L : List (ABNTwoQubitGate m)),
      (∀ g ∈ L, (g.j₁ ∈ S ∧ g.j₂ ∈ S) ∨ (g.j₁ ∉ S ∧ g.j₂ ∉ S) ∨ g.U = 1) →
      ∀ (α β : ABNOut m → ℂ),
        abnLayerUnitary L *ᵥ splitTensor S x₀ α β =
          splitTensor S x₀
            (abnLayerUnitary (filterLayerIn S L) *ᵥ α)
            (abnLayerUnitary (filterLayerOut S L) *ᵥ β)
  | [], _, α, β => by simp [filterLayerIn, filterLayerOut, abnLayerUnitary]
  | g :: gs, hL, α, β => by
      have ih := abnLayerUnitary_mulVec_splitTensor S x₀ gs
        (fun h hh => hL h (List.mem_cons_of_mem g hh)) α β
      by_cases hin : g.j₁ ∈ S ∧ g.j₂ ∈ S
      · have hout : ¬ (g.j₁ ∉ S ∧ g.j₂ ∉ S) := fun h => h.1 hin.1
        have hfin_in : filterLayerIn S (g :: gs) = g :: filterLayerIn S gs :=
          List.filter_cons_of_pos (decide_eq_true hin)
        have hfin_out : filterLayerOut S (g :: gs) = filterLayerOut S gs :=
          List.filter_cons_of_neg (by simp [hout])
        rw [hfin_in, hfin_out]
        unfold abnLayerUnitary at ih ⊢
        rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih,
          List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
        exact abnGateUnitary_mulVec_splitTensor_in S x₀ hin.1 hin.2 _ _
      · by_cases hout : g.j₁ ∉ S ∧ g.j₂ ∉ S
        · have hfin_in : filterLayerIn S (g :: gs) = filterLayerIn S gs :=
            List.filter_cons_of_neg (by simp [hin])
          have hfin_out : filterLayerOut S (g :: gs) = g :: filterLayerOut S gs :=
            List.filter_cons_of_pos (decide_eq_true hout)
          rw [hfin_in, hfin_out]
          unfold abnLayerUnitary at ih ⊢
          rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih,
            List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
          exact abnGateUnitary_mulVec_splitTensor_out S x₀ hout.1 hout.2 _ _
        · have hU1 : g.U = 1 := by
            rcases hL g List.mem_cons_self with h1 | h2 | h3
            · exact absurd h1 hin
            · exact absurd h2 hout
            · exact h3
          have hfin_in : filterLayerIn S (g :: gs) = filterLayerIn S gs :=
            List.filter_cons_of_neg (by simp [hin])
          have hfin_out : filterLayerOut S (g :: gs) = filterLayerOut S gs :=
            List.filter_cons_of_neg (by simp [hout])
          rw [hfin_in, hfin_out]
          unfold abnLayerUnitary at ih ⊢
          rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih,
            abnGateUnitary_eq_one_of_U_eq_one hU1, Matrix.one_mulVec]

theorem pauliStringOp_mulVec_splitTensor_of_I_on {m : ℕ} (S : Finset (Fin m)) (x₀ : ABNOut m)
    {P : Fin m → SinglePauli} (hI : ∀ u ∈ S, P u = SinglePauli.I)
    (α β : ABNOut m → ℂ) :
    pauliStringOp P *ᵥ splitTensor S x₀ α β =
      splitTensor S x₀ α (pauliStringOp P *ᵥ β) := by
  funext x
  unfold splitTensor
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  let validY : Finset (ABNOut m) := Finset.univ.filter fun y => ∀ u ∈ S, y u = x u
  let validZ : Finset (ABNOut m) := Finset.univ.filter fun z => ∀ u ∈ S, z u = x₀ u
  have hIy : ∀ a b : Fin 2, SinglePauli.I.mat a b = if a = b then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> rfl
  have hLHS : (∑ y : ABNOut m,
      pauliStringOp P x y * (α (projToSet S x₀ y) * β (projComplSet S x₀ y))) =
    ∑ y ∈ validY,
      pauliStringOp P x y * (α (projToSet S x₀ y) * β (projComplSet S x₀ y)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hnot : ¬ (∀ u ∈ S, y u = x u) := fun h => hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    push Not at hnot
    rcases hnot with ⟨u₀, hu₀, hne₀⟩
    have h0 : pauliStringOp P x y = 0 := by
      unfold pauliStringOp; rw [Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
      rw [hI u₀ hu₀, hIy]; simp [Ne.symm hne₀]
    rw [h0, zero_mul]
  have hRHS : (∑ z : ABNOut m,
      α (projToSet S x₀ x) * (pauliStringOp P (projComplSet S x₀ x) z * β z)) =
    ∑ z ∈ validZ,
      α (projToSet S x₀ x) * (pauliStringOp P (projComplSet S x₀ x) z * β z) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    have hnot : ¬ (∀ u ∈ S, z u = x₀ u) := fun h => hz (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    push Not at hnot
    rcases hnot with ⟨u₀, hu₀, hne₀⟩
    have h0 : pauliStringOp P (projComplSet S x₀ x) z = 0 := by
      unfold pauliStringOp; rw [Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
      have hc : projComplSet S x₀ x u₀ = x₀ u₀ := by simp [projComplSet, hu₀]
      rw [hc, hI u₀ hu₀, hIy]; simp [Ne.symm hne₀]
    rw [h0, zero_mul, mul_zero]
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun y _ => projComplSet S x₀ y) ?_ ?_ ?_ ?_
  · intro y _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu => by simp [projComplSet, hu]⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 := (Finset.mem_filter.1 hy₁).2
    have h2 := (Finset.mem_filter.1 hy₂).2
    funext u
    by_cases hu : u ∈ S
    · rw [h1 u hu, h2 u hu]
    · have hc := congrFun heq u; simp [projComplSet, hu] at hc; exact hc
  · intro z hz
    have hzc := (Finset.mem_filter.1 hz).2
    let y : ABNOut m := fun u => if u ∈ S then x u else z u
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu => by simp [y, hu]⟩, ?_⟩
    funext u; unfold projComplSet
    by_cases hu : u ∈ S
    · simp [hu, hzc u hu]
    · simp [y, hu]
  · intro y hy
    have hyc := (Finset.mem_filter.1 hy).2
    have hpS : projToSet S x₀ y = projToSet S x₀ x := by
      funext u; unfold projToSet
      by_cases hu : u ∈ S
      · simp [hu, hyc u hu]
      · simp [hu]
    have hP_eq : pauliStringOp P x y =
        pauliStringOp P (projComplSet S x₀ x) (projComplSet S x₀ y) := by
      unfold pauliStringOp; simp only [Matrix.of_apply]
      refine Finset.prod_congr rfl fun u _ => ?_
      by_cases hu : u ∈ S
      · rw [hI u hu, hIy, hIy, hyc u hu]
        simp [projComplSet, hu]
      · simp [projComplSet, hu]
    rw [hpS, hP_eq]; ring

/-- Closed-subsystem `α`-factor after `t` layers of `filterLayerIn S`. -/
def subsystemInEvolution {m : ℕ} (S : Finset (Fin m))
    (layersNat : ℕ → List (ABNTwoQubitGate m)) (x₀ : ABNOut m) : ℕ → (ABNOut m → ℂ)
  | 0 => abnBasisKet x₀
  | t + 1 => abnLayerUnitary (filterLayerIn S (layersNat t)) *ᵥ
      subsystemInEvolution S layersNat x₀ t

theorem noisyPrefixApply_eq_splitTensor_of_faultFree_on {m : ℕ} (S : Finset (Fin m))
    (layersNat : ℕ → List (ABNTwoQubitGate m))
    (ENat : ℕ → (Fin m → SinglePauli)) (x₀ : ABNOut m) :
    ∀ (T : ℕ),
      (∀ t < T, ∀ g ∈ layersNat t,
        (g.j₁ ∈ S ∧ g.j₂ ∈ S) ∨ (g.j₁ ∉ S ∧ g.j₂ ∉ S) ∨ g.U = 1) →
      (∀ t ≤ T, ∀ u ∈ S, ENat t u = SinglePauli.I) →
      ∃ β : ABNOut m → ℂ,
        noisyPrefixApply layersNat ENat (abnBasisKet x₀) T =
          splitTensor S x₀ (subsystemInEvolution S layersNat x₀ T) β
  | 0, _, hE => by
      refine ⟨pauliStringOp (ENat 0) *ᵥ abnBasisKet x₀, ?_⟩
      unfold noisyPrefixApply subsystemInEvolution
      conv_lhs => rw [abnBasisKet_eq_splitTensor S x₀]
      exact pauliStringOp_mulVec_splitTensor_of_I_on S x₀ (hE 0 (le_refl 0)) _ _
  | T + 1, hResp, hE => by
      rcases noisyPrefixApply_eq_splitTensor_of_faultFree_on S layersNat ENat x₀ T
        (fun t ht => hResp t (Nat.lt_succ_of_lt ht))
        (fun t ht => hE t (Nat.le_succ_of_le ht)) with ⟨βT, hT⟩
      refine ⟨pauliStringOp (ENat (T + 1)) *ᵥ
        (abnLayerUnitary (filterLayerOut S (layersNat T)) *ᵥ βT), ?_⟩
      unfold noisyPrefixApply subsystemInEvolution
      rw [hT, abnLayerUnitary_mulVec_splitTensor S x₀ (layersNat T) (hResp T (Nat.lt_succ_self T)),
        pauliStringOp_mulVec_splitTensor_of_I_on S x₀ (hE (T + 1) (le_refl _))]

/-- **Closed-Subsystem Noiseless Transfer Lemma:**
If every non-identity gate in layers `0 .. T - 1` respects `S`, `ENat` acts as `SinglePauli.I` on
`S` across `0 .. T`, and the *noiseless* `T`-step evolution of `|x₀⟩` equals a computational basis
ket `|x_T⟩`, then for every wire `u₀ ∈ S`, the noisy `T`-step state satisfies
`BitAtWire u₀ (x_T u₀)`. -/
theorem bitAtWire_noisyPrefixApply_of_closed_faultFree_set {m D : ℕ}
    (S : Finset (Fin m))
    (layers : Fin D → List (ABNTwoQubitGate m))
    (layersNat : ℕ → List (ABNTwoQubitGate m))
    (hL : ∀ (t : ℕ) (ht : t < D), layersNat t = layers ⟨t, ht⟩)
    (ENat : ℕ → (Fin m → SinglePauli))
    (x₀ x_T : ABNOut m) {T : ℕ} (hTD : T ≤ D)
    (hResp : ∀ t < T, ∀ g ∈ layersNat t,
      (g.j₁ ∈ S ∧ g.j₂ ∈ S) ∨ (g.j₁ ∉ S ∧ g.j₂ ∉ S) ∨ g.U = 1)
    (hE : ∀ t ≤ T, ∀ u ∈ S, ENat t u = SinglePauli.I)
    (hClean : abnCircuitRangeApply layers 0 T (abnBasisKet x₀) = abnBasisKet x_T)
    {u₀ : Fin m} (hu₀ : u₀ ∈ S) :
    BitAtWire u₀ (x_T u₀) (noisyPrefixApply layersNat ENat (abnBasisKet x₀) T) := by
  rcases noisyPrefixApply_eq_splitTensor_of_faultFree_on S layersNat ENat x₀ T hResp hE with
    ⟨β_noisy, h_noisy⟩
  rcases noisyPrefixApply_eq_splitTensor_of_faultFree_on S layersNat
    (fun _ _ => SinglePauli.I) x₀ T hResp (fun _ _ _ _ => rfl) with
    ⟨β_clean, h_clean⟩
  rw [noisyPrefixApply_all_I layers layersNat hL (fun _ _ => SinglePauli.I)
    (abnBasisKet x₀) T hTD (fun _ _ => rfl), hClean] at h_clean
  have h1 : splitTensor S x₀ (subsystemInEvolution S layersNat x₀ T) β_clean x_T = 1 := by
    rw [← h_clean]; simp [abnBasisKet]
  unfold splitTensor at h1
  have hβ_ne : β_clean (projComplSet S x₀ x_T) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h1; exact zero_ne_one h1
  rw [h_noisy]
  intro x hx_ne
  unfold splitTensor
  let y : ABNOut m := fun u => if u ∈ S then x u else x_T u
  have hy_ne : y ≠ x_T := by
    intro heq
    have hu := congrFun heq u₀
    simp [y, hu₀] at hu
    exact hx_ne hu
  have hy0 : splitTensor S x₀ (subsystemInEvolution S layersNat x₀ T) β_clean y = 0 := by
    rw [← h_clean]; simp [abnBasisKet, hy_ne]
  unfold splitTensor at hy0
  have hpS : projToSet S x₀ y = projToSet S x₀ x := by
    funext u; unfold projToSet; by_cases hu : u ∈ S <;> simp [y, hu]
  have hpC : projComplSet S x₀ y = projComplSet S x₀ x_T := by
    funext u; unfold projComplSet; by_cases hu : u ∈ S <;> simp [y, hu]
  rw [hpS, hpC] at hy0
  have hα0 : subsystemInEvolution S layersNat x₀ T (projToSet S x₀ x) = 0 :=
    (mul_eq_zero.1 hy0).resolve_right hβ_ne
  rw [hα0, zero_mul]

/-! ## 3. Disjoint Branch Lightcones `localBranchCone` and Single-Block Fault Tolerance -/

/-- Branch classifier `u ↦ Option (Fin (3^L))` partitioning intra-block data, dummy, repetition,
and witness wires into `3^L` pairwise-disjoint branch cones. -/
def wireBranchOf (L : ℕ) (u : Fin (ftConcatM L)) : Option (Fin (3 ^ L)) :=
  if hd : u.1 < 3 ^ L * 9 ^ L then
    some ⟨u.1 / 9 ^ L, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)⟩
  else if hdu : 64 ^ L ≤ u.1 ∧ u.1 < 64 ^ L + 3 ^ L * 9 ^ L then
    some ⟨(u.1 - 64 ^ L) / 9 ^ L,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
  else if hr : 2 * 64 ^ L ≤ u.1 ∧ u.1 < 2 * 64 ^ L + 3 ^ L then
    some ⟨u.1 - 2 * 64 ^ L, by omega⟩
  else if hw : ftConcatAncPerBlock L ≤ u.1 then
    some ⟨(u.1 - ftConcatAncPerBlock L) / 9 ^ L, by
      have hu2 := u.2
      have hlen : u.1 - ftConcatAncPerBlock L < 3 ^ L * 9 ^ L := by
        unfold ftConcatAncPerBlock at hw ⊢
        have hc : ftConcatCodeLen L = 3 ^ L * 9 ^ L := rfl
        omega
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlen)⟩
  else none

/-- The `3 · 9^L + 1` intra-block wires forming branch `br`'s space-time lightcone across
`0 ≤ t < 22L + 6`. -/
def localBranchCone (L : ℕ) (br : Fin (3 ^ L)) : Finset (Fin (ftConcatM L)) :=
  Finset.univ.filter fun u => wireBranchOf L u = some br

theorem disjoint_localBranchCone (L : ℕ) {b₁ b₂ : Fin (3 ^ L)} (hne : b₁ ≠ b₂) :
    Disjoint (localBranchCone L b₁) (localBranchCone L b₂) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  have e1 := (Finset.mem_filter.1 h1).2
  have e2 := (Finset.mem_filter.1 h2).2
  exact hne (Option.some.inj (e1.symm.trans e2))

theorem wireBranchOf_data (L : ℕ) (br : Fin (3 ^ L)) (sub : Fin (9 ^ L)) :
    wireBranchOf L (localConcatDataIdx L (finProdFinEquiv (br, sub))) = some br := by
  have hpos : 0 < 9 ^ L := by positivity
  have hval : (localConcatDataIdx L (finProdFinEquiv (br, sub))).1 = br.1 * 9 ^ L + sub.1 := by
    dsimp [localConcatDataIdx, finProdFinEquiv]; ring
  have hlt : (localConcatDataIdx L (finProdFinEquiv (br, sub))).1 < 3 ^ L * 9 ^ L :=
    (finProdFinEquiv (br, sub)).2
  have hdiv : (br.1 * 9 ^ L + sub.1) / 9 ^ L = br.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt sub.2, Nat.zero_add]
  unfold wireBranchOf
  simp only [hlt, ↓reduceDIte]
  congr 1; apply Fin.ext
  change (localConcatDataIdx L (finProdFinEquiv (br, sub))).1 / 9 ^ L = br.1
  rw [hval, hdiv]

theorem wireBranchOf_dummy (L : ℕ) (br : Fin (3 ^ L)) (sub : Fin (9 ^ L)) :
    wireBranchOf L (localConcatDummyIdx L (finProdFinEquiv (br, sub))) = some br := by
  have hpos : 0 < 9 ^ L := by positivity
  have hlt_c := ftConcatCodeLen_lt_sixtyFour_pow L
  unfold ftConcatCodeLen at hlt_c
  have hidx_lt : (finProdFinEquiv (br, sub)).1 < 3 ^ L * 9 ^ L := (finProdFinEquiv (br, sub)).2
  have hval : (finProdFinEquiv (br, sub)).1 = br.1 * 9 ^ L + sub.1 := by
    dsimp [finProdFinEquiv]; ring
  have hnot_d : ¬ ((localConcatDummyIdx L (finProdFinEquiv (br, sub))).1 < 3 ^ L * 9 ^ L) := by
    dsimp [localConcatDummyIdx]; omega
  have hdu : 64 ^ L ≤ (localConcatDummyIdx L (finProdFinEquiv (br, sub))).1 ∧
      (localConcatDummyIdx L (finProdFinEquiv (br, sub))).1 < 64 ^ L + 3 ^ L * 9 ^ L := by
    dsimp [localConcatDummyIdx]; omega
  have hdiv : (br.1 * 9 ^ L + sub.1) / 9 ^ L = br.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt sub.2, Nat.zero_add]
  unfold wireBranchOf
  simp only [hnot_d, hdu, and_self, ↓reduceDIte]
  congr 1; apply Fin.ext
  change ((localConcatDummyIdx L (finProdFinEquiv (br, sub))).1 - 64 ^ L) / 9 ^ L = br.1
  have hsub : (localConcatDummyIdx L (finProdFinEquiv (br, sub))).1 - 64 ^ L =
      br.1 * 9 ^ L + sub.1 := by dsimp [localConcatDummyIdx]; omega
  rw [hsub, hdiv]

theorem wireBranchOf_rep (L : ℕ) (br : Fin (3 ^ L)) :
    wireBranchOf L (localConcatRepIdx L br) = some br := by
  have hlt_c := ftConcatCodeLen_lt_sixtyFour_pow L
  unfold ftConcatCodeLen at hlt_c
  have hnot_d : ¬ ((localConcatRepIdx L br).1 < 3 ^ L * 9 ^ L) := by
    dsimp [localConcatRepIdx]; omega
  have hnot_du : ¬ (64 ^ L ≤ (localConcatRepIdx L br).1 ∧
      (localConcatRepIdx L br).1 < 64 ^ L + 3 ^ L * 9 ^ L) := by
    dsimp [localConcatRepIdx]; omega
  have hr : 2 * 64 ^ L ≤ (localConcatRepIdx L br).1 ∧
      (localConcatRepIdx L br).1 < 2 * 64 ^ L + 3 ^ L := by
    dsimp [localConcatRepIdx]; have := br.2; omega
  unfold wireBranchOf
  simp only [hnot_d, hnot_du, hr, and_self, ↓reduceDIte]
  congr 1; apply Fin.ext
  dsimp [localConcatRepIdx]; omega

theorem wireBranchOf_wit (L : ℕ) (br : Fin (3 ^ L)) (sub : Fin (9 ^ L)) :
    wireBranchOf L (localConcatWitIdx L (finProdFinEquiv (br, sub))) = some br := by
  have hpos : 0 < 9 ^ L := by positivity
  have hlt_c := ftConcatCodeLen_lt_sixtyFour_pow L
  have h4 := four_sixtyFour_le_ftConcatAncPerBlock L
  unfold ftConcatCodeLen at hlt_c
  have h3_le := three_pow_le_sixtyFour_pow L
  have hge := anc_le_localConcatWitIdx L (finProdFinEquiv (br, sub))
  have hnot_d : ¬ ((localConcatWitIdx L (finProdFinEquiv (br, sub))).1 < 3 ^ L * 9 ^ L) := by
    omega
  have hnot_du : ¬ (64 ^ L ≤ (localConcatWitIdx L (finProdFinEquiv (br, sub))).1 ∧
      (localConcatWitIdx L (finProdFinEquiv (br, sub))).1 < 64 ^ L + 3 ^ L * 9 ^ L) := by
    omega
  have hnot_r : ¬ (2 * 64 ^ L ≤ (localConcatWitIdx L (finProdFinEquiv (br, sub))).1 ∧
      (localConcatWitIdx L (finProdFinEquiv (br, sub))).1 < 2 * 64 ^ L + 3 ^ L) := by
    omega
  have hval : (finProdFinEquiv (br, sub)).1 = br.1 * 9 ^ L + sub.1 := by
    dsimp [finProdFinEquiv]; ring
  have hdiv : (br.1 * 9 ^ L + sub.1) / 9 ^ L = br.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt sub.2, Nat.zero_add]
  unfold wireBranchOf
  simp only [hnot_d, hnot_du, hnot_r, hge, ↓reduceDIte]
  congr 1; apply Fin.ext
  change ((localConcatWitIdx L (finProdFinEquiv (br, sub))).1 - ftConcatAncPerBlock L) / 9 ^ L = br.1
  have hsub : (localConcatWitIdx L (finProdFinEquiv (br, sub))).1 - ftConcatAncPerBlock L =
      br.1 * 9 ^ L + sub.1 := by dsimp [localConcatWitIdx]; omega
  rw [hsub, hdiv]

theorem mem_localBranchCone_rep (L : ℕ) (br : Fin (3 ^ L)) :
    localConcatRepIdx L br ∈ localBranchCone L br := by
  simp [localBranchCone, wireBranchOf_rep]

private theorem mem_mkHadamardGateList_pair {m : ℕ} :
    ∀ (pairs : List (Fin m × Fin m)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
      {g : ABNTwoQubitGate m}, g ∈ mkHadamardGateList pairs hne → (g.j₁, g.j₂) ∈ pairs
  | [], _, _, hg => by simp [mkHadamardGateList] at hg
  | p :: ps, hne, g, hg => by
      unfold mkHadamardGateList at hg
      rcases List.mem_cons.1 hg with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (mem_mkHadamardGateList_pair ps _ hrest)

private theorem mem_mkCtrlGateList_pair {m : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (pairs : List (Fin m × Fin m)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
      {g : ABNTwoQubitGate m}, g ∈ mkCtrlGateList W pairs hne → (g.j₁, g.j₂) ∈ pairs
  | [], _, _, hg => by simp [mkCtrlGateList] at hg
  | p :: ps, hne, g, hg => by
      unfold mkCtrlGateList at hg
      rcases List.mem_cons.1 hg with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (mem_mkCtrlGateList_pair W ps _ hrest)

private theorem mem_padDisjointGates_or_U_eq_one {m : ℕ} (G : List (ABNTwoQubitGate m))
    {g : ABNTwoQubitGate m} (hg : g ∈ padDisjointGates m G) :
    g ∈ G ∨ g.U = 1 := by
  unfold padDisjointGates at hg
  rcases List.mem_append.1 hg with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (pairIdleGates_U_eq_one _ _ g h2)

private theorem maj3StepLayer_same_branch {L : ℕ} (step : Fin 7)
    (T : List (Fin (ftConcatM L) × Fin (ftConcatM L) × Fin (ftConcatM L)))
    (hT : DisjointWireTriples T)
    (hBr : ∀ t ∈ T, wireBranchOf L t.1 = wireBranchOf L t.2.1 ∧
                     wireBranchOf L t.2.1 = wireBranchOf L t.2.2) :
    ∀ g ∈ maj3StepLayer (ftConcatM L) step T hT,
      wireBranchOf L g.j₁ = wireBranchOf L g.j₂ ∨ g.U = 1 := by
  intro g hg
  unfold maj3StepLayer at hg
  rcases mem_padDisjointGates_or_U_eq_one _ hg with hact | hU1
  · left
    have hp := mem_mkCtrlGateList_pair _ _ _ hact
    fin_cases step <;>
      (unfold maj3StepPairs at hp; simp only [List.mem_map] at hp;
       rcases hp with ⟨t, ht, heq⟩;
       have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2;
       rw [← h1, ← h2];
       have hb := hBr t ht;
       first | exact hb.1 | exact hb.1.symm | exact hb.2
             | exact hb.1.trans hb.2 | exact (hb.1.trans hb.2).symm)
  · exact Or.inr hU1

private theorem shorFrameTriples_same_branch {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (kts : List (Fin 9 × Fin 9 × Fin 9)) :
    ∀ t ∈ shorFrameTriples hlv kts,
      wireBranchOf L t.1 = wireBranchOf L t.2.1 ∧
      wireBranchOf L t.2.1 = wireBranchOf L t.2.2 := by
  intro t ht
  unfold shorFrameTriples at ht
  rw [List.mem_flatMap] at ht
  rcases ht with ⟨bp, _, hkt⟩
  rw [List.mem_map] at hkt
  rcases hkt with ⟨kt, _, rfl⟩
  unfold shorActiveCodeIdx
  simp [wireBranchOf_data]

private theorem shorFrameHadamardLayer_same_branch {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (ks : List (Fin 9)) :
    ∀ g ∈ shorFrameHadamardLayer hlv ks,
      wireBranchOf L g.j₁ = wireBranchOf L g.j₂ ∨ g.U = 1 := by
  intro g hg
  unfold shorFrameHadamardLayer at hg
  rcases mem_padDisjointGates_or_U_eq_one _ hg with hact | hU1
  · left
    have hp := mem_mkHadamardGateList_pair _ _ hact
    unfold shorFrameHadamardPairs at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨bp, _, hk⟩
    rw [List.mem_map] at hk
    rcases hk with ⟨k, _, heq⟩
    rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
    unfold shorActiveCodeIdx
    rw [wireBranchOf_data, wireBranchOf_dummy]
  · exact Or.inr hU1

private theorem shorFrameCnotLayer_same_branch {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (kps : List (Fin 9 × Fin 9)) (hkps : ∀ kp ∈ kps, kp.1 ≠ kp.2) :
    ∀ g ∈ shorFrameCnotLayer hlv kps hkps,
      wireBranchOf L g.j₁ = wireBranchOf L g.j₂ ∨ g.U = 1 := by
  intro g hg
  unfold shorFrameCnotLayer at hg
  rcases mem_padDisjointGates_or_U_eq_one _ hg with hact | hU1
  · left
    have hp := mem_mkCtrlGateList_pair _ _ _ hact
    unfold shorFrameCnotPairs at hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨bp, _, hk⟩
    rw [List.mem_map] at hk
    rcases hk with ⟨kp, _, heq⟩
    rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
    unfold shorActiveCodeIdx
    rw [wireBranchOf_data, wireBranchOf_data]
  · exact Or.inr hU1

/-- Across Stages `0 .. 22L + 5` (`t < 22L + 6`), every active gate in `localConcatLayerNat false L t`
stays within a single branch `wireBranchOf L`. -/
theorem localConcatLayerNat_same_branch_before_maj (L : ℕ) {t : ℕ} (ht : t < 22 * L + 6) :
    ∀ g ∈ localConcatLayerNat false L t,
      wireBranchOf L g.j₁ = wireBranchOf L g.j₂ ∨ g.U = 1 := by
  intro g hg
  unfold localConcatLayerNat at hg
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceDIte] at hg
    unfold branchRootHadamardLayer at hg
    rcases mem_padDisjointGates_or_U_eq_one _ hg with hact | hU1
    · left
      have hp := mem_mkHadamardGateList_pair _ _ hact
      unfold branchRootHadamardPairs at hp
      rw [List.mem_map] at hp
      rcases hp with ⟨br, _, heq⟩
      rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
      unfold localBranchRootIdx localBranchDummyRootIdx
      rw [wireBranchOf_data, wireBranchOf_dummy]
    · exact Or.inr hU1
  · simp only [h0, ↓reduceDIte] at hg
    by_cases henc : t ≤ 6 * L
    · simp only [henc, ↓reduceDIte] at hg
      generalize (⟨(t - 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = sub at hg
      fin_cases sub <;> unfold shorEncLevelLayer at hg <;> dsimp at hg
      · exact shorFrameHadamardLayer_same_branch _ _ g hg
      · exact shorFrameCnotLayer_same_branch _ _ _ g hg
      · exact shorFrameCnotLayer_same_branch _ _ _ g hg
      · exact shorFrameHadamardLayer_same_branch _ _ g hg
      · exact shorFrameCnotLayer_same_branch _ _ _ g hg
      · exact shorFrameCnotLayer_same_branch _ _ _ g hg
    · simp only [henc, ↓reduceDIte] at hg
      by_cases hmem : t = 6 * L + 1
      · simp only [hmem, ↓reduceDIte] at hg
        exact Or.inr (dataDummyIdleLayer_U_eq_one L g hg)
      · simp only [hmem, ↓reduceDIte] at hg
        have hmagic : ∀ g₀ ∈ magicWitnessCouplingLayer L,
            wireBranchOf L g₀.j₁ = wireBranchOf L g₀.j₂ ∨ g₀.U = 1 := by
          intro g₀ hg₀
          unfold magicWitnessCouplingLayer at hg₀
          rcases mem_padDisjointGates_or_U_eq_one _ hg₀ with hact | hU1
          · left
            have hp := mem_mkCtrlGateList_pair _ _ _ hact
            unfold magicWitnessPairs at hp
            rw [List.mem_map] at hp
            rcases hp with ⟨idx, _, heq⟩
            rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
            have hidx : idx = finProdFinEquiv (finProdFinEquiv.symm idx) :=
              (finProdFinEquiv.apply_symm_apply idx).symm
            rw [hidx, wireBranchOf_data, wireBranchOf_wit]
          · exact Or.inr hU1
        by_cases hm1 : t = 6 * L + 2
        · simp only [hm1, ↓reduceDIte] at hg
          exact hmagic g hg
        · simp only [hm1, ↓reduceDIte] at hg
          by_cases hm2 : t = 6 * L + 3
          · simp only [hm2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hg
            exact hmagic g hg
          · simp only [hm2, ↓reduceDIte] at hg
            by_cases hdec : t < 22 * L + 4
            · simp only [hdec, ↓reduceDIte] at hg
              unfold shorDecLevelLayer at hg
              split_ifs at hg with h15
              · unfold shor9DecodeStepLayer at hg
                split_ifs at hg with h7 heq7
                · exact maj3StepLayer_same_branch _ _ _
                    (shorFrameTriples_same_branch _ _) g hg
                · rcases mem_padDisjointGates_or_U_eq_one _ hg with hact | hU1
                  · left
                    have hp := mem_mkHadamardGateList_pair _ _ hact
                    unfold shorFrameHadamardPairs at hp
                    rw [List.mem_flatMap] at hp
                    rcases hp with ⟨bp, _, hk⟩
                    rw [List.mem_map] at hk
                    rcases hk with ⟨k, _, heq⟩
                    rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
                    unfold shorActiveCodeIdx
                    rw [wireBranchOf_data, wireBranchOf_dummy]
                  · exact Or.inr hU1
                · exact maj3StepLayer_same_branch _ _ _
                    (shorFrameTriples_same_branch _ _) g hg
              · exact shorFrameHadamardLayer_same_branch _ _ g hg
            · simp only [hdec, ↓reduceDIte] at hg
              by_cases hbh : t = 22 * L + 4
              · simp only [hbh, ↓reduceIte] at hg
                unfold branchRootHadamardLayer at hg
                rcases mem_padDisjointGates_or_U_eq_one _ hg with hact | hU1
                · left
                  have hp := mem_mkHadamardGateList_pair _ _ hact
                  unfold branchRootHadamardPairs at hp
                  rw [List.mem_map] at hp
                  rcases hp with ⟨br, _, heq⟩
                  rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
                  unfold localBranchRootIdx localBranchDummyRootIdx
                  rw [wireBranchOf_data, wireBranchOf_dummy]
                · exact Or.inr hU1
              · have hrc : t = 22 * L + 5 := by omega
                simp only [hbh, ↓reduceIte] at hg
                simp only [hrc, ↓reduceIte] at hg
                unfold concatRepCopyLayer at hg
                rcases mem_padDisjointGates_or_U_eq_one _ hg with hact | hU1
                · left
                  have hp := mem_mkCtrlGateList_pair _ _ _ hact
                  unfold concatRepCopyPairs at hp
                  rw [List.mem_map] at hp
                  rcases hp with ⟨br, _, heq⟩
                  rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
                  unfold localBranchRootIdx
                  rw [wireBranchOf_data, wireBranchOf_rep]
                · exact Or.inr hU1

theorem localConcatLayerNat_respects_branchCone (L : ℕ) (br : Fin (3 ^ L))
    {t : ℕ} (ht : t < 22 * L + 6) :
    ∀ g ∈ localConcatLayerNat false L t,
      (g.j₁ ∈ localBranchCone L br ∧ g.j₂ ∈ localBranchCone L br) ∨
      (g.j₁ ∉ localBranchCone L br ∧ g.j₂ ∉ localBranchCone L br) ∨
      g.U = 1 := by
  intro g hg
  rcases localConcatLayerNat_same_branch_before_maj L ht g hg with hsame | hU1
  · by_cases h1 : g.j₁ ∈ localBranchCone L br
    · left
      refine ⟨h1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rw [← hsame]; exact (Finset.mem_filter.1 h1).2
    · right; left
      refine ⟨h1, fun h2 => h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)⟩
      rw [hsame]; exact (Finset.mem_filter.1 h2).2
  · exact Or.inr (Or.inr hU1)

/-- For `t ≥ 22L + 6`, every gate in `localConcatLayerNat false L t` is disjoint from
`localConcatRepIdx L br` or has `g.U = 1`. -/
theorem localConcatLayerNat_rep_idle_from_maj (L : ℕ) (br : Fin (3 ^ L))
    {t : ℕ} (ht : 22 * L + 6 ≤ t) :
    ∀ g ∈ localConcatLayerNat false L t,
      (localConcatRepIdx L br ≠ g.j₁ ∧ localConcatRepIdx L br ≠ g.j₂) ∨ g.U = 1 := by
  intro g hg
  unfold localConcatLayerNat at hg
  have h1 : ¬ (t = 0) := by omega
  have h2 : ¬ (t ≤ 6 * L) := by omega
  have h3 : ¬ (t = 6 * L + 1) := by omega
  have h4 : ¬ (t = 6 * L + 2) := by omega
  have h5 : ¬ (t = 6 * L + 3) := by omega
  have h6 : ¬ (t < 22 * L + 4) := by omega
  have h7 : ¬ (t = 22 * L + 4) := by omega
  have h8 : ¬ (t = 22 * L + 5) := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceDIte, ↓reduceIte] at hg
  split_ifs at hg with hmaj
  · unfold maj3TreeLayer maj3StepLayer at hg
    rcases mem_padDisjointGates_or_U_eq_one _ hg with hact | hU1
    · left
      have hp := mem_mkCtrlGateList_pair _ _ _ hact
      have hmem_triple : ∀ u : Fin (ftConcatM L),
          (u = g.j₁ ∨ u = g.j₂) → localConcatRepIdx L br ≠ u := by
        intro u hu
        generalize (⟨(t - (22 * L + 6)) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = st at hp
        have htr_ex : ∃ tr ∈ maj3TreeLevelTriples L (localBranchRootIdx L)
            ((t - (22 * L + 6)) / 7),
            u = tr.1 ∨ u = tr.2.1 ∨ u = tr.2.2 := by
          fin_cases st <;>
            (unfold maj3StepPairs at hp; simp only [List.mem_map] at hp;
             rcases hp with ⟨tr, htr, heq⟩;
             have e1 := (Prod.mk.inj heq).1; have e2 := (Prod.mk.inj heq).2;
             rcases hu with rfl | rfl <;>
               exact ⟨tr, htr, by simp [← e1, ← e2]⟩)
        rcases htr_ex with ⟨tr, htr, hut⟩
        unfold maj3TreeLevelTriples at htr
        split_ifs at htr with hlv
        · rw [List.mem_map] at htr
          rcases htr with ⟨q, _, rfl⟩
          rcases hut with rfl | rfl | rfl <;>
            exact (localConcatDataIdx_ne_rep L _ br).symm
        · simp at htr
      exact ⟨hmem_triple g.j₁ (Or.inl rfl), hmem_triple g.j₂ (Or.inr rfl)⟩
    · exact Or.inr hU1
  · exact Or.inr (padDisjointGates_nil_U_eq_one _ g hg)

/-- Noiseless single-block output immediately after `concatRepCopyLayer` (`T = 22L + 6`). -/
theorem localConcat_noiseless_at_repCopy {D L : ℕ} (hSched : 29 * L + 6 < D)
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnCircuitRangeApply (localConcatLayersFin false D L) 0 (22 * L + 6)
        (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w)) =
      abnBasisKet (applyConcatRepCopyBits L
        (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w)) := by
  have hsplit : 22 * L + 6 = (6 * L + 1) + (3 + (16 * L + (1 + 1))) := by omega
  rw [hsplit, abnCircuitRangeApply_add,
    localConcat_prefix_basis false (by omega) w,
    Nat.zero_add, abnCircuitRangeApply_add,
    localConcat_mid_false (by omega)]
  have hb1 : (6 * L + 1) + 3 = 6 * L + 4 := by omega
  rw [hb1, abnCircuitRangeApply_add]
  have hdec := localConcat_dec_levels (D := D) false (by omega) 0 w L (le_refl L)
  have hst0 : localStridePhaseState (show (L - L) + L = L by omega) 0 w =
      localStridePhaseState (Nat.zero_add L) 0 w := by
    have hcongr : ∀ {lv₁ r₁ lv₂ r₂ : ℕ} (h₁ : lv₁ + r₁ = L) (h₂ : lv₂ + r₂ = L),
        lv₁ = lv₂ → localStridePhaseState h₁ 0 w = localStridePhaseState h₂ 0 w := by
      intro lv₁ r₁ lv₂ r₂ h₁ h₂ he
      subst he
      have hr : r₁ = r₂ := by omega
      subst hr; rfl
    exact hcongr _ _ (Nat.sub_self L)
  rw [hdec, hst0]
  have hb2 : (6 * L + 4) + 16 * L = 22 * L + 4 := by omega
  rw [hb2, abnCircuitRangeApply_add]
  have hlt_bh : 22 * L + 4 < D := by omega
  rw [abnCircuitRangeApply_one _ hlt_bh]
  have hlay_bh : localConcatLayersFin false D L ⟨22 * L + 4, hlt_bh⟩ =
      branchRootHadamardLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have a1 : ¬ (22 * L + 4 = 0) := by omega
    have a2 : ¬ (22 * L + 4 ≤ 6 * L) := by omega
    have a3 : ¬ (22 * L + 4 = 6 * L + 1) := by omega
    have a4 : ¬ (22 * L + 4 = 6 * L + 2) := by omega
    have a5 : ¬ (22 * L + 4 = 6 * L + 3) := by omega
    have a6 : ¬ (22 * L + 4 < 22 * L + 4) := by omega
    simp only [a1, a2, a3, a4, a5, a6, ↓reduceDIte, ↓reduceIte]
  rw [hlay_bh, abnLayerUnitary_branchRootHadamardLayer_dec]
  have hb3 : (22 * L + 4) + 1 = 22 * L + 5 := by omega
  have hlt_rc : 22 * L + 5 < D := by omega
  rw [hb3, abnCircuitRangeApply_one _ hlt_rc]
  have hlay_rc : localConcatLayersFin false D L ⟨22 * L + 5, hlt_rc⟩ =
      concatRepCopyLayer L := by
    dsimp [localConcatLayersFin]; unfold localConcatLayerNat
    have a1 : ¬ (22 * L + 5 = 0) := by omega
    have a2 : ¬ (22 * L + 5 ≤ 6 * L) := by omega
    have a3 : ¬ (22 * L + 5 = 6 * L + 1) := by omega
    have a4 : ¬ (22 * L + 5 = 6 * L + 2) := by omega
    have a5 : ¬ (22 * L + 5 = 6 * L + 3) := by omega
    have a6 : ¬ (22 * L + 5 < 22 * L + 4) := by omega
    have a7 : ¬ (22 * L + 5 = 22 * L + 4) := by omega
    simp only [a1, a2, a3, a4, a5, a6, a7, ↓reduceDIte, ↓reduceIte]
  rw [hlay_rc, abnLayerUnitary_concatRepCopyLayer_mulVec]

/-- If branch `br`'s cone `localBranchCone L br` suffers zero faults across `0 ≤ t ≤ D`, then
`localConcatRepIdx L br` deterministically outputs `0` at depth `D`. -/
theorem bitAtWire_localConcatRepIdx_of_faultFree_cone {D L : ℕ} (hSched : 29 * L + 6 < D)
    (br : Fin (3 ^ L)) (w : Qubits (Fin (ftConcatCodeLen L)))
    (ENat : ℕ → (Fin (ftConcatM L) → SinglePauli))
    (hFree : ∀ t ≤ D, ∀ u ∈ localBranchCone L br, ENat t u = SinglePauli.I) :
    BitAtWire (localConcatRepIdx L br) 0
      (noisyPrefixApply (localConcatLayerNat false L) ENat
        (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w)) D) := by
  let x₀ := mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w
  let x_rc := applyConcatRepCopyBits L x₀
  have hrc0 : x_rc (localConcatRepIdx L br) = 0 := by
    dsimp [x_rc, x₀]
    rw [applyConcatRepCopyBits_rep]
    have hr1 := mkStrideDataWitBits_zero_root L 0 w br
    have hr2 := mkStrideDataWitBits_zero_rep L 0 w br
    change mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w (localBranchRootIdx L br) +
      mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w (localConcatRepIdx L br) = 0
    rw [hr1, hr2, add_zero]
  have hAtCopy : BitAtWire (localConcatRepIdx L br) 0
      (noisyPrefixApply (localConcatLayerNat false L) ENat (abnBasisKet x₀) (22 * L + 6)) := by
    rw [← hrc0]
    exact bitAtWire_noisyPrefixApply_of_closed_faultFree_set
      (localBranchCone L br) (localConcatLayersFin false D L) (localConcatLayerNat false L)
      (fun _ _ => rfl) ENat x₀ x_rc (by omega)
      (fun t ht => localConcatLayerNat_respects_branchCone L br ht)
      (fun t ht => hFree t (by omega))
      (localConcat_noiseless_at_repCopy hSched w)
      (mem_localBranchCone_rep L br)
  have htail : ∀ (k : ℕ), 22 * L + 6 + k ≤ D →
      BitAtWire (localConcatRepIdx L br) 0
        (noisyPrefixApply (localConcatLayerNat false L) ENat (abnBasisKet x₀)
          (22 * L + 6 + k)) := by
    intro k
    induction k with
    | zero => intro _; simpa using hAtCopy
    | succ k ih =>
        intro hle
        rw [← Nat.add_assoc, noisyPrefixApply]
        refine bitAtWire_pauliStringOp
          (hFree (22 * L + 6 + k + 1) hle _ (mem_localBranchCone_rep L br)) ?_
        exact bitAtWire_abnLayerUnitary
          (localConcatLayerNat_rep_idle_from_maj L br (by omega))
          (ih (by omega))
  have hDeq : 22 * L + 6 + (D - (22 * L + 6)) = D := by omega
  have hres := htail (D - (22 * L + 6)) (by omega)
  rw [hDeq] at hres
  exact hres

/-- Single-block `(3^L - 1) / 2`-fault support bound: whenever block `b` suffers at most
`(3^L - 1) / 2` spacetime Pauli faults across `0 .. D`, every output bitstring `y` in the support
has `2 * hammingWeight (repIdx) < 3^L`. -/
theorem singleBlock_perBlockAdv_support_concat {D L : ℕ} (hSched : 29 * L + 6 < D)
    (w : Qubits (Fin (ftConcatCodeLen L)))
    (Eb : Fin (D + 1) → (Fin (ftConcatM L) → SinglePauli))
    (hFaults : (∑ ℓ : Fin (D + 1),
      (Finset.univ.filter fun u : Fin (ftConcatM L) => Eb ℓ u ≠ SinglePauli.I).card) ≤
        (3 ^ L - 1) / 2) :
    ∀ y : ABNOut (ftConcatM L),
      abnNoisyCircuitApply D (localConcatLayersFin false D L) Eb
        (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w)) y ≠ 0 →
      2 * hammingWeight (fun br : Fin (3 ^ L) => y (localConcatRepIdx L br)) < 3 ^ L := by
  let ENat : ℕ → (Fin (ftConcatM L) → SinglePauli) :=
    fun t => if h : t < D + 1 then Eb ⟨t, h⟩ else fun _ => SinglePauli.I
  intro y hy_ne
  rw [abnNoisyCircuitApply_eq_noisyPrefixApply (localConcatLayersFin false D L) Eb
    (localConcatLayerNat false L) ENat (fun _ => rfl)
    (fun ℓ => by dsimp [ENat]; simp [ℓ.2])] at hy_ne
  let F : Fin (D + 1) → Finset (Fin (ftConcatM L)) :=
    fun ℓ => Finset.univ.filter fun u => Eb ℓ u ≠ SinglePauli.I
  let Hit : Finset (Fin (3 ^ L)) :=
    Finset.univ.filter fun br : Fin (3 ^ L) =>
      ∃ ℓ : Fin (D + 1), ∃ u ∈ localBranchCone L br, u ∈ F ℓ
  have hhit_card : Hit.card ≤ (3 ^ L - 1) / 2 :=
    le_trans (card_hit_disjoint_sets_le (localBranchCone L)
      (fun _ _ hne => disjoint_localBranchCone L hne) F) hFaults
  have hsub : (Finset.univ.filter fun br : Fin (3 ^ L) => y (localConcatRepIdx L br) ≠ 0) ⊆ Hit := by
    intro br hbr
    have hy1 : y (localConcatRepIdx L br) ≠ 0 := (Finset.mem_filter.1 hbr).2
    by_contra hnot_hit
    have hfree : ∀ t ≤ D, ∀ u ∈ localBranchCone L br, ENat t u = SinglePauli.I := by
      intro t ht u hu
      have hlt : t < D + 1 := by omega
      dsimp [ENat]
      simp only [hlt, ↓reduceDIte]
      by_contra hneI
      apply hnot_hit
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨t, hlt⟩, u, hu,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hneI⟩⟩⟩
    have hbit := bitAtWire_localConcatRepIdx_of_faultFree_cone hSched br w ENat hfree
    exact hy_ne (hbit y hy1)
  have hwt : hammingWeight (fun br : Fin (3 ^ L) => y (localConcatRepIdx L br)) ≤
      (3 ^ L - 1) / 2 := by
    unfold hammingWeight
    exact le_trans (Finset.card_le_card hsub) hhit_card
  have hodd : Odd (3 ^ L) := Odd.pow (by decide)
  rcases hodd with ⟨m, hm⟩
  omega

/-- Single-block fault-free support bound: if block `b` suffers zero faults across `0 .. D`, every
output bitstring `y` in the support has `y (localConcatAccIdx L) = 0` and
`2 * hammingWeight (repIdx) < 3^L`. -/
theorem singleBlock_noiseless_support_concat {D L : ℕ} (hSched : 29 * L + 6 < D)
    (w : Qubits (Fin (ftConcatCodeLen L)))
    (Eb : Fin (D + 1) → (Fin (ftConcatM L) → SinglePauli))
    (hI : ∀ (ℓ : Fin (D + 1)) (u : Fin (ftConcatM L)), Eb ℓ u = SinglePauli.I) :
    ∀ y : ABNOut (ftConcatM L),
      abnNoisyCircuitApply D (localConcatLayersFin false D L) Eb
        (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) w)) y ≠ 0 →
      y (localConcatAccIdx L) = 0 ∧
      2 * hammingWeight (fun br : Fin (3 ^ L) => y (localConcatRepIdx L br)) < 3 ^ L := by
  let ENat : ℕ → (Fin (ftConcatM L) → SinglePauli) :=
    fun t => if h : t < D + 1 then Eb ⟨t, h⟩ else fun _ => SinglePauli.I
  intro y hy_ne
  rw [abnNoisyCircuitApply_eq_noisyPrefixApply (localConcatLayersFin false D L) Eb
    (localConcatLayerNat false L) ENat (fun _ => rfl)
    (fun ℓ => by dsimp [ENat]; simp [ℓ.2]),
    noisyPrefixApply_all_I (localConcatLayersFin false D L) (localConcatLayerNat false L)
      (fun _ _ => rfl) ENat _ D (le_refl D)
      (fun s _ => by funext u; dsimp [ENat]; split_ifs with h <;> [exact hI ⟨s, h⟩ u; rfl])] at hy_ne
  rcases localConcat_full_false_basis hSched w with ⟨y₀, hy₀, hacc, hrep, _⟩
  rw [hy₀, abnBasisKet] at hy_ne
  have hyeq : y = y₀ := by by_contra hne; simp [hne] at hy_ne
  subst hyeq
  refine ⟨hacc, ?_⟩
  have hwt0 : hammingWeight (fun br : Fin (3 ^ L) => y (localConcatRepIdx L br)) = 0 := by
    unfold hammingWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro br _; simp [hrep br]
  rw [hwt0, Nat.mul_zero]
  positivity

/-! ## 4. Global `2^D`-Wire Entangled-Witness Expansion, Per-Block Soundness, and Noisy Rejection -/

theorem pauliStringOp_mulVec_prod_ftConcatSlice {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (P : Fin (2 ^ D) → SinglePauli)
    (φ : Fin (ftConcatR D L) → (ABNOut (ftConcatM L) → ℂ)) :
    pauliStringOp P *ᵥ (fun y => ∏ b : Fin (ftConcatR D L), φ b (ftConcatSlice hqD y b)) =
      fun x => ∏ b : Fin (ftConcatR D L),
        (pauliStringOp (fun u => P (ftConcatBlockWire hqD b u)) *ᵥ φ b)
          (ftConcatSlice hqD x b) := by
  funext x
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (ftConcatOutEquiv hqD).symm]
  have hpt : ∀ fy : Fin (ftConcatR D L) → ABNOut (ftConcatM L),
      pauliStringOp P x ((ftConcatOutEquiv hqD).symm fy) *
        (∏ b : Fin (ftConcatR D L),
          φ b (ftConcatSlice hqD ((ftConcatOutEquiv hqD).symm fy) b)) =
      ∏ b : Fin (ftConcatR D L),
        (pauliStringOp (fun u => P (ftConcatBlockWire hqD b u))
          (ftConcatSlice hqD x b) (fy b) * φ b (fy b)) := by
    intro fy
    have hP : pauliStringOp P x ((ftConcatOutEquiv hqD).symm fy) =
        ∏ b : Fin (ftConcatR D L),
          pauliStringOp (fun u => P (ftConcatBlockWire hqD b u))
            (ftConcatSlice hqD x b) (fy b) := by
      unfold pauliStringOp
      simp only [Matrix.of_apply]
      rw [← Equiv.prod_comp (ftConcatBlockEquiv hqD), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun b _ => ?_
      refine Finset.prod_congr rfl fun u _ => ?_
      have hy : ((ftConcatOutEquiv hqD).symm fy) (ftConcatBlockEquiv hqD (b, u)) = fy b u :=
        congrFun (congrFun ((ftConcatOutEquiv hqD).apply_symm_apply fy) b) u
      dsimp [ftConcatSlice]; rw [hy]; rfl
    rw [hP, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hy : ftConcatSlice hqD ((ftConcatOutEquiv hqD).symm fy) b = fy b :=
      congrFun ((ftConcatOutEquiv hqD).apply_symm_apply fy) b
    rw [hy]
  rw [Finset.sum_congr rfl fun fy _ => hpt fy,
    ← Fintype.prod_sum (fun b yb =>
      pauliStringOp (fun u => P (ftConcatBlockWire hqD b u))
        (ftConcatSlice hqD x b) yb * φ b yb)]

/-- Global computational-basis initialized state `|0^a⟩ ⊗ |witBasis⟩`. -/
def globalInitBasisBits {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (witBasis : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))) : ABNOut (2 ^ D) :=
  (ftConcatOutEquiv hqD).symm fun b =>
    mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) (witBasis b)

theorem ftConcatSlice_globalInitBasisBits {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (witBasis : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L)))
    (b : Fin (ftConcatR D L)) :
    ftConcatSlice hqD (globalInitBasisBits hqD witBasis) b =
      mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) (witBasis b) := by
  change (ftConcatOutEquiv hqD (globalInitBasisBits hqD witBasis)) b = _
  exact congrFun ((ftConcatOutEquiv hqD).apply_symm_apply _) b

/-- Every `ABNInitValid (ftConcatAncCount D L) ξ` state (including arbitrarily entangled multi-block
witness states) expands uniquely over `abnBasisKet (globalInitBasisBits hqD witBasis)`. -/
theorem abnInitValid_eq_sum_globalInitBasisBits {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    {ξ : ABNOut (2 ^ D) → ℂ} (hinit : ABNInitValid (ftConcatAncCount D L) ξ) :
    ξ = ∑ witBasis : (Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))),
      ξ (globalInitBasisBits hqD witBasis) •
        abnBasisKet (globalInitBasisBits hqD witBasis) := by
  funext x
  rw [Finset.sum_apply]
  by_cases hanc : ∀ j : Fin (2 ^ D), j.1 < ftConcatAncCount D L → x j = 0
  · let wit₀ : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L)) :=
      fun b idx => x (ftConcatWitWire hqD b idx)
    have hx_eq : globalInitBasisBits hqD wit₀ = x := by
      apply (ftConcatOutEquiv hqD).injective
      funext b u
      have hs := congrFun (ftConcatSlice_globalInitBasisBits hqD wit₀ b) u
      change (ftConcatOutEquiv hqD (globalInitBasisBits hqD wit₀)) b u =
        (ftConcatOutEquiv hqD x) b u
      change ftConcatSlice hqD (globalInitBasisBits hqD wit₀) b u =
        x (ftConcatBlockWire hqD b u)
      rw [hs]
      unfold mkStrideDataWitBits
      by_cases hu_d : u.1 < 3 ^ L * 9 ^ L
      · simp only [hu_d, ↓reduceDIte]
        have hj_lt : (ftConcatBlockWire hqD b u).1 < ftConcatAncCount D L := by
          let idx : Fin (ftConcatCodeLen L) := ⟨u.1, hu_d⟩
          have hu_eq : u = localConcatDataIdx L idx := Fin.ext rfl
          rw [hu_eq]
          exact ftConcatDataWire_lt_anc hqD b idx
        rw [hanc _ hj_lt]
        split_ifs <;> rfl
      · simp only [hu_d, ↓reduceDIte]
        by_cases hu_w : ftConcatAncPerBlock L ≤ u.1
        · simp only [hu_w, ↓reduceDIte]
          dsimp [wit₀, ftConcatWitWire]
          congr 2; ext; dsimp [localConcatWitIdx]; omega
        · simp only [hu_w, ↓reduceDIte]
          have hu_lt : u.1 < ftConcatAncPerBlock L := Nat.lt_of_not_le hu_w
          have hj_lt : (ftConcatBlockWire hqD b u).1 < ftConcatAncCount D L := by
            unfold ftConcatBlockWire
            simp only [hu_lt, ↓reduceDIte, ftConcatAncCount]
            have hb := b.2
            have h1 : (b.1 + 1) * ftConcatAncPerBlock L ≤
                ftConcatR D L * ftConcatAncPerBlock L := Nat.mul_le_mul_right _ hb
            nlinarith
          exact (hanc _ hj_lt).symm
    rw [Finset.sum_eq_single wit₀]
    · simp [Pi.smul_apply, abnBasisKet, hx_eq]
    · intro wit _ hne
      have hx_ne : x ≠ globalInitBasisBits hqD wit := by
        intro heq; apply hne; funext b idx
        have h1 := congrFun heq (ftConcatWitWire hqD b idx)
        dsimp [wit₀]; rw [h1]
        have hs := congrFun (ftConcatSlice_globalInitBasisBits hqD wit b)
          (localConcatWitIdx L idx)
        dsimp [ftConcatSlice, ftConcatWitWire] at hs ⊢
        rw [hs, mkStrideDataWitBits_wit]
      simp [Pi.smul_apply, abnBasisKet, hx_ne]
    · intro h; exact absurd (Finset.mem_univ wit₀) h
  · push Not at hanc
    rcases hanc with ⟨j₀, hj₀_lt, hj₀_ne⟩
    have hξ0 : ξ x = 0 := hinit x ⟨j₀, hj₀_lt, hj₀_ne⟩
    rw [hξ0]; symm
    refine Finset.sum_eq_zero fun wit _ => ?_
    have hx_ne : x ≠ globalInitBasisBits hqD wit := by
      intro heq; apply hj₀_ne; rw [heq]
      let p := (ftConcatBlockEquiv hqD).symm j₀
      have hj_eq : j₀ = ftConcatBlockWire hqD p.1 p.2 :=
        ((ftConcatBlockEquiv hqD).apply_symm_apply j₀).symm
      rw [hj_eq]
      have hp_lt : p.2.1 < ftConcatAncPerBlock L := by
        by_contra hnot
        have hge : ftConcatAncPerBlock L ≤ p.2.1 := Nat.le_of_not_lt hnot
        rw [hj_eq] at hj₀_lt
        unfold ftConcatBlockWire at hj₀_lt
        simp only [hnot, ↓reduceDIte] at hj₀_lt
        omega
      have hs := congrFun (ftConcatSlice_globalInitBasisBits hqD wit p.1) p.2
      dsimp [ftConcatSlice] at hs
      rw [hs]
      unfold mkStrideDataWitBits
      by_cases hd : p.2.1 < 3 ^ L * 9 ^ L
      · simp only [hd, ↓reduceDIte]; split_ifs <;> rfl
      · have hnw : ¬ (ftConcatAncPerBlock L ≤ p.2.1) := Nat.not_le.2 hp_lt
        simp [hd, hnw]
    simp [Pi.smul_apply, abnBasisKet, hx_ne]

theorem abnNoisyCircuitApply_ftConcatVerifierLayersL_basis {D L : ℕ}
    (hqD : ftConcatBlockExp L ≤ D)
    (E : Fin (D + 1) → (Fin (2 ^ D) → SinglePauli))
    (witBasis : Fin (ftConcatR D L) → Qubits (Fin (ftConcatCodeLen L))) :
    abnNoisyCircuitApply D (ftConcatVerifierLayersL false D L) E
        (abnBasisKet (globalInitBasisBits hqD witBasis)) =
      fun x => ∏ b : Fin (ftConcatR D L),
        abnNoisyCircuitApply D (localConcatLayersFin false D L)
          (fun ℓ u => E ℓ (ftConcatBlockWire hqD b u))
          (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) (witBasis b)))
          (ftConcatSlice hqD x b) := by
  let ENat : ℕ → (Fin (2 ^ D) → SinglePauli) :=
    fun t => if h : t < D + 1 then E ⟨t, h⟩ else fun _ => SinglePauli.I
  let GN : ℕ → List (ABNTwoQubitGate (2 ^ D)) :=
    fun t => tileConcatBlocks hqD (fun _ => localConcatLayerNat false L t)
  have hGL : ∀ ℓ : Fin D, GN ℓ.1 = ftConcatVerifierLayersL false D L ℓ := by
    intro ℓ; dsimp [GN]; unfold ftConcatVerifierLayersL; simp [hqD]
  rw [abnNoisyCircuitApply_eq_noisyPrefixApply (ftConcatVerifierLayersL false D L) E GN ENat
    hGL (fun ℓ => by dsimp [ENat]; simp [ℓ.2])]
  have hrec : ∀ t : ℕ,
      noisyPrefixApply GN ENat (abnBasisKet (globalInitBasisBits hqD witBasis)) t =
        fun x => ∏ b : Fin (ftConcatR D L),
          noisyPrefixApply (localConcatLayerNat false L)
            (fun s u => ENat s (ftConcatBlockWire hqD b u))
            (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) (witBasis b)))
            t (ftConcatSlice hqD x b) := by
    intro t
    induction t with
    | zero =>
        unfold noisyPrefixApply
        rw [abnBasisKet_eq_prod_ftConcatSlice hqD (globalInitBasisBits hqD witBasis)]
        simp_rw [ftConcatSlice_globalInitBasisBits]
        exact pauliStringOp_mulVec_prod_ftConcatSlice hqD (ENat 0) _
    | succ t ih =>
        unfold noisyPrefixApply
        rw [ih]
        dsimp only [GN]
        rw [abnLayerUnitary_tileConcatBlocks_mulVec_prod hqD,
          pauliStringOp_mulVec_prod_ftConcatSlice hqD (ENat (t + 1))]
  rw [hrec D]
  funext x
  refine Finset.prod_congr rfl fun b _ => ?_
  symm
  exact congrFun (abnNoisyCircuitApply_eq_noisyPrefixApply
    (localConcatLayersFin false D L)
    (fun ℓ u => E ℓ (ftConcatBlockWire hqD b u))
    (localConcatLayerNat false L)
    (fun s u => ENat s (ftConcatBlockWire hqD b u))
    (fun _ => rfl)
    (fun ℓ => by funext u; dsimp [ENat]; simp [ℓ.2]) _) (ftConcatSlice hqD x b)

/-- **Coherent Per-Block Space-Time Fault-Tolerance Theorem:**
Every unit vector `v` in `ABN24PerBlockAdvSubspace` (`≤ (3^L - 1) / 2` spacetime Pauli faults per
block across all `D + 1` timesteps and arbitrary entangled witnesses) has exact rejection
expectation `expVal (abnOutBlockMajReject (ftConcatRepWire hqD)) v = 1`. -/
theorem expVal_abnOutBlockMajReject_perBlockAdv_concat {D L : ℕ}
    (hSched : 29 * L + 6 < D)
    {v : ABNOut (2 ^ D) → ℂ} (hv_unit : IsUnitVec v)
    (hv_mem : have hqD : ftConcatBlockExp L ≤ D := by unfold ftConcatBlockExp; omega
      v ∈ ABN24PerBlockAdvSubspace (ftConcatVerifierLayersL false D L)
        (ftConcatAncCount D L) (ftConcatBlockWire hqD) ((3 ^ L - 1) / 2)) :
    have hqD : ftConcatBlockExp L ≤ D := by unfold ftConcatBlockExp; omega
    expVal (abnOutBlockMajReject (ftConcatRepWire hqD)) v = 1 := by
  intro hqD
  let P : ABNOut (2 ^ D) → Prop := fun y =>
    ∀ b : Fin (ftConcatR D L),
      2 * hammingWeight (fun br : Fin (3 ^ L) => y (ftConcatRepWire hqD b br)) < 3 ^ L
  have hspan : ABN24PerBlockAdvSubspace (ftConcatVerifierLayersL false D L)
      (ftConcatAncCount D L) (ftConcatBlockWire hqD) ((3 ^ L - 1) / 2) ≤
      supportSubmodule P := by
    unfold ABN24PerBlockAdvSubspace
    refine Submodule.span_le.mpr ?_
    rintro w ⟨E, ξ, hbudget, hinit, rfl⟩
    rw [abnInitValid_eq_sum_globalInitBasisBits hqD hinit, abnNoisyCircuitApply_sum]
    refine Submodule.sum_mem _ fun witBasis _ => ?_
    rw [abnNoisyCircuitApply_smul]
    refine Submodule.smul_mem _ _ ?_
    intro y hnotP
    rw [abnNoisyCircuitApply_ftConcatVerifierLayersL_basis hqD E witBasis]
    dsimp [P] at hnotP
    push Not at hnotP
    rcases hnotP with ⟨b₀, hb₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ b₀) ?_
    by_contra hnz
    have hlt := singleBlock_perBlockAdv_support_concat hSched (witBasis b₀)
      (fun ℓ u => E ℓ (ftConcatBlockWire hqD b₀ u)) (hbudget b₀)
      (ftConcatSlice hqD y b₀) hnz
    exact Nat.not_lt.2 hb₀ hlt
  let d : ABNOut (2 ^ D) → ℝ := fun y =>
    (1 / ((ftConcatR D L : ℕ) : ℝ)) *
      ∑ b : Fin (ftConcatR D L),
        if 2 * hammingWeight (fun br : Fin (3 ^ L) => y (ftConcatRepWire hqD b br)) < 3 ^ L
        then (1 : ℝ) else 0
  have hmat : abnOutBlockMajReject (ftConcatRepWire hqD) =
      Matrix.diagonal (fun y => ((d y : ℝ) : ℂ)) := by
    unfold abnOutBlockMajReject; congr 1; funext y; dsimp [d]; push_cast
    congr 1; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [hmat]
  refine expVal_diagonal_eq_of_support_const (P := P) (d := d) (c := 1) ?_ hv_unit (hspan hv_mem)
  intro y hy
  dsimp [d]
  have hsum : (∑ b : Fin (ftConcatR D L),
      if 2 * hammingWeight (fun br : Fin (3 ^ L) => y (ftConcatRepWire hqD b br)) < 3 ^ L
      then (1 : ℝ) else 0) = ((ftConcatR D L : ℕ) : ℝ) := by
    have h1 : ∀ b : Fin (ftConcatR D L),
        (if 2 * hammingWeight (fun br : Fin (3 ^ L) => y (ftConcatRepWire hqD b br)) < 3 ^ L
         then (1 : ℝ) else 0) = 1 := fun b => by simp [hy b]
    simp_rw [h1]; simp
  rw [hsum]
  have hR_pos : (0 : ℝ) < ((ftConcatR D L : ℕ) : ℝ) := by
    unfold ftConcatR; positivity
  exact one_div_mul_cancel hR_pos.ne'

/-- Diagonal Holevo–Helstrom accept projector (`1` iff strictly fewer than `(39 / 40) R` blocks
output `0` on `ftConcatAccWire`). -/
def ftConcatAcceptEffect {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    Matrix (ABNOut (2 ^ D)) (ABNOut (2 ^ D)) ℂ :=
  Matrix.diagonal fun y =>
    if 40 * (Finset.univ.filter fun b : Fin (ftConcatR D L) =>
        y (ftConcatAccWire hqD b) = 0).card <
       39 * ftConcatR D L
    then 1 else 0

theorem conjTranspose_ftConcatAcceptEffect {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    (ftConcatAcceptEffect hqD)ᴴ = ftConcatAcceptEffect hqD := by
  unfold ftConcatAcceptEffect
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext y; dsimp only [Pi.star_apply]; split_ifs <;> simp

theorem ftConcatAcceptEffect_mul_self {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    ftConcatAcceptEffect hqD * ftConcatAcceptEffect hqD = ftConcatAcceptEffect hqD := by
  unfold ftConcatAcceptEffect
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext y; split_ifs <;> simp

theorem isQuantumEffect_ftConcatAcceptEffect {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    IsQuantumEffect (ftConcatAcceptEffect hqD) :=
  isQuantumEffect_of_proj (conjTranspose_ftConcatAcceptEffect hqD)
    (ftConcatAcceptEffect_mul_self hqD)

/-- Good computational-basis output predicate under `ε`-bounded global adversarial faults:
at least `(39 / 40) R` blocks reject on **both** `ftConcatAccWire` and `ftConcatRepWire`. -/
def IsGoodNoisyOutStringConcat {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (y : ABNOut (2 ^ D)) : Prop :=
  39 * ftConcatR D L ≤
    40 * (Finset.univ.filter fun b : Fin (ftConcatR D L) =>
      y (ftConcatAccWire hqD b) = 0).card ∧
  39 * ftConcatR D L ≤
    40 * (Finset.univ.filter fun b : Fin (ftConcatR D L) =>
      2 * hammingWeight (fun br : Fin (3 ^ L) => y (ftConcatRepWire hqD b br)) < 3 ^ L).card

theorem advSubspace_le_goodNoisySupport_concat {D L : ℕ} (hSched : 29 * L + 6 < D)
    {ε : ℝ} (hε : ε * ((ftConcatM L : ℕ) : ℝ) ≤ 1 / 40) :
    have hqD : ftConcatBlockExp L ≤ D := by unfold ftConcatBlockExp; omega
    ABN24AdvSubspace (ftConcatVerifierLayersL false D L) (ftConcatAncCount D L) ε ≤
      supportSubmodule (IsGoodNoisyOutStringConcat hqD) := by
  intro hqD
  unfold ABN24AdvSubspace
  refine Submodule.span_le.mpr ?_
  rintro w ⟨S, E, ξ, hbudget, hsupp, hinit, rfl⟩
  rw [abnInitValid_eq_sum_globalInitBasisBits hqD hinit, abnNoisyCircuitApply_sum]
  refine Submodule.sum_mem _ fun witBasis _ => ?_
  rw [abnNoisyCircuitApply_smul]
  refine Submodule.smul_mem _ _ ?_
  intro y hnotGood
  rw [abnNoisyCircuitApply_ftConcatVerifierLayersL_basis hqD E witBasis]
  let blockOf : Fin (2 ^ D) → Fin (ftConcatR D L) := fun w => ((ftConcatBlockEquiv hqD).symm w).1
  let Touched : Finset (Fin (ftConcatR D L)) :=
    Finset.univ.biUnion fun ℓ : Fin (D + 1) => (S ℓ).image blockOf
  have hcard_touched : 40 * Touched.card ≤ ftConcatR D L := by
    have hnat_le : Touched.card ≤ ∑ ℓ : Fin (D + 1), (S ℓ).card := by
      calc
        Touched.card
          ≤ ∑ ℓ : Fin (D + 1), ((S ℓ).image blockOf).card := Finset.card_biUnion_le
        _ ≤ ∑ ℓ : Fin (D + 1), (S ℓ).card := Finset.sum_le_sum fun ℓ _ => Finset.card_image_le
    have hreal_le : (Touched.card : ℝ) ≤ ∑ ℓ : Fin (D + 1), ((S ℓ).card : ℝ) := by
      exact_mod_cast hnat_le
    have hR_nn : (0 : ℝ) ≤ ((ftConcatR D L : ℕ) : ℝ) := by positivity
    have hpow_split :
        ((2 ^ D : ℕ) : ℝ) = ((ftConcatM L : ℕ) : ℝ) * ((ftConcatR D L : ℕ) : ℝ) := by
      norm_cast
      rw [Nat.mul_comm, ftConcatR_mul_M hqD]
    have hle_real :
        (Touched.card : ℝ) ≤ (1 / 40 : ℝ) * ((ftConcatR D L : ℕ) : ℝ) := by
      calc
        (Touched.card : ℝ)
          ≤ ∑ ℓ : Fin (D + 1), ((S ℓ).card : ℝ) := hreal_le
        _ ≤ ε * ((2 ^ D : ℕ) : ℝ) := hbudget
        _ = (ε * ((ftConcatM L : ℕ) : ℝ)) * ((ftConcatR D L : ℕ) : ℝ) := by
            rw [hpow_split]; ring
        _ ≤ (1 / 40 : ℝ) * ((ftConcatR D L : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hε hR_nn
    have hle40 : (40 * (Touched.card : ℝ)) ≤ ((ftConcatR D L : ℕ) : ℝ) := by linarith
    exact_mod_cast hle40
  by_cases hunt_nz : ∀ b ∉ Touched,
      abnNoisyCircuitApply D (localConcatLayersFin false D L)
        (fun ℓ u => E ℓ (ftConcatBlockWire hqD b u))
        (abnBasisKet (mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => 0) (witBasis b)))
        (ftConcatSlice hqD y b) ≠ 0
  · exfalso
    apply hnotGood
    let Untouched := (Finset.univ : Finset (Fin (ftConcatR D L))) \ Touched
    have hunt_card : ftConcatR D L - Touched.card ≤ Untouched.card := by
      have h1 := Finset.le_card_sdiff Touched (Finset.univ : Finset (Fin (ftConcatR D L)))
      simpa [Untouched] using h1
    have hunt_props : ∀ b ∈ Untouched,
        y (ftConcatAccWire hqD b) = 0 ∧
        2 * hammingWeight (fun br : Fin (3 ^ L) => y (ftConcatRepWire hqD b br)) < 3 ^ L := by
      intro b hb
      have hb_not : b ∉ Touched := (Finset.mem_sdiff.1 hb).2
      have hall_I : ∀ (ℓ : Fin (D + 1)) (u : Fin (ftConcatM L)),
          E ℓ (ftConcatBlockWire hqD b u) = SinglePauli.I := by
        intro ℓ u
        by_contra hneI
        have hmem_supp : ftConcatBlockWire hqD b u ∈ pauliSupport (E ℓ) := by
          simp [pauliSupport, hneI]
        have hmem_S : ftConcatBlockWire hqD b u ∈ S ℓ := hsupp ℓ hmem_supp
        apply hb_not
        simp only [Touched, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨ℓ, ftConcatBlockWire hqD b u, hmem_S, ?_⟩
        dsimp [blockOf]
        have hsymm : (ftConcatBlockEquiv hqD).symm (ftConcatBlockEquiv hqD (b, u)) = (b, u) :=
          (ftConcatBlockEquiv hqD).symm_apply_apply (b, u)
        exact congrArg Prod.fst hsymm
      exact singleBlock_noiseless_support_concat hSched (witBasis b) _ hall_I
        (ftConcatSlice hqD y b) (hunt_nz b hb_not)
    have hsub1 : Untouched ⊆
        Finset.univ.filter (fun b => y (ftConcatAccWire hqD b) = 0) :=
      fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ b, (hunt_props b hb).1⟩
    have hsub2 : Untouched ⊆
        Finset.univ.filter (fun b =>
          2 * hammingWeight (fun br : Fin (3 ^ L) => y (ftConcatRepWire hqD b br)) < 3 ^ L) :=
      fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ b, (hunt_props b hb).2⟩
    have hc1 := Finset.card_le_card hsub1
    have hc2 := Finset.card_le_card hsub2
    exact ⟨by omega, by omega⟩
  · push Not at hunt_nz
    rcases hunt_nz with ⟨b₀, _, hb₀_zero⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) hb₀_zero

/-- **Global Definition 4.2 Noisy Mixed-State Rejection & Holevo–Helstrom Effect Annihilation:**
Whenever `ε * M(D) ≤ 1 / 40`, every `ρ` in `IsABN24NoisyMixed` has
`matExpVal abnOutSingleBitReject ρ > 9 / 10`, `matExpVal abnOutBlockMajReject ρ > 9 / 10`, and
`hsInner ftConcatAcceptEffect ρ.mat = 0`. -/
theorem noisyMixed_reject_and_acceptEffect_zero_concat {D L : ℕ}
    (hSched : 29 * L + 6 < D)
    {ε : ℝ} (hε : ε * ((ftConcatM L : ℕ) : ℝ) ≤ 1 / 40)
    (ρ : DensityMatrix (ABNOut (2 ^ D)))
    (hρ : IsABN24NoisyMixed (ftConcatVerifierLayersL false D L) (ftConcatAncCount D L) ε ρ) :
    have hqD : ftConcatBlockExp L ≤ D := by unfold ftConcatBlockExp; omega
    (9 / 10 : ℝ) < matExpVal (abnOutSingleBitReject (ftConcatAccWire hqD)) ρ ∧
    (9 / 10 : ℝ) < matExpVal (abnOutBlockMajReject (ftConcatRepWire hqD)) ρ ∧
    hsInner (ftConcatAcceptEffect hqD) ρ.mat = 0 := by
  intro hqD
  have hspan := advSubspace_le_goodNoisySupport_concat hSched hε
  rcases hρ with ⟨m, w, ψ, hψ, hw_nn, hw_sum, hmem, hmat⟩
  have hmatExp_sum : ∀ (H : Matrix (ABNOut (2 ^ D)) (ABNOut (2 ^ D)) ℂ),
      Hᴴ = H →
      matExpVal H ρ = ∑ r : Fin m, w r * expVal H (ψ r) := by
    intro H hHH
    unfold matExpVal
    rw [hmat, Matrix.mul_sum]
    have htr : ∀ F : Finset (Fin m),
        Matrix.trace (∑ r ∈ F, H * ((w r : ℂ) • (DensityMatrix.pureVec (hψ r)).mat)) =
          ∑ r ∈ F, (w r : ℂ) * Matrix.trace (H * (DensityMatrix.pureVec (hψ r)).mat) := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | @insert r fs hr ih =>
          rw [Finset.sum_insert hr, Matrix.trace_add, ih, Matrix.mul_smul,
            Matrix.trace_smul, smul_eq_mul, Finset.sum_insert hr]
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hre_mul : ((w r : ℂ) * Matrix.trace (H * (DensityMatrix.pureVec (hψ r)).mat)).re =
        w r * (Matrix.trace (H * (DensityMatrix.pureVec (hψ r)).mat)).re := by
      simp [Complex.mul_re]
    rw [hre_mul]
    congr 1
    exact matExpVal_pureVec_eq_expVal hHH (hψ r)
  have hR_pos : (0 : ℝ) < ((ftConcatR D L : ℕ) : ℝ) := by
    unfold ftConcatR; positivity
  let d1 : ABNOut (2 ^ D) → ℝ := fun y =>
    (1 / ((ftConcatR D L : ℕ) : ℝ)) *
      ∑ b : Fin (ftConcatR D L), if y (ftConcatAccWire hqD b) = 0 then (1 : ℝ) else 0
  let dm : ABNOut (2 ^ D) → ℝ := fun y =>
    (1 / ((ftConcatR D L : ℕ) : ℝ)) *
      ∑ b : Fin (ftConcatR D L),
        if 2 * hammingWeight (fun br : Fin (3 ^ L) => y (ftConcatRepWire hqD b br)) < 3 ^ L
        then (1 : ℝ) else 0
  have hH1_eq : abnOutSingleBitReject (ftConcatAccWire hqD) =
      Matrix.diagonal (fun y => ((d1 y : ℝ) : ℂ)) := by
    unfold abnOutSingleBitReject; congr 1; funext y; dsimp [d1]; push_cast
    congr 1; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have hHm_eq : abnOutBlockMajReject (ftConcatRepWire hqD) =
      Matrix.diagonal (fun y => ((dm y : ℝ) : ℂ)) := by
    unfold abnOutBlockMajReject; congr 1; funext y; dsimp [dm]; push_cast
    congr 1; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have hH1_H : (abnOutSingleBitReject (ftConcatAccWire hqD))ᴴ =
      abnOutSingleBitReject (ftConcatAccWire hqD) := by
    rw [hH1_eq, Matrix.diagonal_conjTranspose]; congr 1; funext y; simp
  have hHm_H : (abnOutBlockMajReject (ftConcatRepWire hqD))ᴴ =
      abnOutBlockMajReject (ftConcatRepWire hqD) := by
    rw [hHm_eq, Matrix.diagonal_conjTranspose]; congr 1; funext y; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hmatExp_sum _ hH1_H]
    have hpure : ∀ r : Fin m,
        (39 / 40 : ℝ) ≤ expVal (abnOutSingleBitReject (ftConcatAccWire hqD)) (ψ r) := by
      intro r
      rw [hH1_eq]
      refine expVal_diagonal_ge_of_support
        (P := IsGoodNoisyOutStringConcat hqD) ?_ (hψ r) (hspan (hmem r))
      intro y hy
      dsimp [d1]
      have hcard_eq : (∑ b : Fin (ftConcatR D L),
          if y (ftConcatAccWire hqD b) = 0 then (1 : ℝ) else 0) =
          (((Finset.univ.filter fun b => y (ftConcatAccWire hqD b) = 0).card : ℕ) : ℝ) := by
        rw [← Finset.sum_filter]; simp
      rw [hcard_eq]
      have h39 : (39 : ℝ) * ((ftConcatR D L : ℕ) : ℝ) ≤
          40 * (((Finset.univ.filter fun b => y (ftConcatAccWire hqD b) = 0).card : ℕ) : ℝ) := by
        exact_mod_cast hy.1
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 40) hR_pos]
      linarith
    have hge : (39 / 40 : ℝ) ≤
        ∑ r : Fin m, w r * expVal (abnOutSingleBitReject (ftConcatAccWire hqD)) (ψ r) := by
      calc
        (39 / 40 : ℝ) = (∑ r : Fin m, w r) * (39 / 40 : ℝ) := by rw [hw_sum, one_mul]
        _ = ∑ r : Fin m, w r * (39 / 40 : ℝ) := Finset.sum_mul _ _ _
        _ ≤ ∑ r : Fin m, w r * expVal (abnOutSingleBitReject (ftConcatAccWire hqD)) (ψ r) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpure r) (hw_nn r)
    linarith
  · rw [hmatExp_sum _ hHm_H]
    have hpure : ∀ r : Fin m,
        (39 / 40 : ℝ) ≤ expVal (abnOutBlockMajReject (ftConcatRepWire hqD)) (ψ r) := by
      intro r
      rw [hHm_eq]
      refine expVal_diagonal_ge_of_support
        (P := IsGoodNoisyOutStringConcat hqD) ?_ (hψ r) (hspan (hmem r))
      intro y hy
      dsimp [dm]
      have hcard_eq : (∑ b : Fin (ftConcatR D L),
          if 2 * hammingWeight (fun br : Fin (3 ^ L) => y (ftConcatRepWire hqD b br)) < 3 ^ L
          then (1 : ℝ) else 0) =
          (((Finset.univ.filter fun b =>
            2 * hammingWeight (fun br : Fin (3 ^ L) =>
              y (ftConcatRepWire hqD b br)) < 3 ^ L).card : ℕ) : ℝ) := by
        rw [← Finset.sum_filter]; simp
      rw [hcard_eq]
      have h39 : (39 : ℝ) * ((ftConcatR D L : ℕ) : ℝ) ≤
          40 * (((Finset.univ.filter fun b =>
            2 * hammingWeight (fun br : Fin (3 ^ L) =>
              y (ftConcatRepWire hqD b br)) < 3 ^ L).card : ℕ) : ℝ) := by
        exact_mod_cast hy.2
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 40) hR_pos]
      linarith
    have hge : (39 / 40 : ℝ) ≤
        ∑ r : Fin m, w r * expVal (abnOutBlockMajReject (ftConcatRepWire hqD)) (ψ r) := by
      calc
        (39 / 40 : ℝ) = (∑ r : Fin m, w r) * (39 / 40 : ℝ) := by rw [hw_sum, one_mul]
        _ = ∑ r : Fin m, w r * (39 / 40 : ℝ) := Finset.sum_mul _ _ _
        _ ≤ ∑ r : Fin m, w r * expVal (abnOutBlockMajReject (ftConcatRepWire hqD)) (ψ r) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpure r) (hw_nn r)
    linarith
  · rw [hmat]
    have hlin : ∀ F : Finset (Fin m),
        hsInner (ftConcatAcceptEffect hqD)
          (∑ r ∈ F, (w r : ℂ) • (DensityMatrix.pureVec (hψ r)).mat) =
        ∑ r ∈ F, (w r : ℂ) *
          hsInner (ftConcatAcceptEffect hqD) (DensityMatrix.pureVec (hψ r)).mat := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp [hsInner]
      | @insert r fs hr ih =>
          rw [Finset.sum_insert hr, Finset.sum_insert hr, ← ih]
          unfold hsInner
          rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hlin]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hsInner_pureVec_of_conjTranspose_eq (conjTranspose_ftConcatAcceptEffect hqD) (hψ r)]
    have hmv0 : ftConcatAcceptEffect hqD *ᵥ ψ r = 0 := by
      funext y
      unfold ftConcatAcceptEffect
      rw [Matrix.mulVec_diagonal]
      by_cases hy : IsGoodNoisyOutStringConcat hqD y
      · have hnlt : ¬ (40 * (Finset.univ.filter fun b => y (ftConcatAccWire hqD b) = 0).card <
            39 * ftConcatR D L) := Nat.not_lt.2 hy.1
        simp [hnlt]
      · have h0 : ψ r y = 0 := hspan (hmem r) y hy
        simp [h0]
    rw [hmv0, dotProduct_zero, mul_zero]

/-- **Trace-Distance Separation (`> 9 / 10`) Against Definition 4.2 `ε`-Noisy Mixed States:**
Any unit PEPS state `Ψ` with `expVal (abnHOutSingleBit (ftConcatAccWire hqD)) Ψ < 1 / 20` has
output marginal `abnOutputState hΨ` at trace distance `> 9 / 10` from every `ε`-noisy mixed state
`ρ` whenever `ε * M(D) ≤ 1 / 40`. -/
theorem traceDistance_abnOutputState_gt_nine_tenths_concat {D L : ℕ}
    (hSched : 29 * L + 6 < D)
    {Ψ : ABNVec (2 ^ D) D} (hΨ : IsUnitVec Ψ)
    (hOut : have hqD : ftConcatBlockExp L ≤ D := by unfold ftConcatBlockExp; omega
      expVal (abnHOutSingleBit (ftConcatAccWire hqD)) Ψ < (1 / 20 : ℝ))
    {ε : ℝ} (hε : ε * ((ftConcatM L : ℕ) : ℝ) ≤ 1 / 40)
    (ρ : DensityMatrix (ABNOut (2 ^ D)))
    (hρ : IsABN24NoisyMixed (ftConcatVerifierLayersL false D L) (ftConcatAncCount D L) ε ρ) :
    (9 / 10 : ℝ) < traceDistance (abnOutputState hΨ) ρ := by
  have hqD : ftConcatBlockExp L ≤ D := by unfold ftConcatBlockExp; omega
  have hhh := re_hsInner_effect_sub_le_traceDistance (abnOutputState hΨ) ρ
    (isQuantumEffect_ftConcatAcceptEffect hqD)
  have hsub_inner :
      hsInner (ftConcatAcceptEffect hqD) ((abnOutputState hΨ).mat - ρ.mat) =
      hsInner (ftConcatAcceptEffect hqD) (abnOutputState hΨ).mat -
        hsInner (ftConcatAcceptEffect hqD) ρ.mat := by
    unfold hsInner; rw [Matrix.mul_sub, Matrix.trace_sub]
  have hzero_ρ : hsInner (ftConcatAcceptEffect hqD) ρ.mat = 0 :=
    (noisyMixed_reject_and_acceptEffect_zero_concat hSched hε ρ hρ).2.2
  rw [hsub_inner, hzero_ρ, sub_zero] at hhh
  let accDiag : ABNOut (2 ^ D) → ℝ := fun y =>
    if 40 * (Finset.univ.filter fun b : Fin (ftConcatR D L) =>
        y (ftConcatAccWire hqD b) = 0).card < 39 * ftConcatR D L
    then 1 else 0
  let rejDiag : ABNOut (2 ^ D) → ℝ := fun y =>
    (1 / ((ftConcatR D L : ℕ) : ℝ)) *
      ∑ b : Fin (ftConcatR D L), if y (ftConcatAccWire hqD b) = 0 then (1 : ℝ) else 0
  have heff_re : (hsInner (ftConcatAcceptEffect hqD) (abnOutputState hΨ).mat).re =
      ∑ x : ABNSystem (2 ^ D) D, accDiag x.2 * ‖Ψ x‖ ^ 2 := by
    rw [hsInner_abnOutputState_of_conjTranspose_eq (conjTranspose_ftConcatAcceptEffect hqD) hΨ,
      Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold ftConcatAcceptEffect
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hc : (if 40 * (Finset.univ.filter fun b₀ => y (ftConcatAccWire hqD b₀) = 0).card <
        39 * ftConcatR D L then (1 : ℂ) else 0) = ((accDiag y : ℝ) : ℂ) := by
      dsimp [accDiag]; split_ifs <;> simp
    rw [hc]
    have hmul : star (Ψ (b, y)) * (((accDiag y : ℝ) : ℂ) * Ψ (b, y)) =
        ((accDiag y : ℝ) : ℂ) * (star (Ψ (b, y)) * Ψ (b, y)) := by ring
    rw [hmul, complex_star_mul_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrej_eq : expVal (abnHOutSingleBit (ftConcatAccWire hqD)) Ψ =
      ∑ x : ABNSystem (2 ^ D) D, rejDiag x.2 * ‖Ψ x‖ ^ 2 := by
    have hmat : (abnHOutSingleBit (ftConcatAccWire hqD) : ABNMat (2 ^ D) D) =
        Matrix.diagonal (fun x : ABNSystem (2 ^ D) D => ((rejDiag x.2 : ℝ) : ℂ)) := by
      unfold abnHOutSingleBit; congr 1; funext x; dsimp [rejDiag]; push_cast
      congr 1; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hmat, expVal_diagonal_eq]
  have hR_pos : (0 : ℝ) < ((ftConcatR D L : ℕ) : ℝ) := by
    unfold ftConcatR; positivity
  have hpt : ∀ y : ABNOut (2 ^ D), 1 - (40 / 39 : ℝ) * rejDiag y ≤ accDiag y := by
    intro y
    have hcard_eq : (∑ b : Fin (ftConcatR D L),
        if y (ftConcatAccWire hqD b) = 0 then (1 : ℝ) else 0) =
        (((Finset.univ.filter fun b => y (ftConcatAccWire hqD b) = 0).card : ℕ) : ℝ) := by
      rw [← Finset.sum_filter]; simp
    have hnn : 0 ≤ rejDiag y := by
      dsimp [rejDiag]; rw [hcard_eq]; positivity
    dsimp [accDiag]
    split_ifs with hlt
    · linarith
    · have hge : (39 : ℝ) * ((ftConcatR D L : ℕ) : ℝ) ≤
          40 * (((Finset.univ.filter fun b => y (ftConcatAccWire hqD b) = 0).card : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_of_not_lt hlt)
      have hrej_ge : (39 / 40 : ℝ) ≤ rejDiag y := by
        dsimp [rejDiag]; rw [hcard_eq, one_div_mul_eq_div,
          div_le_div_iff₀ (by norm_num : (0 : ℝ) < 40) hR_pos]
        linarith
      linarith
  have hsum_ge : 1 - (40 / 39 : ℝ) * expVal (abnHOutSingleBit (ftConcatAccWire hqD)) Ψ ≤
      (hsInner (ftConcatAcceptEffect hqD) (abnOutputState hΨ).mat).re := by
    rw [heff_re, hrej_eq]
    have h1 : (1 : ℝ) = ∑ x : ABNSystem (2 ^ D) D, 1 * ‖Ψ x‖ ^ 2 := by
      simp_rw [one_mul]; exact hΨ.symm
    calc
      1 - (40 / 39 : ℝ) * ∑ x : ABNSystem (2 ^ D) D, rejDiag x.2 * ‖Ψ x‖ ^ 2
        = (∑ x : ABNSystem (2 ^ D) D, 1 * ‖Ψ x‖ ^ 2) -
            ∑ x : ABNSystem (2 ^ D) D, ((40 / 39 : ℝ) * rejDiag x.2) * ‖Ψ x‖ ^ 2 := by
              rw [← h1, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : ABNSystem (2 ^ D) D, (1 - (40 / 39 : ℝ) * rejDiag x.2) * ‖Ψ x‖ ^ 2 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x : ABNSystem (2 ^ D) D, accDiag x.2 * ‖Ψ x‖ ^ 2 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hpt x.2) (sq_nonneg _)
  linarith

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
