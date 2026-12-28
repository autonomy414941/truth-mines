module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fintype.Pi
public import TruthMines.Results.PerfectCompletenessQPCP.SelectSemantics

/-!
# Single-Round Witness-Preserving Kraus Operators and Amplified Rejection Channel Bounds

Formalizes the local Stinespring Jordan-reflection branch operators (`locRoundBranchOp`), their
`M`-qubit Kraus lifts (`roundKrausOp`), and the single-round witness-survival CP map
(`singleRoundPassMap`), establishing:
1. Kraus completeness (`sum_roundKrausOp_conjTranspose_mul = 1`);
2. Exact fixed-point witness restoration on `c = 1` states (`roundKrausOp_honest_eigvec`);
3. Pointwise single-round rejection lower bound (under `ValidDistinctQueries V` and `1 ≤ T`)
   `(V.rejectProb ρ - (8 * 2^q * M^q) / T) / (27 * 2^q) ≤ 1 - (singleRoundPassMap V T ρ).trace.re`
   for **every** `M`-qubit density matrix `ρ`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. Local Stinespring Jordan-Reflection Space (`SimLocBasis`) -/

/-- Stinespring ancilla register `(simWS, simHist)` of a single verification round. -/
abbrev SimHistReg (q w L : ℕ) : Type :=
  AdaptiveWorkspace L w × (Fin q → QubitBasis L)

/-- Full active local basis `(simWS, simHist) × activePf` of a single verification round. -/
abbrev SimLocBasis (q w L : ℕ) : Type :=
  SimHistReg q w L × QubitBasis q

instance instDecidableEqSimHistReg (q w L : ℕ) : DecidableEq (SimHistReg q w L) :=
  @instDecidableEqProd (AdaptiveWorkspace L w) (Fin q → QubitBasis L)
    inferInstance Fintype.decidablePiFintype

instance instDecidableEqSimLocBasis (q w L : ℕ) : DecidableEq (SimLocBasis q w L) :=
  @instDecidableEqProd (SimHistReg q w L) (QubitBasis q) inferInstance inferInstance

/-- Initial all-zero Stinespring ancilla state `(initAdaptiveWorkspace L w, 0)`. -/
def initSimHist (q w L : ℕ) : SimHistReg q w L :=
  (initAdaptiveWorkspace L w, fun _ => zeroQubits L)

/-- Isometric embedding `|initSimHist⟩ ⊗ I_q : QubitBasis q → SimLocBasis q w L`. -/
def locInitEmbed (q w L : ℕ) : Matrix (SimLocBasis q w L) (QubitBasis q) ℂ :=
  workspaceInitEmbed (initSimHist q w L) q

/-- Initial ancilla subspace projector `|initSimHist⟩⟨initSimHist| ⊗ I_q`. -/
def locProjIn (q w L : ℕ) : Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ :=
  Matrix.diagonal fun p => if p.1 = initSimHist q w L then 1 else 0

/-- Path-`S` rejection subspace projector `Π_{hist = S ∧ out = false}` on `SimLocBasis q w L`. -/
def locProjRej {M q : ℕ} (w L : ℕ) (S : Fin q ↪ Fin M) :
    Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ :=
  Matrix.diagonal fun p => if p.1.2 = encodePathBits L S ∧ p.1.1.2.1 = false then 1 else 0

lemma locInitEmbed_conjTranspose_mul (q w L : ℕ) :
    (locInitEmbed q w L)ᴴ * locInitEmbed q w L = 1 := by
  ext u₁ u₂
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (initSimHist q w L)
    (fun bh _ hbh => Finset.sum_eq_zero fun u _ => by
      simp [locInitEmbed, workspaceInitEmbed, hbh])
    (by simp)]
  by_cases hu : u₁ = u₂
  · subst hu
    rw [Finset.sum_eq_single u₁
      (fun u _ hne => by simp [locInitEmbed, workspaceInitEmbed, hne])
      (by simp)]
    simp [locInitEmbed, workspaceInitEmbed]
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (hu hn)]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : u = u₁
    · subst h1; simp [locInitEmbed, workspaceInitEmbed, hu]
    · simp [locInitEmbed, workspaceInitEmbed, h1]

lemma locInitEmbed_mul_conjTranspose (q w L : ℕ) :
    locInitEmbed q w L * (locInitEmbed q w L)ᴴ = locProjIn q w L := by
  ext ⟨bh₁, u₁⟩ ⟨bh₂, u₂⟩
  rw [Matrix.mul_apply, locProjIn]
  by_cases hp : (bh₁, u₁) = (bh₂, u₂)
  · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    rw [Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single u₁
      (fun u _ hne => by simp [locInitEmbed, workspaceInitEmbed, hne.symm])
      (by simp)]
    by_cases hbh : bh₁ = initSimHist q w L <;> simp [locInitEmbed, workspaceInitEmbed, hbh]
  · rw [Matrix.diagonal_apply_ne _ hp]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : bh₁ = initSimHist q w L ∧ u₁ = u
    · rcases h1 with ⟨rfl, rfl⟩
      have hne2 : ¬ (bh₂ = initSimHist q w L ∧ u₂ = u₁) := fun h2 =>
        hp (Prod.ext h2.1.symm h2.2.symm)
      simp [locInitEmbed, workspaceInitEmbed, hne2]
    · simp [locInitEmbed, workspaceInitEmbed, h1]

lemma locProjIn_mul_locInitEmbed (q w L : ℕ) :
    locProjIn q w L * locInitEmbed q w L = locInitEmbed q w L := by
  rw [← locInitEmbed_mul_conjTranspose, Matrix.mul_assoc, locInitEmbed_conjTranspose_mul,
    Matrix.mul_one]

lemma locProjIn_idem (q w L : ℕ) :
    locProjIn q w L * locProjIn q w L = locProjIn q w L := by
  unfold locProjIn
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext p
  by_cases h : p.1 = initSimHist q w L <;> simp [h]

lemma locProjIn_herm (q w L : ℕ) : (locProjIn q w L).IsHermitian := by
  rw [Matrix.IsHermitian, locProjIn, Matrix.diagonal_conjTranspose]
  congr 1; funext p
  by_cases h : p.1 = initSimHist q w L <;> simp [h]

lemma locProjRej_idem {M q : ℕ} (w L : ℕ) (S : Fin q ↪ Fin M) :
    locProjRej w L S * locProjRej w L S = locProjRej w L S := by
  unfold locProjRej
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext p
  by_cases h : p.1.2 = encodePathBits L S ∧ p.1.1.2.1 = false <;> simp [h]

lemma locProjRej_herm {M q : ℕ} (w L : ℕ) (S : Fin q ↪ Fin M) :
    (locProjRej w L S).IsHermitian := by
  rw [Matrix.IsHermitian, locProjRej, Matrix.diagonal_conjTranspose]
  congr 1; funext p
  by_cases h : p.1.2 = encodePathBits L S ∧ p.1.1.2.1 = false <;> simp [h]

/-- Unitary operator induced on `SimLocBasis q w L` by the `ctrl = true` block of
`localCtrlPathSimCircuit q w L`. -/
def locPathSimU {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L) :
    Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ :=
  Matrix.of fun p₁ p₂ =>
    evalTemplateCircuit V (localCtrlPathSimCircuit q w L)
      (mkSimLocState true p₁.1.1 p₁.1.2 p₁.2)
      (mkSimLocState true p₂.1.1 p₂.1.2 p₂.2)

theorem locPathSimU_mem_unitaryGroup {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L) :
    locPathSimU V ∈ Matrix.unitaryGroup (SimLocBasis q w L) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  set U_full := evalTemplateCircuit V (localCtrlPathSimCircuit q w L)
  have hU_full : U_fullᴴ * U_full = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (evalTemplateCircuit_mem_unitaryGroup V (localCtrlPathSimCircuit q w L))
  have hctrl := stepControlledOnWire_localCtrlPathSim q w L
  ext ⟨⟨ws₁, P₁⟩, u₁⟩ ⟨⟨ws₂, P₂⟩, u₂⟩
  have hentry : (U_fullᴴ * U_full)
      (mkSimLocState true ws₁ P₁ u₁) (mkSimLocState true ws₂ P₂ u₂) =
      if (⟨⟨ws₁, P₁⟩, u₁⟩ : SimLocBasis q w L) = ⟨⟨ws₂, P₂⟩, u₂⟩ then 1 else 0 := by
    rw [hU_full, Matrix.one_apply]
    simp [mkSimLocState_inj, Prod.ext_iff, and_assoc]
  rw [Matrix.one_apply, ← hentry, Matrix.mul_apply, Matrix.mul_apply]
  conv_rhs =>
    rw [← Equiv.sum_comp (simLocAllEquiv q w L), Fintype.sum_prod_type, Fintype.sum_bool]
  have hfalse : (∑ x : AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q,
      U_fullᴴ (mkSimLocState true ws₁ P₁ u₁) (simLocAllEquiv q w L (false, x)) *
        U_full (simLocAllEquiv q w L (false, x)) (mkSimLocState true ws₂ P₂ u₂)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [simLocAllEquiv_apply]
    have hz : U_full (mkSimLocState false x.1 x.2.1 x.2.2) (mkSimLocState true ws₂ P₂ u₂) = 0 :=
      (evalTemplateCircuit_of_controlledOnWire V _ _ hctrl _ _).1 (fun h => Bool.false_ne_true h)
    rw [hz, mul_zero]
  rw [hfalse, add_zero]
  let eAssoc : SimLocBasis q w L ≃
      (AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q) :=
    { toFun := fun ⟨⟨ws, P⟩, u⟩ => (ws, (P, u))
      invFun := fun ⟨ws, P, u⟩ => ((ws, P), u)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  conv_rhs => rw [← Equiv.sum_comp eAssoc]
  refine Finset.sum_congr rfl fun ⟨⟨wsm, Pm⟩, um⟩ _ => ?_
  rfl

lemma locPathSimU_mul_locInitEmbed {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (ws : AdaptiveWorkspace L w) (P : Fin q → QubitBasis L) (u₁ u₂ : QubitBasis q) :
    (locPathSimU V * locInitEmbed q w L) ((ws, P), u₁) u₂ =
      (V.stage ⟨q, Nat.lt_succ_self q⟩ *
        rawLocalPrefixOp V q (le_refl q) P) (ws, u₁) u₂ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (initSimHist q w L)
    (fun bh _ hbh => Finset.sum_eq_zero fun u _ => by
      simp [locInitEmbed, workspaceInitEmbed, hbh])
    (by simp)]
  rw [Finset.sum_eq_single u₂
    (fun u _ hu => by simp [locInitEmbed, workspaceInitEmbed, hu])
    (by simp)]
  simp only [locInitEmbed, workspaceInitEmbed, Matrix.of_apply, and_self, ↓reduceIte, mul_one]
  change evalTemplateCircuit V (localCtrlPathSimCircuit q w L)
      (mkSimLocState true ws P u₁)
      (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u₂) = _
  rw [evalTemplateCircuit_localCtrlPathSimCircuit_true]
  simp

lemma locProjRej_mul_locPathSimU_mul_locInitEmbed_merge {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M)
    (ws : AdaptiveWorkspace L w) (P : Fin q → QubitBasis L)
    (u₁ u₂ : QubitBasis q) (v₁ v₂ : ComplWires S → Bool) :
    (if v₁ = v₂ then
      (locProjRej w L S * locPathSimU V * locInitEmbed q w L) ((ws, P), u₁) u₂
     else 0) =
      if P = encodePathBits L S then
        adaptiveOutcomeOp V S false (ws, mergeWires S u₁ v₁) (mergeWires S u₂ v₂)
      else 0 := by
  rw [Matrix.mul_assoc, locProjRej, Matrix.diagonal_mul, locPathSimU_mul_locInitEmbed,
    adaptiveOutcomeOp_eq_rawLocalPrefixOp_merge]
  by_cases hv : v₁ = v₂ <;> by_cases hP : P = encodePathBits L S <;>
    by_cases hout : ws.2.1 = false <;> simp [hv, hP, hout]

lemma locRawOutcomeGram_eq {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M)
    (u₁ u₂ : QubitBasis q) (v₁ v₂ : ComplWires S → Bool) :
    let B := locProjRej w L S * locPathSimU V * locInitEmbed q w L
    ((adaptiveOutcomeOp V S false)ᴴ * adaptiveOutcomeOp V S false)
        (mergeWires S u₁ v₁) (mergeWires S u₂ v₂) =
      if v₁ = v₂ then (Bᴴ * B) u₁ u₂ else 0 := by
  intro B
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hws : ∀ ws : AdaptiveWorkspace L w,
      (∑ x : QubitBasis M,
        (adaptiveOutcomeOp V S false)ᴴ (mergeWires S u₁ v₁) (ws, x) *
          adaptiveOutcomeOp V S false (ws, x) (mergeWires S u₂ v₂)) =
      if v₁ = v₂ then
        ∑ u₃ : QubitBasis q,
          star (B ((ws, encodePathBits L S), u₃) u₁) *
            B ((ws, encodePathBits L S), u₃) u₂
      else 0 := by
    intro ws
    rw [← Equiv.sum_comp (splitWiresEquiv S), Fintype.sum_prod_type]
    by_cases hv : v₁ = v₂
    · subst hv
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl)]
      refine Finset.sum_congr rfl fun u₃ _ => ?_
      rw [Finset.sum_eq_single v₁
        (fun v₃ _ hne => by
          have hsw : splitWiresEquiv S (u₃, v₃) = mergeWires S u₃ v₃ := rfl
          rw [hsw, Matrix.conjTranspose_apply, adaptiveOutcomeOp_eq_rawLocalPrefixOp_merge]
          simp [hne])
        (by simp)]
      have hsw : splitWiresEquiv S (u₃, v₁) = mergeWires S u₃ v₁ := rfl
      rw [hsw, Matrix.conjTranspose_apply]
      have hm1 := locProjRej_mul_locPathSimU_mul_locInitEmbed_merge V S ws
        (encodePathBits L S) u₃ u₁ v₁ v₁
      have hm2 := locProjRej_mul_locPathSimU_mul_locInitEmbed_merge V S ws
        (encodePathBits L S) u₃ u₂ v₁ v₁
      simp only [↓reduceIte] at hm1 hm2
      rw [← hm1, ← hm2]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hv hn)]
      refine Finset.sum_eq_zero fun u₃ _ => Finset.sum_eq_zero fun v₃ _ => ?_
      have hsw : splitWiresEquiv S (u₃, v₃) = mergeWires S u₃ v₃ := rfl
      rw [hsw, Matrix.conjTranspose_apply, adaptiveOutcomeOp_eq_rawLocalPrefixOp_merge,
        adaptiveOutcomeOp_eq_rawLocalPrefixOp_merge]
      by_cases h1 : v₃ = v₁
      · subst h1; simp [hv]
      · simp [h1]
  simp_rw [hws]
  by_cases hv : v₁ = v₂
  · subst hv
    simp only [↓reduceIte]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ws _ => ?_
    rw [Finset.sum_eq_single (encodePathBits L S)
      (fun P _ hP => Finset.sum_eq_zero fun u₃ _ => by
        have hm1 := locProjRej_mul_locPathSimU_mul_locInitEmbed_merge V S ws P u₃ u₁ v₁ v₁
        simp only [↓reduceIte, hP] at hm1
        rw [Matrix.conjTranspose_apply]
        dsimp only [B]
        rw [hm1]
        simp)
      (by simp)]
    rfl
  · simp [hv]

/-- Local Jordan reflection step on `SimLocBasis q w L` for path `S`. -/
def locJordanStep {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) :
    Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ :=
  jordanStep (locProjIn q w L) (locProjRej w L S) (locPathSimU V)

private lemma proj_compl_idem {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℂ) (hidem : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hidem, sub_self, sub_zero]

private lemma proj_compl_sum_sandwich {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (P : Matrix α α ℂ) (M₀ : Matrix α β ℂ) :
    M₀ᴴ * (1 - P) * M₀ + M₀ᴴ * P * M₀ = M₀ᴴ * M₀ := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, sub_add_cancel]

private lemma jordanStep_mem_unitaryGroup_aux {α : Type*} [Fintype α] [DecidableEq α]
    (P_in P_rej U : Matrix α α ℂ)
    (hin_idem : P_in * P_in = P_in) (hin_herm : P_in.IsHermitian)
    (hrej_idem : P_rej * P_rej = P_rej) (hrej_herm : P_rej.IsHermitian)
    (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    jordanStep P_in P_rej U ∈ Matrix.unitaryGroup α ℂ := by
  have hrefl_pos : ∀ (P : Matrix α α ℂ), P * P = P → P.IsHermitian →
      ((2 : ℂ) • P - 1) ∈ Matrix.unitaryGroup α ℂ := by
    intro P hidem hherm
    have hsq : ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) = 1 := by
      rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hidem]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    have hh : ((2 : ℂ) • P - 1)ᴴ = (2 : ℂ) • P - 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hherm.eq, star_ofNat]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hh]
    exact hsq
  have hrefl_neg : ∀ (P : Matrix α α ℂ), P * P = P → P.IsHermitian →
      (1 - (2 : ℂ) • P) ∈ Matrix.unitaryGroup α ℂ := by
    intro P hidem hherm
    have hsq : (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • P) = 1 := by
      rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hidem]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    have hh : (1 - (2 : ℂ) • P)ᴴ = 1 - (2 : ℂ) • P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hherm.eq, star_ofNat]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hh]
    exact hsq
  have hU_inv : Uᴴ ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  unfold jordanStep
  exact mul_mem (mul_mem (mul_mem (hrefl_pos P_in hin_idem hin_herm) hU_inv)
    (hrefl_neg P_rej hrej_idem hrej_herm)) hU

lemma locJordanStep_mem_unitaryGroup {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) :
    locJordanStep V S ∈ Matrix.unitaryGroup (SimLocBasis q w L) ℂ :=
  jordanStep_mem_unitaryGroup_aux _ _ _
    (locProjIn_idem q w L) (locProjIn_herm q w L)
    (locProjRej_idem w L S) (locProjRej_herm w L S)
    (locPathSimU_mem_unitaryGroup V)

/-- Single-round local branch operator (`flag = false` pass, `flag = true` reject) with witness
restoration `(locPathSimU V)ᴴ` included. -/
def locRoundBranchOp {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (K : ℕ) (flag : Bool) :
    Matrix (SimLocBasis q w L) (QubitBasis q) ℂ :=
  let E := if flag then locProjRej w L S else (1 - locProjRej w L S)
  (locPathSimU V)ᴴ * E * locPathSimU V * ((locJordanStep V S) ^ K) * locInitEmbed q w L

lemma locRoundBranchOp_isometry {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (K : ℕ) :
    (locRoundBranchOp V S K false)ᴴ * locRoundBranchOp V S K false +
      (locRoundBranchOp V S K true)ᴴ * locRoundBranchOp V S K true = 1 := by
  have hU1 : (locPathSimU V)ᴴ * locPathSimU V = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (locPathSimU_mem_unitaryGroup V)
  have hU2 : locPathSimU V * (locPathSimU V)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp (locPathSimU_mem_unitaryGroup V))
  have hWK : ((locJordanStep V S) ^ K)ᴴ * ((locJordanStep V S) ^ K) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (pow_mem (locJordanStep_mem_unitaryGroup V S) K)
  set P := locProjRej w L S
  have hPh : Pᴴ = P := (locProjRej_herm w L S).eq
  have hPi : P * P = P := locProjRej_idem w L S
  have h1Ph : (1 - P)ᴴ = 1 - P := by simp [Matrix.conjTranspose_sub, hPh]
  have h1Pi : (1 - P) * (1 - P) = 1 - P := proj_compl_idem P hPi
  set M₀ := locPathSimU V * ((locJordanStep V S) ^ K) * locInitEmbed q w L
  have hf : (locRoundBranchOp V S K false)ᴴ * locRoundBranchOp V S K false =
      M₀ᴴ * (1 - P) * M₀ := by
    have heq : locRoundBranchOp V S K false = (locPathSimU V)ᴴ * (1 - P) * M₀ := by
      unfold locRoundBranchOp; simp [P, M₀, Matrix.mul_assoc]
    rw [heq]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1Ph]
    calc
      M₀ᴴ * ((1 - P) * locPathSimU V) * ((locPathSimU V)ᴴ * (1 - P) * M₀)
          = M₀ᴴ * (1 - P) * (locPathSimU V * (locPathSimU V)ᴴ) * (1 - P) * M₀ := by
              simp [Matrix.mul_assoc]
      _ = M₀ᴴ * ((1 - P) * (1 - P)) * M₀ := by rw [hU2]; simp [Matrix.mul_assoc]
      _ = M₀ᴴ * (1 - P) * M₀ := by rw [h1Pi]
  have ht : (locRoundBranchOp V S K true)ᴴ * locRoundBranchOp V S K true =
      M₀ᴴ * P * M₀ := by
    have heq : locRoundBranchOp V S K true = (locPathSimU V)ᴴ * P * M₀ := by
      unfold locRoundBranchOp; simp [P, M₀, Matrix.mul_assoc]
    rw [heq]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh]
    calc
      M₀ᴴ * (P * locPathSimU V) * ((locPathSimU V)ᴴ * P * M₀)
          = M₀ᴴ * P * (locPathSimU V * (locPathSimU V)ᴴ) * P * M₀ := by simp [Matrix.mul_assoc]
      _ = M₀ᴴ * (P * P) * M₀ := by rw [hU2]; simp [Matrix.mul_assoc]
      _ = M₀ᴴ * P * M₀ := by rw [hPi]
  rw [hf, ht, proj_compl_sum_sandwich]
  dsimp [M₀]
  simp only [Matrix.conjTranspose_mul]
  calc
    (locInitEmbed q w L)ᴴ * (((locJordanStep V S) ^ K)ᴴ * (locPathSimU V)ᴴ) *
        (locPathSimU V * (locJordanStep V S) ^ K * locInitEmbed q w L)
        = (locInitEmbed q w L)ᴴ * ((locJordanStep V S) ^ K)ᴴ *
            ((locPathSimU V)ᴴ * locPathSimU V) * ((locJordanStep V S) ^ K) *
            locInitEmbed q w L := by simp [Matrix.mul_assoc]
    _ = (locInitEmbed q w L)ᴴ * (((locJordanStep V S) ^ K)ᴴ * ((locJordanStep V S) ^ K)) *
          locInitEmbed q w L := by rw [hU1]; simp [Matrix.mul_assoc]
    _ = (locInitEmbed q w L)ᴴ * locInitEmbed q w L := by rw [hWK, Matrix.mul_one]
    _ = 1 := locInitEmbed_conjTranspose_mul q w L

lemma locRoundBranchOp_true_gram {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (K : ℕ) :
    let A_amp := locProjRej w L S * locPathSimU V * ((locJordanStep V S) ^ K) * locProjIn q w L
    (locRoundBranchOp V S K true)ᴴ * locRoundBranchOp V S K true =
      (locInitEmbed q w L)ᴴ * (A_ampᴴ * A_amp) * locInitEmbed q w L := by
  intro A_amp
  have hU2 : locPathSimU V * (locPathSimU V)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (locPathSimU_mem_unitaryGroup V)
  have hA_in : A_amp * locInitEmbed q w L =
      locProjRej w L S * locPathSimU V * ((locJordanStep V S) ^ K) * locInitEmbed q w L := by
    dsimp [A_amp]
    rw [Matrix.mul_assoc _ (locProjIn q w L), locProjIn_mul_locInitEmbed]
  have hbr : locRoundBranchOp V S K true = (locPathSimU V)ᴴ * (A_amp * locInitEmbed q w L) := by
    unfold locRoundBranchOp
    simp only [↓reduceIte]
    rw [hA_in]; simp [Matrix.mul_assoc]
  rw [hbr]
  calc
    ((locPathSimU V)ᴴ * (A_amp * locInitEmbed q w L))ᴴ *
        ((locPathSimU V)ᴴ * (A_amp * locInitEmbed q w L))
        = (locInitEmbed q w L)ᴴ * A_ampᴴ * (locPathSimU V * (locPathSimU V)ᴴ) *
            A_amp * locInitEmbed q w L := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (locInitEmbed q w L)ᴴ * (A_ampᴴ * A_amp) * locInitEmbed q w L := by
            rw [hU2]; simp [Matrix.mul_assoc]

lemma locRoundBranchOp_honest {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (K : ℕ) (u_vec : QubitBasis q → ℂ)
    (hker : (locProjRej w L S * locPathSimU V * locInitEmbed q w L) *ᵥ u_vec = 0) :
    locRoundBranchOp V S K true *ᵥ u_vec = 0 ∧
    locRoundBranchOp V S K false *ᵥ u_vec = locInitEmbed q w L *ᵥ u_vec := by
  let v₀ := locInitEmbed q w L *ᵥ u_vec
  have hv_in : locProjIn q w L *ᵥ v₀ = v₀ := by
    dsimp [v₀]; rw [Matrix.mulVec_mulVec, locProjIn_mul_locInitEmbed]
  have hv_ker : (locProjRej w L S * locPathSimU V) *ᵥ v₀ = 0 := by
    dsimp [v₀]; rwa [Matrix.mulVec_mulVec]
  have hU1 : (locPathSimU V)ᴴ * locPathSimU V = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (locPathSimU_mem_unitaryGroup V)
  have hW_fix : ∀ k : ℕ, ((locJordanStep V S) ^ k) *ᵥ v₀ = v₀ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        unfold locJordanStep jordanStep
        have hrej0 : locProjRej w L S *ᵥ (locPathSimU V *ᵥ v₀) = 0 := by
          rw [Matrix.mulVec_mulVec]; exact hv_ker
        have h1 : (1 - (2 : ℂ) • locProjRej w L S) *ᵥ (locPathSimU V *ᵥ v₀) =
            locPathSimU V *ᵥ v₀ := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            hrej0, smul_zero, sub_zero]
        have h2 : (locPathSimU V)ᴴ *ᵥ (locPathSimU V *ᵥ v₀) = v₀ := by
          rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
        have h3 : ((2 : ℂ) • locProjIn q w L - 1) *ᵥ v₀ = v₀ := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv_in]
          ext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2, h3]
  have hWK : ((locJordanStep V S) ^ K * locInitEmbed q w L) *ᵥ u_vec = v₀ := by
    rw [← Matrix.mulVec_mulVec]; exact hW_fix K
  constructor
  · unfold locRoundBranchOp
    simp only [↓reduceIte]
    calc
      ((locPathSimU V)ᴴ * locProjRej w L S * locPathSimU V * (locJordanStep V S ^ K) *
          locInitEmbed q w L) *ᵥ u_vec
          = (locPathSimU V)ᴴ *ᵥ ((locProjRej w L S * locPathSimU V) *ᵥ
              (((locJordanStep V S ^ K) * locInitEmbed q w L) *ᵥ u_vec)) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (locPathSimU V)ᴴ *ᵥ ((locProjRej w L S * locPathSimU V) *ᵥ v₀) := by rw [hWK]
      _ = 0 := by rw [hv_ker, Matrix.mulVec_zero]
  · unfold locRoundBranchOp
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpass : ((1 - locProjRej w L S) * locPathSimU V) *ᵥ v₀ = locPathSimU V *ᵥ v₀ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, hv_ker, sub_zero]
    calc
      ((locPathSimU V)ᴴ * (1 - locProjRej w L S) * locPathSimU V * (locJordanStep V S ^ K) *
          locInitEmbed q w L) *ᵥ u_vec
          = (locPathSimU V)ᴴ *ᵥ (((1 - locProjRej w L S) * locPathSimU V) *ᵥ
              (((locJordanStep V S ^ K) * locInitEmbed q w L) *ᵥ u_vec)) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (locPathSimU V)ᴴ *ᵥ (((1 - locProjRej w L S) * locPathSimU V) *ᵥ v₀) := by rw [hWK]
      _ = (locPathSimU V)ᴴ *ᵥ (locPathSimU V *ᵥ v₀) := by rw [hpass]
      _ = v₀ := by rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]

/-! ## 2. `M`-Qubit Kraus Lifts (`roundKrausOp`) and Single-Round Survival Channel -/

/-- `M`-qubit Kraus operator for a single round with path `S`, iteration count `K`, final
Stinespring register outcome `bh : SimHistReg q w L`, and flag outcome `flag : Bool`. -/
def roundKrausOp {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (K : ℕ) (bh : SimHistReg q w L) (flag : Bool) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun x y =>
    let sx := (splitWiresEquiv S).symm x
    let sy := (splitWiresEquiv S).symm y
    if sx.2 = sy.2 then
      locRoundBranchOp V S K flag (bh, sx.1) sy.1
    else 0

lemma roundKrausOp_apply_merge {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (K : ℕ) (bh : SimHistReg q w L) (flag : Bool)
    (u₁ u₂ : QubitBasis q) (v₁ v₂ : ComplWires S → Bool) :
    roundKrausOp V S K bh flag (mergeWires S u₁ v₁) (mergeWires S u₂ v₂) =
      if v₁ = v₂ then locRoundBranchOp V S K flag (bh, u₁) u₂ else 0 := by
  unfold roundKrausOp
  rw [Matrix.of_apply]
  have hx : (splitWiresEquiv S).symm (mergeWires S u₁ v₁) = (u₁, v₁) :=
    (splitWiresEquiv S).left_inv (u₁, v₁)
  have hy : (splitWiresEquiv S).symm (mergeWires S u₂ v₂) = (u₂, v₂) :=
    (splitWiresEquiv S).left_inv (u₂, v₂)
  rw [hx, hy]

lemma sum_roundKrausOp_conjTranspose_mul_flag {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (K : ℕ) (flag : Bool)
    (u₁ u₂ : QubitBasis q) (v₁ v₂ : ComplWires S → Bool) :
    (∑ bh : SimHistReg q w L,
      (roundKrausOp V S K bh flag)ᴴ * roundKrausOp V S K bh flag)
      (mergeWires S u₁ v₁) (mergeWires S u₂ v₂) =
      if v₁ = v₂ then
        ((locRoundBranchOp V S K flag)ᴴ * locRoundBranchOp V S K flag) u₁ u₂
      else 0 := by
  rw [Matrix.sum_apply]
  have hbh : ∀ bh : SimHistReg q w L,
      ((roundKrausOp V S K bh flag)ᴴ * roundKrausOp V S K bh flag)
        (mergeWires S u₁ v₁) (mergeWires S u₂ v₂) =
      if v₁ = v₂ then
        ∑ u : QubitBasis q,
          star (locRoundBranchOp V S K flag (bh, u) u₁) *
            locRoundBranchOp V S K flag (bh, u) u₂
      else 0 := by
    intro bh
    rw [Matrix.mul_apply, ← Equiv.sum_comp (splitWiresEquiv S), Fintype.sum_prod_type]
    by_cases hv : v₁ = v₂
    · subst hv
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single v₁
        (fun v _ hne => by
          have hsw : splitWiresEquiv S (u, v) = mergeWires S u v := rfl
          rw [hsw, Matrix.conjTranspose_apply, roundKrausOp_apply_merge]
          simp [hne])
        (by simp)]
      have hsw : splitWiresEquiv S (u, v₁) = mergeWires S u v₁ := rfl
      rw [hsw, Matrix.conjTranspose_apply, roundKrausOp_apply_merge, roundKrausOp_apply_merge]
      simp
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hv hn)]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      have hsw : splitWiresEquiv S (u, v) = mergeWires S u v := rfl
      rw [hsw, Matrix.conjTranspose_apply, roundKrausOp_apply_merge, roundKrausOp_apply_merge]
      by_cases h1 : v = v₁
      · subst h1; simp [hv]
      · simp [h1]
  simp_rw [hbh]
  by_cases hv : v₁ = v₂
  · subst hv
    simp only [↓reduceIte]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  · simp [hv]

theorem sum_roundKrausOp_conjTranspose_mul {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (K : ℕ) :
    (∑ bh : SimHistReg q w L,
      (roundKrausOp V S K bh false)ᴴ * roundKrausOp V S K bh false) +
    (∑ bh : SimHistReg q w L,
      (roundKrausOp V S K bh true)ᴴ * roundKrausOp V S K bh true) = 1 := by
  ext x y
  rcases (splitWiresEquiv S).surjective x with ⟨⟨u₁, v₁⟩, rfl⟩
  rcases (splitWiresEquiv S).surjective y with ⟨⟨u₂, v₂⟩, rfl⟩
  rw [Matrix.add_apply, Matrix.one_apply]
  change (∑ bh : SimHistReg q w L,
      (roundKrausOp V S K bh false)ᴴ * roundKrausOp V S K bh false)
        (mergeWires S u₁ v₁) (mergeWires S u₂ v₂) +
    (∑ bh : SimHistReg q w L,
      (roundKrausOp V S K bh true)ᴴ * roundKrausOp V S K bh true)
        (mergeWires S u₁ v₁) (mergeWires S u₂ v₂) =
    if mergeWires S u₁ v₁ = mergeWires S u₂ v₂ then 1 else 0
  rw [sum_roundKrausOp_conjTranspose_mul_flag, sum_roundKrausOp_conjTranspose_mul_flag]
  by_cases hv : v₁ = v₂
  · subst hv
    simp only [mergeWires_inj, and_true, ↓reduceIte, ← Matrix.add_apply,
      locRoundBranchOp_isometry, Matrix.one_apply]
  · simp [mergeWires_inj, hv]

theorem roundKrausOp_honest_eigvec {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ)
    (hacc : V.acceptProb ξ = 1) (S : Fin q ↪ Fin M) (K : ℕ)
    (bh : SimHistReg q w L) (flag : Bool)
    (m : QubitBasis M) (hm : hξ.1.isHermitian.eigenvalues m ≠ 0) :
    let em := (hξ.1.isHermitian.eigenvectorBasis m).ofLp
    roundKrausOp V S K bh flag *ᵥ em =
      if bh = initSimHist q w L ∧ flag = false then em else 0 := by
  intro em
  have hadapt0 := adaptiveOutcomeOp_false_mulVec_eq_zero V hvalid hξ hacc S m hm
  have hker_v : ∀ v : ComplWires S → Bool,
      (locProjRej w L S * locPathSimU V * locInitEmbed q w L) *ᵥ
        (fun u => em (mergeWires S u v)) = 0 := by
    intro v
    ext ⟨⟨ws, P⟩, u₁⟩
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    by_cases hP : P = encodePathBits L S
    · subst hP
      have hpt : ∀ u₂ : QubitBasis q,
          (locProjRej w L S * locPathSimU V * locInitEmbed q w L)
            ((ws, encodePathBits L S), u₁) u₂ * em (mergeWires S u₂ v) =
          adaptiveOutcomeOp V S false (ws, mergeWires S u₁ v) (mergeWires S u₂ v) *
            em (mergeWires S u₂ v) := by
        intro u₂
        have hm_eq := locProjRej_mul_locPathSimU_mul_locInitEmbed_merge V S ws
          (encodePathBits L S) u₁ u₂ v v
        simp only [↓reduceIte] at hm_eq
        rw [hm_eq]
      simp_rw [hpt]
      have hfull := congrFun hadapt0 (ws, mergeWires S u₁ v)
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct,
        ← Equiv.sum_comp (splitWiresEquiv S), Fintype.sum_prod_type] at hfull
      rw [← hfull]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.sum_eq_single v
        (fun v₂ _ hvne => by
          have hsw : splitWiresEquiv S (u₂, v₂) = mergeWires S u₂ v₂ := rfl
          rw [hsw, adaptiveOutcomeOp_eq_rawLocalPrefixOp_merge]
          simp [hvne.symm])
        (by simp)]
      rfl
    · refine Finset.sum_eq_zero fun u₂ _ => ?_
      have hm_eq := locProjRej_mul_locPathSimU_mul_locInitEmbed_merge V S ws P u₁ u₂ v v
      simp only [↓reduceIte, hP] at hm_eq
      rw [hm_eq, zero_mul]
  ext x
  rcases (splitWiresEquiv S).surjective x with ⟨⟨u₁, v₁⟩, rfl⟩
  have hsw1 : splitWiresEquiv S (u₁, v₁) = mergeWires S u₁ v₁ := rfl
  rw [hsw1, Matrix.mulVec, dotProduct, ← Equiv.sum_comp (splitWiresEquiv S), Fintype.sum_prod_type]
  have hcollapse : ∀ u₂ : QubitBasis q,
      (∑ v₂ : ComplWires S → Bool,
        roundKrausOp V S K bh flag (mergeWires S u₁ v₁) (splitWiresEquiv S (u₂, v₂)) *
          em (splitWiresEquiv S (u₂, v₂))) =
      locRoundBranchOp V S K flag (bh, u₁) u₂ * em (mergeWires S u₂ v₁) := by
    intro u₂
    rw [Finset.sum_eq_single v₁
      (fun v₂ _ hne => by
        have hsw2 : splitWiresEquiv S (u₂, v₂) = mergeWires S u₂ v₂ := rfl
        rw [hsw2, roundKrausOp_apply_merge]
        simp [hne.symm])
      (by simp)]
    have hsw2 : splitWiresEquiv S (u₂, v₁) = mergeWires S u₂ v₁ := rfl
    rw [hsw2, roundKrausOp_apply_merge]
    simp
  simp_rw [hcollapse]
  change (locRoundBranchOp V S K flag *ᵥ (fun u => em (mergeWires S u v₁))) (bh, u₁) = _
  have hhon := locRoundBranchOp_honest V S K (fun u => em (mergeWires S u v₁)) (hker_v v₁)
  cases flag
  · rw [hhon.2]
    simp only [and_true, Matrix.mulVec, dotProduct, locInitEmbed, workspaceInitEmbed, Matrix.of_apply]
    by_cases hbh : bh = initSimHist q w L
    · subst hbh
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl)]
      rw [Finset.sum_eq_single u₁ (fun u₂ _ hne => by simp [hne.symm]) (by simp)]
      simp
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hbh hn), Pi.zero_apply]
      exact Finset.sum_eq_zero fun u₂ _ => by simp [hbh]
  · rw [hhon.1, Pi.zero_apply]
    simp

/-! ## 3. Single-Round Average Survival Map (`singleRoundPassMap`) and Soundness Contraction -/

/-- Single-round average witness survival CP map (`roundFlag = false` branch averaged over dummy
selection path `S ~ dummyPathProb V` and `T` dummy estimation trials `e`). -/
def singleRoundPassMap {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L) (T : ℕ)
    (σ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  ∑ S : Fin q ↪ Fin M,
    ∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
      (dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2 : ℝ) •
        ∑ bh : SimHistReg q w L,
          let N_hit := (Finset.univ.filter fun j : Fin T =>
            (decodeDummyWires (e j)).1 = encodePathBits L S).card
          let K := integerGroverSteps q T N_hit
          roundKrausOp V S K bh false * σ * (roundKrausOp V S K bh false)ᴴ

lemma singleRoundPassMap_real_smul {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L) (T : ℕ)
    (c : ℝ) (σ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    singleRoundPassMap V T (c • σ) = c • singleRoundPassMap V T σ := by
  ext x y
  unfold singleRoundPassMap
  simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Finset.mul_sum,
    Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun bh _ => ?_
  ring

private lemma finset_sum_psd_aux {ι α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem singleRoundPassMap_posSemidef {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (T : ℕ) {σ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hσ : σ.PosSemidef) :
    (singleRoundPassMap V T σ).PosSemidef := by
  unfold singleRoundPassMap
  refine finset_sum_psd_aux Finset.univ _ fun S _ => ?_
  refine finset_sum_psd_aux Finset.univ _ fun e _ => ?_
  have hw_nonneg : 0 ≤ dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2 :=
    mul_nonneg (dummyPathProb_nonneg V S) (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  refine (finset_sum_psd_aux Finset.univ _ fun bh _ => ?_).smul hw_nonneg
  simpa using hσ.conjTranspose_mul_mul_same (roundKrausOp V S _ bh false)ᴴ

private lemma trace_conj_kraus_eq {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (K : ℕ) (flag : Bool)
    (σ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    (∑ bh : SimHistReg q w L,
      roundKrausOp V S K bh flag * σ * (roundKrausOp V S K bh flag)ᴴ).trace =
    ((∑ bh : SimHistReg q w L,
      (roundKrausOp V S K bh flag)ᴴ * roundKrausOp V S K bh flag) * σ).trace := by
  rw [Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun bh _ => ?_
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

private lemma trace_mul_psd_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (B σ : Matrix α α ℂ) (hσ : σ.PosSemidef) :
    0 ≤ ((Bᴴ * B) * σ).trace.re := by
  have hpsd : (B * σ * Bᴴ).PosSemidef := by
    simpa using hσ.conjTranspose_mul_mul_same Bᴴ
  have h1 : ((Bᴴ * B) * σ).trace = (B * σ * Bᴴ).trace := by
    rw [Matrix.trace_mul_comm (B * σ) Bᴴ, Matrix.mul_assoc]
  rw [h1]
  let U : Matrix α α ℂ := (hpsd.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let d : α → ℂ := fun m => ((hpsd.isHermitian.eigenvalues m : ℝ) : ℂ)
  have hspec : B * σ * Bᴴ = U * Matrix.diagonal d * Uᴴ := hpsd.isHermitian.spectral_theorem
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hpsd.isHermitian.eigenvectorUnitary.2
  have htr : (B * σ * Bᴴ).trace = ∑ m : α, d m := by
    calc
      (B * σ * Bᴴ).trace = ((U * Matrix.diagonal d) * Uᴴ).trace := by rw [hspec]
      _ = (Uᴴ * (U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * Matrix.diagonal d).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal d).trace := by rw [hU_left, Matrix.one_mul]
      _ = ∑ m : α, d m := by simp [Matrix.trace]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun m _ => ?_
  simpa [d] using hpsd.eigenvalues_nonneg m

theorem singleRoundPassMap_trace_le {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V) (T : ℕ)
    {σ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hσ : σ.PosSemidef) :
    (singleRoundPassMap V T σ).trace.re ≤ σ.trace.re := by
  unfold singleRoundPassMap
  rw [Matrix.trace_sum, Complex.re_sum]
  have hbound : ∀ S : Fin q ↪ Fin M,
      (∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
        ((dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2 : ℝ) •
          ∑ bh : SimHistReg q w L,
            roundKrausOp V S
              (integerGroverSteps q T
                ((Finset.univ.filter fun j : Fin T =>
                  (decodeDummyWires (e j)).1 = encodePathBits L S).card))
              bh false * σ *
            (roundKrausOp V S
              (integerGroverSteps q T
                ((Finset.univ.filter fun j : Fin T =>
                  (decodeDummyWires (e j)).1 = encodePathBits L S).card))
              bh false)ᴴ)).trace.re ≤
      dummyPathProb V S * σ.trace.re := by
    intro S
    rw [Matrix.trace_sum, Complex.re_sum]
    have he_le : ∀ e : Fin T → QubitBasis (dummyTrialWidth q w L),
        let K := integerGroverSteps q T
          ((Finset.univ.filter fun j : Fin T =>
            (decodeDummyWires (e j)).1 = encodePathBits L S).card)
        (((dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2 : ℝ) •
          ∑ bh : SimHistReg q w L,
            roundKrausOp V S K bh false * σ * (roundKrausOp V S K bh false)ᴴ).trace).re ≤
        (dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) * σ.trace.re := by
      intro e K
      rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hw : 0 ≤ dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2 :=
        mul_nonneg (dummyPathProb_nonneg V S) (Finset.prod_nonneg fun _ _ => sq_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ hw
      rw [trace_conj_kraus_eq]
      have htot :
          (((∑ bh : SimHistReg q w L,
              (roundKrausOp V S K bh false)ᴴ * roundKrausOp V S K bh false) * σ).trace).re +
          (((∑ bh : SimHistReg q w L,
              (roundKrausOp V S K bh true)ᴴ * roundKrausOp V S K bh true) * σ).trace).re =
          σ.trace.re := by
        rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul,
          sum_roundKrausOp_conjTranspose_mul, Matrix.one_mul]
      have htrue_nn :
          0 ≤ (((∑ bh : SimHistReg q w L,
              (roundKrausOp V S K bh true)ᴴ * roundKrausOp V S K bh true) * σ).trace).re := by
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        exact Finset.sum_nonneg fun bh _ => trace_mul_psd_nonneg _ σ hσ
      linarith
    calc
      (∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
        (((dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2 : ℝ) •
          ∑ bh : SimHistReg q w L,
            roundKrausOp V S _ bh false * σ * (roundKrausOp V S _ bh false)ᴴ).trace).re)
          ≤ ∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
              (dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) * σ.trace.re :=
          Finset.sum_le_sum fun e _ => he_le e
      _ = dummyPathProb V S *
            (∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
              ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) * σ.trace.re := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = dummyPathProb V S * σ.trace.re := by
          rw [sum_dummyTrialAmp_pi_eq_one, mul_one]
  calc
    (∑ S : Fin q ↪ Fin M, _) ≤ ∑ S : Fin q ↪ Fin M, dummyPathProb V S * σ.trace.re :=
        Finset.sum_le_sum fun S _ => hbound S
    _ = (∑ S : Fin q ↪ Fin M, dummyPathProb V S) * σ.trace.re := (Finset.sum_mul _ _ _).symm
    _ = σ.trace.re := by rw [sum_dummyPathProb_eq_one V hvalid, one_mul]

private lemma trace_lift_gram_eq {M q : ℕ} (S : Fin q ↪ Fin M)
    (G_M : Matrix (QubitBasis M) (QubitBasis M) ℂ)
    (G_q : Matrix (QubitBasis q) (QubitBasis q) ℂ)
    (hG : ∀ (u₁ u₂ : QubitBasis q) (v₁ v₂ : ComplWires S → Bool),
      G_M (mergeWires S u₁ v₁) (mergeWires S u₂ v₂) = if v₁ = v₂ then G_q u₁ u₂ else 0)
    (σ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    (G_M * σ).trace =
      (G_q * Matrix.of (fun u₁ u₂ => ∑ v : ComplWires S → Bool,
        σ (mergeWires S u₁ v) (mergeWires S u₂ v))).trace := by
  rw [Matrix.trace, Matrix.trace, ← Equiv.sum_comp (splitWiresEquiv S), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  conv_rhs =>
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  have hsw1 : splitWiresEquiv S (u₁, v₁) = mergeWires S u₁ v₁ := rfl
  rw [hsw1, Matrix.diag_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (splitWiresEquiv S), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [Finset.sum_eq_single v₁
    (fun v₂ _ hne => by
      have hsw2 : splitWiresEquiv S (u₂, v₂) = mergeWires S u₂ v₂ := rfl
      rw [hsw2, hG]
      simp [hne.symm])
    (by simp)]
  have hsw2 : splitWiresEquiv S (u₂, v₁) = mergeWires S u₂ v₁ := rfl
  rw [hsw2, hG, ite_eq_left_iff.mpr fun hn => False.elim (hn rfl)]

private lemma locRayleigh_le_min_one_dummyPathProb {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M)
    (v : SimLocBasis q w L → ℂ) (hv : locProjIn q w L *ᵥ v = v) :
    let R := locProjIn q w L * (locPathSimU V)ᴴ * locProjRej w L S * locPathSimU V * locProjIn q w L
    (star v ⬝ᵥ (R *ᵥ v)).re ≤
      min 1 ((2 : ℝ) ^ q * dummyPathProb V S) * (star v ⬝ᵥ v).re := by
  intro R
  let u : QubitBasis q → ℂ := (locInitEmbed q w L)ᴴ *ᵥ v
  have hv_eq : locInitEmbed q w L *ᵥ u = v := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, locInitEmbed_mul_conjTranspose, hv]
  have hvv_eq : star v ⬝ᵥ v = star u ⬝ᵥ u := by
    rw [← hv_eq, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      locInitEmbed_conjTranspose_mul, Matrix.vecMul_one]
  have huu_nn : 0 ≤ (star u ⬝ᵥ u).re := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hmul : star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Pi.star_apply, hmul, Complex.ofReal_re]
    exact sq_nonneg _
  have hvv_nn : 0 ≤ (star v ⬝ᵥ v).re := by rw [hvv_eq]; exact huu_nn
  rw [min_mul_of_nonneg _ _ hvv_nn, le_min_iff]
  constructor
  · -- Bound `≤ 1 * (star v ⬝ᵥ v).re` from `locProjRej + (1 - locProjRej) = 1` and unitarity of `U`.
    have hU1 : (locPathSimU V)ᴴ * locPathSimU V = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (locPathSimU_mem_unitaryGroup V)
    let wv := locPathSimU V *ᵥ v
    have hwv_norm : star wv ⬝ᵥ wv = star v ⬝ᵥ v := by
      dsimp [wv]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU1, Matrix.vecMul_one]
    have hR_eq : star v ⬝ᵥ (R *ᵥ v) = star wv ⬝ᵥ (locProjRej w L S *ᵥ wv) := by
      dsimp [R, wv]
      have hp1 : (locProjIn q w L * (locPathSimU V)ᴴ * locProjRej w L S * locPathSimU V *
          locProjIn q w L) *ᵥ v =
          locProjIn q w L *ᵥ ((locPathSimU V)ᴴ *ᵥ (locProjRej w L S *ᵥ (locPathSimU V *ᵥ v))) := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv]
      rw [hp1, Matrix.dotProduct_mulVec, ← (locProjIn_herm q w L).eq, ← Matrix.star_mulVec, hv,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have hcomp_nn : 0 ≤ (star wv ⬝ᵥ ((1 - locProjRej w L S) *ᵥ wv)).re := by
      have h1_idem : (1 - locProjRej w L S)ᴴ * (1 - locProjRej w L S) = 1 - locProjRej w L S := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (locProjRej_herm w L S).eq]
        exact proj_compl_idem _ (locProjRej_idem w L S)
      rw [← h1_idem, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      set zv := (1 - locProjRej w L S) *ᵥ wv
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have hmul : star (zv i) * zv i = ((‖zv i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Pi.star_apply, hmul, Complex.ofReal_re]; exact sq_nonneg _
    have hsum_w : (star wv ⬝ᵥ (locProjRej w L S *ᵥ wv)).re +
        (star wv ⬝ᵥ ((1 - locProjRej w L S) *ᵥ wv)).re = (star v ⬝ᵥ v).re := by
      rw [← Complex.add_re, ← dotProduct_add, Matrix.sub_mulVec, Matrix.one_mulVec,
        add_sub_cancel, hwv_norm]
    rw [hR_eq, one_mul]
    linarith
  · -- Bound `≤ 2^q * dummyPathProb V S * (star v ⬝ᵥ v).re` via `pureDensityMatrix` on `QubitBasis M`.
    by_cases hu0 : (star u ⬝ᵥ u).re = 0
    · have hu_zero : u = 0 := by
        funext i
        have hsum : (∑ j : QubitBasis q, ‖u j‖ ^ 2) = 0 := by
          rw [← hu0, dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmul : star (u j) * u j = ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [Pi.star_apply, hmul, Complex.ofReal_re]
        have hi0 : ‖u i‖ ^ 2 = 0 :=
          le_antisymm
            ((Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)).trans
              (le_of_eq hsum))
            (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
      have hv_zero : v = 0 := by rw [← hv_eq, hu_zero, Matrix.mulVec_zero]
      simp [hv_zero]
    · have hu_pos : 0 < (star u ⬝ᵥ u).re := lt_of_le_of_ne huu_nn (Ne.symm hu0)
      let v₀ : ComplWires S → Bool := fun _ => false
      let c_inv : ℝ := 1 / Real.sqrt (star u ⬝ᵥ u).re
      let ψ : QubitBasis M → ℂ := fun x =>
        let sx := (splitWiresEquiv S).symm x
        if sx.2 = v₀ then (c_inv : ℂ) * u sx.1 else 0
      have hψ_merge : ∀ (u' : QubitBasis q) (v' : ComplWires S → Bool),
          ψ (mergeWires S u' v') = if v' = v₀ then (c_inv : ℂ) * u u' else 0 := by
        intro u' v'
        have hleft : (splitWiresEquiv S).symm (mergeWires S u' v') = (u', v') :=
          (splitWiresEquiv S).left_inv (u', v')
        dsimp only [ψ]
        rw [hleft]
      have hψ_dm : IsDensityMatrix (pureDensityMatrix ψ) := by
        refine ⟨?_, ?_⟩
        · let rowΨ : Matrix Unit (QubitBasis M) ℂ := Matrix.of fun _ a => star (ψ a)
          have hgram : pureDensityMatrix ψ = rowΨᴴ * rowΨ := by
            ext x y
            simp [pureDensityMatrix, rowΨ, Matrix.mul_apply]
          rw [hgram]
          exact Matrix.posSemidef_conjTranspose_mul_self rowΨ
        · rw [Matrix.trace, ← Equiv.sum_comp (splitWiresEquiv S), Fintype.sum_prod_type]
          conv_lhs => rw [Finset.sum_comm]
          rw [Finset.sum_eq_single v₀
            (fun v' _ hne => Finset.sum_eq_zero fun u' _ => by
              have hsw : splitWiresEquiv S (u', v') = mergeWires S u' v' := rfl
              rw [hsw, Matrix.diag_apply, pureDensityMatrix, Matrix.of_apply, hψ_merge]
              simp [hne])
            (by simp)]
          have hc_sq : c_inv ^ 2 * (star u ⬝ᵥ u).re = 1 := by
            dsimp [c_inv]
            rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hu_pos)]
            exact one_div_mul_cancel (ne_of_gt hu_pos)
          have hsum_u :
              (∑ u' : QubitBasis q,
                (pureDensityMatrix ψ).diag (splitWiresEquiv S (u', v₀))) =
              (((c_inv ^ 2 * (star u ⬝ᵥ u).re : ℝ) : ℂ)) := by
            have hu_re : (star u ⬝ᵥ u).re = ∑ u' : QubitBasis q, ‖u u'‖ ^ 2 := by
              rw [dotProduct, Complex.re_sum]
              refine Finset.sum_congr rfl fun u' _ => ?_
              have hmul : star (u u') * u u' = ((‖u u'‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              rw [Pi.star_apply, hmul, Complex.ofReal_re]
            rw [hu_re, Finset.mul_sum, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun u' _ => ?_
            have hsw : splitWiresEquiv S (u', v₀) = mergeWires S u' v₀ := rfl
            rw [hsw, Matrix.diag_apply, pureDensityMatrix, Matrix.of_apply, hψ_merge,
              ite_eq_left_iff.mpr fun hn => False.elim (hn rfl)]
            have hmul : ((c_inv : ℂ) * u u') * star ((c_inv : ℂ) * u u') =
                (((c_inv ^ 2 * ‖u u'‖ ^ 2 : ℝ) : ℂ)) := by
              rw [star_mul, Complex.star_def, Complex.conj_ofReal]
              calc
                (c_inv : ℂ) * u u' * ((starRingEnd ℂ) (u u') * (c_inv : ℂ))
                    = ((c_inv : ℂ) * (c_inv : ℂ)) * (u u' * (starRingEnd ℂ) (u u')) := by ring
                _ = (((c_inv ^ 2 : ℝ) : ℂ)) * (((‖u u'‖ ^ 2 : ℝ) : ℂ)) := by
                    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
                _ = (((c_inv ^ 2 * ‖u u'‖ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
            exact hmul
          rw [hsum_u, hc_sq, Complex.ofReal_one]
      have hbound_ψ := pathOutcomeProb_le_two_pow_mul_dummyPathProb V hψ_dm S
      -- Identify `V.pathOutcomeProb (pureDensityMatrix ψ) S false = c_inv^2 * (star v ⬝ᵥ (R *ᵥ v)).re`
      let B := locProjRej w L S * locPathSimU V * locInitEmbed q w L
      have hprob_eq :
          V.pathOutcomeProb (pureDensityMatrix ψ) S false =
            c_inv ^ 2 * (star v ⬝ᵥ (R *ᵥ v)).re := by
        unfold AdaptiveQPCPVerifier.pathOutcomeProb
        dsimp only
        rw [trace_lift_gram_eq S _ (Bᴴ * B) (locRawOutcomeGram_eq V S)]
        have hptr_ψ :
            Matrix.of (fun u₁ u₂ => ∑ v' : ComplWires S → Bool,
              pureDensityMatrix ψ (mergeWires S u₁ v') (mergeWires S u₂ v')) =
            ((c_inv ^ 2 : ℝ) : ℂ) • pureDensityMatrix u := by
          ext u₁ u₂
          rw [Matrix.of_apply, Finset.sum_eq_single v₀
            (fun v' _ hne => by simp [pureDensityMatrix, hψ_merge, hne])
            (by simp)]
          simp only [pureDensityMatrix, Matrix.smul_apply, Matrix.of_apply, hψ_merge, ↓reduceIte,
            smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
          push_cast; ring
        rw [hptr_ψ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        have htr_pure : ∀ G : Matrix (QubitBasis q) (QubitBasis q) ℂ,
            (G * pureDensityMatrix u).trace = star u ⬝ᵥ (G *ᵥ u) := by
          intro G
          rw [Matrix.trace, dotProduct]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
            Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          simp only [pureDensityMatrix, Matrix.of_apply]
          ring
        rw [htr_pure (Bᴴ * B)]
        have hB_R : star u ⬝ᵥ ((Bᴴ * B) *ᵥ u) = star v ⬝ᵥ (R *ᵥ v) := by
          rw [← hv_eq]
          dsimp [B, R]
          simp only [Matrix.conjTranspose_mul, (locProjRej_herm w L S).eq, Matrix.mul_assoc]
          have h1 : locProjIn q w L * locInitEmbed q w L = locInitEmbed q w L :=
            locProjIn_mul_locInitEmbed q w L
          have h2 : (locInitEmbed q w L)ᴴ * locProjIn q w L = (locInitEmbed q w L)ᴴ := by
            rw [← (locProjIn_herm q w L).eq, ← Matrix.conjTranspose_mul, h1]
          simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            Matrix.mulVec_mulVec]
          congr 2
          have hL : (locInitEmbed q w L)ᴴ * ((locPathSimU V)ᴴ * (locProjRej w L S *
              (locProjRej w L S * (locPathSimU V * locInitEmbed q w L)))) =
              (locInitEmbed q w L)ᴴ * (locPathSimU V)ᴴ * locProjRej w L S *
                locPathSimU V * locInitEmbed q w L := by
            calc
              (locInitEmbed q w L)ᴴ * ((locPathSimU V)ᴴ * (locProjRej w L S *
                  (locProjRej w L S * (locPathSimU V * locInitEmbed q w L))))
                  = (locInitEmbed q w L)ᴴ * (locPathSimU V)ᴴ *
                      (locProjRej w L S * locProjRej w L S) * locPathSimU V *
                      locInitEmbed q w L := by simp [Matrix.mul_assoc]
              _ = (locInitEmbed q w L)ᴴ * (locPathSimU V)ᴴ * locProjRej w L S *
                    locPathSimU V * locInitEmbed q w L := by rw [locProjRej_idem]
          have hR : (locInitEmbed q w L)ᴴ *
              (locProjIn q w L *
                ((locPathSimU V)ᴴ * (locProjRej w L S * (locPathSimU V * locProjIn q w L))) *
                locInitEmbed q w L) =
              (locInitEmbed q w L)ᴴ * (locPathSimU V)ᴴ * locProjRej w L S *
                locPathSimU V * locInitEmbed q w L := by
            calc
              (locInitEmbed q w L)ᴴ *
                  (locProjIn q w L *
                    ((locPathSimU V)ᴴ * (locProjRej w L S * (locPathSimU V * locProjIn q w L))) *
                    locInitEmbed q w L)
                  = ((locInitEmbed q w L)ᴴ * locProjIn q w L) * (locPathSimU V)ᴴ *
                      locProjRej w L S * locPathSimU V *
                      (locProjIn q w L * locInitEmbed q w L) := by simp [Matrix.mul_assoc]
              _ = (locInitEmbed q w L)ᴴ * (locPathSimU V)ᴴ * locProjRej w L S *
                    locPathSimU V * locInitEmbed q w L := by rw [h2, h1]
          rw [hL, hR]
        rw [hB_R]
      rw [hprob_eq] at hbound_ψ
      have hc_pos : 0 < c_inv ^ 2 := by
        dsimp [c_inv]
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hu_pos)]
        exact one_div_pos.mpr hu_pos
      have hc_inv_eq : c_inv ^ 2 * (star v ⬝ᵥ v).re = 1 := by
        rw [hvv_eq]
        dsimp [c_inv]
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hu_pos)]
        exact one_div_mul_cancel (ne_of_gt hu_pos)
      have hmul := mul_le_mul_of_nonneg_right hbound_ψ hvv_nn
      calc
        (star v ⬝ᵥ (R *ᵥ v)).re
            = (c_inv ^ 2 * (star v ⬝ᵥ v).re) * (star v ⬝ᵥ (R *ᵥ v)).re := by
                rw [hc_inv_eq, one_mul]
        _ = (c_inv ^ 2 * (star v ⬝ᵥ (R *ᵥ v)).re) * (star v ⬝ᵥ v).re := by ring
        _ ≤ (2 : ℝ) ^ q * dummyPathProb V S * (star v ⬝ᵥ v).re := hmul

/-- **Pointwise Single-Round Amplified Rejection Lower Bound**:
For every `1 ≤ T` and every `M`-qubit density matrix `ρ`, a single round of dummy path selection +
`T`-trial threshold-scheduled Jordan reflection rejects `ρ` with probability at least
`(V.rejectProb ρ - (8 * 2^q * M^q) / T) / (27 * 2^q)`. -/
theorem singleRoundPassMap_reject_lower {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    {T : ℕ} (hT : 1 ≤ T)
    {ρ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hρ : IsDensityMatrix ρ) :
    (V.rejectProb ρ - (8 * (2 : ℝ) ^ q * (M : ℝ) ^ q) / (T : ℝ)) / (27 * (2 : ℝ) ^ q) ≤
      1 - (singleRoundPassMap V T ρ).trace.re := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hT)
  let rejK (S : Fin q ↪ Fin M) (K : ℕ) : ℝ :=
    (((∑ bh : SimHistReg q w L,
      (roundKrausOp V S K bh true)ᴴ * roundKrausOp V S K bh true) * ρ).trace).re
  have hrejK_nonneg : ∀ S K, 0 ≤ rejK S K := by
    intro S K
    dsimp [rejK]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun bh _ => trace_mul_psd_nonneg _ ρ hρ.1
  have hpass_add_rej :
      (singleRoundPassMap V T ρ).trace.re +
        (∑ S : Fin q ↪ Fin M,
          dummyPathProb V S *
            ∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
              (∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) *
                rejK S (integerGroverSteps q T
                  ((Finset.univ.filter fun j : Fin T =>
                    (decodeDummyWires (e j)).1 = encodePathBits L S).card))) = 1 := by
    unfold singleRoundPassMap
    rw [Matrix.trace_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    have hS_eq : ∀ S : Fin q ↪ Fin M,
        (∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
          (dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2 : ℝ) •
            ∑ bh : SimHistReg q w L,
              roundKrausOp V S
                (integerGroverSteps q T
                  ((Finset.univ.filter fun j : Fin T =>
                    (decodeDummyWires (e j)).1 = encodePathBits L S).card))
                bh false * ρ *
              (roundKrausOp V S
                (integerGroverSteps q T
                  ((Finset.univ.filter fun j : Fin T =>
                    (decodeDummyWires (e j)).1 = encodePathBits L S).card))
                bh false)ᴴ).trace.re +
        dummyPathProb V S *
          (∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
            (∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) *
              rejK S (integerGroverSteps q T
                ((Finset.univ.filter fun j : Fin T =>
                  (decodeDummyWires (e j)).1 = encodePathBits L S).card))) =
        dummyPathProb V S := by
      intro S
      rw [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have he_eq : ∀ e : Fin T → QubitBasis (dummyTrialWidth q w L),
          let K := integerGroverSteps q T
            ((Finset.univ.filter fun j : Fin T =>
              (decodeDummyWires (e j)).1 = encodePathBits L S).card)
          (((dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2 : ℝ) •
            ∑ bh : SimHistReg q w L,
              roundKrausOp V S K bh false * ρ * (roundKrausOp V S K bh false)ᴴ).trace).re +
          dummyPathProb V S * ((∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) * rejK S K) =
          dummyPathProb V S * (∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) := by
        intro e K
        rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, trace_conj_kraus_eq]
        have htot :
            (((∑ bh : SimHistReg q w L,
                (roundKrausOp V S K bh false)ᴴ * roundKrausOp V S K bh false) * ρ).trace).re +
              rejK S K = 1 := by
          dsimp [rejK]
          rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul,
            sum_roundKrausOp_conjTranspose_mul, Matrix.one_mul, hρ.2, Complex.one_re]
        calc
          (dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) *
              (((∑ bh : SimHistReg q w L,
                  (roundKrausOp V S K bh false)ᴴ * roundKrausOp V S K bh false) * ρ).trace).re +
            dummyPathProb V S * ((∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) * rejK S K)
              = (dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) *
                  ((((∑ bh : SimHistReg q w L,
                      (roundKrausOp V S K bh false)ᴴ * roundKrausOp V S K bh false) * ρ).trace).re +
                    rejK S K) := by ring
          _ = dummyPathProb V S * (∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) := by
              rw [htot, mul_one]
      rw [Finset.sum_congr rfl fun e _ => he_eq e, ← Finset.mul_sum,
        sum_dummyTrialAmp_pi_eq_one, mul_one]
    rw [Finset.sum_congr rfl fun S _ => hS_eq S, sum_dummyPathProb_eq_one V hvalid]
  -- Pointwise Jordan bound on `rejK S (integerGroverSteps q T N)` for `N` in the Chebyshev window.
  have hrejK_jordan : ∀ (S : Fin q ↪ Fin M) (N : ℕ),
      8 / (T : ℝ) ≤ dummyPathProb V S →
      (T : ℝ) * dummyPathProb V S / 2 ≤ (N : ℝ) →
      (N : ℝ) ≤ 3 * (T : ℝ) * dummyPathProb V S / 2 →
      (2 / (27 * (2 : ℝ) ^ q * dummyPathProb V S)) * V.pathOutcomeProb ρ S false ≤
        rejK S (integerGroverSteps q T N) := by
    intro S N hQ_lo hN_lo hN_hi
    have hTQ : 8 ≤ (T : ℝ) * dummyPathProb V S := by
      have hm := mul_le_mul_of_nonneg_left hQ_lo (le_of_lt hT_pos)
      have hc : (T : ℝ) * (8 / (T : ℝ)) = 8 := mul_div_cancel₀ 8 (ne_of_gt hT_pos)
      linarith
    have hN_ge1 : 1 ≤ N := by
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by linarith
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast hN1
    let slice (v : ComplWires S → Bool) : Matrix (QubitBasis M) (QubitBasis q) ℂ :=
      Matrix.of fun x u => if x = mergeWires S u v then 1 else 0
    let ρ_q : Matrix (QubitBasis q) (QubitBasis q) ℂ :=
      ∑ v : ComplWires S → Bool, (slice v)ᴴ * ρ * (slice v)
    have hρ_q_apply : ∀ u₁ u₂ : QubitBasis q,
        ρ_q u₁ u₂ = ∑ v : ComplWires S → Bool, ρ (mergeWires S u₁ v) (mergeWires S u₂ v) := by
      intro u₁ u₂
      dsimp [ρ_q, slice]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single (mergeWires S u₂ v)
        (fun y _ hy => by simp [hy]) (by simp)]
      simp only [Matrix.of_apply, ↓reduceIte, mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single (mergeWires S u₁ v) (fun x _ hx => by simp [hx]) (by simp)]
      simp
    have hρ_q_eq_of : ρ_q = Matrix.of (fun u₁ u₂ => ∑ v : ComplWires S → Bool,
        ρ (mergeWires S u₁ v) (mergeWires S u₂ v)) := by
      ext u₁ u₂; rw [hρ_q_apply, Matrix.of_apply]
    have hρ_q_psd : ρ_q.PosSemidef :=
      finset_sum_psd_aux Finset.univ _ fun v _ => hρ.1.conjTranspose_mul_mul_same (slice v)
    let ρ_loc : Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ :=
      locInitEmbed q w L * ρ_q * (locInitEmbed q w L)ᴴ
    have hρ_loc_dm : IsDensityMatrix ρ_loc := by
      refine ⟨by simpa [ρ_loc] using hρ_q_psd.conjTranspose_mul_mul_same (locInitEmbed q w L)ᴴ, ?_⟩
      dsimp [ρ_loc]
      rw [Matrix.trace_mul_comm (locInitEmbed q w L * ρ_q), ← Matrix.mul_assoc,
        locInitEmbed_conjTranspose_mul, Matrix.one_mul, Matrix.trace]
      simp_rw [Matrix.diag_apply, hρ_q_apply]
      have hsum : (∑ u : QubitBasis q, ∑ v : ComplWires S → Bool,
          ρ (mergeWires S u v) (mergeWires S u v)) = ρ.trace := by
        rw [Matrix.trace, ← Equiv.sum_comp (splitWiresEquiv S), Fintype.sum_prod_type]
        rfl
      rw [hsum, hρ.2]
    have hρ_loc_in : locProjIn q w L * ρ_loc * locProjIn q w L = ρ_loc := by
      dsimp [ρ_loc]
      have h1 : locProjIn q w L * (locInitEmbed q w L * ρ_q * (locInitEmbed q w L)ᴴ) =
          locInitEmbed q w L * ρ_q * (locInitEmbed q w L)ᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, locProjIn_mul_locInitEmbed]
      rw [h1, Matrix.mul_assoc, ← (locProjIn_herm q w L).eq, ← Matrix.conjTranspose_mul,
        locProjIn_mul_locInitEmbed]
    let B := min 1 (((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ))
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hB_ge : min 1 ((2 : ℝ) ^ q * dummyPathProb V S) ≤ B := by
      dsimp [B]
      refine min_le_min_left 1 ?_
      rw [pow_succ, le_div_iff₀ hT_pos]
      nlinarith [hN_lo, h2q_pos]
    have h_norm : ∀ v : SimLocBasis q w L → ℂ, locProjIn q w L *ᵥ v = v →
        let R := locProjIn q w L * (locPathSimU V)ᴴ * locProjRej w L S * locPathSimU V *
          locProjIn q w L
        (star v ⬝ᵥ (R *ᵥ v)).re ≤ B * (star v ⬝ᵥ v).re := by
      intro v hv
      have h1 := locRayleigh_le_min_one_dummyPathProb V S v hv
      have hvv_nn : 0 ≤ (star v ⬝ᵥ v).re := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_nonneg fun i _ => ?_
        have hm : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Pi.star_apply, hm, Complex.ofReal_re]; exact sq_nonneg _
      exact h1.trans (mul_le_mul_of_nonneg_right hB_ge hvv_nn)
    have hamp := jordan_reflection_amplified_lower
      (locProjIn q w L) (locProjRej w L S) (locPathSimU V)
      (locProjIn_idem q w L) (locProjIn_herm q w L)
      (locProjRej_idem w L S) (locProjRej_herm w L S)
      (locPathSimU_mem_unitaryGroup V)
      hT hN_ge1 h_norm ρ_loc hρ_loc_dm hρ_loc_in
    dsimp only at hamp
    -- Match `A_raw` and `A_amp` traces on `ρ_loc` with `V.pathOutcomeProb ρ S false` and `rejK`.
    let A_raw := locProjRej w L S * locPathSimU V * locProjIn q w L
    have hraw_eq : (A_rawᴴ * A_raw * ρ_loc).trace.re = V.pathOutcomeProb ρ S false := by
      dsimp [ρ_loc]
      rw [← Matrix.mul_assoc (A_rawᴴ * A_raw) (locInitEmbed q w L * ρ_q) (locInitEmbed q w L)ᴴ,
        Matrix.trace_mul_comm (A_rawᴴ * A_raw * (locInitEmbed q w L * ρ_q))]
      have hcyc : ((locInitEmbed q w L)ᴴ * (A_rawᴴ * A_raw * (locInitEmbed q w L * ρ_q))).trace =
          (((A_raw * locInitEmbed q w L)ᴴ * (A_raw * locInitEmbed q w L)) * ρ_q).trace := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hcyc]
      have hA_in : A_raw * locInitEmbed q w L =
          locProjRej w L S * locPathSimU V * locInitEmbed q w L := by
        dsimp [A_raw]; rw [Matrix.mul_assoc _ (locProjIn q w L), locProjIn_mul_locInitEmbed]
      rw [hA_in, hρ_q_eq_of, ← trace_lift_gram_eq S _ _ (locRawOutcomeGram_eq V S) ρ]
      rfl
    let K := integerGroverSteps q T N
    let A_amp := locProjRej w L S * locPathSimU V * ((locJordanStep V S) ^ K) * locProjIn q w L
    have hamp_eq : (A_ampᴴ * A_amp * ρ_loc).trace.re = rejK S K := by
      dsimp [rejK, ρ_loc]
      rw [← Matrix.mul_assoc (A_ampᴴ * A_amp) (locInitEmbed q w L * ρ_q) (locInitEmbed q w L)ᴴ,
        Matrix.trace_mul_comm (A_ampᴴ * A_amp * (locInitEmbed q w L * ρ_q))]
      have hcyc : ((locInitEmbed q w L)ᴴ * (A_ampᴴ * A_amp * (locInitEmbed q w L * ρ_q))).trace =
          (((locInitEmbed q w L)ᴴ * (A_ampᴴ * A_amp) * locInitEmbed q w L) * ρ_q).trace := by
        simp [Matrix.mul_assoc]
      rw [hcyc, ← locRoundBranchOp_true_gram V S K, hρ_q_eq_of,
        ← trace_lift_gram_eq S _ _ (sum_roundKrausOp_conjTranspose_mul_flag V S K true) ρ]
    change (2 / (9 * B)) * (A_rawᴴ * A_raw * ρ_loc).trace.re ≤
        (A_ampᴴ * A_amp * ρ_loc).trace.re at hamp
    rw [hraw_eq, hamp_eq] at hamp
    -- Compare `2 / (27 * 2^q * Q) ≤ 2 / (9 * B)` using `0 < B ≤ 3 * 2^q * Q`.
    have hQ_pos : 0 < dummyPathProb V S := lt_of_lt_of_le (div_pos (by norm_num) hT_pos) hQ_lo
    have hB_pos : 0 < B := by
      dsimp [B]
      rw [lt_min_iff]
      refine ⟨by norm_num, div_pos (mul_pos (by positivity) (by exact_mod_cast hN_ge1)) hT_pos⟩
    have hB_le : B ≤ 3 * (2 : ℝ) ^ q * dummyPathProb V S := by
      calc
        B ≤ ((2 : ℝ) ^ (q + 1) * (N : ℝ)) / (T : ℝ) := min_le_right _ _
        _ ≤ 3 * (2 : ℝ) ^ q * dummyPathProb V S := by
            rw [pow_succ, div_le_iff₀ hT_pos]
            nlinarith [hN_hi]
    have hcoef_le : 2 / (27 * (2 : ℝ) ^ q * dummyPathProb V S) ≤ 2 / (9 * B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hB_le]
    have hp_nn : 0 ≤ V.pathOutcomeProb ρ S false := pathOutcomeProb_nonneg V hρ S false
    exact (mul_le_mul_of_nonneg_right hcoef_le hp_nn).trans hamp
  -- Combine heavy paths (`8 / T ≤ Q(S)`) via Chebyshev and bound light paths (`Q(S) < 8 / T`).
  have hS_heavy : ∀ S : Fin q ↪ Fin M,
      8 / (T : ℝ) ≤ dummyPathProb V S →
      V.pathOutcomeProb ρ S false / (27 * (2 : ℝ) ^ q) ≤
        dummyPathProb V S *
          ∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
            (∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) *
              rejK S (integerGroverSteps q T
                ((Finset.univ.filter fun j : Fin T =>
                  (decodeDummyWires (e j)).1 = encodePathBits L S).card)) := by
    intro S hQ_lo
    set Q := dummyPathProb V S
    have hQ_pos : 0 < Q := lt_of_lt_of_le (div_pos (by norm_num) hT_pos) hQ_lo
    have hQ1 : Q ≤ 1 := dummyPathProb_le_one V hvalid S
    rw [sum_dummyTrialAmp_binomial_filter V T S (fun N => rejK S (integerGroverSteps q T N))]
    have hcheb := chebyshev_binomial_window (T := T) (Q := Q) (τ := 8 / (T : ℝ))
      (div_pos (by norm_num) hT_pos) hQ_lo hQ1
      (by rw [div_mul_cancel₀ 8 (ne_of_gt hT_pos)])
    have hpt_b : ∀ b : Fin T → Bool,
        let N := (Finset.univ.filter fun j : Fin T => b j).card
        ((∏ j : Fin T, if b j then Q else (1 - Q)) *
          (if (T : ℝ) * Q / 2 ≤ (N : ℝ) ∧ (N : ℝ) ≤ 3 * (T : ℝ) * Q / 2 then (1 : ℝ) else 0)) *
          ((2 / (27 * (2 : ℝ) ^ q * Q)) * V.pathOutcomeProb ρ S false) ≤
        (∏ j : Fin T, if b j then Q else (1 - Q)) * rejK S (integerGroverSteps q T N) := by
      intro b N
      have hprob_b : 0 ≤ ∏ j : Fin T, if b j then Q else (1 - Q) := by
        refine Finset.prod_nonneg fun j _ => ?_
        cases b j
        · simp; linarith
        · simp; linarith
      by_cases hw : (T : ℝ) * Q / 2 ≤ (N : ℝ) ∧ (N : ℝ) ≤ 3 * (T : ℝ) * Q / 2
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hw), mul_one]
        exact mul_le_mul_of_nonneg_left (hrejK_jordan S N hQ_lo hw.1 hw.2) hprob_b
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hw hn), mul_zero, zero_mul]
        exact mul_nonneg hprob_b (hrejK_nonneg S _)
    have hsum_b := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpt_b b
    rw [← Finset.sum_mul] at hsum_b
    have hp_nn : 0 ≤ (2 / (27 * (2 : ℝ) ^ q * Q)) * V.pathOutcomeProb ρ S false :=
      mul_nonneg (by positivity) (pathOutcomeProb_nonneg V hρ S false)
    have hhalf_le := (mul_le_mul_of_nonneg_right hcheb hp_nn).trans hsum_b
    have hmulQ := mul_le_mul_of_nonneg_left hhalf_le (le_of_lt hQ_pos)
    have hcancel :
        Q * ((1 / 2 : ℝ) * ((2 / (27 * (2 : ℝ) ^ q * Q)) * V.pathOutcomeProb ρ S false)) =
          V.pathOutcomeProb ρ S false / (27 * (2 : ℝ) ^ q) := by
      have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
      have h2q_ne : ((2 : ℝ) ^ q) ≠ 0 := by positivity
      field_simp [hQ_ne, h2q_ne]
    linarith
  -- Sum over all `S : Fin q ↪ Fin M`, splitting heavy vs light!
  have hcard_le : (Fintype.card (Fin q ↪ Fin M) : ℝ) ≤ (M : ℝ) ^ q := by
    have hnat : Fintype.card (Fin q ↪ Fin M) ≤ M ^ q := by
      calc
        Fintype.card (Fin q ↪ Fin M)
            ≤ Fintype.card (Fin q → Fin M) :=
              Fintype.card_le_of_injective (fun f : Fin q ↪ Fin M => (f : Fin q → Fin M))
                DFunLike.coe_injective
        _ = M ^ q := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast hnat
  have hS_all : ∀ S : Fin q ↪ Fin M,
      (V.pathOutcomeProb ρ S false -
        (if dummyPathProb V S < 8 / (T : ℝ) then (8 * (2 : ℝ) ^ q) / (T : ℝ) else 0)) /
        (27 * (2 : ℝ) ^ q) ≤
      dummyPathProb V S *
        ∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
          (∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) *
            rejK S (integerGroverSteps q T
              ((Finset.univ.filter fun j : Fin T =>
                (decodeDummyWires (e j)).1 = encodePathBits L S).card)) := by
    intro S
    by_cases hlt : dummyPathProb V S < 8 / (T : ℝ)
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hlt)]
      have hlight : V.pathOutcomeProb ρ S false ≤ (8 * (2 : ℝ) ^ q) / (T : ℝ) := by
        have h1 := pathOutcomeProb_le_two_pow_mul_dummyPathProb V hρ S
        have h2 : (2 : ℝ) ^ q * dummyPathProb V S ≤ (2 : ℝ) ^ q * (8 / (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hlt) (by positivity)
        calc
          V.pathOutcomeProb ρ S false ≤ (2 : ℝ) ^ q * (8 / (T : ℝ)) := h1.trans h2
          _ = (8 * (2 : ℝ) ^ q) / (T : ℝ) := by ring
      have hneg : (V.pathOutcomeProb ρ S false - (8 * (2 : ℝ) ^ q) / (T : ℝ)) /
          (27 * (2 : ℝ) ^ q) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      refine hneg.trans (mul_nonneg (dummyPathProb_nonneg V S) ?_)
      exact Finset.sum_nonneg fun e _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) (hrejK_nonneg S _)
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hlt hn), sub_zero]
      exact hS_heavy S (not_lt.mp hlt)
  have hsum_all := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => hS_all S
  have hlight_sum :
      (∑ S : Fin q ↪ Fin M,
        if dummyPathProb V S < 8 / (T : ℝ) then (8 * (2 : ℝ) ^ q) / (T : ℝ) else 0) ≤
      (8 * (2 : ℝ) ^ q * (M : ℝ) ^ q) / (T : ℝ) := by
    calc
      (∑ S : Fin q ↪ Fin M,
        if dummyPathProb V S < 8 / (T : ℝ) then (8 * (2 : ℝ) ^ q) / (T : ℝ) else 0)
          ≤ ∑ _S : Fin q ↪ Fin M, (8 * (2 : ℝ) ^ q) / (T : ℝ) := by
            refine Finset.sum_le_sum fun S _ => ?_
            by_cases h : dummyPathProb V S < 8 / (T : ℝ)
            · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h)]
            · rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn)]; positivity
      _ = (Fintype.card (Fin q ↪ Fin M) : ℝ) * ((8 * (2 : ℝ) ^ q) / (T : ℝ)) := by
            simp [Finset.sum_const]
      _ ≤ (M : ℝ) ^ q * ((8 * (2 : ℝ) ^ q) / (T : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (8 * (2 : ℝ) ^ q * (M : ℝ) ^ q) / (T : ℝ) := by ring
  have hlhs_sum :
      (V.rejectProb ρ - (8 * (2 : ℝ) ^ q * (M : ℝ) ^ q) / (T : ℝ)) / (27 * (2 : ℝ) ^ q) ≤
      ∑ S : Fin q ↪ Fin M,
        (V.pathOutcomeProb ρ S false -
          (if dummyPathProb V S < 8 / (T : ℝ) then (8 * (2 : ℝ) ^ q) / (T : ℝ) else 0)) /
          (27 * (2 : ℝ) ^ q) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    have hrej_def : (∑ S : Fin q ↪ Fin M, V.pathOutcomeProb ρ S false) = V.rejectProb ρ := rfl
    rw [hrej_def]
    exact div_le_div_of_nonneg_right (by linarith [hlight_sum]) (by positivity)
  linarith [hlhs_sum.trans hsum_all, hpass_add_rej]

end TruthMines.Results.PerfectCompletenessQPCP
end
