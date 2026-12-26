/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TruthMines.Results.UnboundedAncillaMagicHamiltonians.PauliCliffordBasics

/-!
# Symplectic Darboux Frames, Stabilizer Computational-Basis Slices, and Exact Convex-Hull Ancilla-Saturation

Machine-checked structural Clifford/symplectic pillars for Claim 1 of
`TruthMines.Results.UnboundedAncillaMagicHamiltonians`:
1. `isotropic_frame_to_clifford`: maps any `u` pairwise-commuting, `𝔽₂`-symplectically independent
   signed `u`-qubit Pauli strings to `+ Z_0, ..., + Z_{u-1}` via `C ∈ Clif(u)`.
2. `darboux_pairs_to_clifford`: maps any `m₀ ≤ u` symplectic Darboux pairs of signed `u`-qubit Pauli
   strings to `(+ Z_a, + X_a)_{a < m₀}` via `C ∈ Clif(u)`.
3. `stabilizerVec_slice`: every nonzero computational-basis slice of an `(u + r)`-qubit stabilizer
   vector normalizes up to a global phase `e^{i γ}` to a `u`-qubit stabilizer vector.
4. `observable_xspan_rank_and_align` & `oneSandwichDiag_convex_saturation`: proves `m₀ ≤ u ≤ 2 m₀`
   (`A₀ = u - m₀ ≤ m₀`) by symplectic isotropy + Rank–Nullity over `𝔽₂` and decomposes every
   `ρ ∈ OneSandwichDiagStates m₀ A` (`A ∈ ℕ`) as an exact finite convex combination of states in
   `OneSandwichDiagStates m₀ A₀`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.UnboundedAncillaMagicHamiltonians

open Matrix
open scoped BigOperators ComplexOrder
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum

/-! ## 1. `𝔽₂` Vector-Space Dimension, Single-Site Paulis, and Elementary Transvection Cliffords -/

private instance instFactPrimeTwoLocal : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem zmod2_card_eq_two_pow_finrank {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  classical
  let B := Module.Basis.ofVectorSpace (ZMod 2) V
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) V) := Fintype.ofFinite _
  have hcard : Fintype.card V =
      Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod 2) V → ZMod 2) :=
    Fintype.card_congr B.equivFun.toEquiv
  rw [hcard, Fintype.card_fun, ZMod.card, Module.finrank_eq_card_basis B]

noncomputable def zmod2FinBasis (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] :
    Module.Basis (Fin (Module.finrank (ZMod 2) V)) (ZMod 2) V :=
  let B := Module.Basis.ofVectorSpace (ZMod 2) V
  letI : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) V) := Fintype.ofFinite _
  B.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis B).symm)

/-- Single-site Pauli index string placing `b : Fin 4` on wire `q : Fin M` and `0` (`I`) elsewhere. -/
def singleSitePauli (M : ℕ) [DecidableEq (Fin M)] (q : Fin M) (b : Fin 4) : Fin M → Fin 4 :=
  Function.update (fun _ : Fin M => (0 : Fin 4)) q b

theorem pauliXVec_singleSitePauli_three {M : ℕ} (q : Fin M) :
    pauliXVec (singleSitePauli M q 3) = 0 := by
  funext i
  unfold pauliXVec singleSitePauli
  by_cases hi : i = q <;> simp [hi, pauliSympPair]

theorem pauliZVec_singleSitePauli_three {M : ℕ} (q : Fin M) :
    pauliZVec (singleSitePauli M q 3) = Pi.single q 1 := by
  funext i
  unfold pauliZVec singleSitePauli
  by_cases hi : i = q
  · subst hi; simp [pauliSympPair]
  · simp [hi, pauliSympPair]

theorem pauliXVec_singleSitePauli_one {M : ℕ} (q : Fin M) :
    pauliXVec (singleSitePauli M q 1) = Pi.single q 1 := by
  funext i
  unfold pauliXVec singleSitePauli
  by_cases hi : i = q
  · subst hi; simp [pauliSympPair]
  · simp [hi, pauliSympPair]

theorem pauliZVec_singleSitePauli_one {M : ℕ} (q : Fin M) :
    pauliZVec (singleSitePauli M q 1) = 0 := by
  funext i
  unfold pauliZVec singleSitePauli
  by_cases hi : i = q <;> simp [hi, pauliSympPair]

theorem sympForm_singleSitePauli_three_left {M : ℕ} (q : Fin M) (p : Fin M → Fin 4) :
    sympForm (singleSitePauli M q 3) p = pauliXVec p q := by
  unfold sympForm singleSitePauli pauliXVec
  rw [Finset.sum_eq_single q]
  · simp only [Function.update_self]
    generalize p q = b
    fin_cases b <;> decide
  · intro i _ hi
    simp [Function.update_of_ne hi, pauliSympPair, sympForm1]
  · intro h; exact (h (Finset.mem_univ q)).elim

theorem sympForm_singleSitePauli_one_left {M : ℕ} (q : Fin M) (p : Fin M → Fin 4) :
    sympForm (singleSitePauli M q 1) p = pauliZVec p q := by
  unfold sympForm singleSitePauli pauliZVec
  rw [Finset.sum_eq_single q]
  · simp only [Function.update_self]
    generalize p q = b
    fin_cases b <;> decide
  · intro i _ hi
    simp [Function.update_of_ne hi, pauliSympPair, sympForm1]
  · intro h; exact (h (Finset.mem_univ q)).elim

theorem sympForm_comm_zmod2 {M : ℕ} (p q : Fin M → Fin 4) :
    sympForm p q = sympForm q p := by
  unfold sympForm
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize p i = a
  generalize q i = b
  fin_cases a <;> fin_cases b <;> decide

theorem conj_smul_pauliString {M : ℕ}
    (U : Matrix (QubitBasis M) (QubitBasis M) ℂ) (s : Bool) (p : Fin M → Fin 4) :
    U * ((if s then (-1 : ℂ) else 1) • pauliString p) * Uᴴ =
      (if s then (-1 : ℂ) else 1) • (U * pauliString p * Uᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem embedSingleH_conj_pauliString_explicit {M : ℕ} (q : Fin M) (p : Fin M → Fin 4) :
    embedSingleGate q singleQubitH * pauliString p * (embedSingleGate q singleQubitH)ᴴ =
      (if p q = 2 then (-1 : ℂ) else 1) •
        pauliString (Function.update p q
          (if p q = 0 then 0 else if p q = 1 then 3 else if p q = 2 then 2 else 1)) := by
  have h := embedSingleGate_conj_pauliString q singleQubitH p (decide (p q = 2))
    (if p q = 0 then 0 else if p q = 1 then 3 else if p q = 2 then 2 else 1) (by
      have hc2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
        have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
        have hC := congr_arg Complex.ofReal hR
        push_cast at hC ⊢; exact hC
      have hH_sym : singleQubitHᴴ = singleQubitH := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [singleQubitH, Matrix.conjTranspose_apply]
      rw [hH_sym]
      set H₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, -1]
      change (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) * pauliMatrix (p q) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) = _
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2]
      generalize p q = b
      fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [H₀, pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  simpa using h

theorem embedSingleS_conj_pauliString_explicit {M : ℕ} (q : Fin M) (p : Fin M → Fin 4) :
    embedSingleGate q singleQubitS * pauliString p * (embedSingleGate q singleQubitS)ᴴ =
      (if p q = 2 then (-1 : ℂ) else 1) •
        pauliString (Function.update p q
          (if p q = 0 then 0 else if p q = 1 then 2 else if p q = 2 then 1 else 3)) := by
  have h := embedSingleGate_conj_pauliString q singleQubitS p (decide (p q = 2))
    (if p q = 0 then 0 else if p q = 1 then 2 else if p q = 2 then 1 else 3) (by
      generalize p q = b
      fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [singleQubitS, pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, Complex.I_mul_I])
  simpa using h

theorem embedSingleGate_fixes_other_singleSite {M : ℕ}
    {q a : Fin M} (hqa : a ≠ q) (b : Fin 4)
    {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : u * uᴴ = 1) :
    embedSingleGate q u * pauliString (singleSitePauli M a b) * (embedSingleGate q u)ᴴ =
      pauliString (singleSitePauli M a b) := by
  have hpq : singleSitePauli M a b q = 0 := by
    simp [singleSitePauli, Function.update_of_ne hqa.symm]
  have h1 := embedSingleGate_conj_pauliString q u (singleSitePauli M a b) false 0 (by
    rw [hpq, pauliMatrix_zero, Matrix.mul_one, hu]; simp)
  have hupd : Function.update (singleSitePauli M a b) q 0 = singleSitePauli M a b :=
    Function.update_eq_self_iff.mpr hpq.symm
  simpa [hupd] using h1

theorem singleQubitH_mul_conjTranspose : singleQubitH * singleQubitHᴴ = 1 := by
  have hc2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    have hC := congr_arg Complex.ofReal hR
    push_cast at hC ⊢; exact hC
  have hH_sym : singleQubitHᴴ = singleQubitH := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [singleQubitH, Matrix.conjTranspose_apply]
  rw [hH_sym]
  set H₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, -1]
  change (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) * (((1 / Real.sqrt 2 : ℝ) : ℂ) • H₀) = 1
  rw [smul_mul_smul_comm, hc2]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [H₀, Matrix.mul_apply, Fin.sum_univ_two]

theorem singleQubitS_mul_conjTranspose : singleQubitS * singleQubitSᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [singleQubitS, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.I_mul_I]

theorem linearPermUnitary_fixes_singleSite_three {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) (a : Fin M)
    (hZ : dualInvZMod2 L (Pi.single a 1) = Pi.single a 1) :
    linearPermUnitary L * pauliString (singleSitePauli M a 3) * (linearPermUnitary L)ᴴ =
      pauliString (singleSitePauli M a 3) := by
  ext x y
  rw [linearPermUnitary_conj_apply, pauliString_entry_zmod2, pauliString_entry_zmod2]
  simp only [Equiv.apply_symm_apply, pauliXVec_singleSitePauli_three,
    pauliZVec_singleSitePauli_three, add_zero]
  have hprod : (∏ i : Fin M, if (0 : Fin M → ZMod 2) i = 1 ∧
      (Pi.single a 1 : Fin M → ZMod 2) i = 1 then Complex.I else 1) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have h0 : ((0 : ZMod 2) = 1) ↔ False := by decide
    simp [h0]
  rw [hprod]
  have hdot : (∑ i : Fin M, (Pi.single a 1 : Fin M → ZMod 2) i * L.symm (qubitEquivZMod2 M y) i) =
      ∑ i : Fin M, (Pi.single a 1 : Fin M → ZMod 2) i * qubitEquivZMod2 M y i := by
    rw [← dualInvZMod2_dot, hZ]
  rw [hdot]
  have hcond : (L.symm (qubitEquivZMod2 M x) = L.symm (qubitEquivZMod2 M y)) ↔
      (qubitEquivZMod2 M x = qubitEquivZMod2 M y) :=
    ⟨fun h => L.symm.injective h, fun h => congr_arg L.symm h⟩
  by_cases hc : qubitEquivZMod2 M x = qubitEquivZMod2 M y
  · simp [hc]
  · have hc' : ¬ (L.symm (qubitEquivZMod2 M x) = L.symm (qubitEquivZMod2 M y)) :=
      fun h => hc (hcond.mp h)
    simp [hc, hc']

theorem linearPermUnitary_fixes_singleSite_one {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) (a : Fin M)
    (hX : L (Pi.single a 1) = Pi.single a 1) :
    linearPermUnitary L * pauliString (singleSitePauli M a 1) * (linearPermUnitary L)ᴴ =
      pauliString (singleSitePauli M a 1) := by
  ext x y
  rw [linearPermUnitary_conj_apply, pauliString_entry_zmod2, pauliString_entry_zmod2]
  simp only [Equiv.apply_symm_apply, pauliXVec_singleSitePauli_one,
    pauliZVec_singleSitePauli_one]
  have hprod : (∏ i : Fin M, if (Pi.single a 1 : Fin M → ZMod 2) i = 1 ∧
      (0 : Fin M → ZMod 2) i = 1 then Complex.I else 1) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have h0 : ((0 : ZMod 2) = 1) ↔ False := by decide
    simp [h0]
  rw [hprod]
  have hzero : ∀ v : Fin M → ZMod 2,
      (if (∑ i : Fin M, (0 : Fin M → ZMod 2) i * v i) = 1 then (-1 : ℂ) else 1) = 1 := by
    intro v
    have hs : (∑ i : Fin M, (0 : Fin M → ZMod 2) i * v i) = 0 := by simp
    rw [hs]
    have h0 : ((0 : ZMod 2) = 1) ↔ False := by decide
    simp [h0]
  rw [hzero, hzero]
  have hcond : (L.symm (qubitEquivZMod2 M x) =
      L.symm (qubitEquivZMod2 M y) + (Pi.single a 1 : Fin M → ZMod 2)) ↔
      (qubitEquivZMod2 M x = qubitEquivZMod2 M y + (Pi.single a 1 : Fin M → ZMod 2)) := by
    constructor
    · intro h
      have h' := congr_arg L h
      simpa [map_add, hX] using h'
    · intro h
      have h' := congr_arg L.symm h
      have hXs : L.symm (Pi.single a 1) = Pi.single a 1 := by
        simpa using congr_arg L.symm hX.symm
      simpa [map_add, hXs] using h'
  by_cases hc : qubitEquivZMod2 M x = qubitEquivZMod2 M y + (Pi.single a 1 : Fin M → ZMod 2)
  · have hc' := hcond.mpr hc
    simp only [hc', ↓reduceIte]
    simp [hc]
  · have hc' : ¬ (L.symm (qubitEquivZMod2 M x) =
        L.symm (qubitEquivZMod2 M y) + (Pi.single a 1 : Fin M → ZMod 2)) :=
      fun h => hc (hcond.mp h)
    simp only [hc', ↓reduceIte]
    simp [hc]

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- Explicit `𝔽₂`-linear involution swapping coordinates `q₁` and `q₂`. -/
def zmod2SwapEquiv {M : ℕ} (q₁ q₂ : Fin M) :
    (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (_root_.Equiv.swap q₁ q₂)

theorem zmod2SwapEquiv_single_of_ne {M : ℕ} {q₁ q₂ a : Fin M}
    (h₁ : a ≠ q₁) (h₂ : a ≠ q₂) :
    zmod2SwapEquiv q₁ q₂ (Pi.single a 1) = Pi.single a 1 := by
  funext i
  change (Pi.single a 1 : Fin M → ZMod 2) (_root_.Equiv.swap q₁ q₂ i) =
    (Pi.single a 1 : Fin M → ZMod 2) i
  by_cases hi : i = a
  · subst hi; simp [_root_.Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · have hne : _root_.Equiv.swap q₁ q₂ i ≠ a := by
      intro hc
      have := congr_arg (_root_.Equiv.swap q₁ q₂) hc
      simp [_root_.Equiv.swap_apply_of_ne_of_ne h₁ h₂] at this
      exact hi this
    simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hne]

theorem dualInvZMod2_swapEquiv {M : ℕ} (q₁ q₂ : Fin M) (c : Fin M → ZMod 2) :
    dualInvZMod2 (zmod2SwapEquiv q₁ q₂) c = fun i => c (_root_.Equiv.swap q₁ q₂ i) := by
  funext i
  unfold dualInvZMod2 zmod2SwapEquiv
  rw [Finset.sum_eq_single (_root_.Equiv.swap q₁ q₂ i)]
  · have heq : LinearEquiv.symm (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (_root_.Equiv.swap q₁ q₂))
        (Pi.single i 1) (_root_.Equiv.swap q₁ q₂ i) = 1 := by
      change (Pi.single i 1 : Fin M → ZMod 2)
        (_root_.Equiv.swap q₁ q₂ (_root_.Equiv.swap q₁ q₂ i)) = 1
      simp
    rw [heq, mul_one]
  · intro j _ hj
    have heq : LinearEquiv.symm (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (_root_.Equiv.swap q₁ q₂))
        (Pi.single i 1) j = 0 := by
      change (Pi.single i 1 : Fin M → ZMod 2) (_root_.Equiv.swap q₁ q₂ j) = 0
      have hne : _root_.Equiv.swap q₁ q₂ j ≠ i := by
        intro hc
        apply hj
        have := congr_arg (_root_.Equiv.swap q₁ q₂) hc
        simpa using this
      exact Pi.single_eq_of_ne hne 1
    rw [heq, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Explicit `𝔽₂`-linear transvection involution `v ↦ update v q (∑ j, z j * v j)` when `z q = 1`,
whose dual inverse maps `z` to `Pi.single q 1` while fixing `Pi.single a 1` for all `a ≠ q`. -/
def zmod2TransvectionZ {M : ℕ} (q : Fin M) (z : Fin M → ZMod 2) (hzq : z q = 1) :
    (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2) :=
  let f : (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) :=
    { toFun := fun v => Function.update v q (∑ j : Fin M, z j * v j)
      map_add' := fun v₁ v₂ => by
        funext i
        by_cases hi : i = q
        · subst hi
          simp only [Function.update_self, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        · simp [Function.update_of_ne hi]
      map_smul' := fun c v => by
        funext i
        by_cases hi : i = q
        · subst hi
          simp only [Function.update_self, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · simp [Function.update_of_ne hi] }
  have hinv : ∀ v : Fin M → ZMod 2, f (f v) = v := fun v => by
    funext i
    dsimp [f]
    by_cases hi : i = q
    · subst hi
      rw [Function.update_self]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, hzq, one_mul,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzq, one_mul]
      have hrest : (∑ x ∈ Finset.univ.erase i, z x * Function.update v i (v i + ∑ x ∈ Finset.univ.erase i, z x * v x) x) =
          ∑ x ∈ Finset.univ.erase i, z x * v x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, add_assoc, zmod2_add_self, add_zero]
    · simp [Function.update_of_ne hi]
  LinearEquiv.ofLinearMap f f (LinearMap.ext hinv) (LinearMap.ext hinv)

theorem dualInvZMod2_transvectionZ_target {M : ℕ} (q : Fin M) (z : Fin M → ZMod 2)
    (hzq : z q = 1) :
    dualInvZMod2 (zmod2TransvectionZ q z hzq) z = Pi.single q 1 := by
  funext i
  unfold dualInvZMod2
  let e0 : Fin M → ZMod 2 := Pi.single i 1
  have hsymm : ∀ j : Fin M,
      (zmod2TransvectionZ q z hzq).symm e0 j =
        Function.update e0 q (z i) j := by
    intro j
    change Function.update e0 q (∑ k : Fin M, z k * e0 k) j = _
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [e0]
    · intro k _ hk; simp [e0, Pi.single_eq_of_ne hk]
    · intro h; exact (h (Finset.mem_univ i)).elim
  change (∑ j : Fin M, z j * (zmod2TransvectionZ q z hzq).symm e0 j) =
    (Pi.single q 1 : Fin M → ZMod 2) i
  simp_rw [hsymm]
  by_cases hi : i = q
  · subst hi
    have hupd : Function.update e0 i (z i) = e0 := by
      rw [hzq]; funext j
      by_cases hj : j = i
      · subst hj; simp [e0]
      · simp [Function.update_of_ne hj]
    rw [hupd, Finset.sum_eq_single i]
    · simp [e0, hzq]
    · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), Function.update_self, hzq, one_mul]
    have hi_mem : i ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase _ _ hi_mem, Function.update_of_ne hi]
    have he0i : e0 i = 1 := by simp [e0]
    rw [he0i, mul_one]
    have hzero : (∑ j ∈ (Finset.univ.erase q).erase i,
        z j * Function.update e0 q (z i) j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_i : j ≠ i := (Finset.mem_erase.mp hj).1
      have hj_q : j ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [Function.update_of_ne hj_q]
      have he0j : e0 j = 0 := by simp [e0, Pi.single_eq_of_ne hj_i]
      rw [he0j, mul_zero]
    rw [hzero, add_zero, zmod2_add_self, Pi.single_eq_of_ne hi]

theorem dualInvZMod2_transvectionZ_other {M : ℕ} {q a : Fin M} (haq : a ≠ q)
    (z : Fin M → ZMod 2) (hzq : z q = 1) :
    dualInvZMod2 (zmod2TransvectionZ q z hzq) (Pi.single a 1) = Pi.single a 1 := by
  funext i
  unfold dualInvZMod2
  let e0 : Fin M → ZMod 2 := Pi.single i 1
  let ea : Fin M → ZMod 2 := Pi.single a 1
  change (∑ j : Fin M, ea j * (zmod2TransvectionZ q z hzq).symm e0 j) = ea i
  rw [Finset.sum_eq_single a]
  · have hea : ea a = 1 := by simp [ea]
    rw [hea, one_mul]
    change Function.update e0 q _ a = ea i
    rw [Function.update_of_ne haq]
    by_cases hia : i = a
    · subst hia; simp [e0, ea]
    · simp [e0, ea, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne (Ne.symm hia)]
  · intro j _ hj; simp [ea, Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- Explicit `𝔽₂`-linear transvection involution mapping `x` (with `x q = 1`) to `Pi.single q 1`
while fixing `Pi.single a 1` (and its dual inverse) for all `a` with `x a = 0` (and dual inverse at
`q`). -/
def zmod2TransvectionX {M : ℕ} (q : Fin M) (x : Fin M → ZMod 2) (hxq : x q = 1) :
    (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2) :=
  let g : (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) :=
    { toFun := fun v i => if i = q then v q else v i + x i * v q
      map_add' := fun v₁ v₂ => by
        funext i
        by_cases hi : i = q
        · subst hi; simp
        · simp only [hi, ↓reduceIte, Pi.add_apply]; ring
      map_smul' := fun c v => by
        funext i
        by_cases hi : i = q
        · subst hi; simp
        · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hinv : ∀ v : Fin M → ZMod 2, g (g v) = v := fun v => by
    funext i
    dsimp [g]
    by_cases hi : i = q
    · subst hi; simp
    · simp only [hi, ↓reduceIte, add_assoc, zmod2_add_self, add_zero]
  LinearEquiv.ofLinearMap g g (LinearMap.ext hinv) (LinearMap.ext hinv)

theorem zmod2TransvectionX_target {M : ℕ} (q : Fin M) (x : Fin M → ZMod 2) (hxq : x q = 1) :
    zmod2TransvectionX q x hxq x = Pi.single q 1 := by
  funext i
  change (if i = q then x q else x i + x i * x q) = (Pi.single q 1 : Fin M → ZMod 2) i
  by_cases hi : i = q
  · subst hi; simp [hxq]
  · simp [hi, hxq, zmod2_add_self]

theorem zmod2TransvectionX_other {M : ℕ} {q a : Fin M} (haq : a ≠ q)
    (x : Fin M → ZMod 2) (hxq : x q = 1) :
    zmod2TransvectionX q x hxq (Pi.single a 1) = Pi.single a 1 := by
  funext i
  let ea : Fin M → ZMod 2 := Pi.single a 1
  change (if i = q then ea q else ea i + x i * ea q) = ea i
  have h0 : ea q = 0 := Pi.single_eq_of_ne haq.symm 1
  by_cases hi : i = q
  · subst hi; simp [h0]
  · simp [hi, h0]

theorem dualInvZMod2_transvectionX_fix {M : ℕ} (q a : Fin M)
    (x : Fin M → ZMod 2) (hxq : x q = 1) (ha : a = q ∨ x a = 0) :
    dualInvZMod2 (zmod2TransvectionX q x hxq) (Pi.single a 1) = Pi.single a 1 := by
  funext i
  unfold dualInvZMod2
  let e0 : Fin M → ZMod 2 := Pi.single i 1
  let ea : Fin M → ZMod 2 := Pi.single a 1
  change (∑ j : Fin M, ea j * (zmod2TransvectionX q x hxq).symm e0 j) = ea i
  rw [Finset.sum_eq_single a]
  · have hea : ea a = 1 := by simp [ea]
    rw [hea, one_mul]
    change (if a = q then e0 q else e0 a + x a * e0 q) = ea i
    rcases ha with rfl | hxa0
    · simp only [↓reduceIte]
      by_cases hia : i = a
      · subst hia; simp [e0, ea]
      · simp [e0, ea, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne (Ne.symm hia)]
    · by_cases haq : a = q
      · subst haq; rw [hxq] at hxa0; exact absurd hxa0 (by decide)
      · simp only [haq, ↓reduceIte, hxa0, zero_mul, add_zero]
        by_cases hia : i = a
        · subst hia; simp [e0, ea]
        · simp [e0, ea, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne (Ne.symm hia)]
  · intro j _ hj; simp [ea, Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ a)).elim

theorem zmod2TransvectionZ_other_of_zero {M : ℕ} {q a : Fin M} (haq : a ≠ q)
    (z : Fin M → ZMod 2) (hzq : z q = 1) (hza : z a = 0) :
    zmod2TransvectionZ q z hzq (Pi.single a 1) = Pi.single a 1 := by
  funext i
  let ea : Fin M → ZMod 2 := Pi.single a 1
  change Function.update ea q (∑ j : Fin M, z j * ea j) i = ea i
  have hsum : (∑ j : Fin M, z j * ea j) = 0 := by
    rw [Finset.sum_eq_single a]
    · simp [ea, hza]
    · intro j _ hj; simp [ea, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ a)).elim
  rw [hsum]
  by_cases hi : i = q
  · subst hi; simp [ea, Pi.single_eq_of_ne haq.symm]
  · simp [Function.update_of_ne hi]

/-! ## 2. Constructive Symplectic Frame Alignment (`isotropic_frame_to_clifford` & `darboux_pairs_to_clifford`) -/

private theorem eq_pauliIdx_of_pauliString_eq_smul {M : ℕ}
    {p q : Fin M → Fin 4} {c : ℂ}
    (h : pauliString p = c • pauliString q) : p = q := by
  by_contra hpq
  have htr := congr_arg (fun X => (X * pauliString p).trace) h
  rw [pauliString_sq, Matrix.trace_one, card_qubitBasis, Matrix.smul_mul, Matrix.trace_smul,
    pauliString_trace_mul] at htr
  simp only [Ne.symm hpq, ↓reduceIte, smul_zero] at htr
  have hne : ((2 ^ M : ℕ) : ℂ) ≠ 0 := by positivity
  exact hne htr

private theorem sympPair_pauliMulIdx (a b : Fin 4) :
    pauliSympPair (pauliMulIdx a b) = pauliSympPair a + pauliSympPair b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem clear_x_above_k {u : ℕ} (k : ℕ) (p : Fin u → Fin 4) :
    ∃ U : Matrix (QubitBasis u) (QubitBasis u) ℂ,
      IsCliffordUnitary u U ∧
      (∀ (a : Fin u), a.1 < k → ∀ (b : Fin 4),
        U * pauliString (singleSitePauli u a b) * Uᴴ = pauliString (singleSitePauli u a b)) ∧
      ∃ (s : Bool) (p' : Fin u → Fin 4),
        U * pauliString p * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString p' ∧
        (∀ i : Fin u, i.1 < k → p' i = p i) ∧
        (∀ i : Fin u, k ≤ i.1 → pauliXVec p' i = 0 ∧ (p i ≠ 0 → pauliZVec p' i = 1)) := by
  suffices hstep : ∀ m : ℕ, m ≤ u →
      ∃ U : Matrix (QubitBasis u) (QubitBasis u) ℂ,
        IsCliffordUnitary u U ∧
        (∀ (a : Fin u), a.1 < k → ∀ (b : Fin 4),
          U * pauliString (singleSitePauli u a b) * Uᴴ = pauliString (singleSitePauli u a b)) ∧
        ∃ (s : Bool) (p' : Fin u → Fin 4),
          U * pauliString p * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString p' ∧
          (∀ i : Fin u, i.1 < k → p' i = p i) ∧
          (∀ i : Fin u, k ≤ i.1 → i.1 < m →
            pauliXVec p' i = 0 ∧ (p i ≠ 0 → pauliZVec p' i = 1)) ∧
          (∀ i : Fin u, m ≤ i.1 → p' i = p i) by
    rcases hstep u le_rfl with ⟨U, hU, hfix, s, p', hconj, hlt, hmid, _⟩
    exact ⟨U, hU, hfix, s, p', hconj, hlt, fun i hki => hmid i hki i.2⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨1, isCliffordUnitary_one u, fun _ _ _ => by simp, false, p, by simp,
      fun _ _ => rfl, fun i _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ m ih =>
    intro hm
    rcases ih (Nat.le_of_succ_le hm) with ⟨U, hU, hfix, s, p', hconj, hlt, hmid, hge⟩
    by_cases hkm : k ≤ m
    · let q : Fin u := ⟨m, hm⟩
      have hpq : p' q = p q := hge q le_rfl
      by_cases h12 : p' q = 1 ∨ p' q = 2
      · rcases h12 with hp1 | hp2
        · let V := embedSingleGate q singleQubitH
          refine ⟨V * U, isCliffordUnitary_mul (isCliffordUnitary_embedSingleH q) hU, ?_,
            s, Function.update p' q 3, ?_, ?_, ?_, ?_⟩
          · intro a ha b
            have haq : a ≠ q := fun hc => by
              have := congr_arg Fin.val hc; dsimp [q] at this; omega
            calc (V * U) * pauliString (singleSitePauli u a b) * (V * U)ᴴ
                = V * (U * pauliString (singleSitePauli u a b) * Uᴴ) * Vᴴ := by
                    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = pauliString (singleSitePauli u a b) := by
                    rw [hfix a ha b]
                    exact embedSingleGate_fixes_other_singleSite haq b singleQubitH_mul_conjTranspose
          · calc (V * U) * pauliString p * (V * U)ᴴ
                = V * (U * pauliString p * Uᴴ) * Vᴴ := by
                    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = (if s then (-1 : ℂ) else 1) • (V * pauliString p' * Vᴴ) := by
                    rw [hconj, conj_smul_pauliString]
              _ = (if s then (-1 : ℂ) else 1) • pauliString (Function.update p' q 3) := by
                    rw [embedSingleH_conj_pauliString_explicit, hp1]
                    simp
          · intro i hi
            have hiq : i ≠ q := fun hc => by
              have := congr_arg Fin.val hc; dsimp [q] at this; omega
            rw [Function.update_of_ne hiq, hlt i hi]
          · intro i hki him
            by_cases hiq : i = q
            · subst hiq
              simp [pauliXVec, pauliZVec, pauliSympPair]
            · have him' : i.1 < m := by
                have hne : i.1 ≠ m := fun hc => hiq (Fin.ext hc)
                omega
              simp only [pauliXVec, pauliZVec, Function.update_of_ne hiq]
              exact hmid i hki him'
          · intro i him
            have hiq : i ≠ q := fun hc => by
              have := congr_arg Fin.val hc; dsimp [q] at this; omega
            rw [Function.update_of_ne hiq, hge i (by omega)]
        · let V₁ := embedSingleGate q singleQubitS
          let V₂ := embedSingleGate q singleQubitH
          let V := V₂ * V₁
          refine ⟨V * U, isCliffordUnitary_mul
            (isCliffordUnitary_mul (isCliffordUnitary_embedSingleH q)
              (isCliffordUnitary_embedSingleS q)) hU, ?_,
            !s, Function.update p' q 3, ?_, ?_, ?_, ?_⟩
          · intro a ha b
            have haq : a ≠ q := fun hc => by
              have := congr_arg Fin.val hc; dsimp [q] at this; omega
            calc (V * U) * pauliString (singleSitePauli u a b) * (V * U)ᴴ
                = V₂ * (V₁ * (U * pauliString (singleSitePauli u a b) * Uᴴ) * V₁ᴴ) * V₂ᴴ := by
                    dsimp [V]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
                    simp only [Matrix.mul_assoc]
              _ = pauliString (singleSitePauli u a b) := by
                    rw [hfix a ha b,
                      embedSingleGate_fixes_other_singleSite haq b singleQubitS_mul_conjTranspose,
                      embedSingleGate_fixes_other_singleSite haq b singleQubitH_mul_conjTranspose]
          · calc (V * U) * pauliString p * (V * U)ᴴ
                = V₂ * (V₁ * (U * pauliString p * Uᴴ) * V₁ᴴ) * V₂ᴴ := by
                    dsimp [V]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
                    simp only [Matrix.mul_assoc]
              _ = (if s then (-1 : ℂ) else 1) • (V₂ * (V₁ * pauliString p' * V₁ᴴ) * V₂ᴴ) := by
                    rw [hconj, conj_smul_pauliString, Matrix.mul_smul, Matrix.smul_mul]
              _ = (if !s then (-1 : ℂ) else 1) • pauliString (Function.update p' q 3) := by
                    dsimp [V₁, V₂]
                    rw [embedSingleS_conj_pauliString_explicit, hp2]
                    have h2_upd : (if (2 : Fin 4) = 0 then (0 : Fin 4) else
                        if (2 : Fin 4) = 1 then 2 else if (2 : Fin 4) = 2 then 1 else 3) = 1 := by
                      decide
                    have h2_sgn : (if (2 : Fin 4) = 2 then (-1 : ℂ) else 1) = -1 := by simp
                    rw [h2_upd, h2_sgn, Matrix.mul_smul, Matrix.smul_mul,
                      embedSingleH_conj_pauliString_explicit, Function.update_self]
                    have h1_upd : (if (1 : Fin 4) = 0 then (0 : Fin 4) else
                        if (1 : Fin 4) = 1 then 3 else if (1 : Fin 4) = 2 then 2 else 1) = 3 := by
                      decide
                    have h1_sgn : (if (1 : Fin 4) = 2 then (-1 : ℂ) else 1) = 1 := by simp
                    rw [h1_upd, h1_sgn, one_smul, Function.update_idem, smul_smul]
                    congr 1
                    cases s <;> norm_num
          · intro i hi
            have hiq : i ≠ q := fun hc => by
              have := congr_arg Fin.val hc; dsimp [q] at this; omega
            rw [Function.update_of_ne hiq, hlt i hi]
          · intro i hki him
            by_cases hiq : i = q
            · subst hiq
              simp [pauliXVec, pauliZVec, pauliSympPair]
            · have him' : i.1 < m := by
                have hne : i.1 ≠ m := fun hc => hiq (Fin.ext hc)
                omega
              simp only [pauliXVec, pauliZVec, Function.update_of_ne hiq]
              exact hmid i hki him'
          · intro i him
            have hiq : i ≠ q := fun hc => by
              have := congr_arg Fin.val hc; dsimp [q] at this; omega
            rw [Function.update_of_ne hiq, hge i (by omega)]
      · push Not at h12
        have h03 : p' q = 0 ∨ p' q = 3 := by
          rcases h12 with ⟨hne1, hne2⟩
          generalize p' q = b at hne1 hne2 ⊢
          fin_cases b
          · exact Or.inl rfl
          · exact (hne1 rfl).elim
          · exact (hne2 rfl).elim
          · exact Or.inr rfl
        refine ⟨U, hU, hfix, s, p', hconj, hlt, ?_, fun i hi => hge i (by omega)⟩
        intro i hki him
        by_cases hiq : i = q
        · subst hiq
          rcases h03 with h0 | h3
          · refine ⟨by simp [pauliXVec, h0, pauliSympPair], fun hpne => ?_⟩
            rw [← hpq] at hpne; exact (hpne h0).elim
          · exact ⟨by simp [pauliXVec, h3, pauliSympPair],
              fun _ => by simp [pauliZVec, h3, pauliSympPair]⟩
        · have him' : i.1 < m := by
            have hne : i.1 ≠ m := fun hc => hiq (Fin.ext hc)
            omega
          exact hmid i hki him'
    · refine ⟨U, hU, hfix, s, p', hconj, hlt, ?_, fun i hi => hge i (by omega)⟩
      intro i hki him
      omega

private theorem align_single_z_above_k {u k : ℕ} (hk : k < u)
    (s₀ : Bool) (p₀ : Fin u → Fin 4)
    (hx_lt : ∀ a : Fin u, a.1 < k → pauliXVec p₀ a = 0)
    (hi₀_ex : ∃ i₀ : Fin u, k ≤ i₀.1 ∧ p₀ i₀ ≠ 0) :
    ∃ U : Matrix (QubitBasis u) (QubitBasis u) ℂ,
      IsCliffordUnitary u U ∧
      (∀ a : Fin u, a.1 < k →
        U * pauliString (singleSitePauli u a 3) * Uᴴ = pauliString (singleSitePauli u a 3)) ∧
      ((∀ a : Fin u, a.1 < k → p₀ a = 0) →
        ∀ a : Fin u, a.1 < k →
          U * pauliString (singleSitePauli u a 1) * Uᴴ = pauliString (singleSitePauli u a 1)) ∧
      U * ((if s₀ then (-1 : ℂ) else 1) • pauliString p₀) * Uᴴ =
        pauliString (singleSitePauli u ⟨k, hk⟩ 3) := by
  rcases hi₀_ex with ⟨i₀, hki₀, hpi₀⟩
  rcases clear_x_above_k k p₀ with ⟨U₁, hU₁, hfix₁, s₁, p₁, hconj₁, hlt₁, hge₁⟩
  let qk : Fin u := ⟨k, hk⟩
  have hp₁_X : pauliXVec p₁ = 0 := by
    funext i
    by_cases hik : i.1 < k
    · simp [pauliXVec, hlt₁ i hik, show (pauliSympPair (p₀ i)).1 = 0 from hx_lt i hik]
    · exact (hge₁ i (by omega)).1
  have hp₁_Zi₀ : pauliZVec p₁ i₀ = 1 := (hge₁ i₀ hki₀).2 hpi₀
  -- Step B: swap `qk` and `i₀`
  let L_sw := zmod2SwapEquiv qk i₀
  let W₂ := linearPermUnitary L_sw
  rcases linearPermUnitary_conj_pauliString L_sw p₁ with ⟨s₂, hconj₂⟩
  set p₂ : Fin u → Fin 4 :=
    fun i => sympPairToPauli (L_sw (pauliXVec p₁) i, dualInvZMod2 L_sw (pauliZVec p₁) i)
  have hp₂_X : pauliXVec p₂ = 0 := by
    funext i
    simp [p₂, pauliXVec, sympPairToPauli_right_inv, hp₁_X]
  have hp₂_Zqk : pauliZVec p₂ qk = 1 := by
    simp only [p₂, L_sw, pauliZVec, sympPairToPauli_right_inv, dualInvZMod2_swapEquiv,
      _root_.Equiv.swap_apply_left]
    exact hp₁_Zi₀
  -- Step C: transvection `zmod2TransvectionZ qk (pauliZVec p₂) hp₂_Zqk`
  let L_tr := zmod2TransvectionZ qk (pauliZVec p₂) hp₂_Zqk
  let W₃ := linearPermUnitary L_tr
  rcases linearPermUnitary_conj_pauliString L_tr p₂ with ⟨s₃, hconj₃⟩
  set p₃ : Fin u → Fin 4 :=
    fun i => sympPairToPauli (L_tr (pauliXVec p₂) i, dualInvZMod2 L_tr (pauliZVec p₂) i)
  have hp₃_eq : p₃ = singleSitePauli u qk 3 := by
    funext i
    have hX : L_tr (pauliXVec p₂) i = 0 := by simp [hp₂_X]
    have hZ : dualInvZMod2 L_tr (pauliZVec p₂) i = (Pi.single qk 1 : Fin u → ZMod 2) i := by
      rw [dualInvZMod2_transvectionZ_target]
    dsimp [p₃]
    rw [hX, hZ]
    by_cases hi : i = qk
    · subst hi; simp [singleSitePauli, sympPairToPauli]
    · simp [singleSitePauli, Function.update_of_ne hi, Pi.single_eq_of_ne hi, sympPairToPauli]
  -- Step D: optional sign flip by `X_{qk}`
  set s_tot : Bool := xor s₀ (xor s₁ (xor s₂ s₃))
  let W₄ : Matrix (QubitBasis u) (QubitBasis u) ℂ :=
    if s_tot then pauliString (singleSitePauli u qk 1) else 1
  have hW₄_clif : IsCliffordUnitary u W₄ := by
    dsimp [W₄]; split_ifs
    · exact isCliffordUnitary_pauliString _
    · exact isCliffordUnitary_one u
  let U := W₄ * (W₃ * (W₂ * U₁))
  have hU_clif : IsCliffordUnitary u U :=
    isCliffordUnitary_mul hW₄_clif
      (isCliffordUnitary_mul (isCliffordUnitary_linearPermUnitary L_tr)
        (isCliffordUnitary_mul (isCliffordUnitary_linearPermUnitary L_sw) hU₁))
  have hW₄_fix_lt : ∀ (a : Fin u), a.1 < k → ∀ (b : Fin 4), b = 1 ∨ b = 3 →
      W₄ * pauliString (singleSitePauli u a b) * W₄ᴴ = pauliString (singleSitePauli u a b) := by
    intro a ha b _
    dsimp [W₄]
    cases hs : s_tot
    · simp
    · simp only [↓reduceIte]
      have haq : a ≠ qk := fun hc => by
        have := congr_arg Fin.val hc; dsimp [qk] at this; omega
      have hsym : sympForm (singleSitePauli u qk 1) (singleSitePauli u a b) = 0 := by
        rw [sympForm_singleSitePauli_one_left]
        unfold pauliZVec singleSitePauli
        simp [Function.update_of_ne haq.symm, pauliSympPair]
      rw [pauliString_conjTranspose, pauliString_comm_eq (singleSitePauli u qk 1)]
      simp only [hsym, show ((0 : ZMod 2) = 1) ↔ False by decide, ↓reduceIte, one_smul,
        Matrix.mul_assoc, pauliString_sq, Matrix.mul_one]
  refine ⟨U, hU_clif, ?_, ?_, ?_⟩
  · intro a ha
    have ha_qk : a ≠ qk := fun hc => by
      have := congr_arg Fin.val hc; dsimp [qk] at this; omega
    have ha_i₀ : a ≠ i₀ := fun hc => by
      have := congr_arg Fin.val hc; omega
    have hZ_sw : dualInvZMod2 L_sw (Pi.single a 1) = Pi.single a 1 := by
      funext i
      rw [dualInvZMod2_swapEquiv]
      change (Pi.single a 1 : Fin u → ZMod 2) (_root_.Equiv.swap qk i₀ i) =
        (Pi.single a 1 : Fin u → ZMod 2) i
      by_cases hia : i = a
      · subst hia; simp [_root_.Equiv.swap_apply_of_ne_of_ne ha_qk ha_i₀]
      · have hne : _root_.Equiv.swap qk i₀ i ≠ a := by
          intro hc
          have := congr_arg (_root_.Equiv.swap qk i₀) hc
          simp [_root_.Equiv.swap_apply_of_ne_of_ne ha_qk ha_i₀] at this
          exact hia this
        simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hne]
    have hZ_tr : dualInvZMod2 L_tr (Pi.single a 1) = Pi.single a 1 :=
      dualInvZMod2_transvectionZ_other ha_qk _ hp₂_Zqk
    calc U * pauliString (singleSitePauli u a 3) * Uᴴ
        = W₄ * (W₃ * (W₂ * (U₁ * pauliString (singleSitePauli u a 3) * U₁ᴴ) * W₂ᴴ) * W₃ᴴ) * W₄ᴴ := by
            dsimp [U]
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = pauliString (singleSitePauli u a 3) := by
            rw [hfix₁ a ha 3,
              linearPermUnitary_fixes_singleSite_three L_sw a hZ_sw,
              linearPermUnitary_fixes_singleSite_three L_tr a hZ_tr,
              hW₄_fix_lt a ha 3 (Or.inr rfl)]
  · intro hp0 a ha
    have ha_qk : a ≠ qk := fun hc => by
      have := congr_arg Fin.val hc; dsimp [qk] at this; omega
    have ha_i₀ : a ≠ i₀ := fun hc => by
      have := congr_arg Fin.val hc; omega
    have hza : pauliZVec p₂ a = 0 := by
      simp only [p₂, L_sw, pauliZVec, sympPairToPauli_right_inv, dualInvZMod2_swapEquiv,
        _root_.Equiv.swap_apply_of_ne_of_ne ha_qk ha_i₀]
      simp [hlt₁ a ha, hp0 a ha, pauliSympPair]
    have hX_sw : L_sw (Pi.single a 1) = Pi.single a 1 :=
      zmod2SwapEquiv_single_of_ne ha_qk ha_i₀
    have hX_tr : L_tr (Pi.single a 1) = Pi.single a 1 :=
      zmod2TransvectionZ_other_of_zero ha_qk _ hp₂_Zqk hza
    calc U * pauliString (singleSitePauli u a 1) * Uᴴ
        = W₄ * (W₃ * (W₂ * (U₁ * pauliString (singleSitePauli u a 1) * U₁ᴴ) * W₂ᴴ) * W₃ᴴ) * W₄ᴴ := by
            dsimp [U]
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = pauliString (singleSitePauli u a 1) := by
            rw [hfix₁ a ha 1,
              linearPermUnitary_fixes_singleSite_one L_sw a hX_sw,
              linearPermUnitary_fixes_singleSite_one L_tr a hX_tr,
              hW₄_fix_lt a ha 1 (Or.inl rfl)]
  · have h3 : (W₃ * (W₂ * U₁)) * ((if s₀ then (-1 : ℂ) else 1) • pauliString p₀) *
        (W₃ * (W₂ * U₁))ᴴ =
        (if s_tot then (-1 : ℂ) else 1) • pauliString (singleSitePauli u qk 3) := by
      calc (W₃ * (W₂ * U₁)) * ((if s₀ then (-1 : ℂ) else 1) • pauliString p₀) * (W₃ * (W₂ * U₁))ᴴ
          = (if s₀ then (-1 : ℂ) else 1) •
              (W₃ * (W₂ * (U₁ * pauliString p₀ * U₁ᴴ) * W₂ᴴ) * W₃ᴴ) := by
              rw [conj_smul_pauliString]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (if s_tot then (-1 : ℂ) else 1) • pauliString (singleSitePauli u qk 3) := by
              rw [hconj₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
                hconj₂, conj_smul_pauliString, hconj₃, hp₃_eq, smul_smul, smul_smul, smul_smul]
              congr 1
              dsimp [s_tot]
              cases s₀ <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> norm_num
    calc U * ((if s₀ then (-1 : ℂ) else 1) • pauliString p₀) * Uᴴ
        = W₄ * ((W₃ * (W₂ * U₁)) * ((if s₀ then (-1 : ℂ) else 1) • pauliString p₀) *
            (W₃ * (W₂ * U₁))ᴴ) * W₄ᴴ := by
            dsimp [U]
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = pauliString (singleSitePauli u qk 3) := by
            rw [h3, conj_smul_pauliString]
            dsimp [W₄]
            cases hs : s_tot
            · simp
            · simp only [↓reduceIte]
              have hsym : sympForm (singleSitePauli u qk 1) (singleSitePauli u qk 3) = 1 := by
                rw [sympForm_singleSitePauli_one_left, pauliZVec_singleSitePauli_three]
                simp
              rw [pauliString_conjTranspose, pauliString_comm_eq (singleSitePauli u qk 1)]
              simp only [hsym, ↓reduceIte, Matrix.smul_mul, Matrix.mul_assoc, pauliString_sq,
                Matrix.mul_one, smul_smul]
              norm_num
private theorem clear_z_for_partner_x {u k : ℕ} (hk : k < u) (p : Fin u → Fin 4) :
    ∃ U : Matrix (QubitBasis u) (QubitBasis u) ℂ,
      IsCliffordUnitary u U ∧
      (∀ (a : Fin u), a.1 < k → ∀ (b : Fin 4),
        U * pauliString (singleSitePauli u a b) * Uᴴ = pauliString (singleSitePauli u a b)) ∧
      U * pauliString (singleSitePauli u ⟨k, hk⟩ 3) * Uᴴ =
        pauliString (singleSitePauli u ⟨k, hk⟩ 3) ∧
      ∃ (s : Bool) (p' : Fin u → Fin 4),
        U * pauliString p * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString p' ∧
        (∀ i : Fin u, i.1 < k → p' i = p i) ∧
        (pauliXVec p ⟨k, hk⟩ = 1 → p' ⟨k, hk⟩ = 1) ∧
        (∀ i : Fin u, k < i.1 → pauliZVec p' i = 0) := by
  let qk : Fin u := ⟨k, hk⟩
  suffices hstep : ∀ m : ℕ, m ≤ u →
      ∃ U : Matrix (QubitBasis u) (QubitBasis u) ℂ,
        IsCliffordUnitary u U ∧
        (∀ (a : Fin u), a.1 < k → ∀ (b : Fin 4),
          U * pauliString (singleSitePauli u a b) * Uᴴ = pauliString (singleSitePauli u a b)) ∧
        U * pauliString (singleSitePauli u qk 3) * Uᴴ = pauliString (singleSitePauli u qk 3) ∧
        ∃ (s : Bool) (p' : Fin u → Fin 4),
          U * pauliString p * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString p' ∧
          (∀ i : Fin u, i.1 < k → p' i = p i) ∧
          (k < m → pauliXVec p qk = 1 → p' qk = 1) ∧
          (∀ i : Fin u, k < i.1 → i.1 < m → pauliZVec p' i = 0) ∧
          (∀ i : Fin u, m ≤ i.1 → p' i = p i) by
    rcases hstep u le_rfl with ⟨U, hU, hfix, hfixZ, s, p', hconj, hlt, hqk, hgt, _⟩
    exact ⟨U, hU, hfix, hfixZ, s, p', hconj, hlt, hqk hk, fun i hki => hgt i hki i.2⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨1, isCliffordUnitary_one u, fun _ _ _ => by simp, by simp, false, p, by simp,
      fun _ _ => rfl, fun h => absurd h (Nat.not_lt_zero _),
      fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ m ih =>
    intro hm
    rcases ih (Nat.le_of_succ_le hm) with
      ⟨U, hU, hfix, hfixZ, s, p', hconj, hlt, hqk, hgt, hge⟩
    by_cases hmk : m < k
    · refine ⟨U, hU, hfix, hfixZ, s, p', hconj, hlt, fun h => by omega,
        fun i hki _ => by omega, fun i hi => hge i (by omega)⟩
    · by_cases heq_mk : m = k
      · subst heq_mk
        have hpq : p' qk = p qk := hge qk le_rfl
        by_cases hp2 : p' qk = 2
        · let V := embedSingleGate qk singleQubitS
          have hVZ : V * pauliString (singleSitePauli u qk 3) * Vᴴ =
              pauliString (singleSitePauli u qk 3) := by
            dsimp [V]
            rw [embedSingleS_conj_pauliString_explicit]
            have h3 : singleSitePauli u qk 3 qk = 3 := by simp [singleSitePauli]
            rw [h3]
            simp only [show (3 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 0 by decide,
              show (3 : Fin 4) ≠ 1 by decide, ↓reduceIte, one_smul]
            congr 1
            exact Function.update_eq_self_iff.mpr h3.symm
          refine ⟨V * U, isCliffordUnitary_mul (isCliffordUnitary_embedSingleS qk) hU,
            ?_, ?_, !s, Function.update p' qk 1, ?_, ?_, ?_, ?_, ?_⟩
          · intro a ha b
            have haq : a ≠ qk := fun hc => by
              have := congr_arg Fin.val hc; dsimp [qk] at this; omega
            calc (V * U) * pauliString (singleSitePauli u a b) * (V * U)ᴴ
                = V * (U * pauliString (singleSitePauli u a b) * Uᴴ) * Vᴴ := by
                    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = pauliString (singleSitePauli u a b) := by
                    rw [hfix a ha b]
                    exact embedSingleGate_fixes_other_singleSite haq b singleQubitS_mul_conjTranspose
          · calc (V * U) * pauliString (singleSitePauli u qk 3) * (V * U)ᴴ
                = V * (U * pauliString (singleSitePauli u qk 3) * Uᴴ) * Vᴴ := by
                    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = pauliString (singleSitePauli u qk 3) := by rw [hfixZ, hVZ]
          · calc (V * U) * pauliString p * (V * U)ᴴ
                = (if s then (-1 : ℂ) else 1) • (V * pauliString p' * Vᴴ) := by
                    rw [Matrix.conjTranspose_mul]
                    calc V * U * pauliString p * (Uᴴ * Vᴴ)
                        = V * (U * pauliString p * Uᴴ) * Vᴴ := by simp only [Matrix.mul_assoc]
                      _ = _ := by rw [hconj, conj_smul_pauliString]
              _ = (if !s then (-1 : ℂ) else 1) • pauliString (Function.update p' qk 1) := by
                    dsimp [V]
                    rw [embedSingleS_conj_pauliString_explicit, hp2]
                    have h2_upd : (if (2 : Fin 4) = 0 then (0 : Fin 4) else
                        if (2 : Fin 4) = 1 then 2 else if (2 : Fin 4) = 2 then 1 else 3) = 1 := by
                      decide
                    have h2_sgn : (if (2 : Fin 4) = 2 then (-1 : ℂ) else 1) = -1 := by simp
                    rw [h2_upd, h2_sgn, smul_smul]
                    congr 1
                    cases s <;> norm_num
          · intro i hi
            have hiq : i ≠ qk := fun hc => by
              have := congr_arg Fin.val hc; dsimp [qk] at this; omega
            rw [Function.update_of_ne hiq, hlt i hi]
          · intro _ _; simp
          · intro i hki him; omega
          · intro i him
            have hiq : i ≠ qk := fun hc => by
              have := congr_arg Fin.val hc; dsimp [qk] at this; omega
            rw [Function.update_of_ne hiq, hge i (by omega)]
        · refine ⟨U, hU, hfix, hfixZ, s, p', hconj, hlt, ?_,
            fun i hki him => by omega, fun i hi => hge i (by omega)⟩
          intro _ hx1
          rw [hpq] at hp2 ⊢
          simp only [pauliXVec] at hx1
          generalize p qk = b at hx1 hp2 ⊢
          fin_cases b
          · simp [pauliSympPair] at hx1
          · rfl
          · exact (hp2 rfl).elim
          · simp [pauliSympPair] at hx1
      · have hkm : k < m := by omega
        let q : Fin u := ⟨m, hm⟩
        have hqqk : qk ≠ q := by intro hc; have := congr_arg Fin.val hc; dsimp [qk, q] at this; omega
        by_cases h23 : p' q = 2 ∨ p' q = 3
        · rcases h23 with hp2 | hp3
          · let V := embedSingleGate q singleQubitS
            refine ⟨V * U, isCliffordUnitary_mul (isCliffordUnitary_embedSingleS q) hU,
              ?_, ?_, !s, Function.update p' q 1, ?_, ?_, ?_, ?_, ?_⟩
            · intro a ha b
              have haq : a ≠ q := fun hc => by
                have := congr_arg Fin.val hc; dsimp [q] at this; omega
              calc (V * U) * pauliString (singleSitePauli u a b) * (V * U)ᴴ
                  = V * (U * pauliString (singleSitePauli u a b) * Uᴴ) * Vᴴ := by
                      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
                _ = pauliString (singleSitePauli u a b) := by
                      rw [hfix a ha b]
                      exact embedSingleGate_fixes_other_singleSite haq b
                        singleQubitS_mul_conjTranspose
            · calc (V * U) * pauliString (singleSitePauli u qk 3) * (V * U)ᴴ
                  = V * (U * pauliString (singleSitePauli u qk 3) * Uᴴ) * Vᴴ := by
                      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
                _ = pauliString (singleSitePauli u qk 3) := by
                      rw [hfixZ]
                      exact embedSingleGate_fixes_other_singleSite hqqk 3
                        singleQubitS_mul_conjTranspose
            · calc (V * U) * pauliString p * (V * U)ᴴ
                  = (if s then (-1 : ℂ) else 1) • (V * pauliString p' * Vᴴ) := by
                      rw [Matrix.conjTranspose_mul]
                      calc V * U * pauliString p * (Uᴴ * Vᴴ)
                          = V * (U * pauliString p * Uᴴ) * Vᴴ := by simp only [Matrix.mul_assoc]
                        _ = _ := by rw [hconj, conj_smul_pauliString]
                _ = (if !s then (-1 : ℂ) else 1) • pauliString (Function.update p' q 1) := by
                      dsimp [V]
                      rw [embedSingleS_conj_pauliString_explicit, hp2]
                      have h2_upd : (if (2 : Fin 4) = 0 then (0 : Fin 4) else
                          if (2 : Fin 4) = 1 then 2 else if (2 : Fin 4) = 2 then 1 else 3) = 1 := by
                        decide
                      have h2_sgn : (if (2 : Fin 4) = 2 then (-1 : ℂ) else 1) = -1 := by simp
                      rw [h2_upd, h2_sgn, smul_smul]
                      congr 1
                      cases s <;> norm_num
            · intro i hi
              have hiq : i ≠ q := fun hc => by
                have := congr_arg Fin.val hc; dsimp [q] at this; omega
              rw [Function.update_of_ne hiq, hlt i hi]
            · intro _ hx1
              rw [Function.update_of_ne hqqk]
              exact hqk hkm hx1
            · intro i hki him
              by_cases hiq : i = q
              · subst hiq; simp [pauliZVec, pauliSympPair]
              · have him' : i.1 < m := by
                  have hne : i.1 ≠ m := fun hc => hiq (Fin.ext hc)
                  omega
                simp only [pauliZVec, Function.update_of_ne hiq]
                exact hgt i hki him'
            · intro i him
              have hiq : i ≠ q := fun hc => by
                have := congr_arg Fin.val hc; dsimp [q] at this; omega
              rw [Function.update_of_ne hiq, hge i (by omega)]
          · let V := embedSingleGate q singleQubitH
            refine ⟨V * U, isCliffordUnitary_mul (isCliffordUnitary_embedSingleH q) hU,
              ?_, ?_, s, Function.update p' q 1, ?_, ?_, ?_, ?_, ?_⟩
            · intro a ha b
              have haq : a ≠ q := fun hc => by
                have := congr_arg Fin.val hc; dsimp [q] at this; omega
              calc (V * U) * pauliString (singleSitePauli u a b) * (V * U)ᴴ
                  = V * (U * pauliString (singleSitePauli u a b) * Uᴴ) * Vᴴ := by
                      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
                _ = pauliString (singleSitePauli u a b) := by
                      rw [hfix a ha b]
                      exact embedSingleGate_fixes_other_singleSite haq b
                        singleQubitH_mul_conjTranspose
            · calc (V * U) * pauliString (singleSitePauli u qk 3) * (V * U)ᴴ
                  = V * (U * pauliString (singleSitePauli u qk 3) * Uᴴ) * Vᴴ := by
                      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
                _ = pauliString (singleSitePauli u qk 3) := by
                      rw [hfixZ]
                      exact embedSingleGate_fixes_other_singleSite hqqk 3
                        singleQubitH_mul_conjTranspose
            · calc (V * U) * pauliString p * (V * U)ᴴ
                  = (if s then (-1 : ℂ) else 1) • (V * pauliString p' * Vᴴ) := by
                      rw [Matrix.conjTranspose_mul]
                      calc V * U * pauliString p * (Uᴴ * Vᴴ)
                          = V * (U * pauliString p * Uᴴ) * Vᴴ := by simp only [Matrix.mul_assoc]
                        _ = _ := by rw [hconj, conj_smul_pauliString]
                _ = (if s then (-1 : ℂ) else 1) • pauliString (Function.update p' q 1) := by
                      dsimp [V]
                      rw [embedSingleH_conj_pauliString_explicit, hp3]
                      simp
            · intro i hi
              have hiq : i ≠ q := fun hc => by
                have := congr_arg Fin.val hc; dsimp [q] at this; omega
              rw [Function.update_of_ne hiq, hlt i hi]
            · intro _ hx1
              rw [Function.update_of_ne hqqk]
              exact hqk hkm hx1
            · intro i hki him
              by_cases hiq : i = q
              · subst hiq; simp [pauliZVec, pauliSympPair]
              · have him' : i.1 < m := by
                  have hne : i.1 ≠ m := fun hc => hiq (Fin.ext hc)
                  omega
                simp only [pauliZVec, Function.update_of_ne hiq]
                exact hgt i hki him'
            · intro i him
              have hiq : i ≠ q := fun hc => by
                have := congr_arg Fin.val hc; dsimp [q] at this; omega
              rw [Function.update_of_ne hiq, hge i (by omega)]
        · push Not at h23
          have h01 : p' q = 0 ∨ p' q = 1 := by
            rcases h23 with ⟨hne2, hne3⟩
            generalize p' q = b at hne2 hne3 ⊢
            fin_cases b
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hne2 rfl).elim
            · exact (hne3 rfl).elim
          refine ⟨U, hU, hfix, hfixZ, s, p', hconj, hlt, fun _ => hqk hkm, ?_,
            fun i hi => hge i (by omega)⟩
          intro i hki him
          by_cases hiq : i = q
          · subst hiq
            rcases h01 with h0 | h1
            · simp [pauliZVec, h0, pauliSympPair]
            · simp [pauliZVec, h1, pauliSympPair]
          · have him' : i.1 < m := by
              have hne : i.1 ≠ m := fun hc => hiq (Fin.ext hc)
              omega
            exact hgt i hki him'

private theorem align_partner_x_at_k {u k : ℕ} (hk : k < u)
    (s₀ : Bool) (p₀ : Fin u → Fin 4)
    (hlt₀ : ∀ a : Fin u, a.1 < k → p₀ a = 0)
    (hxk₀ : pauliXVec p₀ ⟨k, hk⟩ = 1) :
    ∃ U : Matrix (QubitBasis u) (QubitBasis u) ℂ,
      IsCliffordUnitary u U ∧
      (∀ a : Fin u, a.1 < k →
        U * pauliString (singleSitePauli u a 3) * Uᴴ = pauliString (singleSitePauli u a 3) ∧
        U * pauliString (singleSitePauli u a 1) * Uᴴ = pauliString (singleSitePauli u a 1)) ∧
      U * pauliString (singleSitePauli u ⟨k, hk⟩ 3) * Uᴴ =
        pauliString (singleSitePauli u ⟨k, hk⟩ 3) ∧
      U * ((if s₀ then (-1 : ℂ) else 1) • pauliString p₀) * Uᴴ =
        pauliString (singleSitePauli u ⟨k, hk⟩ 1) := by
  let qk : Fin u := ⟨k, hk⟩
  rcases clear_z_for_partner_x hk p₀ with
    ⟨U₁, hU₁, hfix₁, hfixZ₁, s₁, p₁, hconj₁, hlt₁, hqk₁, hgt₁⟩
  have hp₁_qk : p₁ qk = 1 := hqk₁ hxk₀
  have hp₁_Z : pauliZVec p₁ = 0 := by
    funext i
    by_cases hik : i.1 < k
    · simp [pauliZVec, hlt₁ i hik, hlt₀ i hik, pauliSympPair]
    · by_cases heq : i = qk
      · subst heq; simp [pauliZVec, hp₁_qk, pauliSympPair]
      · have hgt : k < i.1 := by
          have hne : i.1 ≠ k := fun hc => heq (Fin.ext hc)
          omega
        exact hgt₁ i hgt
  have hp₁_Xqk : pauliXVec p₁ qk = 1 := by
    simp [pauliXVec, hp₁_qk, pauliSympPair]
  let L_tr := zmod2TransvectionX qk (pauliXVec p₁) hp₁_Xqk
  let W₂ := linearPermUnitary L_tr
  rcases linearPermUnitary_conj_pauliString L_tr p₁ with ⟨s₂, hconj₂⟩
  set p₂ : Fin u → Fin 4 :=
    fun i => sympPairToPauli (L_tr (pauliXVec p₁) i, dualInvZMod2 L_tr (pauliZVec p₁) i)
  have hp₂_eq : p₂ = singleSitePauli u qk 1 := by
    funext i
    have hX : L_tr (pauliXVec p₁) i = (Pi.single qk 1 : Fin u → ZMod 2) i := by
      rw [zmod2TransvectionX_target]
    have hZ : dualInvZMod2 L_tr (pauliZVec p₁) i = 0 := by
      simp [hp₁_Z, dualInvZMod2]
    dsimp [p₂]
    rw [hX, hZ]
    by_cases hi : i = qk
    · subst hi; simp [singleSitePauli, sympPairToPauli]
    · simp [singleSitePauli, Function.update_of_ne hi, Pi.single_eq_of_ne hi, sympPairToPauli]
  set s_tot : Bool := xor s₀ (xor s₁ s₂)
  let W₃ : Matrix (QubitBasis u) (QubitBasis u) ℂ :=
    if s_tot then pauliString (singleSitePauli u qk 3) else 1
  have hW₃_clif : IsCliffordUnitary u W₃ := by
    dsimp [W₃]; split_ifs
    · exact isCliffordUnitary_pauliString _
    · exact isCliffordUnitary_one u
  let U := W₃ * (W₂ * U₁)
  have hU_clif : IsCliffordUnitary u U :=
    isCliffordUnitary_mul hW₃_clif
      (isCliffordUnitary_mul (isCliffordUnitary_linearPermUnitary L_tr) hU₁)
  have hW₃_fix_other : ∀ (a : Fin u) (b : Fin 4), (a ≠ qk ∨ b = 3) →
      W₃ * pauliString (singleSitePauli u a b) * W₃ᴴ = pauliString (singleSitePauli u a b) := by
    intro a b hab
    dsimp [W₃]
    cases hs : s_tot
    · simp
    · simp only [↓reduceIte]
      have hsym : sympForm (singleSitePauli u qk 3) (singleSitePauli u a b) = 0 := by
        rw [sympForm_singleSitePauli_three_left]
        rcases hab with hne | rfl
        · unfold pauliXVec singleSitePauli
          simp [Function.update_of_ne hne.symm, pauliSympPair]
        · rw [pauliXVec_singleSitePauli_three]; rfl
      rw [pauliString_conjTranspose, pauliString_comm_eq (singleSitePauli u qk 3)]
      simp only [hsym, show ((0 : ZMod 2) = 1) ↔ False by decide, ↓reduceIte, one_smul,
        Matrix.mul_assoc, pauliString_sq, Matrix.mul_one]
  refine ⟨U, hU_clif, ?_, ?_, ?_⟩
  · intro a ha
    have ha_qk : a ≠ qk := fun hc => by
      have := congr_arg Fin.val hc; dsimp [qk] at this; omega
    have hxa0 : pauliXVec p₁ a = 0 := by
      simp [pauliXVec, hlt₁ a ha, hlt₀ a ha, pauliSympPair]
    refine ⟨?_, ?_⟩
    · calc U * pauliString (singleSitePauli u a 3) * Uᴴ
          = W₃ * (W₂ * (U₁ * pauliString (singleSitePauli u a 3) * U₁ᴴ) * W₂ᴴ) * W₃ᴴ := by
              dsimp [U]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = pauliString (singleSitePauli u a 3) := by
              rw [hfix₁ a ha 3,
                linearPermUnitary_fixes_singleSite_three L_tr a
                  (dualInvZMod2_transvectionX_fix qk a _ hp₁_Xqk (Or.inr hxa0)),
                hW₃_fix_other a 3 (Or.inl ha_qk)]
    · calc U * pauliString (singleSitePauli u a 1) * Uᴴ
          = W₃ * (W₂ * (U₁ * pauliString (singleSitePauli u a 1) * U₁ᴴ) * W₂ᴴ) * W₃ᴴ := by
              dsimp [U]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = pauliString (singleSitePauli u a 1) := by
              rw [hfix₁ a ha 1,
                linearPermUnitary_fixes_singleSite_one L_tr a
                  (zmod2TransvectionX_other ha_qk _ hp₁_Xqk),
                hW₃_fix_other a 1 (Or.inl ha_qk)]
  · calc U * pauliString (singleSitePauli u qk 3) * Uᴴ
        = W₃ * (W₂ * (U₁ * pauliString (singleSitePauli u qk 3) * U₁ᴴ) * W₂ᴴ) * W₃ᴴ := by
            dsimp [U]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = pauliString (singleSitePauli u qk 3) := by
            rw [hfixZ₁,
              linearPermUnitary_fixes_singleSite_three L_tr qk
                (dualInvZMod2_transvectionX_fix qk qk _ hp₁_Xqk (Or.inl rfl)),
              hW₃_fix_other qk 3 (Or.inr rfl)]
  · have h2 : (W₂ * U₁) * ((if s₀ then (-1 : ℂ) else 1) • pauliString p₀) * (W₂ * U₁)ᴴ =
        (if s_tot then (-1 : ℂ) else 1) • pauliString (singleSitePauli u qk 1) := by
      calc (W₂ * U₁) * ((if s₀ then (-1 : ℂ) else 1) • pauliString p₀) * (W₂ * U₁)ᴴ
          = (if s₀ then (-1 : ℂ) else 1) • (W₂ * (U₁ * pauliString p₀ * U₁ᴴ) * W₂ᴴ) := by
              rw [conj_smul_pauliString]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (if s_tot then (-1 : ℂ) else 1) • pauliString (singleSitePauli u qk 1) := by
              rw [hconj₁, conj_smul_pauliString, hconj₂, hp₂_eq, smul_smul, smul_smul]
              congr 1
              dsimp [s_tot]
              cases s₀ <;> cases s₁ <;> cases s₂ <;> norm_num
    calc U * ((if s₀ then (-1 : ℂ) else 1) • pauliString p₀) * Uᴴ
        = W₃ * ((W₂ * U₁) * ((if s₀ then (-1 : ℂ) else 1) • pauliString p₀) * (W₂ * U₁)ᴴ) * W₃ᴴ := by
            dsimp [U]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = pauliString (singleSitePauli u qk 1) := by
            rw [h2, conj_smul_pauliString]
            dsimp [W₃]
            cases hs : s_tot
            · simp
            · simp only [↓reduceIte]
              have hsym : sympForm (singleSitePauli u qk 3) (singleSitePauli u qk 1) = 1 := by
                rw [sympForm_singleSitePauli_three_left, pauliXVec_singleSitePauli_one]
                simp
              rw [pauliString_conjTranspose, pauliString_comm_eq (singleSitePauli u qk 3)]
              simp only [hsym, ↓reduceIte, Matrix.smul_mul, Matrix.mul_assoc, pauliString_sq,
                Matrix.mul_one, smul_smul]
              norm_num
/-- Any `m₀ ≤ u` symplectic Darboux pairs of signed `u`-qubit Pauli operators map under a single
global Clifford `C ∈ Clif(u)` to `(+ Z_a, + X_a)_{a < m₀}` on the first `m₀` qubits. -/
theorem darboux_pairs_to_clifford {m₀ u : ℕ} (hm : m₀ ≤ u)
    (sM sH : Fin m₀ → Bool) (pM pH : Fin m₀ → Fin u → Fin 4)
    (hMM : ∀ a b : Fin m₀, sympForm (pM a) (pM b) = 0)
    (hHH : ∀ a b : Fin m₀, sympForm (pH a) (pH b) = 0)
    (hMH : ∀ a b : Fin m₀, sympForm (pM a) (pH b) = if a = b then 1 else 0) :
    ∃ C : Matrix (QubitBasis u) (QubitBasis u) ℂ,
      IsCliffordUnitary u C ∧
      (∀ a : Fin m₀,
        C * ((if sM a then (-1 : ℂ) else 1) • pauliString (pM a)) * Cᴴ =
          pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3) ∧
        C * ((if sH a then (-1 : ℂ) else 1) • pauliString (pH a)) * Cᴴ =
          pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1)) := by
  suffices hstep : ∀ k : ℕ, k ≤ m₀ →
      ∃ C : Matrix (QubitBasis u) (QubitBasis u) ℂ,
        IsCliffordUnitary u C ∧
        (∀ a : Fin m₀, a.1 < k →
          C * ((if sM a then (-1 : ℂ) else 1) • pauliString (pM a)) * Cᴴ =
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3) ∧
          C * ((if sH a then (-1 : ℂ) else 1) • pauliString (pH a)) * Cᴴ =
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1)) by
    rcases hstep m₀ le_rfl with ⟨C, hC, hall⟩
    exact ⟨C, hC, fun a => hall a a.2⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, isCliffordUnitary_one u, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk_le
    rcases ih (Nat.le_of_succ_le hk_le) with ⟨C, hC, hall⟩
    have hku : k < u := Nat.lt_of_lt_of_le hk_le hm
    let ak : Fin m₀ := ⟨k, hk_le⟩
    let qk : Fin u := ⟨k, hku⟩
    rcases hC.2 (pM ak) with ⟨sM', qM, hqM⟩
    rcases hC.2 (pH ak) with ⟨sH', qH, hqH⟩
    -- Helper transforming `C * ((if s then -1 else 1) • P) * Cᴴ = pauliString r` to `C * P * Cᴴ = (if s then -1 else 1) • pauliString r`
    have hraw_lt : ∀ a : Fin m₀, a.1 < k →
        C * pauliString (pM a) * Cᴴ =
          (if sM a then (-1 : ℂ) else 1) •
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3) ∧
        C * pauliString (pH a) * Cᴴ =
          (if sH a then (-1 : ℂ) else 1) •
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1) := by
      intro a ha
      rcases hall a ha with ⟨h1, h2⟩
      rw [conj_smul_pauliString] at h1 h2
      refine ⟨?_, ?_⟩
      · have := congr_arg (fun X => (if sM a then (-1 : ℂ) else 1) • X) h1
        rw [smul_smul] at this
        have hss : (if sM a then (-1 : ℂ) else 1) * (if sM a then (-1 : ℂ) else 1) = 1 := by
          cases sM a <;> norm_num
        rwa [hss, one_smul] at this
      · have := congr_arg (fun X => (if sH a then (-1 : ℂ) else 1) • X) h2
        rw [smul_smul] at this
        have hss : (if sH a then (-1 : ℂ) else 1) * (if sH a then (-1 : ℂ) else 1) = 1 := by
          cases sH a <;> norm_num
        rwa [hss, one_smul] at this
    -- `qM` vanishes on all wires `< k`
    have hqM_lt : ∀ a : Fin u, a.1 < k → qM a = 0 := by
      intro a ha
      let am : Fin m₀ := ⟨a.1, by omega⟩
      have ham_eq : (⟨am.1, Nat.lt_of_lt_of_le am.2 hm⟩ : Fin u) = a := Fin.ext rfl
      have hX0 : pauliXVec qM a = 0 := by
        rw [← sympForm_singleSitePauli_three_left, ← ham_eq,
          clifford_conj_sympForm hC.1 (hraw_lt am ha).1 hqM, hMM am ak]
      have hZ0 : pauliZVec qM a = 0 := by
        rw [← sympForm_singleSitePauli_one_left, ← ham_eq,
          clifford_conj_sympForm hC.1 (hraw_lt am ha).2 hqM, sympForm_comm_zmod2, hMH ak am]
        have hne : ak ≠ am := by intro hc; have := congr_arg Fin.val hc; dsimp [ak, am] at this; omega
        simp [hne]
      simp only [pauliXVec, pauliZVec] at hX0 hZ0
      generalize qM a = b at hX0 hZ0 ⊢
      fin_cases b <;> first | rfl | (simp [pauliSympPair] at hX0 hZ0)
    -- Since `sympForm qM qH = 1`, `qM i₀ ≠ 0` for some `i₀ ≥ k`
    have hsym_MH : sympForm qM qH = 1 := by
      rw [clifford_conj_sympForm hC.1 hqM hqH, hMH ak ak]
      simp
    have hi₀_ex : ∃ i₀ : Fin u, k ≤ i₀.1 ∧ qM i₀ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hqM0 : ∀ i : Fin u, qM i = 0 := fun i =>
        if hi : i.1 < k then hqM_lt i hi else hall0 i (by omega)
      have h0 : sympForm qM qH = 0 := by
        unfold sympForm
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hqM0 i, pauliSympPair, sympForm1]
      rw [hsym_MH] at h0
      exact absurd h0 (by decide)
    -- Step 1: align `(xor (sM ak) sM', qM)` to `+ Z_k`
    rcases align_single_z_above_k hku (xor (sM ak) sM') qM
      (fun a ha => by simp [pauliXVec, hqM_lt a ha, pauliSympPair]) hi₀_ex with
      ⟨U₁, hU₁, hU₁_fixZ, hU₁_fixX_imp, hU₁_target⟩
    have hU₁_fixX := hU₁_fixX_imp hqM_lt
    -- Now examine `U₁ * ((if xor (sH ak) sH' then -1 else 1) • pauliString qH) * U₁ᴴ`
    rcases hU₁.2 qH with ⟨sH'', qH', hqH'⟩
    have hC₁ : IsCliffordUnitary u (U₁ * C) := isCliffordUnitary_mul hU₁ hC
    have hC₁_M_ak : (U₁ * C) * pauliString (pM ak) * (U₁ * C)ᴴ =
        (if sM ak then (-1 : ℂ) else 1) • pauliString (singleSitePauli u qk 3) := by
      have h1 : (U₁ * C) * ((if sM ak then (-1 : ℂ) else 1) • pauliString (pM ak)) * (U₁ * C)ᴴ =
          pauliString (singleSitePauli u qk 3) := by
        calc (U₁ * C) * ((if sM ak then (-1 : ℂ) else 1) • pauliString (pM ak)) * (U₁ * C)ᴴ
            = U₁ * (C * ((if sM ak then (-1 : ℂ) else 1) • pauliString (pM ak)) * Cᴴ) * U₁ᴴ := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = U₁ * ((if xor (sM ak) sM' then (-1 : ℂ) else 1) • pauliString qM) * U₁ᴴ := by
                rw [conj_smul_pauliString, hqM, smul_smul]
                congr 2
                cases sM ak <;> cases sM' <;> norm_num
          _ = pauliString (singleSitePauli u qk 3) := hU₁_target
      rw [conj_smul_pauliString] at h1
      have := congr_arg (fun X => (if sM ak then (-1 : ℂ) else 1) • X) h1
      rw [smul_smul] at this
      have hss : (if sM ak then (-1 : ℂ) else 1) * (if sM ak then (-1 : ℂ) else 1) = 1 := by
        cases sM ak <;> norm_num
      rwa [hss, one_smul] at this
    have hC₁_H_ak : (U₁ * C) * pauliString (pH ak) * (U₁ * C)ᴴ =
        (if xor sH' sH'' then (-1 : ℂ) else 1) • pauliString qH' := by
      calc (U₁ * C) * pauliString (pH ak) * (U₁ * C)ᴴ
          = U₁ * (C * pauliString (pH ak) * Cᴴ) * U₁ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (if xor sH' sH'' then (-1 : ℂ) else 1) • pauliString qH' := by
              rw [hqH, conj_smul_pauliString, hqH', smul_smul]
              congr 1; cases sH' <;> cases sH'' <;> norm_num
    have hC₁_lt : ∀ a : Fin m₀, a.1 < k →
        (U₁ * C) * pauliString (pM a) * (U₁ * C)ᴴ =
          (if sM a then (-1 : ℂ) else 1) •
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3) ∧
        (U₁ * C) * pauliString (pH a) * (U₁ * C)ᴴ =
          (if sH a then (-1 : ℂ) else 1) •
            pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1) := by
      intro a ha
      have hau : (⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ : Fin u).1 < k := ha
      refine ⟨?_, ?_⟩
      · calc (U₁ * C) * pauliString (pM a) * (U₁ * C)ᴴ
            = U₁ * (C * pauliString (pM a) * Cᴴ) * U₁ᴴ := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [(hraw_lt a ha).1, conj_smul_pauliString, hU₁_fixZ _ hau]
      · calc (U₁ * C) * pauliString (pH a) * (U₁ * C)ᴴ
            = U₁ * (C * pauliString (pH a) * Cᴴ) * U₁ᴴ := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [(hraw_lt a ha).2, conj_smul_pauliString, hU₁_fixX _ hau]
    have hqH'_lt : ∀ a : Fin u, a.1 < k → qH' a = 0 := by
      intro a ha
      let am : Fin m₀ := ⟨a.1, by omega⟩
      have ham_eq : (⟨am.1, Nat.lt_of_lt_of_le am.2 hm⟩ : Fin u) = a := Fin.ext rfl
      have hX0 : pauliXVec qH' a = 0 := by
        rw [← sympForm_singleSitePauli_three_left, ← ham_eq,
          clifford_conj_sympForm hC₁.1 (hC₁_lt am ha).1 hC₁_H_ak, hMH am ak]
        have hne : am ≠ ak := by intro hc; have := congr_arg Fin.val hc; dsimp [am, ak] at this; omega
        simp [hne]
      have hZ0 : pauliZVec qH' a = 0 := by
        rw [← sympForm_singleSitePauli_one_left, ← ham_eq,
          clifford_conj_sympForm hC₁.1 (hC₁_lt am ha).2 hC₁_H_ak, hHH am ak]
      simp only [pauliXVec, pauliZVec] at hX0 hZ0
      generalize qH' a = b at hX0 hZ0 ⊢
      fin_cases b <;> first | rfl | (simp [pauliSympPair] at hX0 hZ0)
    have hqH'_Xqk : pauliXVec qH' qk = 1 := by
      rw [← sympForm_singleSitePauli_three_left,
        clifford_conj_sympForm hC₁.1 hC₁_M_ak hC₁_H_ak, hMH ak ak]
      simp
    -- Step 2: align `(xor (sH ak) (xor sH' sH''), qH')` to `+ X_k` while fixing `+ Z_k` and `< k`
    rcases align_partner_x_at_k hku (xor (sH ak) (xor sH' sH'')) qH' hqH'_lt hqH'_Xqk with
      ⟨U₂, hU₂, hU₂_fix_lt, hU₂_fix_Zk, hU₂_target⟩
    refine ⟨U₂ * (U₁ * C), isCliffordUnitary_mul hU₂ hC₁, ?_⟩
    intro a ha_succ
    by_cases ha_lt : a.1 < k
    · rcases hall a ha_lt with ⟨hm_lt, hh_lt⟩
      have hau : (⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ : Fin u).1 < k := ha_lt
      refine ⟨?_, ?_⟩
      · calc (U₂ * (U₁ * C)) * ((if sM a then (-1 : ℂ) else 1) • pauliString (pM a)) *
              (U₂ * (U₁ * C))ᴴ
            = U₂ * (U₁ * (C * ((if sM a then (-1 : ℂ) else 1) • pauliString (pM a)) * Cᴴ) * U₁ᴴ) *
                U₂ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 3) := by
                rw [hm_lt, hU₁_fixZ _ hau, (hU₂_fix_lt _ hau).1]
      · calc (U₂ * (U₁ * C)) * ((if sH a then (-1 : ℂ) else 1) • pauliString (pH a)) *
              (U₂ * (U₁ * C))ᴴ
            = U₂ * (U₁ * (C * ((if sH a then (-1 : ℂ) else 1) • pauliString (pH a)) * Cᴴ) * U₁ᴴ) *
                U₂ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = pauliString (singleSitePauli u ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ 1) := by
                rw [hh_lt, hU₁_fixX _ hau, (hU₂_fix_lt _ hau).2]
    · have hak : a = ak := Fin.ext (by dsimp [ak]; omega)
      subst hak
      have hqk_eq : (⟨ak.1, Nat.lt_of_lt_of_le ak.2 hm⟩ : Fin u) = qk := Fin.ext rfl
      rw [hqk_eq]
      refine ⟨?_, ?_⟩
      · calc (U₂ * (U₁ * C)) * ((if sM ak then (-1 : ℂ) else 1) • pauliString (pM ak)) *
              (U₂ * (U₁ * C))ᴴ
            = U₂ * ((if sM ak then (-1 : ℂ) else 1) •
                ((U₁ * C) * pauliString (pM ak) * (U₁ * C)ᴴ)) * U₂ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_assoc]
          _ = pauliString (singleSitePauli u qk 3) := by
                rw [hC₁_M_ak, smul_smul]
                have hss : (if sM ak then (-1 : ℂ) else 1) * (if sM ak then (-1 : ℂ) else 1) = 1 := by
                  cases sM ak <;> norm_num
                rw [hss, one_smul, hU₂_fix_Zk]
      · calc (U₂ * (U₁ * C)) * ((if sH ak then (-1 : ℂ) else 1) • pauliString (pH ak)) *
              (U₂ * (U₁ * C))ᴴ
            = U₂ * ((if sH ak then (-1 : ℂ) else 1) •
                ((U₁ * C) * pauliString (pH ak) * (U₁ * C)ᴴ)) * U₂ᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_assoc]
          _ = pauliString (singleSitePauli u qk 1) := by
                rw [hC₁_H_ak, smul_smul]
                have hss : (if sH ak then (-1 : ℂ) else 1) *
                    (if xor sH' sH'' then (-1 : ℂ) else 1) =
                    (if xor (sH ak) (xor sH' sH'') then (-1 : ℂ) else 1) := by
                  cases sH ak <;> cases sH' <;> cases sH'' <;> norm_num
                rw [hss]
                exact hU₂_target

private theorem list_prod_conj_unitary {u : ℕ}
    {C : Matrix (QubitBasis u) (QubitBasis u) ℂ}
    (hCC : C * Cᴴ = 1) (hC'C : Cᴴ * C = 1)
    (L : List (Matrix (QubitBasis u) (QubitBasis u) ℂ)) :
    Cᴴ * L.prod * C = (L.map fun A => Cᴴ * A * C).prod := by
  induction L with
  | nil =>
    simp [hC'C]
  | cons A L ih =>
    simp only [List.prod_cons, List.map_cons, ← ih]
    calc Cᴴ * (A * L.prod) * C
        = Cᴴ * A * (C * Cᴴ) * L.prod * C := by
            rw [hCC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Cᴴ * A * C) * (Cᴴ * L.prod * C) := by simp only [Matrix.mul_assoc]

private theorem list_prod_singleSite_three {u : ℕ} (L : List (Fin u)) (hnd : L.Nodup) :
    (L.map fun a => pauliString (singleSitePauli u a 3)).prod =
      pauliString (fun i : Fin u => if i ∈ L then 3 else 0) := by
  induction L with
  | nil =>
    simpa using (pauliString_zero u).symm
  | cons a L ih =>
    rcases List.nodup_cons.mp hnd with ⟨haL, hndL⟩
    simp only [List.map_cons, List.prod_cons, ih hndL, pauliString_mul_eq]
    have hph : (∏ i : Fin u, pauliMulPhase (singleSitePauli u a 3 i)
        (if i ∈ L then 3 else 0)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      unfold singleSitePauli
      by_cases hia : i = a
      · subst hia; simp [haL, pauliMulPhase]
      · simp [Function.update_of_ne hia, pauliMulPhase]
    have hid : (fun i : Fin u => pauliMulIdx (singleSitePauli u a 3 i)
        (if i ∈ L then 3 else 0)) =
        fun i : Fin u => if i ∈ a :: L then 3 else 0 := by
      funext i
      unfold singleSitePauli
      by_cases hia : i = a
      · subst hia; simp [haL, pauliMulIdx]
      · by_cases hiL : i ∈ L <;> simp [hia, hiL, pauliMulIdx]
    rw [hph, hid, one_smul]

private theorem list_prod_signed_pauli_symp {u : ℕ} (L : List (Fin u))
    (s : Fin u → Bool) (p : Fin u → Fin u → Fin 4) :
    ∃ (c : ℂ) (r : Fin u → Fin 4),
      (L.map fun a => (if s a then (-1 : ℂ) else 1) • pauliString (p a)).prod =
        c • pauliString r ∧
      (fun i : Fin u => pauliSympPair (r i)) =
        (L.map fun a => fun i : Fin u => pauliSympPair (p a i)).sum := by
  induction L with
  | nil =>
    refine ⟨1, fun _ => 0, ?_, ?_⟩
    · simp [pauliString_zero]
    · funext i; simp [pauliSympPair]
  | cons a L ih =>
    rcases ih with ⟨c, r, hprod, hsym⟩
    refine ⟨((if s a then (-1 : ℂ) else 1) * c) *
      ∏ i : Fin u, pauliMulPhase (p a i) (r i),
      fun i => pauliMulIdx (p a i) (r i), ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, hprod, smul_mul_smul_comm,
        pauliString_mul_eq, smul_smul]
    · funext i
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, sympPair_pauliMulIdx]
      rw [← hsym]

/-- Any `u` pairwise-commuting signed `u`-qubit Pauli operators whose symplectic vectors are
`𝔽₂`-linearly independent map under a single global Clifford `C ∈ Clif(u)` to
`+ Z_0, ..., + Z_{u-1}`. -/
theorem isotropic_frame_to_clifford {u : ℕ}
    (s : Fin u → Bool) (p : Fin u → Fin u → Fin 4)
    (hcomm : ∀ a b : Fin u, sympForm (p a) (p b) = 0)
    (hind : LinearIndependent (ZMod 2) (fun a : Fin u => fun i : Fin u => pauliSympPair (p a i))) :
    ∃ C : Matrix (QubitBasis u) (QubitBasis u) ℂ,
      IsCliffordUnitary u C ∧
      ∀ a : Fin u,
        C * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * Cᴴ =
          pauliString (singleSitePauli u a 3) := by
  suffices hstep : ∀ k : ℕ, k ≤ u →
      ∃ C : Matrix (QubitBasis u) (QubitBasis u) ℂ,
        IsCliffordUnitary u C ∧
        ∀ a : Fin u, a.1 < k →
          C * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * Cᴴ =
            pauliString (singleSitePauli u a 3) by
    rcases hstep u le_rfl with ⟨C, hC, hall⟩
    exact ⟨C, hC, fun a => hall a a.2⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, isCliffordUnitary_one u, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk_le
    rcases ih (Nat.le_of_succ_le hk_le) with ⟨C, hC, hall⟩
    let qk : Fin u := ⟨k, hk_le⟩
    rcases hC.2 (p qk) with ⟨sk', q, hq⟩
    have hraw_lt : ∀ a : Fin u, a.1 < k →
        C * pauliString (p a) * Cᴴ =
          (if s a then (-1 : ℂ) else 1) • pauliString (singleSitePauli u a 3) := by
      intro a ha
      have h1 := hall a ha
      rw [conj_smul_pauliString] at h1
      have := congr_arg (fun X => (if s a then (-1 : ℂ) else 1) • X) h1
      rw [smul_smul] at this
      have hss : (if s a then (-1 : ℂ) else 1) * (if s a then (-1 : ℂ) else 1) = 1 := by
        cases s a <;> norm_num
      rwa [hss, one_smul] at this
    have hx_lt : ∀ a : Fin u, a.1 < k → pauliXVec q a = 0 := by
      intro a ha
      rw [← sympForm_singleSitePauli_three_left,
        clifford_conj_sympForm hC.1 (hraw_lt a ha) hq, hcomm a qk]
    have hCC : C * Cᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hC.1)
    have hC'C : Cᴴ * C = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hC.1)
    have hi₀_ex : ∃ i₀ : Fin u, k ≤ i₀.1 ∧ q i₀ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      let S : Finset (Fin u) := Finset.univ.filter fun a : Fin u => a.1 < k ∧ q a = 3
      let L : List (Fin u) := S.toList
      have hnd : L.Nodup := Finset.nodup_toList S
      have hq_eq : q = fun i : Fin u => if i ∈ L then 3 else 0 := by
        funext i
        have hmem : i ∈ L ↔ i.1 < k ∧ q i = 3 := by
          simp [L, S]
        by_cases hik : i.1 < k
        · have hx0 := hx_lt i hik
          simp only [pauliXVec] at hx0
          have h03 : q i = 0 ∨ q i = 3 := by
            generalize q i = b at hx0 ⊢
            fin_cases b
            · exact Or.inl rfl
            · simp [pauliSympPair] at hx0
            · simp [pauliSympPair] at hx0
            · exact Or.inr rfl
          rcases h03 with h0 | h3
          · have hnot : i ∉ L := fun hm => by rw [(hmem.mp hm).2] at h0; exact absurd h0 (by decide)
            simp [hnot, h0]
          · have hin : i ∈ L := hmem.mpr ⟨hik, h3⟩
            simp [hin, h3]
        · have h0 := hall0 i (by omega)
          have hnot : i ∉ L := fun hm => hik (hmem.mp hm).1
          simp [hnot, h0]
      have hprodZ : (L.map fun a => pauliString (singleSitePauli u a 3)).prod = pauliString q := by
        rw [list_prod_singleSite_three L hnd, ← hq_eq]
      have hconj_back : ∀ a : Fin u, a.1 < k →
          Cᴴ * pauliString (singleSitePauli u a 3) * C =
            (if s a then (-1 : ℂ) else 1) • pauliString (p a) := by
        intro a ha
        rw [← hall a ha]
        calc Cᴴ * (C * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * Cᴴ) * C
            = (Cᴴ * C) * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * (Cᴴ * C) := by
                simp only [Matrix.mul_assoc]
          _ = (if s a then (-1 : ℂ) else 1) • pauliString (p a) := by
                rw [hC'C, Matrix.one_mul, Matrix.mul_one]
      have hconj_qk : Cᴴ * pauliString q * C =
          (if sk' then (-1 : ℂ) else 1) • pauliString (p qk) := by
        have h1 : Cᴴ * ((if sk' then (-1 : ℂ) else 1) • pauliString q) * C = pauliString (p qk) := by
          rw [← hq]
          calc Cᴴ * (C * pauliString (p qk) * Cᴴ) * C
              = (Cᴴ * C) * pauliString (p qk) * (Cᴴ * C) := by simp only [Matrix.mul_assoc]
            _ = pauliString (p qk) := by rw [hC'C, Matrix.one_mul, Matrix.mul_one]
        rw [Matrix.mul_smul, Matrix.smul_mul] at h1
        have := congr_arg (fun X => (if sk' then (-1 : ℂ) else 1) • X) h1
        rw [smul_smul] at this
        have hss : (if sk' then (-1 : ℂ) else 1) * (if sk' then (-1 : ℂ) else 1) = 1 := by
          cases sk' <;> norm_num
        rwa [hss, one_smul] at this
      have hback := list_prod_conj_unitary hCC hC'C
        (L.map fun a => pauliString (singleSitePauli u a 3))
      rw [hprodZ, hconj_qk, List.map_map] at hback
      have hmap_congr : List.map ((fun A => Cᴴ * A * C) ∘ fun a => pauliString (singleSitePauli u a 3)) L =
          List.map (fun a => (if s a then (-1 : ℂ) else 1) • pauliString (p a)) L := by
        refine List.map_congr_left fun a ha => ?_
        have hlt : a.1 < k := by
          have : a ∈ S := Finset.mem_toList.mp ha
          exact (Finset.mem_filter.mp this).2.1
        exact hconj_back a hlt
      rw [hmap_congr] at hback
      rcases list_prod_signed_pauli_symp L s p with ⟨c, r, hr_prod, hr_sym⟩
      rw [hr_prod] at hback
      have hp_eq_r : p qk = r := by
        have hsm : pauliString (p qk) =
            ((if sk' then (-1 : ℂ) else 1) * c) • pauliString r := by
          have := congr_arg (fun X => (if sk' then (-1 : ℂ) else 1) • X) hback
          simp only [smul_smul] at this
          have hss : (if sk' then (-1 : ℂ) else 1) * (if sk' then (-1 : ℂ) else 1) = 1 := by
            cases sk' <;> norm_num
          rwa [hss, one_smul] at this
        exact eq_pauliIdx_of_pauliString_eq_smul hsm
      have hsum_finset : (L.map fun a => fun i : Fin u => pauliSympPair (p a i)).sum =
          ∑ a ∈ S, (fun i : Fin u => pauliSympPair (p a i)) := by
        rw [← List.sum_toFinset _ hnd]
        have htf : L.toFinset = S := Finset.toList_toFinset S
        rw [htf]
      have hlin_dep : ∑ a : Fin u,
          (if a = qk then (1 : ZMod 2) else if a ∈ S then (1 : ZMod 2) else 0) •
            (fun i : Fin u => pauliSympPair (p a i)) = 0 := by
        have hqk_notS : qk ∉ S := by
          simp [S, qk]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ qk)]
        simp only [↓reduceIte, one_smul]
        have herase : (∑ x ∈ Finset.univ.erase qk,
            (if x = qk then (1 : ZMod 2) else if x ∈ S then 1 else 0) •
              (fun i : Fin u => pauliSympPair (p x i))) =
            ∑ a ∈ S, (fun i : Fin u => pauliSympPair (p a i)) := by
          have hsub : S ⊆ Finset.univ.erase qk := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => hqk_notS (h ▸ hx), Finset.mem_univ x⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hne : x ≠ qk := fun h => hqk_notS (h ▸ hx)
            simp [hne, hx]
          · intro x hx hnot
            have hne : x ≠ qk := (Finset.mem_erase.mp hx).1
            simp [hne, hnot]
        rw [herase, ← hsum_finset, ← hr_sym, ← hp_eq_r]
        ext i <;> exact zmod2_add_self _
      have hcoeff0 := Fintype.linearIndependent_iff.mp hind
        (fun a : Fin u => if a = qk then (1 : ZMod 2) else if a ∈ S then 1 else 0) hlin_dep qk
      simp at hcoeff0
    rcases align_single_z_above_k hk_le (xor (s qk) sk') q hx_lt hi₀_ex with
      ⟨U₁, hU₁, hU₁_fixZ, _, hU₁_target⟩
    refine ⟨U₁ * C, isCliffordUnitary_mul hU₁ hC, ?_⟩
    intro a ha_succ
    by_cases ha_lt : a.1 < k
    · calc (U₁ * C) * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * (U₁ * C)ᴴ
          = U₁ * (C * ((if s a then (-1 : ℂ) else 1) • pauliString (p a)) * Cᴴ) * U₁ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = pauliString (singleSitePauli u a 3) := by
              rw [hall a ha_lt, hU₁_fixZ a ha_lt]
    · have hak : a = qk := Fin.ext (by dsimp [qk]; omega)
      subst hak
      calc (U₁ * C) * ((if s qk then (-1 : ℂ) else 1) • pauliString (p qk)) * (U₁ * C)ᴴ
          = U₁ * ((if s qk then (-1 : ℂ) else 1) • (C * pauliString (p qk) * Cᴴ)) * U₁ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_assoc]
        _ = U₁ * ((if xor (s qk) sk' then (-1 : ℂ) else 1) • pauliString q) * U₁ᴴ := by
              rw [hq, smul_smul]
              congr 2
              cases s qk <;> cases sk' <;> norm_num
        _ = pauliString (singleSitePauli u qk 3) := hU₁_target

end TruthMines.Results.UnboundedAncillaMagicHamiltonians
