/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.PermutationClifford

/-!
# Single-site Pauli operators and elementary transvections

The elementary Clifford conjugations and binary coordinate transvections underlying exact signed symplectic frame alignment.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.InformationTheory.Quantum

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open TruthMines.Core
open TruthMines.Core.LinearAlgebra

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
      rw [hrest, add_assoc, CharTwo.add_self_eq_zero, add_zero]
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
    rw [hzero, add_zero, CharTwo.add_self_eq_zero, Pi.single_eq_of_ne hi]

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
    · simp only [hi, ↓reduceIte, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  LinearEquiv.ofLinearMap g g (LinearMap.ext hinv) (LinearMap.ext hinv)

theorem zmod2TransvectionX_target {M : ℕ} (q : Fin M) (x : Fin M → ZMod 2) (hxq : x q = 1) :
    zmod2TransvectionX q x hxq x = Pi.single q 1 := by
  funext i
  change (if i = q then x q else x i + x i * x q) = (Pi.single q 1 : Fin M → ZMod 2) i
  by_cases hi : i = q
  · subst hi; simp [hxq]
  · simp [hi, hxq, CharTwo.add_self_eq_zero]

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

end TruthMines.Core.InformationTheory.Quantum
