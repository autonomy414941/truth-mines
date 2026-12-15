import TruthMines.AndrewsCurtisConjecture.BaumslagSolitarTransvections
import TruthMines.AndrewsCurtisConjecture.NielsenAutF2Generation

/-!
# Solitar–Burns–Macedońska Two-Parameter Tower and Parametric `P₁(n) ~_{AC} P₆(n)` Theorem

This module builds on `BaumslagSolitarTransvections` to prove two new infinite-family theorems in
Andrews–Curtis theory:

1. **Full `Aut⁺(F₂)`-Invariance of the Two-Parameter Solitar–Burns–Macedońska Family `SBM(m, n)`
   and Full `Aut(F₂)`-Invariance on the Diagonal `SBM(n, n)` (`∀ m n : ℤ`)**:
   For `SBM(m, n) = ⟨x, y | x⁻¹ y^n x = y^(n+1), y⁻¹ x^m y = x^(m+1)⟩`, every orientation-preserving
   automorphism `φ ∈ AutPlusF2` satisfies `ACEquiv (applyAut φ (SBM m n)) (SBM m n)`, and on the
   diagonal `m = n` (and anti-diagonal `n = -(m + 1)`) every `φ ∈ NielsenAutF2` satisfies
   `ACEquiv (applyAut φ (SBM n n)) (SBM n n)`—including `n = 2` (Solitar / Johnson 1980 /
   Burns–Macedońska 1993 Candidate #1, length-14 frontier class `14_2`).

2. **Closed-Form Parametric `P₁(n) ~_{AC} P₆(n)` Equivalence and Full `Aut(F₂)`-Invariance of
   `SBM(2, n)` for All `n : ℤ`**:
   For `P₁(n) = MS(n, x⁻² y⁻¹ x² y)` and `P₆(n) = MS(n, y x² y⁻¹ x⁻²)`, we construct an explicit
   inductive Andrews–Curtis chain proving `ACEquiv (millerSchuppP1 n) (millerSchuppP6 n)` and full
   `NielsenAutF2`-invariance of `SBM(2, n)` for every integer `n : ℤ`. This generalizes Carreras's
   July 2026 machine certificate (`n = 2`) to all `n : ℤ` and collapses open classes `22_2 = 22_3`
   (`n = 6`) and `24_2 = 24_3` (`n = 7`) in the Fagan–Tarquini–Shehper–Gukov ICML 2026 benchmark.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: Two-Relator Elementary Move Helpers -/

lemma acEquiv_conj_slot0 (u v c : FreeGroup (Fin 2)) {u' : FreeGroup (Fin 2)}
    (h : c * u * c⁻¹ = u') :
    ACEquiv ![u, v] ![u', v] := by
  have hc := acEquiv_conjWord (![u, v] : BalancedPresentation 2) 0 c
  have hEq : updateRelator (![u, v] : BalancedPresentation 2) 0 (c * u * c⁻¹) = ![u', v] := by
    funext i; fin_cases i
    · change updateRelator (![u, v] : BalancedPresentation 2) 0 (c * u * c⁻¹) 0 = u'
      rw [updateRelator_same, h]
    · change updateRelator (![u, v] : BalancedPresentation 2) 0 (c * u * c⁻¹) 1 = v
      rw [updateRelator_other _ _ (by decide)]; rfl
  exact hEq ▸ hc

lemma acEquiv_conj_slot1 (u v c : FreeGroup (Fin 2)) {v' : FreeGroup (Fin 2)}
    (h : c * v * c⁻¹ = v') :
    ACEquiv ![u, v] ![u, v'] := by
  have hc := acEquiv_conjWord (![u, v] : BalancedPresentation 2) 1 c
  have hEq : updateRelator (![u, v] : BalancedPresentation 2) 1 (c * v * c⁻¹) = ![u, v'] := by
    funext i; fin_cases i
    · change updateRelator (![u, v] : BalancedPresentation 2) 1 (c * v * c⁻¹) 0 = u
      rw [updateRelator_other _ _ (by decide)]; rfl
    · change updateRelator (![u, v] : BalancedPresentation 2) 1 (c * v * c⁻¹) 1 = v'
      rw [updateRelator_same, h]
  exact hEq ▸ hc

lemma acEquiv_inv_slot0 (u v : FreeGroup (Fin 2)) {u' : FreeGroup (Fin 2)}
    (h : u⁻¹ = u') :
    ACEquiv ![u, v] ![u', v] := by
  have hi := ACEquiv.single (ACStep.invert (![u, v] : BalancedPresentation 2) 0)
  have hEq : updateRelator (![u, v] : BalancedPresentation 2) 0 u⁻¹ = ![u', v] := by
    funext i; fin_cases i
    · change updateRelator (![u, v] : BalancedPresentation 2) 0 u⁻¹ 0 = u'
      rw [updateRelator_same, h]
    · change updateRelator (![u, v] : BalancedPresentation 2) 0 u⁻¹ 1 = v
      rw [updateRelator_other _ _ (by decide)]; rfl
  exact hEq ▸ hi

lemma acEquiv_inv_slot1 (u v : FreeGroup (Fin 2)) {v' : FreeGroup (Fin 2)}
    (h : v⁻¹ = v') :
    ACEquiv ![u, v] ![u, v'] := by
  have hi := ACEquiv.single (ACStep.invert (![u, v] : BalancedPresentation 2) 1)
  have hEq : updateRelator (![u, v] : BalancedPresentation 2) 1 v⁻¹ = ![u, v'] := by
    funext i; fin_cases i
    · change updateRelator (![u, v] : BalancedPresentation 2) 1 v⁻¹ 0 = u
      rw [updateRelator_other _ _ (by decide)]; rfl
    · change updateRelator (![u, v] : BalancedPresentation 2) 1 v⁻¹ 1 = v'
      rw [updateRelator_same, h]
  exact hEq ▸ hi

lemma acEquiv_mul_slot0 (u v c : FreeGroup (Fin 2)) {u' : FreeGroup (Fin 2)}
    (h : u * (c * v * c⁻¹) = u') :
    ACEquiv ![u, v] ![u', v] := by
  have hm := acEquiv_mulRightConj (![u, v] : BalancedPresentation 2)
    (by decide : (0 : Fin 2) ≠ 1) c
  have hEq : updateRelator (![u, v] : BalancedPresentation 2) 0 (u * (c * v * c⁻¹)) =
      ![u', v] := by
    funext i; fin_cases i
    · change updateRelator (![u, v] : BalancedPresentation 2) 0 (u * (c * v * c⁻¹)) 0 = u'
      rw [updateRelator_same, h]
    · change updateRelator (![u, v] : BalancedPresentation 2) 0 (u * (c * v * c⁻¹)) 1 = v
      rw [updateRelator_other _ _ (by decide)]; rfl
  exact hEq ▸ hm

lemma acEquiv_mulInv_slot0 (u v c : FreeGroup (Fin 2)) {u' : FreeGroup (Fin 2)}
    (h : u * (c * v⁻¹ * c⁻¹) = u') :
    ACEquiv ![u, v] ![u', v] := by
  have hm := acEquiv_mulRightConjInv (![u, v] : BalancedPresentation 2)
    (by decide : (0 : Fin 2) ≠ 1) c
  have hEq : updateRelator (![u, v] : BalancedPresentation 2) 0 (u * (c * v⁻¹ * c⁻¹)) =
      ![u', v] := by
    funext i; fin_cases i
    · change updateRelator (![u, v] : BalancedPresentation 2) 0 (u * (c * v⁻¹ * c⁻¹)) 0 = u'
      rw [updateRelator_same, h]
    · change updateRelator (![u, v] : BalancedPresentation 2) 0 (u * (c * v⁻¹ * c⁻¹)) 1 = v
      rw [updateRelator_other _ _ (by decide)]; rfl
  exact hEq ▸ hm

lemma acEquiv_mul_slot1 (u v c : FreeGroup (Fin 2)) {v' : FreeGroup (Fin 2)}
    (h : v * (c * u * c⁻¹) = v') :
    ACEquiv ![u, v] ![u, v'] := by
  have hm := acEquiv_mulRightConj (![u, v] : BalancedPresentation 2)
    (by decide : (1 : Fin 2) ≠ 0) c
  have hEq : updateRelator (![u, v] : BalancedPresentation 2) 1 (v * (c * u * c⁻¹)) =
      ![u, v'] := by
    funext i; fin_cases i
    · change updateRelator (![u, v] : BalancedPresentation 2) 1 (v * (c * u * c⁻¹)) 0 = u
      rw [updateRelator_other _ _ (by decide)]; rfl
    · change updateRelator (![u, v] : BalancedPresentation 2) 1 (v * (c * u * c⁻¹)) 1 = v'
      rw [updateRelator_same, h]
  exact hEq ▸ hm

lemma acEquiv_mulInv_slot1 (u v c : FreeGroup (Fin 2)) {v' : FreeGroup (Fin 2)}
    (h : v * (c * u⁻¹ * c⁻¹) = v') :
    ACEquiv ![u, v] ![u, v'] := by
  have hm := acEquiv_mulRightConjInv (![u, v] : BalancedPresentation 2)
    (by decide : (1 : Fin 2) ≠ 0) c
  have hEq : updateRelator (![u, v] : BalancedPresentation 2) 1 (v * (c * u⁻¹ * c⁻¹)) =
      ![u, v'] := by
    funext i; fin_cases i
    · change updateRelator (![u, v] : BalancedPresentation 2) 1 (v * (c * u⁻¹ * c⁻¹)) 0 = u
      rw [updateRelator_other _ _ (by decide)]; rfl
    · change updateRelator (![u, v] : BalancedPresentation 2) 1 (v * (c * u⁻¹ * c⁻¹)) 1 = v'
      rw [updateRelator_same, h]
  exact hEq ▸ hm

/-- Chaining an `AutPlusF2` step onto an `ACEquiv` path starting at an `AutPlusF2`-invariant
presentation `P`. -/
lemma acEquiv_step_autPlus {P Q R : BalancedPresentation 2}
    (hPlus : ∀ ψ ∈ AutPlusF2, ACEquiv (applyAut ψ P) P)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ AutPlusF2)
    (hPQ : ACEquiv P Q) (hQR : ACEquiv (applyAut φ Q) R) :
    ACEquiv P R :=
  (hPlus φ hφ).symm.trans ((acEquiv_applyAut φ hPQ).trans hQR)

lemma applyAut_pair (φ : MulAut (FreeGroup (Fin 2))) {u v u' v' : FreeGroup (Fin 2)}
    (hu : φ u = u') (hv : φ v = v') :
    applyAut φ ![u, v] = ![u', v'] := by
  funext i; fin_cases i
  · exact hu
  · exact hv

/-! ### Section 2: The Two-Parameter Solitar–Burns–Macedońska Tower `SBM(m, n)` -/

/-- The two-parameter Solitar–Burns–Macedońska presentation
`SBM(m, n) = ⟨x, y | x⁻¹ y^n x (y^(n+1))⁻¹, y⁻¹ x^m y (x^(m+1))⁻¹⟩`. -/
def solitarBurnsMacedonska (m n : ℤ) : BalancedPresentation 2 :=
  ![baumslagSolitarRelator n, baumslagSolitarRelatorY m]

/-- **Theorem 2a (Universal `Aut⁺(F₂)`-Invariance of `SBM(m, n)`)**:
Every orientation-preserving automorphism `φ ∈ AutPlusF2` is realized by elementary Andrews–Curtis
moves on `solitarBurnsMacedonska m n` for all `m n : ℤ`. -/
theorem acEquiv_autPlus_solitarBurnsMacedonska (m n : ℤ)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ AutPlusF2) :
    ACEquiv (applyAut φ (solitarBurnsMacedonska m n)) (solitarBurnsMacedonska m n) :=
  acEquiv_of_autPlusF2
    (acEquiv_autTransvectionX_baumslagSolitar n (baumslagSolitarRelatorY m))
    (acEquiv_autTransvectionY_baumslagSolitarY_slot1 m (baumslagSolitarRelator n))
    hφ

/-- Generator swap `τ` exchanges the two parameters of `SBM(m, n)`:
`τ(SBM(m, n)) ~_{AC} SBM(n, m)`. -/
theorem acEquiv_autSwap_solitarBurnsMacedonska (m n : ℤ) :
    ACEquiv (applyAut autSwap (solitarBurnsMacedonska m n)) (solitarBurnsMacedonska n m) := by
  have hEq : applyAut autSwap (solitarBurnsMacedonska m n) =
      ![baumslagSolitarRelatorY n, baumslagSolitarRelator m] := by
    funext i; fin_cases i
    · exact autSwap_baumslagSolitarRelator n
    · exact autSwap_baumslagSolitarRelatorY m
  rw [hEq]
  exact acEquiv_swap_pair (baumslagSolitarRelatorY n) (baumslagSolitarRelator m)

/-- First-generator reflection `σ_x` reflects parameter `n` across `-1/2`:
`σ_x(SBM(m, n)) ~_{AC} SBM(m, -(n + 1))`. -/
theorem acEquiv_autInvertX_solitarBurnsMacedonska (m n : ℤ) :
    ACEquiv (applyAut autInvertX (solitarBurnsMacedonska m n))
      (solitarBurnsMacedonska m (-(n + 1))) := by
  have hEq : applyAut autInvertX (solitarBurnsMacedonska m n) =
      ![genX * genY ^ n * genX⁻¹ * (genY ^ (n + 1))⁻¹,
        genY⁻¹ * genX ^ (-m) * genY * genX ^ (m + 1)] := by
    refine applyAut_pair autInvertX ?_ ?_
    · simp only [baumslagSolitarRelator, map_mul, map_inv, map_zpow,
        autInvertX_genX, autInvertX_genY]
      group
    · simp only [baumslagSolitarRelatorY, map_mul, map_inv, map_zpow,
        autInvertX_genX, autInvertX_genY]
      group
  rw [hEq]
  have h0 : ACEquiv
      ![genX * genY ^ n * genX⁻¹ * (genY ^ (n + 1))⁻¹,
        genY⁻¹ * genX ^ (-m) * genY * genX ^ (m + 1)]
      ![baumslagSolitarRelator (-(n + 1)),
        genY⁻¹ * genX ^ (-m) * genY * genX ^ (m + 1)] :=
    acEquiv_conj_slot0 _ _ (genY ^ (-n) * genX⁻¹) (by
      dsimp only [baumslagSolitarRelator]
      group)
  have h1 : ACEquiv
      ![baumslagSolitarRelator (-(n + 1)),
        genY⁻¹ * genX ^ (-m) * genY * genX ^ (m + 1)]
      ![baumslagSolitarRelator (-(n + 1)),
        (genX ^ (m + 1))⁻¹ * genY⁻¹ * genX ^ m * genY] :=
    acEquiv_inv_slot1 _ _ (by group)
  have h2 : ACEquiv
      ![baumslagSolitarRelator (-(n + 1)),
        (genX ^ (m + 1))⁻¹ * genY⁻¹ * genX ^ m * genY]
      (solitarBurnsMacedonska m (-(n + 1))) :=
    acEquiv_conj_slot1 _ _ (genX ^ (m + 1)) (by
      dsimp only [baumslagSolitarRelatorY]
      group)
  exact h0.trans (h1.trans h2)

/-- Second-generator reflection `σ_y` reflects parameter `m` across `-1/2`:
`σ_y(SBM(m, n)) ~_{AC} SBM(-(m + 1), n)`. -/
theorem acEquiv_autInvertY_solitarBurnsMacedonska (m n : ℤ) :
    ACEquiv (applyAut autInvertY (solitarBurnsMacedonska m n))
      (solitarBurnsMacedonska (-(m + 1)) n) := by
  have hEq : applyAut autInvertY (solitarBurnsMacedonska m n) =
      ![genX⁻¹ * genY ^ (-n) * genX * genY ^ (n + 1),
        genY * genX ^ m * genY⁻¹ * (genX ^ (m + 1))⁻¹] := by
    refine applyAut_pair autInvertY ?_ ?_
    · simp only [baumslagSolitarRelator, map_mul, map_inv, map_zpow,
        autInvertY_genX, autInvertY_genY]
      group
    · simp only [baumslagSolitarRelatorY, map_mul, map_inv, map_zpow,
        autInvertY_genX, autInvertY_genY]
      group
  rw [hEq]
  have h0a : ACEquiv
      ![genX⁻¹ * genY ^ (-n) * genX * genY ^ (n + 1),
        genY * genX ^ m * genY⁻¹ * (genX ^ (m + 1))⁻¹]
      ![(genY ^ (n + 1))⁻¹ * genX⁻¹ * genY ^ n * genX,
        genY * genX ^ m * genY⁻¹ * (genX ^ (m + 1))⁻¹] :=
    acEquiv_inv_slot0 _ _ (by group)
  have h0b : ACEquiv
      ![(genY ^ (n + 1))⁻¹ * genX⁻¹ * genY ^ n * genX,
        genY * genX ^ m * genY⁻¹ * (genX ^ (m + 1))⁻¹]
      ![baumslagSolitarRelator n,
        genY * genX ^ m * genY⁻¹ * (genX ^ (m + 1))⁻¹] :=
    acEquiv_conj_slot0 _ _ (genY ^ (n + 1)) (by
      dsimp only [baumslagSolitarRelator]
      group)
  have h1 : ACEquiv
      ![baumslagSolitarRelator n,
        genY * genX ^ m * genY⁻¹ * (genX ^ (m + 1))⁻¹]
      (solitarBurnsMacedonska (-(m + 1)) n) :=
    acEquiv_conj_slot1 _ _ (genX ^ (-m) * genY⁻¹) (by
      dsimp only [baumslagSolitarRelatorY]
      group)
  exact h0a.trans (h0b.trans h1)

/-- Pure Andrews–Curtis duality `SBM(m, n) ~_{AC} SBM(-(m + 1), -(n + 1))` for all `m n : ℤ`,
since `ι = σ_x * σ_y ∈ Aut⁺(F₂)`. -/
theorem acEquiv_solitarBurnsMacedonska_neg_both (m n : ℤ) :
    ACEquiv (solitarBurnsMacedonska m n) (solitarBurnsMacedonska (-(m + 1)) (-(n + 1))) := by
  have hIot : ACEquiv (solitarBurnsMacedonska m n)
      (applyAut autInvertBoth (solitarBurnsMacedonska m n)) :=
    (acEquiv_autPlus_solitarBurnsMacedonska m n autInvertBoth_mem_autPlusF2).symm
  have hStep1 : ACEquiv
      (applyAut autInvertX (applyAut autInvertY (solitarBurnsMacedonska m n)))
      (applyAut autInvertX (solitarBurnsMacedonska (-(m + 1)) n)) :=
    acEquiv_applyAut autInvertX (acEquiv_autInvertY_solitarBurnsMacedonska m n)
  have hStep2 := acEquiv_autInvertX_solitarBurnsMacedonska (-(m + 1)) n
  exact hIot.trans (hStep1.trans hStep2)

/-- **Theorem 2b (Full `Aut(F₂)`-Invariance on the Diagonal `SBM(n, n)` for All `n : ℤ`)**:
Every automorphism `φ ∈ NielsenAutF2` is realized by elementary Andrews–Curtis moves on
`solitarBurnsMacedonska n n` for all `n : ℤ` (including `n = 2`, Solitar / Johnson 1980 /
Burns–Macedońska 1993 Candidate #1, class `14_2`). -/
theorem acEquiv_nielsenAutF2_solitarBurnsMacedonska_diag (n : ℤ)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ NielsenAutF2) :
    ACEquiv (applyAut φ (solitarBurnsMacedonska n n)) (solitarBurnsMacedonska n n) :=
  acEquiv_of_nielsenAutF2_of_swap
    (acEquiv_autTransvectionX_baumslagSolitar n (baumslagSolitarRelatorY n))
    (acEquiv_autSwap_solitarBurnsMacedonska n n)
    hφ

/-- Full `Aut(F₂)`-invariance on the anti-diagonal `SBM(n, -(n + 1))` for all `n : ℤ`. -/
theorem acEquiv_nielsenAutF2_solitarBurnsMacedonska_antidiag (n : ℤ)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ NielsenAutF2) :
    ACEquiv (applyAut φ (solitarBurnsMacedonska n (-(n + 1))))
      (solitarBurnsMacedonska n (-(n + 1))) := by
  have hIX : autInvertX ∈ NielsenAutF2 :=
    Subgroup.subset_closure (Or.inl (by simp))
  exact acEquiv_nielsenAutF2_of_applyAut hIX
    (acEquiv_autInvertX_solitarBurnsMacedonska n n).symm
    (fun ξ hξ => acEquiv_nielsenAutF2_solitarBurnsMacedonska_diag n hξ)
    hφ

/-- Degenerate parameter `n = 0`: `SBM(m, 0)` is Andrews–Curtis trivial for every `m : ℤ`. -/
theorem acTrivial_solitarBurnsMacedonska_zero_right (m : ℤ) :
    ACTrivial (solitarBurnsMacedonska m 0) := by
  have h0 : solitarBurnsMacedonska m 0 = ![genY⁻¹, baumslagSolitarRelatorY m] := by
    funext i; fin_cases i
    · change baumslagSolitarRelator 0 = genY⁻¹
      dsimp only [baumslagSolitarRelator]; group
    · rfl
  rw [ACTrivial, h0]
  have h1 : ACEquiv ![genY⁻¹, baumslagSolitarRelatorY m] ![genY, baumslagSolitarRelatorY m] :=
    acEquiv_inv_slot0 _ _ (by group)
  -- Eliminate the two occurrences of `y` in `y⁻¹ * x^m * y * (x^(m+1))⁻¹`
  have h2 : ACEquiv ![genY, baumslagSolitarRelatorY m]
      ![genY, genX ^ m * genY * (genX ^ (m + 1))⁻¹] :=
    acEquiv_mul_slot1 _ _ (genX ^ (m + 1) * genY⁻¹ * genX ^ (-m)) (by
      dsimp only [baumslagSolitarRelatorY]; group)
  have h3 : ACEquiv ![genY, genX ^ m * genY * (genX ^ (m + 1))⁻¹] ![genY, genX⁻¹] :=
    acEquiv_mulInv_slot1 _ _ (genX ^ (m + 1)) (by group)
  have h4 : ACEquiv ![genY, genX⁻¹] ![genY, genX] :=
    acEquiv_inv_slot1 _ _ (by group)
  have h5 : ACEquiv ![genY, genX] (trivialPresentation 2) := by
    have hs := acEquiv_swap_pair genY genX
    have hTriv : (![genX, genY] : BalancedPresentation 2) = trivialPresentation 2 := by
      funext i; fin_cases i <;> rfl
    rwa [hTriv] at hs
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Degenerate parameter `n = -1`: `SBM(m, -1)` is Andrews–Curtis trivial for every `m : ℤ`. -/
theorem acTrivial_solitarBurnsMacedonska_neg_one_right (m : ℤ) :
    ACTrivial (solitarBurnsMacedonska m (-1)) := by
  have hDual := acEquiv_solitarBurnsMacedonska_neg_both m (-1)
  have hSimp : (-( (-1 : ℤ) + 1)) = 0 := by omega
  rw [hSimp] at hDual
  exact hDual.trans (acTrivial_solitarBurnsMacedonska_zero_right (-(m + 1)))

/-! ### Section 3: Parametric Miller–Schupp Family `P₁(n)` and `P₆(n)` -/

/-- Parametric Miller–Schupp presentation `P₁(n) = MS(n, x⁻² y⁻¹ x² y)`. At `n = 2`, this is
Carreras's `P₁` and Fagan et al.'s class `14_2`; at `n = 6, 7`, Table-2/3 classes `22_3` and
`24_3`. -/
def millerSchuppP1 (n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY)

/-- Parametric Miller–Schupp presentation `P₆(n) = MS(n, y x² y⁻¹ x⁻²)`. At `n = 2`, this is
Carreras's `P₆`; at `n = 6, 7`, Fagan et al.'s Table-2/3 classes `22_2` and `24_2`. -/
def millerSchuppP6 (n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n (genY * genX ^ 2 * genY⁻¹ * genX⁻¹ ^ 2)

/-- `P₁(n)` is Andrews–Curtis equivalent to `SBM(2, n)` by conjugating slot `1` by `x³`. -/
theorem millerSchuppP1_acEquiv_solitarBurnsMacedonska (n : ℤ) :
    ACEquiv (millerSchuppP1 n) (solitarBurnsMacedonska 2 n) :=
  acEquiv_conj_slot1 _ _ (genX ^ 3) (by
    dsimp only [baumslagSolitarRelatorY]
    group)

/-- `P₆(n)` is Andrews–Curtis equivalent to `σ_y(P₁(n))` for every `n : ℤ`. -/
theorem millerSchuppP6_acEquiv_invertY_p1 (n : ℤ) :
    ACEquiv (millerSchuppP6 n) (applyAut autInvertY (millerSchuppP1 n)) := by
  have hRHS : applyAut autInvertY (millerSchuppP1 n) =
      ![genX⁻¹ * genY ^ (-n) * genX * genY ^ (n + 1),
        genX⁻¹ ^ 3 * genY * genX ^ 2 * genY⁻¹] := by
    refine applyAut_pair autInvertY ?_ ?_
    · simp only [baumslagSolitarRelator, map_mul, map_inv, map_zpow,
        autInvertY_genX, autInvertY_genY]
      group
    · simp only [map_mul, map_inv, map_pow, autInvertY_genX, autInvertY_genY]
      group
  rw [hRHS]
  have h0a : ACEquiv (millerSchuppP6 n)
      ![(genY ^ (n + 1)) * genX⁻¹ * genY ^ (-n) * genX,
        genX⁻¹ * (genY * genX ^ 2 * genY⁻¹ * genX⁻¹ ^ 2)] :=
    acEquiv_inv_slot0 _ _ (by
      dsimp only [baumslagSolitarRelator]; group)
  have h0b : ACEquiv
      ![(genY ^ (n + 1)) * genX⁻¹ * genY ^ (-n) * genX,
        genX⁻¹ * (genY * genX ^ 2 * genY⁻¹ * genX⁻¹ ^ 2)]
      ![genX⁻¹ * genY ^ (-n) * genX * genY ^ (n + 1),
        genX⁻¹ * (genY * genX ^ 2 * genY⁻¹ * genX⁻¹ ^ 2)] :=
    acEquiv_conj_slot0 _ _ ((genY ^ (n + 1))⁻¹) (by group)
  have h1 : ACEquiv
      ![genX⁻¹ * genY ^ (-n) * genX * genY ^ (n + 1),
        genX⁻¹ * (genY * genX ^ 2 * genY⁻¹ * genX⁻¹ ^ 2)]
      ![genX⁻¹ * genY ^ (-n) * genX * genY ^ (n + 1),
        genX⁻¹ ^ 3 * genY * genX ^ 2 * genY⁻¹] :=
    acEquiv_conj_slot1 _ _ (genX⁻¹ ^ 2) (by group)
  exact h0a.trans (h0b.trans h1)

/-- `P₁(n)` is invariant under all of `Aut⁺(F₂)` for every `n : ℤ`. -/
theorem acEquiv_autPlus_millerSchuppP1 (n : ℤ)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ AutPlusF2) :
    ACEquiv (applyAut φ (millerSchuppP1 n)) (millerSchuppP1 n) := by
  have h1 := acEquiv_applyAut φ (millerSchuppP1_acEquiv_solitarBurnsMacedonska n)
  have h2 := acEquiv_autPlus_solitarBurnsMacedonska 2 n hφ
  exact h1.trans (h2.trans (millerSchuppP1_acEquiv_solitarBurnsMacedonska n).symm)

/-- Reflection `autInvertY` normalizes `AutPlusF2`, so `P₆(n) ~_{AC} σ_y(P₁(n))` is also invariant
under all of `Aut⁺(F₂)` for every `n : ℤ`. -/
lemma autInvertY_conj_mem_autPlusF2 {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ AutPlusF2) :
    autInvertY * φ * autInvertY ∈ AutPlusF2 := by
  have hIY2 : autInvertY * autInvertY = 1 := by
    apply mulAut_f2_ext <;> simp
  induction hφ using Subgroup.closure_induction with
  | mem ψ hψ =>
    rcases hψ with hpair | ⟨c, rfl⟩
    · rcases hpair with rfl | hty
      · have hEq : autInvertY * autTransvectionX * autInvertY = autTransvectionX⁻¹ := by
          apply mulAut_f2_ext
          · rw [autTransvectionX_inv_genX]; simp
          · rw [autTransvectionX_inv_genY]; simp
        rw [hEq]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl (Set.mem_insert _ _)))
      · rw [Set.mem_singleton_iff] at hty
        subst hty
        have hEq : autInvertY * autTransvectionY * autInvertY =
            innerAut genX⁻¹ * autTransvectionY⁻¹ := by
          apply mulAut_f2_ext
          · change (autInvertY * autTransvectionY * autInvertY) genX =
              innerAut genX⁻¹ (autTransvectionY⁻¹ genX)
            rw [autTransvectionY_inv_genX]
            simp
          · change (autInvertY * autTransvectionY * autInvertY) genY =
              innerAut genX⁻¹ (autTransvectionY⁻¹ genY)
            rw [autTransvectionY_inv_genY]
            simp; group
        rw [hEq]
        exact Subgroup.mul_mem _
          (Subgroup.subset_closure (Or.inr ⟨genX⁻¹, rfl⟩))
          (Subgroup.inv_mem _
            (Subgroup.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    · have hEq : autInvertY * innerAut c * autInvertY = innerAut (autInvertY c) := by
        apply mulAut_f2_ext <;> simp
      rw [hEq]
      exact Subgroup.subset_closure (Or.inr ⟨autInvertY c, rfl⟩)
  | one =>
    rw [mul_one, hIY2]
    exact Subgroup.one_mem _
  | mul ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    have hAssoc : autInvertY * (ψ₁ * ψ₂) * autInvertY =
        (autInvertY * ψ₁ * autInvertY) * (autInvertY * ψ₂ * autInvertY) := by
      calc autInvertY * (ψ₁ * ψ₂) * autInvertY
          = autInvertY * ψ₁ * 1 * ψ₂ * autInvertY := by group
        _ = autInvertY * ψ₁ * (autInvertY * autInvertY) * ψ₂ * autInvertY := by rw [hIY2]
        _ = (autInvertY * ψ₁ * autInvertY) * (autInvertY * ψ₂ * autInvertY) := by group
    rw [hAssoc]
    exact Subgroup.mul_mem _ ih₁ ih₂
  | inv ψ _ ih =>
    have hInv : (autInvertY * ψ * autInvertY)⁻¹ = autInvertY * ψ⁻¹ * autInvertY := by
      have hIYinv : autInvertY⁻¹ = autInvertY :=
        inv_eq_of_mul_eq_one_right hIY2
      calc (autInvertY * ψ * autInvertY)⁻¹
          = autInvertY⁻¹ * ψ⁻¹ * autInvertY⁻¹ := by group
        _ = autInvertY * ψ⁻¹ * autInvertY := by rw [hIYinv]
    rw [← hInv]
    exact Subgroup.inv_mem _ ih

theorem acEquiv_autPlus_millerSchuppP6 (n : ℤ)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ AutPlusF2) :
    ACEquiv (applyAut φ (millerSchuppP6 n)) (millerSchuppP6 n) := by
  have hIY2 : autInvertY * autInvertY = 1 := by
    apply mulAut_f2_ext <;> simp
  have h1 : ACEquiv (applyAut φ (millerSchuppP6 n))
      (applyAut φ (applyAut autInvertY (millerSchuppP1 n))) :=
    acEquiv_applyAut φ (millerSchuppP6_acEquiv_invertY_p1 n)
  let ψ := autInvertY * φ * autInvertY
  have hψ : ψ ∈ AutPlusF2 := autInvertY_conj_mem_autPlusF2 hφ
  have h2 : ACEquiv (applyAut autInvertY (applyAut ψ (millerSchuppP1 n)))
      (applyAut autInvertY (millerSchuppP1 n)) :=
    acEquiv_applyAut autInvertY (acEquiv_autPlus_millerSchuppP1 n hψ)
  have hEq : applyAut autInvertY (applyAut ψ (millerSchuppP1 n)) =
      applyAut φ (applyAut autInvertY (millerSchuppP1 n)) := by
    dsimp only [ψ]
    simp only [← applyAut_mul]
    have hmul : autInvertY * (autInvertY * φ * autInvertY) = φ * autInvertY := by
      calc autInvertY * (autInvertY * φ * autInvertY)
          = (autInvertY * autInvertY) * φ * autInvertY := by group
        _ = φ * autInvertY := by rw [hIY2, one_mul]
    rw [hmul]
  rw [hEq] at h2
  exact h1.trans (h2.trans (millerSchuppP6_acEquiv_invertY_p1 n).symm)

/-! ### Section 4: Closed-Form Parametric Proof of `P₁(n) ~_{AC} P₆(n)` and Full `Aut(F₂)`-Invariance
of `SBM(2, n)` for All `n : ℤ` -/

lemma autTransvectionY_zpow_genX (m : ℤ) : (autTransvectionY ^ m) genX = genX := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, MulAut.mul_apply, autTransvectionY_genX, ih]
  | pred k ih =>
    have hsub : -(↑k : ℤ) - 1 = -(↑k : ℤ) + (-1) := rfl
    rw [hsub, zpow_add, MulAut.mul_apply, zpow_neg_one, autTransvectionY_inv_genX, ih]

lemma autTransvectionY_zpow_genY (m : ℤ) : (autTransvectionY ^ m) genY = genY * genX ^ m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, MulAut.mul_apply, autTransvectionY_genY, map_mul, ih,
      autTransvectionY_zpow_genX]
    group
  | pred k ih =>
    have hsub : -(↑k : ℤ) - 1 = -(↑k : ℤ) + (-1) := rfl
    rw [hsub, zpow_add, MulAut.mul_apply, zpow_neg_one, autTransvectionY_inv_genY,
      map_mul, map_inv, ih, autTransvectionY_zpow_genX]
    group

/-- Auxiliary compound word `x * y²` appearing in the inductive ladder of Theorem 3. -/
private def wordXYY : FreeGroup (Fin 2) :=
  genX * genY ^ 2

/-- Auxiliary compound word `x⁻¹ * y⁻²` appearing in the inductive ladder of Theorem 3. -/
private def wordXiYYi : FreeGroup (Fin 2) :=
  genX⁻¹ * (genY ^ 2)⁻¹

/-- Fixed anchor relator `u₆ = x³ * y * x⁻² * y` of the inductive ladder. -/
private def ladderAnchor : FreeGroup (Fin 2) :=
  genX ^ 3 * genY * (genX ^ 2)⁻¹ * genY

/-- Two-parameter ladder word `L(a, b) = x² * (x y²)^a * x * y⁴ * (x⁻¹ y⁻²)^b * x⁻¹ * y⁻¹`. -/
private def ladderWord (a b : ℕ) : FreeGroup (Fin 2) :=
  genX ^ 2 * wordXYY ^ a * genX * genY ^ 4 * wordXiYYi ^ b * genX⁻¹ * genY⁻¹

/-- Single step `(a + 1, b) ↦ (a, b + 1)` of the inductive ladder against fixed `ladderAnchor`. -/
private lemma acEquiv_ladder_step (a b : ℕ) :
    ACEquiv ![ladderAnchor, ladderWord (a + 1) b] ![ladderAnchor, ladderWord a (b + 1)] := by
  let mid : FreeGroup (Fin 2) :=
    genX ^ 2 * genY * wordXYY ^ a * genX * genY ^ 4 * wordXiYYi ^ (b + 1)
  let c1 : FreeGroup (Fin 2) :=
    genY * genX * (wordXiYYi ^ b)⁻¹ * (genY ^ 2)⁻¹ * (wordXYY ^ a * wordXYY)⁻¹ *
      (genY ^ 2)⁻¹ * (genX ^ 3)⁻¹
  have h1a : ACEquiv ![ladderAnchor, ladderWord (a + 1) b]
      ![ladderAnchor, genY⁻¹ * mid * genY] := by
    refine acEquiv_mulInv_slot1 _ _ c1 ?_
    dsimp only [ladderAnchor, ladderWord, mid, c1]
    rw [pow_succ' wordXYY a, pow_succ wordXiYYi b]
    dsimp only [wordXYY, wordXiYYi]
    group
  have h1b : ACEquiv ![ladderAnchor, genY⁻¹ * mid * genY] ![ladderAnchor, mid] :=
    acEquiv_conj_slot1 _ _ genY (by group)
  let c2 : FreeGroup (Fin 2) :=
    (wordXiYYi ^ (b + 1))⁻¹ * (genY ^ 2)⁻¹ * (wordXYY ^ a)⁻¹ * (genY ^ 2)⁻¹ * (genX ^ 3)⁻¹ * genY
  have h2a : ACEquiv ![ladderAnchor, mid]
      ![ladderAnchor, (genY * genX)⁻¹ * ladderWord a (b + 1) * (genY * genX)] := by
    refine acEquiv_mulInv_slot1 _ _ c2 ?_
    have hComm : wordXYY ^ a * genX * genY ^ 4 = genX * genY ^ 2 * wordXYY ^ a * genY ^ 2 := by
      have hc : wordXYY ^ a * wordXYY = wordXYY * wordXYY ^ a := by
        rw [← pow_succ, pow_succ']
      dsimp only [wordXYY] at hc ⊢
      calc (genX * genY ^ 2) ^ a * genX * genY ^ 4
          = ((genX * genY ^ 2) ^ a * (genX * genY ^ 2)) * genY ^ 2 := by group
        _ = ((genX * genY ^ 2) * (genX * genY ^ 2) ^ a) * genY ^ 2 := by rw [hc]
        _ = genX * genY ^ 2 * (genX * genY ^ 2) ^ a * genY ^ 2 := by group
    dsimp only [ladderAnchor, ladderWord, mid, c2]
    have hMid : genX ^ 2 * genY * wordXYY ^ a * genX * genY ^ 4 * wordXiYYi ^ (b + 1) =
        genX ^ 2 * genY * (wordXYY ^ a * genX * genY ^ 4) * wordXiYYi ^ (b + 1) := by group
    have hRhs : (genY * genX)⁻¹ *
        (genX ^ 2 * wordXYY ^ a * genX * genY ^ 4 * wordXiYYi ^ (b + 1) * genX⁻¹ * genY⁻¹) *
        (genY * genX) =
        (genY * genX)⁻¹ *
        (genX ^ 2 * (wordXYY ^ a * genX * genY ^ 4) * wordXiYYi ^ (b + 1) * genX⁻¹ * genY⁻¹) *
        (genY * genX) := by group
    rw [hMid, hRhs, hComm]
    group
  have h2b : ACEquiv ![ladderAnchor, (genY * genX)⁻¹ * ladderWord a (b + 1) * (genY * genX)]
      ![ladderAnchor, ladderWord a (b + 1)] :=
    acEquiv_conj_slot1 _ _ (genY * genX) (by group)
  exact h1a.trans (h1b.trans (h2a.trans h2b))

/-- Full `d`-step inductive ladder `(d, 0) ↦ (0, d)`. -/
private lemma acEquiv_ladder_all (d : ℕ) :
    ∀ b : ℕ, ACEquiv ![ladderAnchor, ladderWord d b] ![ladderAnchor, ladderWord 0 (d + b)] := by
  induction d with
  | zero =>
    intro b
    rw [Nat.zero_add]
    exact ACEquiv.refl _
  | succ a ih =>
    intro b
    have hStep := acEquiv_ladder_step a b
    have hRest := ih (b + 1)
    have hAdd : a + (b + 1) = a + 1 + b := by omega
    rw [hAdd] at hRest
    exact hStep.trans hRest

/-- Post-ladder two-substitution exit from `ladderWord 0 d` to
`x² * y² * (x⁻¹ y⁻²)^(d + 1) * x⁻¹ * y⁻¹`. -/
private lemma acEquiv_post_ladder (d : ℕ) :
    ACEquiv ![ladderAnchor, ladderWord 0 d]
      ![ladderAnchor, genX ^ 2 * genY ^ 2 * wordXiYYi ^ (d + 1) * genX⁻¹ * genY⁻¹] := by
  let end1 : FreeGroup (Fin 2) := genX ^ 2 * genY ^ 3 * wordXiYYi ^ (d + 1)
  let cPost1 : FreeGroup (Fin 2) :=
    genY * genX * (wordXiYYi ^ d)⁻¹ * (genY ^ 4)⁻¹ * (genX ^ 3)⁻¹
  have h1a : ACEquiv ![ladderAnchor, ladderWord 0 d] ![ladderAnchor, genY⁻¹ * end1 * genY] := by
    refine acEquiv_mulInv_slot1 _ _ cPost1 ?_
    dsimp only [ladderAnchor, ladderWord, end1, cPost1]
    rw [pow_zero, mul_one, pow_succ wordXiYYi d]
    dsimp only [wordXiYYi]
    group
  have h1b : ACEquiv ![ladderAnchor, genY⁻¹ * end1 * genY] ![ladderAnchor, end1] :=
    acEquiv_conj_slot1 _ _ genY (by group)
  let end2 : FreeGroup (Fin 2) := genX ^ 2 * genY ^ 2 * wordXiYYi ^ (d + 1) * genX⁻¹ * genY⁻¹
  let cPost2 : FreeGroup (Fin 2) :=
    (wordXiYYi ^ (d + 1))⁻¹ * (genY ^ 2)⁻¹ * (genX ^ 2)⁻¹ * genY
  have h2a : ACEquiv ![ladderAnchor, end1]
      ![ladderAnchor, (genY * genX)⁻¹ * end2 * (genY * genX)] := by
    refine acEquiv_mulInv_slot1 _ _ cPost2 ?_
    dsimp only [ladderAnchor, end1, end2, cPost2]
    group
  have h2b : ACEquiv ![ladderAnchor, (genY * genX)⁻¹ * end2 * (genY * genX)]
      ![ladderAnchor, end2] :=
    acEquiv_conj_slot1 _ _ (genY * genX) (by group)
  exact h1a.trans (h1b.trans (h2a.trans h2b))

/-- Orientation-preserving automorphism `φ₄ = ι * θ̃⁻² : (x, y) ↦ (x⁻¹ y², y⁻¹)` in `Aut⁺(F₂)`. -/
private def autLadderExit : MulAut (FreeGroup (Fin 2)) :=
  autInvertBoth * (autTransvectionX⁻¹ * autTransvectionX⁻¹)

private lemma autLadderExit_mem_autPlusF2 : autLadderExit ∈ AutPlusF2 := by
  have hTXi : autTransvectionX⁻¹ ∈ AutPlusF2 :=
    Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl (Set.mem_insert _ _)))
  exact Subgroup.mul_mem _ autInvertBoth_mem_autPlusF2 (Subgroup.mul_mem _ hTXi hTXi)

private lemma autLadderExit_genX : autLadderExit genX = genX⁻¹ * genY ^ 2 := by
  simp only [autLadderExit, MulAut.mul_apply, autTransvectionX_inv_genX, map_mul, map_inv,
    autTransvectionX_inv_genY, autInvertBoth_genX, autInvertBoth_genY, pow_two]
  group

private lemma autLadderExit_genY : autLadderExit genY = genY⁻¹ := by
  simp only [autLadderExit, MulAut.mul_apply, autTransvectionX_inv_genY, autInvertBoth_genY]

private lemma autLadderExit_pow_wordXiYYi (m : ℕ) :
    autLadderExit (wordXiYYi ^ m) = (genY ^ 2)⁻¹ * genX ^ (m : ℤ) * genY ^ 2 := by
  induction m with
  | zero =>
    simp only [pow_zero, map_one, Nat.cast_zero, zpow_zero]
    group
  | succ k ih =>
    rw [pow_succ, map_mul, ih]
    dsimp only [wordXiYYi]
    simp only [map_mul, map_inv, map_pow, autLadderExit_genX, autLadderExit_genY, Nat.cast_add,
      Nat.cast_one]
    group

/-- **Theorem 3a (Positive-Parameter Closed-Form `P₁(n) ~_{AC} P₆(n)` Equivalence)**:
For every `d : ℕ` (setting `n = d + 1 ≥ 1`), `millerSchuppP1 (d + 1)` is Andrews–Curtis equivalent
to `millerSchuppP6 (d + 1)`. -/
theorem millerSchuppP1_acEquiv_millerSchuppP6_nat_succ (d : ℕ) :
    ACEquiv (millerSchuppP1 ((d : ℤ) + 1)) (millerSchuppP6 ((d : ℤ) + 1)) := by
  let n : ℤ := (d : ℤ) + 1
  have hP1Plus : ∀ ψ ∈ AutPlusF2, ACEquiv (applyAut ψ (millerSchuppP1 n)) (millerSchuppP1 n) :=
    fun ψ hψ => acEquiv_autPlus_millerSchuppP1 n hψ
  have hP6Plus : ∀ ψ ∈ AutPlusF2, ACEquiv (applyAut ψ (millerSchuppP6 n)) (millerSchuppP6 n) :=
    fun ψ hψ => acEquiv_autPlus_millerSchuppP6 n hψ
  have hTX_mem : autTransvectionX ∈ AutPlusF2 :=
    Subgroup.subset_closure (Or.inl (Set.mem_insert _ _))
  have hTY_mem : autTransvectionY ∈ AutPlusF2 :=
    Subgroup.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

  -- ===== A-BRANCH: from `millerSchuppP1 n` =====
  let A0_0 : FreeGroup (Fin 2) := genX ^ 3 * genY * (genX ^ 2)⁻¹ * genY⁻¹
  let A0_1 : FreeGroup (Fin 2) := genX * genY ^ n * genX⁻¹ * (genY ^ (n + 1))⁻¹
  -- Apply `autInvertBoth ∈ AutPlusF2` to `millerSchuppP1 n` -> `![A0_0, A0_1]`
  have hA0 : ACEquiv (millerSchuppP1 n) ![A0_0, A0_1] := by
    refine acEquiv_step_autPlus hP1Plus autInvertBoth_mem_autPlusF2 (ACEquiv.refl _) ?_
    have hImg : applyAut autInvertBoth (millerSchuppP1 n) =
        ![genX * genY ^ (-n) * genX⁻¹ * genY ^ (n + 1), A0_0] := by
      refine applyAut_pair autInvertBoth ?_ ?_
      · simp only [baumslagSolitarRelator, map_mul, map_inv, map_zpow,
          autInvertBoth_genX, autInvertBoth_genY]
        group
      · simp only [A0_0, map_mul, map_inv, map_pow, autInvertBoth_genX, autInvertBoth_genY]
        group
    rw [hImg]
    have hs1 := acEquiv_inv_slot0 (genX * genY ^ (-n) * genX⁻¹ * genY ^ (n + 1)) A0_0
      (u' := (genY ^ (n + 1))⁻¹ * genX * genY ^ n * genX⁻¹) (by group)
    have hs2 := acEquiv_conj_slot0 ((genY ^ (n + 1))⁻¹ * genX * genY ^ n * genX⁻¹) A0_0
      (genY ^ (n + 1)) (u' := A0_1) (by dsimp only [A0_1]; group)
    exact hs1.trans (hs2.trans (acEquiv_swap_pair A0_1 A0_0))

  -- Step A1: 1 sub + swap + `autBraidS⁻¹ ∈ AutPlusF2` -> `![u1, v1]`
  let tA1 : FreeGroup (Fin 2) :=
    genX ^ 3 * genY ^ (1 - n) * genX⁻¹ * genY ^ (n + 1) * genX⁻¹ * genY⁻¹
  have hA1_sub : ACEquiv ![A0_0, A0_1] ![A0_1, tA1] :=
    (acEquiv_mulInv_slot0 A0_0 A0_1 (genY * genX ^ 2 * genY ^ (-n) * genX⁻¹)
      (by dsimp only [A0_0, A0_1, tA1]; group)).trans (acEquiv_swap_pair tA1 A0_1)

  let u1 : FreeGroup (Fin 2) := genX ^ (n + 1) * genY * genX ^ (-n) * genY⁻¹
  let v1 : FreeGroup (Fin 2) :=
    genX ^ (n + 1) * genY * genX ^ (1 - n) * (genY ^ 3)⁻¹ * genX⁻¹ * genY
  have hSi_X : autBraidS⁻¹ genX = genY :=
    (MulEquiv.symm_apply_eq autBraidS).mpr autBraidS_genY.symm
  have hSi_Y : autBraidS⁻¹ genY = genX⁻¹ := by
    apply (MulEquiv.symm_apply_eq autBraidS).mpr
    rw [map_inv, autBraidS_genX, inv_inv]
  have hA1 : ACEquiv (millerSchuppP1 n) ![u1, v1] := by
    refine acEquiv_step_autPlus hP1Plus (Subgroup.inv_mem _ autBraidS_mem_autPlusF2)
      (hA0.trans hA1_sub) ?_
    have hImg : applyAut autBraidS⁻¹ ![A0_1, tA1] =
        ![genY * genX ^ (-n) * genY⁻¹ * genX ^ (n + 1),
          genY ^ 3 * genX ^ (n - 1) * genY⁻¹ * genX ^ (-(n + 1)) * genY⁻¹ * genX] := by
      refine applyAut_pair autBraidS⁻¹ ?_ ?_
      · simp only [A0_1, map_mul, map_inv, map_zpow, hSi_X, hSi_Y]
        group
      · simp only [tA1, map_mul, map_inv, map_pow, map_zpow, hSi_X, hSi_Y]
        group
    rw [hImg]
    let tA1Img : FreeGroup (Fin 2) :=
      genY ^ 3 * genX ^ (n - 1) * genY⁻¹ * genX ^ (-(n + 1)) * genY⁻¹ * genX
    let tA1Inv : FreeGroup (Fin 2) :=
      genX⁻¹ * genY * genX ^ (n + 1) * genY * genX ^ (1 - n) * (genY ^ 3)⁻¹
    have hs1 := acEquiv_conj_slot0 (genY * genX ^ (-n) * genY⁻¹ * genX ^ (n + 1)) tA1Img
      (genX ^ (n + 1)) (u' := u1) (by dsimp only [u1]; group)
    have hs2 := acEquiv_inv_slot1 u1 tA1Img (v' := tA1Inv) (by dsimp only [tA1Img, tA1Inv]; group)
    have hs3 := acEquiv_conj_slot1 u1 tA1Inv (genY⁻¹ * genX) (v' := v1)
      (by dsimp only [tA1Inv, v1]; group)
    exact hs1.trans (hs2.trans hs3)

  -- Step A2: 1 sub + `f2 = innerAut (genX ^ (-(n + 1))) * autTransvectionY ^ (-(n + 1))` -> `![u1, v2]`
  let v2Pre : FreeGroup (Fin 2) :=
    genX ^ (n + 1) * genY * genX * genY⁻¹ * genX ^ (-(n + 1)) * (genY ^ 2)⁻¹ * genX⁻¹ * genY
  have hA2_sub : ACEquiv ![u1, v1] ![u1, v2Pre] :=
    acEquiv_mulInv_slot1 u1 v1 (genY⁻¹ * genX * genY ^ 2)
      (by dsimp only [u1, v1, v2Pre]; group)

  let f2 : MulAut (FreeGroup (Fin 2)) :=
    innerAut (genX ^ (-(n + 1))) * autTransvectionY ^ (-(n + 1))
  have hf2_mem : f2 ∈ AutPlusF2 :=
    Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨genX ^ (-(n + 1)), rfl⟩))
      (zpow_mem hTY_mem (-(n + 1)))
  have hf2_X : f2 genX = genX := by
    simp only [f2, MulAut.mul_apply, autTransvectionY_zpow_genX, innerAut_apply]
    group
  have hf2_Y : f2 genY = genX ^ (-(n + 1)) * genY := by
    simp only [f2, MulAut.mul_apply, autTransvectionY_zpow_genY, innerAut_apply]
    group
  let v2 : FreeGroup (Fin 2) :=
    genX ^ (n + 1) * genY⁻¹ * genX⁻¹ * genY ^ 2 * genX * (genY ^ 2)⁻¹
  have hA2 : ACEquiv (millerSchuppP1 n) ![u1, v2] := by
    refine acEquiv_step_autPlus hP1Plus hf2_mem (hA1.trans hA2_sub) ?_
    have hImg : applyAut f2 ![u1, v2Pre] =
        ![genY * genX ^ (-n) * genY⁻¹ * genX ^ (n + 1),
          (genY ^ 2 * genX⁻¹ * genY⁻¹)⁻¹ * v2 * (genY ^ 2 * genX⁻¹ * genY⁻¹)] := by
      refine applyAut_pair f2 ?_ ?_
      · simp only [u1, map_mul, map_inv, map_zpow, hf2_X, hf2_Y]
        group
      · simp only [v2Pre, v2, pow_succ, pow_zero, one_mul, map_mul, map_inv, map_zpow,
          hf2_X, hf2_Y, mul_inv_rev, inv_inv]
        group
    rw [hImg]
    have hs1 := acEquiv_conj_slot0
      (genY * genX ^ (-n) * genY⁻¹ * genX ^ (n + 1))
      ((genY ^ 2 * genX⁻¹ * genY⁻¹)⁻¹ * v2 * (genY ^ 2 * genX⁻¹ * genY⁻¹))
      (genX ^ (n + 1)) (u' := u1) (by dsimp only [u1]; group)
    have hs2 := acEquiv_conj_slot1 u1
      ((genY ^ 2 * genX⁻¹ * genY⁻¹)⁻¹ * v2 * (genY ^ 2 * genX⁻¹ * genY⁻¹))
      (genY ^ 2 * genX⁻¹ * genY⁻¹) (v' := v2) (by group)
    exact hs1.trans hs2

  -- Step A3: 4 substitutions `![u1, v2] -> ![u5, v6Raw]`
  let v3 : FreeGroup (Fin 2) :=
    genX ^ n * genY ^ 2 * genX * (genY ^ 2)⁻¹ * genX * genY⁻¹
  have hA3a : ACEquiv ![u1, v2] ![u1, v3] :=
    (acEquiv_mul_slot1 u1 v2 (genY ^ 2 * genX⁻¹ * (genY ^ 2)⁻¹ * genX ^ (-n))
      (v' := (genY * genX⁻¹)⁻¹ * v3 * (genY * genX⁻¹))
      (by dsimp only [u1, v2, v3]; group)).trans
      (acEquiv_conj_slot1 u1 _ (genY * genX⁻¹) (by group))

  let u4 : FreeGroup (Fin 2) :=
    genX ^ n * genY * genX * (genY ^ 2)⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY
  have hA3b : ACEquiv ![u1, v3] ![u4, v3] :=
    (acEquiv_mulInv_slot0 u1 v3 (genY * genX ^ n * genY⁻¹ * genX ^ (-n))
      (u' := (genY * u4 * genY⁻¹)⁻¹)
      (by dsimp only [u1, v3, u4]; group)).trans
      ((acEquiv_inv_slot0 _ v3 (u' := genY * u4 * genY⁻¹) (by group)).trans
        (acEquiv_conj_slot0 _ v3 genY⁻¹ (by group)))

  let u5 : FreeGroup (Fin 2) :=
    genX * genY * genX⁻¹ * genY ^ 2 * genX⁻¹ * genY * genX * (genY ^ 2)⁻¹ * genX * (genY ^ 2)⁻¹
  have hA3c : ACEquiv ![u4, v3] ![u5, v3] :=
    (acEquiv_mulInv_slot0 u4 v3
      (genY⁻¹ * genX * genY * genX⁻¹ * genY ^ 2 * genX⁻¹ * genY⁻¹ * genX ^ (-n))
      (u' := (genY⁻¹ * u5 * genY)⁻¹)
      (by dsimp only [u4, v3, u5]; group)).trans
      ((acEquiv_inv_slot0 _ v3 (u' := genY⁻¹ * u5 * genY) (by group)).trans
        (acEquiv_conj_slot0 _ v3 genY (by group)))

  let v6Raw : FreeGroup (Fin 2) :=
    genX ^ n * genY ^ 4 * genX⁻¹ * genY⁻¹ * genX * (genY ^ 2)⁻¹ * genX * (genY ^ 2)⁻¹
  have hA3d : ACEquiv ![u5, v3] ![u5, v6Raw] :=
    acEquiv_mulInv_slot1 u5 v3 (genY * genX⁻¹) (by dsimp only [u5, v3, v6Raw]; group)

  -- Step A4: apply `f3 = autTransvectionX * autTransvectionX ∈ AutPlusF2` -> `![ladderAnchor, ladderWord d 0]`
  let f3 : MulAut (FreeGroup (Fin 2)) := autTransvectionX * autTransvectionX
  have hf3_mem : f3 ∈ AutPlusF2 := Subgroup.mul_mem _ hTX_mem hTX_mem
  have hf3_X : f3 genX = wordXYY := by
    dsimp only [f3, wordXYY]
    simp only [MulAut.mul_apply, autTransvectionX_genX, map_mul, autTransvectionX_genY, pow_two]
    group
  have hf3_Y : f3 genY = genY := by
    simp [f3]
  have hf3_Xn : f3 (genX ^ n) = wordXYY ^ d * (genX * genY ^ 2) := by
    have hn_eq : n = ((d + 1 : ℕ) : ℤ) := by
      dsimp only [n]; push_cast; rfl
    rw [hn_eq, zpow_natCast, map_pow, hf3_X, pow_succ wordXYY d]
    rfl
  have hA4 : ACEquiv (millerSchuppP1 n) ![ladderAnchor, ladderWord d 0] := by
    refine acEquiv_step_autPlus hP1Plus hf3_mem
      (hA2.trans (hA3a.trans (hA3b.trans (hA3c.trans hA3d)))) ?_
    let cA4 : FreeGroup (Fin 2) := genY⁻¹ * genX ^ 2 * genY⁻¹ * genX⁻¹
    have hImg : applyAut f3 ![u5, v6Raw] =
        ![cA4⁻¹ * ladderAnchor * cA4, (genX ^ 2)⁻¹ * ladderWord d 0 * genX ^ 2] := by
      refine applyAut_pair f3 ?_ ?_
      · dsimp only [u5, ladderAnchor, cA4]
        simp only [map_mul, map_inv, map_pow, hf3_X, hf3_Y]
        dsimp only [wordXYY]
        simp only [mul_inv_rev, inv_inv, pow_succ, pow_zero, one_mul]
        group
      · dsimp only [v6Raw, ladderWord]
        rw [pow_zero, mul_one]
        simp only [map_mul, map_inv, map_pow, hf3_Xn, hf3_X, hf3_Y]
        have hTail : (genX * genY ^ 2) * genY ^ 4 * wordXYY⁻¹ * genY⁻¹ * wordXYY *
            (genY ^ 2)⁻¹ * wordXYY * (genY ^ 2)⁻¹ =
            genX * genY ^ 4 * genX⁻¹ * genY⁻¹ * genX ^ 2 := by
          dsimp only [wordXYY]
          rw [pow_two genX]
          group
        calc wordXYY ^ d * (genX * genY ^ 2) * genY ^ 4 * wordXYY⁻¹ * genY⁻¹ * wordXYY *
              (genY ^ 2)⁻¹ * wordXYY * (genY ^ 2)⁻¹
            = wordXYY ^ d * ((genX * genY ^ 2) * genY ^ 4 * wordXYY⁻¹ * genY⁻¹ * wordXYY *
              (genY ^ 2)⁻¹ * wordXYY * (genY ^ 2)⁻¹) := by group
          _ = wordXYY ^ d * (genX * genY ^ 4 * genX⁻¹ * genY⁻¹ * genX ^ 2) := by rw [hTail]
          _ = (genX ^ 2)⁻¹ * (genX ^ 2 * wordXYY ^ d * genX * genY ^ 4 * genX⁻¹ * genY⁻¹) *
              genX ^ 2 := by group
    rw [hImg]
    have hs1 := acEquiv_conj_slot0 (cA4⁻¹ * ladderAnchor * cA4)
      ((genX ^ 2)⁻¹ * ladderWord d 0 * genX ^ 2) cA4 (u' := ladderAnchor) (by group)
    have hs2 := acEquiv_conj_slot1 ladderAnchor ((genX ^ 2)⁻¹ * ladderWord d 0 * genX ^ 2)
      (genX ^ 2) (v' := ladderWord d 0) (by group)
    exact hs1.trans hs2

  -- Step A5: run the `d`-step inductive ladder + 2 post-ladder substitutions + swap
  let end2 : FreeGroup (Fin 2) := genX ^ 2 * genY ^ 2 * wordXiYYi ^ (d + 1) * genX⁻¹ * genY⁻¹
  have hLad : ACEquiv ![ladderAnchor, ladderWord d 0] ![end2, ladderAnchor] := by
    have hAll := acEquiv_ladder_all d 0
    rw [Nat.add_zero] at hAll
    exact (hAll.trans (acEquiv_post_ladder d)).trans (acEquiv_swap_pair ladderAnchor end2)

  -- Step A6: apply `autLadderExit ∈ AutPlusF2` -> `![up2, vp2]`, then 1 sub + swap -> `![vp2, ubr]`
  let up2 : FreeGroup (Fin 2) :=
    genX ^ (n + 1) * genY * genX⁻¹ * genY ^ 2 * genX⁻¹ * (genY ^ 2)⁻¹
  let vp2 : FreeGroup (Fin 2) :=
    genX * genY * genX⁻¹ * genY ^ 2 * genX⁻¹ * genY * genX * (genY ^ 2)⁻¹ * genX * (genY ^ 2)⁻¹
  have hA6 : ACEquiv (millerSchuppP1 n) ![up2, vp2] := by
    refine acEquiv_step_autPlus hP1Plus autLadderExit_mem_autPlusF2 (hA4.trans hLad) ?_
    have hPow := autLadderExit_pow_wordXiYYi (d + 1)
    have hn_cast : ((d + 1 : ℕ) : ℤ) = n := by
      dsimp only [n]; push_cast; rfl
    rw [hn_cast] at hPow
    let cUp2 : FreeGroup (Fin 2) := genY ^ 2 * genX * (genY ^ 2)⁻¹ * genX
    let cVp2 : FreeGroup (Fin 2) :=
      genY ^ 2 * genX⁻¹ * genY ^ 2 * genX⁻¹ * genY⁻¹ * genX * (genY ^ 2)⁻¹ * genX * genY⁻¹
    have hImg : applyAut autLadderExit ![end2, ladderAnchor] =
        ![cUp2⁻¹ * up2 * cUp2, (cVp2⁻¹ * vp2 * cVp2)⁻¹] := by
      refine applyAut_pair autLadderExit ?_ ?_
      · dsimp only [end2, up2, cUp2]
        rw [map_mul, map_mul, map_mul, map_mul, hPow]
        have hx2 : autLadderExit (genX ^ 2) = autLadderExit genX * autLadderExit genX := by
          rw [pow_two, map_mul]
        have hy2 : autLadderExit (genY ^ 2) = autLadderExit genY * autLadderExit genY := by
          rw [pow_two, map_mul]
        rw [hx2, hy2, map_inv, map_inv, autLadderExit_genX, autLadderExit_genY]
        group
      · dsimp only [ladderAnchor, vp2, cVp2]
        have hx3 : autLadderExit (genX ^ 3) =
            autLadderExit genX * autLadderExit genX * autLadderExit genX := by
          have h3 : (3 : ℕ) = 2 + 1 := rfl
          rw [h3, pow_succ, pow_two, map_mul, map_mul]
        have hx2 : autLadderExit ((genX ^ 2)⁻¹) =
            (autLadderExit genX * autLadderExit genX)⁻¹ := by
          rw [map_inv, pow_two, map_mul]
        rw [map_mul, map_mul, map_mul, hx3, hx2, autLadderExit_genX, autLadderExit_genY]
        group
    rw [hImg]
    have hs1 := acEquiv_conj_slot0 (cUp2⁻¹ * up2 * cUp2) (cVp2⁻¹ * vp2 * cVp2)⁻¹
      cUp2 (u' := up2) (by group)
    have hs2 := acEquiv_inv_slot1 up2 (cVp2⁻¹ * vp2 * cVp2)⁻¹
      (v' := cVp2⁻¹ * vp2 * cVp2) (by group)
    have hs3 := acEquiv_conj_slot1 up2 (cVp2⁻¹ * vp2 * cVp2) cVp2 (v' := vp2) (by group)
    exact hs1.trans (hs2.trans hs3)

  let ubr : FreeGroup (Fin 2) :=
    genX ^ (n + 1) * genY⁻¹ * genX * genY * genX⁻¹ * genY ^ 2 * genX⁻¹ * genY⁻¹
  have hA7_sub : ACEquiv ![up2, vp2] ![vp2, ubr] :=
    (acEquiv_mul_slot0 up2 vp2 (genY * genX * (genY ^ 2)⁻¹ * genX * genY⁻¹ * genX⁻¹)
      (u' := ubr) (by dsimp only [up2, vp2, ubr]; group)).trans
      (acEquiv_swap_pair ubr vp2)
  have hA_final : ACEquiv (millerSchuppP1 n) (applyAut autTransvectionY ![vp2, ubr]) :=
    acEquiv_step_autPlus hP1Plus hTY_mem (hA6.trans hA7_sub) (ACEquiv.refl _)

  -- ===== B-BRANCH: from `millerSchuppP6 n` =====
  let B0_0 : FreeGroup (Fin 2) := genX ^ 3 * genY * (genX ^ 2)⁻¹ * genY⁻¹
  let B0_1 : FreeGroup (Fin 2) := genX * genY ^ (n + 1) * genX⁻¹ * (genY ^ n)⁻¹
  have hB0 : ACEquiv (millerSchuppP6 n) ![B0_0, B0_1] := by
    have hs0a : ACEquiv (millerSchuppP6 n)
        ![genY ^ n * genX * (genY ^ (n + 1))⁻¹ * genX⁻¹,
          genX⁻¹ * (genY * genX ^ 2 * genY⁻¹ * genX⁻¹ ^ 2)] :=
      acEquiv_conj_slot0 _ _ genX (by dsimp only [baumslagSolitarRelator]; group)
    have hs0b := acEquiv_inv_slot0 (genY ^ n * genX * (genY ^ (n + 1))⁻¹ * genX⁻¹)
      (genX⁻¹ * (genY * genX ^ 2 * genY⁻¹ * genX⁻¹ ^ 2)) (u' := B0_1)
      (by dsimp only [B0_1]; group)
    have hs1a := acEquiv_inv_slot1 B0_1 (genX⁻¹ * (genY * genX ^ 2 * genY⁻¹ * genX⁻¹ ^ 2))
      (v' := genX ^ 2 * genY * (genX ^ 2)⁻¹ * genY⁻¹ * genX) (by group)
    have hs1b := acEquiv_conj_slot1 B0_1 (genX ^ 2 * genY * (genX ^ 2)⁻¹ * genY⁻¹ * genX)
      genX (v' := B0_0) (by dsimp only [B0_0]; group)
    exact hs0a.trans (hs0b.trans (hs1a.trans (hs1b.trans (acEquiv_swap_pair B0_1 B0_0))))

  -- Step B1: 1 sub + swap + `autBraidS ∈ AutPlusF2` -> `![u1, bv1]`
  let bT1 : FreeGroup (Fin 2) :=
    genX ^ 3 * genY * genX⁻¹ * genY ^ (-(n + 1)) * genX⁻¹ * genY ^ (n - 1)
  have hB1_sub : ACEquiv ![B0_0, B0_1] ![B0_1, bT1] :=
    (acEquiv_mulInv_slot0 B0_0 B0_1 (genY ^ (1 - n))
      (u' := bT1) (by dsimp only [B0_0, B0_1, bT1]; group)).trans
      (acEquiv_swap_pair bT1 B0_1)

  let bv1 : FreeGroup (Fin 2) :=
    genX ^ (n + 1) * genY⁻¹ * genX⁻¹ * genY ^ 3 * genX ^ (1 - n) * genY⁻¹
  have hB1 : ACEquiv (millerSchuppP6 n) ![u1, bv1] := by
    refine acEquiv_step_autPlus hP6Plus autBraidS_mem_autPlusF2 (hB0.trans hB1_sub) ?_
    have hImg : applyAut autBraidS ![B0_1, bT1] =
        ![genY⁻¹ * genX ^ (n + 1) * genY * genX ^ (-n),
          (genY ^ 3)⁻¹ * genX * genY * genX ^ (-(n + 1)) * genY * genX ^ (n - 1)] := by
      refine applyAut_pair autBraidS ?_ ?_
      · simp only [B0_1, map_mul, map_inv, map_zpow, autBraidS_genX, autBraidS_genY]
        group
      · simp only [bT1, map_mul, map_inv, map_pow, map_zpow, autBraidS_genX, autBraidS_genY]
        group
    rw [hImg]
    let bT1Img : FreeGroup (Fin 2) :=
      (genY ^ 3)⁻¹ * genX * genY * genX ^ (-(n + 1)) * genY * genX ^ (n - 1)
    let bT1Inv : FreeGroup (Fin 2) :=
      genX ^ (1 - n) * genY⁻¹ * genX ^ (n + 1) * genY⁻¹ * genX⁻¹ * genY ^ 3
    have hs1 := acEquiv_conj_slot0 (genY⁻¹ * genX ^ (n + 1) * genY * genX ^ (-n)) bT1Img
      genY (u' := u1) (by dsimp only [u1]; group)
    have hs2 := acEquiv_inv_slot1 u1 bT1Img (v' := bT1Inv) (by dsimp only [bT1Img, bT1Inv]; group)
    have hs3 := acEquiv_conj_slot1 u1 bT1Inv (genY * genX ^ (n - 1)) (v' := bv1)
      (by dsimp only [bT1Inv, bv1]; group)
    exact hs1.trans (hs2.trans hs3)

  -- Step B2: 1 sub + `bf2 = autTransvectionY ^ (n + 1) ∈ AutPlusF2` -> `![u1, bv2]`
  let bv2Pre : FreeGroup (Fin 2) :=
    genX ^ (n + 1) * genY⁻¹ * genX⁻¹ * genY ^ 2 * genX ^ (-(n + 1)) * genY * genX * genY⁻¹
  have hB2_sub : ACEquiv ![u1, bv1] ![u1, bv2Pre] :=
    acEquiv_mulInv_slot1 u1 bv1 (genY * genX⁻¹ * genY⁻¹)
      (by dsimp only [u1, bv1, bv2Pre]; group)

  let bf2 : MulAut (FreeGroup (Fin 2)) := autTransvectionY ^ (n + 1)
  have hbf2_mem : bf2 ∈ AutPlusF2 := zpow_mem hTY_mem (n + 1)
  let bv2 : FreeGroup (Fin 2) :=
    genX ^ (n + 1) * genY ^ 2 * genX * (genY ^ 2)⁻¹ * genX⁻¹ * genY
  have hB2 : ACEquiv (millerSchuppP6 n) ![u1, bv2] := by
    refine acEquiv_step_autPlus hP6Plus hbf2_mem (hB1.trans hB2_sub) ?_
    have hImg : applyAut bf2 ![u1, bv2Pre] =
        ![u1, (genY⁻¹ * genX * genY)⁻¹ * bv2 * (genY⁻¹ * genX * genY)] := by
      refine applyAut_pair bf2 ?_ ?_
      · dsimp only [bf2, u1]
        simp only [map_mul, map_inv, map_zpow, autTransvectionY_zpow_genX,
          autTransvectionY_zpow_genY]
        group
      · dsimp only [bf2, bv2Pre, bv2]
        simp only [pow_succ, pow_zero, one_mul, map_mul, map_inv, map_zpow,
          autTransvectionY_zpow_genX, autTransvectionY_zpow_genY]
        group
    rw [hImg]
    exact acEquiv_conj_slot1 u1 _ (genY⁻¹ * genX * genY) (by group)

  -- Step B3: 3 substitutions + swap -> `![bv5, bu4]`
  let bv3 : FreeGroup (Fin 2) :=
    genX ^ n * genY * genX * genY ^ 2 * genX * (genY ^ 2)⁻¹
  have hB3a : ACEquiv ![u1, bv2] ![u1, bv3] :=
    (acEquiv_mul_slot1 u1 bv2
      (genY⁻¹ * genX * genY ^ 2 * genX⁻¹ * (genY ^ 2)⁻¹ * genX⁻¹ * genY⁻¹ * genX ^ (-(n + 1)))
      (v' := (genX⁻¹ * genY)⁻¹ * bv3 * (genX⁻¹ * genY))
      (by dsimp only [u1, bv2, bv3]; group)).trans
      (acEquiv_conj_slot1 u1 _ (genX⁻¹ * genY) (by group))

  let bu4 : FreeGroup (Fin 2) :=
    genX ^ n * genY⁻¹ * genX⁻¹ * genY * genX * genY ^ 2 * genX * genY⁻¹
  have hB3b : ACEquiv ![u1, bv3] ![bu4, bv3] :=
    (acEquiv_mulInv_slot0 u1 bv3 (genY * genX ^ n * genY⁻¹ * genX ^ (-(n + 1)))
      (u' := (genY * bu4 * genY⁻¹)⁻¹)
      (by dsimp only [u1, bv3, bu4]; group)).trans
      ((acEquiv_inv_slot0 _ bv3 (u' := genY * bu4 * genY⁻¹) (by group)).trans
        (acEquiv_conj_slot0 _ bv3 genY⁻¹ (by group)))

  let bv5 : FreeGroup (Fin 2) :=
    genX * genY * genX⁻¹ * (genY ^ 2)⁻¹ * genX⁻¹ * (genY ^ 2)⁻¹ * genX⁻¹ * genY * genX * genY ^ 2
  let cBv5 : FreeGroup (Fin 2) :=
    (genY ^ 2)⁻¹ * genX⁻¹ * genY⁻¹ * genX * genY ^ 2 * genX * genY ^ 2 * genX * (genY ^ 2)⁻¹
  have hB3c : ACEquiv ![bu4, bv3] ![bv5, bu4] :=
    (acEquiv_mulInv_slot1 bu4 bv3 (genY ^ 2 * genX⁻¹ * (genY ^ 2)⁻¹ * genX⁻¹ * genY⁻¹ * genX ^ (-n))
      (v' := (cBv5⁻¹ * bv5 * cBv5)⁻¹)
      (by dsimp only [bu4, bv3, bv5, cBv5]; simp only [mul_inv_rev, inv_inv, pow_two]; group)).trans
      ((acEquiv_inv_slot1 bu4 (cBv5⁻¹ * bv5 * cBv5)⁻¹ (v' := cBv5⁻¹ * bv5 * cBv5) (by group)).trans
        ((acEquiv_conj_slot1 bu4 (cBv5⁻¹ * bv5 * cBv5) cBv5 (v' := bv5) (by group)).trans
          (acEquiv_swap_pair bu4 bv5)))

  have hB_final : ACEquiv (millerSchuppP6 n) (applyAut autInvertBoth ![bv5, bu4]) :=
    acEquiv_step_autPlus hP6Plus autInvertBoth_mem_autPlusF2
      (hB2.trans (hB3a.trans (hB3b.trans hB3c))) (ACEquiv.refl _)

  -- ===== FINAL BRIDGE: `applyAut autTransvectionY ![vp2, ubr] ~_{AC} applyAut autInvertBoth ![bv5, bu4]` =====
  have hBridge : ACEquiv (applyAut autTransvectionY ![vp2, ubr])
      (applyAut autInvertBoth ![bv5, bu4]) := by
    have hL : applyAut autTransvectionY ![vp2, ubr] = ![autTransvectionY vp2, autTransvectionY ubr] :=
      applyAut_pair autTransvectionY rfl rfl
    have hR : applyAut autInvertBoth ![bv5, bu4] = ![autInvertBoth bv5, autInvertBoth bu4] :=
      applyAut_pair autInvertBoth rfl rfl
    rw [hL, hR]
    let cM0 : FreeGroup (Fin 2) :=
      genY ^ 2 * genX * genY * genX⁻¹ * (genY ^ 2)⁻¹ * genX⁻¹ * (genY ^ 2)⁻¹ * genX⁻¹
    have hm0 : ACEquiv ![autTransvectionY vp2, autTransvectionY ubr]
        ![autInvertBoth bv5, autTransvectionY ubr] :=
      acEquiv_conj_slot0 _ _ cM0 (by
        dsimp only [vp2, bv5, cM0]
        simp only [pow_succ, pow_zero, one_mul, map_mul, map_inv, autTransvectionY_genX,
          autTransvectionY_genY, autInvertBoth_genX, autInvertBoth_genY]
        group)
    let cM1 : FreeGroup (Fin 2) :=
      genY⁻¹ * genX * genY ^ 2 * genX * genY * genX⁻¹ * genY⁻¹
    have hm1a : ACEquiv ![autInvertBoth bv5, autTransvectionY ubr]
        ![autInvertBoth bv5, (autTransvectionY ubr)⁻¹] :=
      acEquiv_inv_slot1 _ _ rfl
    have hm1b : ACEquiv ![autInvertBoth bv5, (autTransvectionY ubr)⁻¹]
        ![autInvertBoth bv5, autInvertBoth bu4] :=
      acEquiv_conj_slot1 _ _ cM1 (by
        dsimp only [ubr, bu4, cM1]
        simp only [pow_succ, pow_zero, one_mul, map_mul, map_inv, map_zpow,
          autTransvectionY_genX, autTransvectionY_genY, autInvertBoth_genX, autInvertBoth_genY]
        group)
    exact hm0.trans (hm1a.trans hm1b)

  exact hA_final.trans (hBridge.trans hB_final.symm)

/-- **Theorem 3b (Full `Aut(F₂)`-Invariance of `SBM(2, n)` for Every Integer `n : ℤ`)**:
Every automorphism `φ ∈ NielsenAutF2` is realized by elementary Andrews–Curtis moves on
`solitarBurnsMacedonska 2 n` for all `n : ℤ` (covering `n ≥ 1` via Theorem 3a, `n ∈ {0, -1}` via
degenerate trivializability, and `n ≤ -2` via `σ_x`-reflection duality). -/
theorem acEquiv_nielsenAutF2_solitarBurnsMacedonska_two (n : ℤ)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ NielsenAutF2) :
    ACEquiv (applyAut φ (solitarBurnsMacedonska 2 n)) (solitarBurnsMacedonska 2 n) := by
  have hPos : ∀ d : ℕ, ∀ ξ ∈ NielsenAutF2,
      ACEquiv (applyAut ξ (solitarBurnsMacedonska 2 ((d : ℤ) + 1)))
        (solitarBurnsMacedonska 2 ((d : ℤ) + 1)) := by
    intro d ξ hξ
    let m : ℤ := (d : ℤ) + 1
    have hP1P6 := millerSchuppP1_acEquiv_millerSchuppP6_nat_succ d
    have hP6IY := millerSchuppP6_acEquiv_invertY_p1 m
    have hP1IY : ACEquiv (applyAut autInvertY (millerSchuppP1 m)) (millerSchuppP1 m) :=
      (hP1P6.trans hP6IY).symm
    have hP1Aut : ∀ ζ ∈ NielsenAutF2, ACEquiv (applyAut ζ (millerSchuppP1 m)) (millerSchuppP1 m) :=
      fun ζ hζ => acEquiv_of_nielsenAutF2_of_autPlus_and_invertY
        (fun ψ hψ => acEquiv_autPlus_millerSchuppP1 m hψ) hP1IY hζ
    exact acEquiv_nielsenAutF2_of_acEquiv
      (millerSchuppP1_acEquiv_solitarBurnsMacedonska m).symm hP1Aut hξ
  by_cases hn1 : 1 ≤ n
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = (d : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    exact hPos d φ hφ
  · by_cases hn0 : n = 0
    · subst hn0
      exact acEquiv_nielsenAutF2_of_acEquiv
        (acTrivial_solitarBurnsMacedonska_zero_right 2)
        (fun _ hξ => acEquiv_nielsenAutF2_trivialPresentation hξ) hφ
    · by_cases hnm1 : n = -1
      · subst hnm1
        exact acEquiv_nielsenAutF2_of_acEquiv
          (acTrivial_solitarBurnsMacedonska_neg_one_right 2)
          (fun _ hξ => acEquiv_nielsenAutF2_trivialPresentation hξ) hφ
      · -- `n ≤ -2`: write `-(n + 1) = (d : ℤ) + 1` with `d : ℕ`
        have hm_pos : 1 ≤ -(n + 1) := by omega
        obtain ⟨d, hd⟩ : ∃ d : ℕ, -(n + 1) = (d : ℤ) + 1 :=
          ⟨(-(n + 1) - 1).toNat, by omega⟩
        have hn_eq : n = -(((d : ℤ) + 1) + 1) := by omega
        rw [hn_eq]
        have hIX : autInvertX ∈ NielsenAutF2 :=
          Subgroup.subset_closure (Or.inl (by simp))
        exact acEquiv_nielsenAutF2_of_applyAut hIX
          (acEquiv_autInvertX_solitarBurnsMacedonska 2 ((d : ℤ) + 1)).symm
          (hPos d) hφ

/-- **Theorem 3c (Universal `P₁(n) ~_{AC} P₆(n)` Equivalence and Full `Aut(F₂)`-Invariance of
`P₁(n)` for Every Integer `n : ℤ`)**:
For every integer `n : ℤ`, `millerSchuppP1 n` is invariant under all of `NielsenAutF2`, and
`millerSchuppP1 n` is Andrews–Curtis equivalent to `millerSchuppP6 n`. -/
theorem acEquiv_nielsenAutF2_millerSchuppP1 (n : ℤ)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ NielsenAutF2) :
    ACEquiv (applyAut φ (millerSchuppP1 n)) (millerSchuppP1 n) :=
  acEquiv_nielsenAutF2_of_acEquiv
    (millerSchuppP1_acEquiv_solitarBurnsMacedonska n)
    (fun _ hξ => acEquiv_nielsenAutF2_solitarBurnsMacedonska_two n hξ)
    hφ

theorem millerSchuppP1_acEquiv_millerSchuppP6 (n : ℤ) :
    ACEquiv (millerSchuppP1 n) (millerSchuppP6 n) := by
  have hIY : autInvertY ∈ NielsenAutF2 :=
    Subgroup.subset_closure (Or.inl (by simp))
  exact (acEquiv_nielsenAutF2_millerSchuppP1 n hIY).symm.trans
    (millerSchuppP6_acEquiv_invertY_p1 n).symm


/-- **Full `Aut(F₂)`-Invariance on the Diagonal `SBM(n, n)` (`∀ n : ℤ`)**:
Combining `acEquiv_nielsenAutF2_solitarBurnsMacedonska_diag` with Nielsen's Rank-2 Generation
Theorem (`nielsenAutF2_eq_top`), every automorphism `φ : MulAut (FreeGroup (Fin 2))` is realized
by elementary Andrews–Curtis moves on `solitarBurnsMacedonska n n` (including `n = 2`, Solitar's
length-14 candidate counterexample `14_2`). -/
theorem acEquiv_autF2_solitarBurnsMacedonska_diag (n : ℤ)
    (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (solitarBurnsMacedonska n n)) (solitarBurnsMacedonska n n) :=
  acEquiv_autF2_of_nielsenAutF2
    (fun hψ => acEquiv_nielsenAutF2_solitarBurnsMacedonska_diag n hψ) φ

/-- full `Aut(F₂)`-invariance on the anti-diagonal `SBM(n, -(n + 1))` (`∀ n : ℤ`). -/
theorem acEquiv_autF2_solitarBurnsMacedonska_antidiag (n : ℤ)
    (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (solitarBurnsMacedonska n (-(n + 1))))
      (solitarBurnsMacedonska n (-(n + 1))) :=
  acEquiv_autF2_of_nielsenAutF2
    (fun hψ => acEquiv_nielsenAutF2_solitarBurnsMacedonska_antidiag n hψ) φ

/-- **Full `Aut(F₂)`-Invariance of `SBM(2, n)` (`∀ n : ℤ`)**:
Every automorphism `φ : MulAut (FreeGroup (Fin 2))` is realized by elementary Andrews–Curtis moves
on `solitarBurnsMacedonska 2 n` for every integer `n : ℤ`. -/
theorem acEquiv_autF2_solitarBurnsMacedonska_two (n : ℤ)
    (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (solitarBurnsMacedonska 2 n)) (solitarBurnsMacedonska 2 n) :=
  acEquiv_autF2_of_nielsenAutF2
    (fun hψ => acEquiv_nielsenAutF2_solitarBurnsMacedonska_two n hψ) φ

/-- **Full `Aut(F₂)`-Invariance of `P₁(n)` (`∀ n : ℤ`)**:
Every automorphism `φ : MulAut (FreeGroup (Fin 2))` is realized by elementary Andrews–Curtis moves
on `millerSchuppP1 n` for every integer `n : ℤ`. -/
theorem acEquiv_autF2_millerSchuppP1 (n : ℤ)
    (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (millerSchuppP1 n)) (millerSchuppP1 n) :=
  acEquiv_autF2_of_nielsenAutF2
    (fun hψ => acEquiv_nielsenAutF2_millerSchuppP1 n hψ) φ

end TruthMines.AndrewsCurtisConjecture
