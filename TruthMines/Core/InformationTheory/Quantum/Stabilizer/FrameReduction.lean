/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.ElementaryFrameClifford

/-!
# Clifford coordinate reduction for symplectic frames

The internal constructive steps fixing earlier wires and aligning a new Z operator and its symplectic X partner. These are used by the complete frame normalization theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.InformationTheory.Quantum

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open TruthMines.Core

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

end TruthMines.Core.InformationTheory.Quantum
