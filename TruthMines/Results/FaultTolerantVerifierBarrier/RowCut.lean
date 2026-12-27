module

public import TruthMines.Results.FaultTolerantVerifierBarrier.CutPrefix

/-! # Balanced noisy GHZ pairs at the memory cut -/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.FaultTolerantVerifierBarrier

noncomputable section
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

private theorem norm_zSign (p : ABNBellLabel) (b : Fin 2) : ‖p.zSign b‖ = 1 := by
  have h : p.zSign b = 1 ∨ p.zSign b = -1 := by
    cases p <;> fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases h with h | h <;> simp [h]

/-- Arbitrary Pauli faults preserve the equal-amplitude complementary pair produced by
the dyadic GHZ encoder and the identity memory layer. -/
theorem blockBellCircuitVec_balanced_pair {D k : ℕ} (hk : 1 ≤ k) (hkD : k + 1 ≤ D)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) :
    ∃ (γ₀ γ₁ : ℂ) (u : TreeBits k),
      blockBellCircuitVec k hk D P = γ₀ • outKet u + γ₁ • outKet (u + onesBits k) ∧
      ‖γ₀‖ = ‖γ₁‖ := by
  have hprefix : ∀ (t : ℕ) (ht : t ≤ D), 1 ≤ t →
      ∃ (γ₀ γ₁ : ℂ) (u v : TreeBits k),
        blockPrefixVec D k hk P t ht = γ₀ • outKet u + γ₁ • outKet v ∧
        cnotTreeSuffixX k (t - 1) v = cnotTreeSuffixX k (t - 1) u + onesBits k ∧
        ‖γ₀‖ = ‖γ₁‖ := by
    intro t
    induction t with
    | zero => intro _ h1; omega
    | succ s ih =>
        intro ht _
        by_cases hs0 : s = 0
        · subst hs0
          let Q0 : Fin (2 ^ k) → ABNBellLabel := fun u => P (⟨0, ht⟩, u)
          let x0 : TreeBits k := fun u => (Q0 u).xBit
          let ph0 : ℂ := ∏ u : Fin (2 ^ k), (Q0 u).zSign 0
          let cL : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if x0 ⟨0, by positivity⟩ = 1 then -1 else 1)
          let cR : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          refine ⟨ph0 * cL, ph0 * cR, x0, x0 + singleBit k ⟨0, by positivity⟩, ?_, ?_, ?_⟩
          · change blockLayerUnitary k hk 0 *ᵥ
              (bellPauliStringOp Q0 *ᵥ zeroOutKet (2 ^ k)) = _
            rw [zeroOutKet_eq_outKet, bellPauliStringOp_mulVec_outKet]
            have h0add : (0 : TreeBits k) + x0 = x0 := zero_add x0
            change blockLayerUnitary k hk 0 *ᵥ (ph0 • outKet ((0 : TreeBits k) + x0)) = _
            rw [h0add, Matrix.mulVec_smul]
            unfold blockLayerUnitary blockLayerGates
            rw [prod_map_abnGateUnitary_topStrideGates,
              abnGateUnitary_topRootGate_gateHadLeft_mulVec_outKet, smul_add, smul_smul, smul_smul]
          · simp only [Nat.sub_self, cnotTreeSuffixX_add, cnotTreeSuffixX_root]
          · simp only [cL, cR, norm_mul]
            split_ifs <;> simp
        · obtain ⟨γ₀, γ₁, u_prev, v_prev, hvec, hrel, hnorm⟩ :=
            ih (Nat.le_of_succ_le ht) (by omega)
          let Qs : Fin (2 ^ k) → ABNBellLabel := fun u => P (⟨s, ht⟩, u)
          let es : TreeBits k := fun u => (Qs u).xBit
          let η₀ : ℂ := ∏ w : Fin (2 ^ k), (Qs w).zSign (u_prev w)
          let η₁ : ℂ := ∏ w : Fin (2 ^ k), (Qs w).zSign (v_prev w)
          obtain ⟨u_next, hu_ket, hu_suf⟩ :=
            blockLayerUnitary_succ_mulVec_outKet k hk (s - 1) (u_prev + es)
          obtain ⟨v_next, hv_ket, hv_suf⟩ :=
            blockLayerUnitary_succ_mulVec_outKet k hk (s - 1) (v_prev + es)
          have hs_eq : s - 1 + 1 = s := by omega
          rw [hs_eq] at hu_ket hu_suf hv_ket hv_suf
          refine ⟨γ₀ * η₀, γ₁ * η₁, u_next, v_next, ?_, ?_, ?_⟩
          · unfold blockPrefixVec
            rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
            change blockLayerUnitary k hk s *ᵥ
              (γ₀ • (bellPauliStringOp Qs *ᵥ outKet u_prev) +
               γ₁ • (bellPauliStringOp Qs *ᵥ outKet v_prev)) = _
            rw [bellPauliStringOp_mulVec_outKet, bellPauliStringOp_mulVec_outKet,
              smul_smul, smul_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              hu_ket, hv_ket]
          · simp only [Nat.add_sub_cancel]
            rw [hv_suf, hu_suf, cnotTreeSuffixX_add, cnotTreeSuffixX_add, hrel]
            funext i
            change (cnotTreeSuffixX k (s - 1) u_prev i + onesBits k i) +
                cnotTreeSuffixX k (s - 1) es i =
              (cnotTreeSuffixX k (s - 1) u_prev i + cnotTreeSuffixX k (s - 1) es i) +
                onesBits k i
            abel
          · rw [norm_mul, norm_mul, hnorm]
            have hη₀ : ‖η₀‖ = 1 := by
              unfold η₀
              rw [norm_prod]
              simp [norm_zSign]
            have hη₁ : ‖η₁‖ = 1 := by
              unfold η₁
              rw [norm_prod]
              simp [norm_zSign]
            rw [hη₀, hη₁]
  obtain ⟨γ₀, γ₁, u, v, hvec, hrel, hnorm⟩ := hprefix D (le_refl D) (by omega)
  rw [cnotTreeSuffixX_of_not_lt (by omega), cnotTreeSuffixX_of_not_lt (by omega)] at hrel
  have hfin : blockPrefixVec D k hk P D (le_refl D) = blockBellCircuitVec k hk D P := by
    rw [blockPrefixVec_eq_blockBellCircuitVec]
  rw [hfin, hrel] at hvec
  exact ⟨γ₀, γ₁, u, hvec, hnorm⟩

/-- The two branches of the complementary pair have identical squared magnitudes. -/
theorem norm_blockBellCircuitVec_compl {D k : ℕ} (hk : 1 ≤ k) (hkD : k + 1 ≤ D)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) (x : TreeBits k) :
    ‖blockBellCircuitVec k hk D P (x + onesBits k)‖ =
      ‖blockBellCircuitVec k hk D P x‖ := by
  obtain ⟨a, b, u, h, hab⟩ := blockBellCircuitVec_balanced_pair hk hkD P
  have hne : u + onesBits k ≠ u := by
    intro hh
    have := add_left_cancel (hh.trans (add_zero u).symm)
    exact onesBits_ne_zero k this
  have hinv (y : TreeBits k) : y + onesBits k + onesBits k = y := by
    rw [add_assoc, treeBits_add_self, add_zero]
  rw [h]
  by_cases hx : x = u
  · subst x
    simp [outKet, hne, Ne.symm hne, hab]
  · by_cases hx' : x = u + onesBits k
    · subst x
      simp [outKet, hne, Ne.symm hne, hinv, hab]
    · have hx'' : x + onesBits k ≠ u := by
        intro hh
        apply hx'
        rw [← hh, hinv]
      have hx''' : x + onesBits k ≠ u + onesBits k := fun hh => hx (add_right_cancel hh)
      simp [outKet, hx, hx', hx'', hx''']

/-- Antisymmetry makes the expectation of the cut sign exactly zero, for every Bell pattern. -/
theorem dotProduct_blockBellCircuitVec_cut {D k B : ℕ} (hk : 1 ≤ k)
    (hkD : k + 1 ≤ D) (hB : 2*B+2 ≤ (k+1)/2)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) :
    star (blockBellCircuitVec k hk D P) ⬝ᵥ
      (Matrix.diagonal (fun y => (treeCutSign B y : ℂ)) *ᵥ blockBellCircuitVec k hk D P) = 0 := by
  let v := blockBellCircuitVec k hk D P
  let e : TreeBits k ≃ TreeBits k :=
    ⟨fun y => y + onesBits k, fun y => y + onesBits k,
      fun y => by change y + onesBits k + onesBits k = y; rw [add_assoc, treeBits_add_self, add_zero],
      fun y => by change y + onesBits k + onesBits k = y; rw [add_assoc, treeBits_add_self, add_zero]⟩
  change star v ⬝ᵥ (Matrix.diagonal (fun y => (treeCutSign B y : ℂ)) *ᵥ v) = 0
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal]
  let f := fun y : TreeBits k => star (v y) * ((treeCutSign B y : ℂ) * v y)
  change (∑ y, f y) = 0
  have hsign (y : TreeBits k) : f (e y) = -f y := by
    have hv := norm_blockBellCircuitVec_compl hk hkD P y
    have hprod (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm]
    change star (v (y + onesBits k)) * ((treeCutSign B (y + onesBits k) : ℂ) *
      v (y + onesBits k)) = -(star (v y) * ((treeCutSign B y : ℂ) * v y))
    rw [treeCutSign_compl hk hB, Complex.ofReal_neg]
    calc
      _ = -((treeCutSign B y : ℂ) * (star (v (y + onesBits k)) * v (y + onesBits k))) := by ring
      _ = -((treeCutSign B y : ℂ) * (star (v y) * v y)) := by
        rw [hprod, hprod, show ‖v (y + onesBits k)‖ = ‖v y‖ from hv]
      _ = _ := by ring
  have h := Equiv.sum_comp e f
  simp_rw [hsign, Finset.sum_neg_distrib] at h
  linear_combination -h / 2

end

end TruthMines.Results.FaultTolerantVerifierBarrier
