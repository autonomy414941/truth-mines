import TruthMines.MetricTSPFourThirds.CycleCutParity
import TruthMines.MetricTSPFourThirds.TriangularPrismUpperBound
import TruthMines.MetricTSPFourThirds.TriangularPrismExtremizer
import TruthMines.MetricTSPFourThirds.TriangularPrismMetric

/-!
# Universal Hamiltonian-Cycle Lower Bound and Master Exact Gap Profile on `𝓕₃(n)`

Proves via cyclic-tour column parity and slice-cut lower bounds that **every** Hamiltonian cycle
`w` on `Fin (prism3Vertices L₀ L₁ L₂)` has cost at least `4 + 2 * (1/L₀ + 1/L₁ + 1/L₂)` under
`prism3Metric L₀ L₁ L₂`, establishing the exact integrality-gap profile on `𝓕₃(n)` for arbitrary
unequal spoke-length vectors `(L₀, L₁, L₂) ∈ ℕ_{≥ 1}^3`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset

private lemma sum_fin3_nat (f : Fin 3 → ℕ) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

private def pairViaTop {L₀ L₁ L₂ : ℕ} (u v : Fin (prism3Vertices L₀ L₁ L₂)) : Prop :=
  prism3Col L₀ L₁ L₂ u ≠ prism3Col L₀ L₁ L₂ v ∧
    alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v ≤ 1

private def pairViaBot {L₀ L₁ L₂ : ℕ} (u v : Fin (prism3Vertices L₀ L₁ L₂)) : Prop :=
  prism3Col L₀ L₁ L₂ u ≠ prism3Col L₀ L₁ L₂ v ∧
    ¬ (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v ≤ 1)

private def pairTouchesCol {L₀ L₁ L₂ : ℕ} (i : Fin 3)
    (u v : Fin (prism3Vertices L₀ L₁ L₂)) : Prop :=
  prism3Col L₀ L₁ L₂ u = i ∨ prism3Col L₀ L₁ L₂ v = i

private def pairSpokeHit {L₀ L₁ L₂ : ℕ} (i : Fin 3) (s : ℕ)
    (u v : Fin (prism3Vertices L₀ L₁ L₂)) : Prop :=
  (prism3Col L₀ L₁ L₂ u = i ∧ prism3Col L₀ L₁ L₂ v = i ∧
    ((prism3Pos L₀ L₁ L₂ u ≤ s ∧ s < prism3Pos L₀ L₁ L₂ v) ∨
     (prism3Pos L₀ L₁ L₂ v ≤ s ∧ s < prism3Pos L₀ L₁ L₂ u))) ∨
  (pairViaTop u v ∧
    ((prism3Col L₀ L₁ L₂ u = i ∧ s < prism3Pos L₀ L₁ L₂ u) ∨
     (prism3Col L₀ L₁ L₂ v = i ∧ s < prism3Pos L₀ L₁ L₂ v))) ∨
  (pairViaBot u v ∧
    ((prism3Col L₀ L₁ L₂ u = i ∧ prism3Pos L₀ L₁ L₂ u ≤ s) ∨
     (prism3Col L₀ L₁ L₂ v = i ∧ prism3Pos L₀ L₁ L₂ v ≤ s)))

noncomputable instance {L₀ L₁ L₂ : ℕ} :
    DecidableRel (pairViaTop (L₀ := L₀) (L₁ := L₁) (L₂ := L₂)) :=
  fun _ _ => Classical.propDecidable _

noncomputable instance {L₀ L₁ L₂ : ℕ} :
    DecidableRel (pairViaBot (L₀ := L₀) (L₁ := L₁) (L₂ := L₂)) :=
  fun _ _ => Classical.propDecidable _

noncomputable instance {L₀ L₁ L₂ : ℕ} (i : Fin 3) :
    DecidableRel (pairTouchesCol (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) i) :=
  fun _ _ => Classical.propDecidable _

noncomputable instance {L₀ L₁ L₂ : ℕ} (i : Fin 3) (s : ℕ) :
    DecidableRel (pairSpokeHit (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) i s) :=
  fun _ _ => Classical.propDecidable _

private lemma prism3Dist_eq_sum_loads {L₀ L₁ L₂ : ℕ}
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    (u v : Fin (prism3Vertices L₀ L₁ L₂)) :
    prism3Dist L₀ L₁ L₂ u v =
      ∑ i : Fin 3, pCol L₀ L₁ L₂ i *
        ((if pairViaTop u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
         (if pairViaBot u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
         ∑ s : Fin (prism3Len L₀ L₁ L₂ i),
           if pairSpokeHit i s.1 u v then (1 : ℝ) else 0) := by
  classical
  dsimp only [prism3Dist]
  by_cases hcol : prism3Col L₀ L₁ L₂ u = prism3Col L₀ L₁ L₂ v
  · simp only [hcol, ↓reduceIte]
    let i₀ := prism3Col L₀ L₁ L₂ v
    have hnotT : ¬ pairViaTop u v := fun h => h.1 hcol
    have hnotB : ¬ pairViaBot u v := fun h => h.1 hcol
    have hsum_eq :
        (∑ i : Fin 3, pCol L₀ L₁ L₂ i *
          ((if pairViaTop u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
           (if pairViaBot u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
           ∑ s : Fin (prism3Len L₀ L₁ L₂ i),
             if pairSpokeHit i s.1 u v then (1 : ℝ) else 0)) =
        pCol L₀ L₁ L₂ i₀ *
          (∑ s : Fin (prism3Len L₀ L₁ L₂ i₀),
            if (prism3Pos L₀ L₁ L₂ u ≤ s.1 ∧ s.1 < prism3Pos L₀ L₁ L₂ v) ∨
               (prism3Pos L₀ L₁ L₂ v ≤ s.1 ∧ s.1 < prism3Pos L₀ L₁ L₂ u) then (1 : ℝ) else 0) := by
      rw [Finset.sum_eq_single i₀]
      · simp only [hnotT, hnotB, false_and, ↓reduceIte, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [pairSpokeHit]
        simp [hcol, i₀, hnotT, hnotB]
      · intro i _ hi
        have hcu : prism3Col L₀ L₁ L₂ u ≠ i := by rw [hcol]; exact Ne.symm hi
        have hcv : prism3Col L₀ L₁ L₂ v ≠ i := Ne.symm hi
        have hzero : ∀ s : Fin (prism3Len L₀ L₁ L₂ i), ¬ pairSpokeHit i s.1 u v := by
          intro s; dsimp [pairSpokeHit]; simp [hcu, hcv, hnotT, hnotB]
        simp [hnotT, hnotB, hzero]
      · intro h; exact absurd (mem_univ i₀) h
    have hu_le : prism3Pos L₀ L₁ L₂ u ≤ prism3Len L₀ L₁ L₂ i₀ := by
      dsimp [i₀]; rw [← hcol]; exact prism3Pos_le L₀ L₁ L₂ u
    rw [hsum_eq,
      sum_fin_between_real (prism3Len L₀ L₁ L₂ i₀)
        (prism3Pos L₀ L₁ L₂ u) (prism3Pos L₀ L₁ L₂ v)
        hu_le (prism3Pos_le L₀ L₁ L₂ v)]
    have hp_pos := pCol_pos h₀ h₁ h₂ i₀
    dsimp [alphaOf, i₀]
    rw [hcol, ← sub_mul, abs_mul, abs_of_pos hp_pos, mul_comm]
  · simp only [hcol, ↓reduceIte]
    let iu := prism3Col L₀ L₁ L₂ u
    let iv := prism3Col L₀ L₁ L₂ v
    by_cases htop : alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v ≤ 1
    · have hVT : pairViaTop u v := ⟨hcol, htop⟩
      have hnotB : ¬ pairViaBot u v := fun h => h.2 htop
      have hmin : min (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v)
          (2 - (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v)) =
          alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v :=
        min_eq_left (by linarith)
      rw [hmin]
      have hTerm_u :
          pCol L₀ L₁ L₂ iu *
            ((if pairViaTop u v ∧ pairTouchesCol iu u v then (1 : ℝ) else 0) +
             (if pairViaBot u v ∧ pairTouchesCol iu u v then (1 : ℝ) else 0) +
             ∑ s : Fin (prism3Len L₀ L₁ L₂ iu),
               if pairSpokeHit iu s.1 u v then (1 : ℝ) else 0) =
          pCol L₀ L₁ L₂ iu + alphaOf L₀ L₁ L₂ u := by
        have htc : pairTouchesCol iu u v := Or.inl rfl
        have hsp :
            (∑ s : Fin (prism3Len L₀ L₁ L₂ iu),
              if pairSpokeHit iu s.1 u v then (1 : ℝ) else 0) =
            (prism3Pos L₀ L₁ L₂ u : ℝ) := by
          have h1 :
              (∑ s : Fin (prism3Len L₀ L₁ L₂ iu),
                if pairSpokeHit iu s.1 u v then (1 : ℝ) else 0) =
              ∑ s : Fin (prism3Len L₀ L₁ L₂ iu),
                if s.1 < prism3Pos L₀ L₁ L₂ u then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hv_ne : prism3Col L₀ L₁ L₂ v ≠ iu := Ne.symm hcol
            dsimp [pairSpokeHit]
            simp [iu, hv_ne, hVT, hnotB]
          rw [h1, sum_fin_lt_real _ _ (prism3Pos_le L₀ L₁ L₂ u)]
        simp only [hVT, htc, and_self, ↓reduceIte, hnotB, false_and, add_zero, hsp]
        dsimp [alphaOf, iu]; ring
      have hTerm_v :
          pCol L₀ L₁ L₂ iv *
            ((if pairViaTop u v ∧ pairTouchesCol iv u v then (1 : ℝ) else 0) +
             (if pairViaBot u v ∧ pairTouchesCol iv u v then (1 : ℝ) else 0) +
             ∑ s : Fin (prism3Len L₀ L₁ L₂ iv),
               if pairSpokeHit iv s.1 u v then (1 : ℝ) else 0) =
          pCol L₀ L₁ L₂ iv + alphaOf L₀ L₁ L₂ v := by
        have htc : pairTouchesCol iv u v := Or.inr rfl
        have hsp :
            (∑ s : Fin (prism3Len L₀ L₁ L₂ iv),
              if pairSpokeHit iv s.1 u v then (1 : ℝ) else 0) =
            (prism3Pos L₀ L₁ L₂ v : ℝ) := by
          have h1 :
              (∑ s : Fin (prism3Len L₀ L₁ L₂ iv),
                if pairSpokeHit iv s.1 u v then (1 : ℝ) else 0) =
              ∑ s : Fin (prism3Len L₀ L₁ L₂ iv),
                if s.1 < prism3Pos L₀ L₁ L₂ v then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hu_ne : prism3Col L₀ L₁ L₂ u ≠ iv := hcol
            dsimp [pairSpokeHit]
            simp [iv, hu_ne, hVT, hnotB]
          rw [h1, sum_fin_lt_real _ _ (prism3Pos_le L₀ L₁ L₂ v)]
        simp only [hVT, htc, and_self, ↓reduceIte, hnotB, false_and, add_zero, hsp]
        dsimp [alphaOf, iv]; ring
      have hOther : ∀ i : Fin 3, i ≠ iu → i ≠ iv →
          pCol L₀ L₁ L₂ i *
            ((if pairViaTop u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
             (if pairViaBot u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
             ∑ s : Fin (prism3Len L₀ L₁ L₂ i),
               if pairSpokeHit i s.1 u v then (1 : ℝ) else 0) = 0 := by
        intro i hiu hiv
        have hnot_tc : ¬ pairTouchesCol i u v := by
          dsimp [pairTouchesCol]; exact fun h => h.elim (fun e => hiu e.symm) (fun e => hiv e.symm)
        have hsp0 : ∀ s : Fin (prism3Len L₀ L₁ L₂ i), ¬ pairSpokeHit i s.1 u v := by
          intro s; dsimp [pairSpokeHit]
          have h1 : prism3Col L₀ L₁ L₂ u ≠ i := Ne.symm hiu
          have h2 : prism3Col L₀ L₁ L₂ v ≠ i := Ne.symm hiv
          simp [h1, h2]
        simp [hnot_tc, hsp0]
      rw [← Finset.add_sum_erase Finset.univ _ (mem_univ iu),
        ← Finset.add_sum_erase (Finset.univ.erase iu) _ (mem_erase.mpr ⟨Ne.symm hcol, mem_univ iv⟩)]
      have hrest0 :
          ∑ i ∈ (Finset.univ.erase iu).erase iv,
            pCol L₀ L₁ L₂ i *
              ((if pairViaTop u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
               (if pairViaBot u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
               ∑ s : Fin (prism3Len L₀ L₁ L₂ i),
                 if pairSpokeHit i s.1 u v then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [mem_erase, mem_univ, and_true] at hi
        exact hOther i hi.2 hi.1
      rw [hTerm_u, hTerm_v, hrest0]
      dsimp [iu, iv]; ring
    · have hVB : pairViaBot u v := ⟨hcol, htop⟩
      have hnotT : ¬ pairViaTop u v := fun h => htop h.2
      have hmin : min (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v)
          (2 - (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v)) =
          2 - (alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v) :=
        min_eq_right (by linarith)
      rw [hmin]
      have hTerm_u :
          pCol L₀ L₁ L₂ iu *
            ((if pairViaTop u v ∧ pairTouchesCol iu u v then (1 : ℝ) else 0) +
             (if pairViaBot u v ∧ pairTouchesCol iu u v then (1 : ℝ) else 0) +
             ∑ s : Fin (prism3Len L₀ L₁ L₂ iu),
               if pairSpokeHit iu s.1 u v then (1 : ℝ) else 0) =
          pCol L₀ L₁ L₂ iu + (1 - alphaOf L₀ L₁ L₂ u) := by
        have htc : pairTouchesCol iu u v := Or.inl rfl
        have hsp :
            (∑ s : Fin (prism3Len L₀ L₁ L₂ iu),
              if pairSpokeHit iu s.1 u v then (1 : ℝ) else 0) =
            (prism3Len L₀ L₁ L₂ iu : ℝ) - (prism3Pos L₀ L₁ L₂ u : ℝ) := by
          have h1 :
              (∑ s : Fin (prism3Len L₀ L₁ L₂ iu),
                if pairSpokeHit iu s.1 u v then (1 : ℝ) else 0) =
              ∑ s : Fin (prism3Len L₀ L₁ L₂ iu),
                if prism3Pos L₀ L₁ L₂ u ≤ s.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hv_ne : prism3Col L₀ L₁ L₂ v ≠ iu := Ne.symm hcol
            dsimp [pairSpokeHit]
            simp [iu, hv_ne, hVB, hnotT]
          rw [h1, sum_fin_ge_real _ _ (prism3Pos_le L₀ L₁ L₂ u)]
        simp only [hnotT, false_and, ↓reduceIte, zero_add, hVB, htc, and_self, hsp]
        have hmul_len := len_mul_pCol h₀ h₁ h₂ iu
        dsimp [alphaOf, iu] at hmul_len ⊢
        linarith
      have hTerm_v :
          pCol L₀ L₁ L₂ iv *
            ((if pairViaTop u v ∧ pairTouchesCol iv u v then (1 : ℝ) else 0) +
             (if pairViaBot u v ∧ pairTouchesCol iv u v then (1 : ℝ) else 0) +
             ∑ s : Fin (prism3Len L₀ L₁ L₂ iv),
               if pairSpokeHit iv s.1 u v then (1 : ℝ) else 0) =
          pCol L₀ L₁ L₂ iv + (1 - alphaOf L₀ L₁ L₂ v) := by
        have htc : pairTouchesCol iv u v := Or.inr rfl
        have hsp :
            (∑ s : Fin (prism3Len L₀ L₁ L₂ iv),
              if pairSpokeHit iv s.1 u v then (1 : ℝ) else 0) =
            (prism3Len L₀ L₁ L₂ iv : ℝ) - (prism3Pos L₀ L₁ L₂ v : ℝ) := by
          have h1 :
              (∑ s : Fin (prism3Len L₀ L₁ L₂ iv),
                if pairSpokeHit iv s.1 u v then (1 : ℝ) else 0) =
              ∑ s : Fin (prism3Len L₀ L₁ L₂ iv),
                if prism3Pos L₀ L₁ L₂ v ≤ s.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hu_ne : prism3Col L₀ L₁ L₂ u ≠ iv := hcol
            dsimp [pairSpokeHit]
            simp [iv, hu_ne, hVB, hnotT]
          rw [h1, sum_fin_ge_real _ _ (prism3Pos_le L₀ L₁ L₂ v)]
        simp only [hnotT, false_and, ↓reduceIte, zero_add, hVB, htc, and_self, hsp]
        have hmul_len := len_mul_pCol h₀ h₁ h₂ iv
        dsimp [alphaOf, iv] at hmul_len ⊢
        linarith
      have hOther : ∀ i : Fin 3, i ≠ iu → i ≠ iv →
          pCol L₀ L₁ L₂ i *
            ((if pairViaTop u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
             (if pairViaBot u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
             ∑ s : Fin (prism3Len L₀ L₁ L₂ i),
               if pairSpokeHit i s.1 u v then (1 : ℝ) else 0) = 0 := by
        intro i hiu hiv
        have hnot_tc : ¬ pairTouchesCol i u v := by
          dsimp [pairTouchesCol]; exact fun h => h.elim (fun e => hiu e.symm) (fun e => hiv e.symm)
        have hsp0 : ∀ s : Fin (prism3Len L₀ L₁ L₂ i), ¬ pairSpokeHit i s.1 u v := by
          intro s; dsimp [pairSpokeHit]
          have h1 : prism3Col L₀ L₁ L₂ u ≠ i := Ne.symm hiu
          have h2 : prism3Col L₀ L₁ L₂ v ≠ i := Ne.symm hiv
          simp [h1, h2]
        simp [hnot_tc, hsp0]
      rw [← Finset.add_sum_erase Finset.univ _ (mem_univ iu),
        ← Finset.add_sum_erase (Finset.univ.erase iu) _ (mem_erase.mpr ⟨Ne.symm hcol, mem_univ iv⟩)]
      have hrest0 :
          ∑ i ∈ (Finset.univ.erase iu).erase iv,
            pCol L₀ L₁ L₂ i *
              ((if pairViaTop u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
               (if pairViaBot u v ∧ pairTouchesCol i u v then (1 : ℝ) else 0) +
               ∑ s : Fin (prism3Len L₀ L₁ L₂ i),
                 if pairSpokeHit i s.1 u v then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [mem_erase, mem_univ, and_true] at hi
        exact hOther i hi.2 hi.1
      rw [hTerm_u, hTerm_v, hrest0]
      dsimp [iu, iv]; ring

private def upperSlice (L₀ L₁ L₂ : ℕ) (i : Fin 3) (s : ℕ) :
    Finset (Fin (prism3Vertices L₀ L₁ L₂)) :=
  Finset.univ.filter fun w => prism3Col L₀ L₁ L₂ w = i ∧ prism3Pos L₀ L₁ L₂ w ≤ s

private def lowerSlice (L₀ L₁ L₂ : ℕ) (i : Fin 3) (s : ℕ) :
    Finset (Fin (prism3Vertices L₀ L₁ L₂)) :=
  Finset.univ.filter fun w => prism3Col L₀ L₁ L₂ w = i ∧ s < prism3Pos L₀ L₁ L₂ w

private def midSlice (L₀ L₁ L₂ : ℕ) (i : Fin 3) (s₁ s₂ : ℕ) :
    Finset (Fin (prism3Vertices L₀ L₁ L₂)) :=
  Finset.univ.filter fun w =>
    prism3Col L₀ L₁ L₂ w = i ∧ s₁ < prism3Pos L₀ L₁ L₂ w ∧ prism3Pos L₀ L₁ L₂ w ≤ s₂

private lemma pair_colBlock_eq {L₀ L₁ L₂ : ℕ} (i : Fin 3)
    (u v : Fin (prism3Vertices L₀ L₁ L₂)) :
    (if pairViaTop u v ∧ pairTouchesCol i u v then (1 : ℕ) else 0) +
      (if pairViaBot u v ∧ pairTouchesCol i u v then (1 : ℕ) else 0) =
    (if s(u, v) ∈ cutEdges (prism3ColBlock L₀ L₁ L₂ i) then (1 : ℕ) else 0) := by
  classical
  simp only [mem_cutEdges_iff, prism3ColBlock, Finset.mem_filter, Finset.mem_univ, true_and,
    pairViaTop, pairViaBot, pairTouchesCol]
  by_cases htop : alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v ≤ 1 <;>
    simp only [htop, not_true_eq_false, not_false_eq_true, and_true, and_false, false_and,
      ↓reduceIte, add_zero, zero_add] <;>
    generalize prism3Col L₀ L₁ L₂ u = cu <;>
    generalize prism3Col L₀ L₁ L₂ v = cv <;>
    fin_cases i <;> fin_cases cu <;> fin_cases cv <;>
    decide

private lemma pair_upperSlice_eq {L₀ L₁ L₂ : ℕ} (i : Fin 3) (s : ℕ)
    (u v : Fin (prism3Vertices L₀ L₁ L₂)) :
    (if pairSpokeHit i s u v then (1 : ℕ) else 0) +
      (if pairViaTop u v ∧ pairTouchesCol i u v then (1 : ℕ) else 0) =
    (if s(u, v) ∈ cutEdges (upperSlice L₀ L₁ L₂ i s) then (1 : ℕ) else 0) +
      2 * (if pairViaTop u v ∧
            ((prism3Col L₀ L₁ L₂ u = i ∧ s < prism3Pos L₀ L₁ L₂ u) ∨
             (prism3Col L₀ L₁ L₂ v = i ∧ s < prism3Pos L₀ L₁ L₂ v)) then (1 : ℕ) else 0) := by
  classical
  simp only [mem_cutEdges_iff, upperSlice, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hcu : prism3Col L₀ L₁ L₂ u = i <;> by_cases hcv : prism3Col L₀ L₁ L₂ v = i
  · have hcol : prism3Col L₀ L₁ L₂ u = prism3Col L₀ L₁ L₂ v := hcu.trans hcv.symm
    have hnotT : ¬ pairViaTop u v := fun h => h.1 hcol
    have hnotB : ¬ pairViaBot u v := fun h => h.1 hcol
    by_cases hpu : prism3Pos L₀ L₁ L₂ u ≤ s <;> by_cases hpv : prism3Pos L₀ L₁ L₂ v ≤ s
    · have h1 : ¬ (s < prism3Pos L₀ L₁ L₂ u) := by omega
      have h2 : ¬ (s < prism3Pos L₀ L₁ L₂ v) := by omega
      simp [pairSpokeHit, hcu, hcv, hnotT, hnotB, hpu, hpv, h1, h2]
    · have h2 : s < prism3Pos L₀ L₁ L₂ v := by omega
      simp [pairSpokeHit, hcu, hcv, hnotT, hnotB, hpu, hpv, h2]
    · have h1 : s < prism3Pos L₀ L₁ L₂ u := by omega
      simp [pairSpokeHit, hcu, hcv, hnotT, hnotB, hpu, hpv, h1]
    · have h1 : s < prism3Pos L₀ L₁ L₂ u := by omega
      have h2 : s < prism3Pos L₀ L₁ L₂ v := by omega
      simp [pairSpokeHit, hcu, hcv, hnotT, hnotB, hpu, hpv, h1, h2]
  · have hcol : prism3Col L₀ L₁ L₂ u ≠ prism3Col L₀ L₁ L₂ v := fun e => hcv (e.symm.trans hcu)
    have htc : pairTouchesCol i u v := Or.inl hcu
    by_cases htop : alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v ≤ 1
    · have hVT : pairViaTop u v := ⟨hcol, htop⟩
      have hnotB : ¬ pairViaBot u v := fun h => h.2 htop
      by_cases hpu : prism3Pos L₀ L₁ L₂ u ≤ s
      · have h1 : ¬ (s < prism3Pos L₀ L₁ L₂ u) := by omega
        simp [pairSpokeHit, hcu, hcv, hVT, hnotB, htc, hpu, h1]
      · have h1 : s < prism3Pos L₀ L₁ L₂ u := by omega
        simp [pairSpokeHit, hcu, hcv, hVT, hnotB, htc, hpu, h1]
    · have hVB : pairViaBot u v := ⟨hcol, htop⟩
      have hnotT : ¬ pairViaTop u v := fun h => htop h.2
      by_cases hpu : prism3Pos L₀ L₁ L₂ u ≤ s
      · simp [pairSpokeHit, hcu, hcv, hVB, hnotT, htc, hpu]
      · simp [pairSpokeHit, hcu, hcv, hVB, hnotT, htc, hpu]
  · have hcol : prism3Col L₀ L₁ L₂ u ≠ prism3Col L₀ L₁ L₂ v := fun e => hcu (e.trans hcv)
    have htc : pairTouchesCol i u v := Or.inr hcv
    by_cases htop : alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v ≤ 1
    · have hVT : pairViaTop u v := ⟨hcol, htop⟩
      have hnotB : ¬ pairViaBot u v := fun h => h.2 htop
      by_cases hpv : prism3Pos L₀ L₁ L₂ v ≤ s
      · have h2 : ¬ (s < prism3Pos L₀ L₁ L₂ v) := by omega
        simp [pairSpokeHit, hcu, hcv, hVT, hnotB, htc, hpv, h2]
      · have h2 : s < prism3Pos L₀ L₁ L₂ v := by omega
        simp [pairSpokeHit, hcu, hcv, hVT, hnotB, htc, hpv, h2]
    · have hVB : pairViaBot u v := ⟨hcol, htop⟩
      have hnotT : ¬ pairViaTop u v := fun h => htop h.2
      by_cases hpv : prism3Pos L₀ L₁ L₂ v ≤ s
      · simp [pairSpokeHit, hcu, hcv, hVB, hnotT, htc, hpv]
      · simp [pairSpokeHit, hcu, hcv, hVB, hnotT, htc, hpv]
  · have hnotTC : ¬ pairTouchesCol i u v := fun h => h.elim hcu hcv
    simp [pairSpokeHit, hcu, hcv, hnotTC]

private lemma pair_lowerSlice_le {L₀ L₁ L₂ : ℕ} (i : Fin 3) (s : ℕ)
    (u v : Fin (prism3Vertices L₀ L₁ L₂)) :
    (if s(u, v) ∈ cutEdges (lowerSlice L₀ L₁ L₂ i s) then (1 : ℕ) else 0) ≤
      (if pairSpokeHit i s u v then (1 : ℕ) else 0) +
        (if pairViaBot u v ∧ pairTouchesCol i u v then (1 : ℕ) else 0) := by
  classical
  by_cases hL : s(u, v) ∈ cutEdges (lowerSlice L₀ L₁ L₂ i s)
  · simp only [hL, ↓reduceIte]
    simp only [mem_cutEdges_iff, lowerSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hL
    have hHit : pairSpokeHit i s u v ∨ (pairViaBot u v ∧ pairTouchesCol i u v) := by
      rcases hL with ⟨⟨hcu, hu1⟩, hv_not⟩ | ⟨⟨hcv, hv1⟩, hu_not⟩
      · by_cases hcv : prism3Col L₀ L₁ L₂ v = i
        · have hv1 : prism3Pos L₀ L₁ L₂ v ≤ s := by omega
          exact Or.inl (Or.inl ⟨hcu, hcv, Or.inr ⟨hv1, hu1⟩⟩)
        · have hcol : prism3Col L₀ L₁ L₂ u ≠ prism3Col L₀ L₁ L₂ v := fun e => hcv (e.symm.trans hcu)
          by_cases htop : alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v ≤ 1
          · exact Or.inl (Or.inr (Or.inl ⟨⟨hcol, htop⟩, Or.inl ⟨hcu, hu1⟩⟩))
          · exact Or.inr ⟨⟨hcol, htop⟩, Or.inl hcu⟩
      · by_cases hcu : prism3Col L₀ L₁ L₂ u = i
        · have hu1 : prism3Pos L₀ L₁ L₂ u ≤ s := by omega
          exact Or.inl (Or.inl ⟨hcu, hcv, Or.inl ⟨hu1, hv1⟩⟩)
        · have hcol : prism3Col L₀ L₁ L₂ u ≠ prism3Col L₀ L₁ L₂ v := fun e => hcu (e.trans hcv)
          by_cases htop : alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v ≤ 1
          · exact Or.inl (Or.inr (Or.inl ⟨⟨hcol, htop⟩, Or.inr ⟨hcv, hv1⟩⟩))
          · exact Or.inr ⟨⟨hcol, htop⟩, Or.inr hcv⟩
    rcases hHit with h1 | h2
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h2.1, h2.2, and_self, ↓reduceIte]; omega
  · simp only [hL, ↓reduceIte]; exact Nat.zero_le _

private lemma pair_midSlice_le {L₀ L₁ L₂ : ℕ} (i : Fin 3) {s₁ s₂ : ℕ} (_hs12 : s₁ < s₂)
    (u v : Fin (prism3Vertices L₀ L₁ L₂)) :
    (if s(u, v) ∈ cutEdges (midSlice L₀ L₁ L₂ i s₁ s₂) then (1 : ℕ) else 0) ≤
      (if pairSpokeHit i s₁ u v then (1 : ℕ) else 0) +
        (if pairSpokeHit i s₂ u v then (1 : ℕ) else 0) := by
  classical
  by_cases hL : s(u, v) ∈ cutEdges (midSlice L₀ L₁ L₂ i s₁ s₂)
  · simp only [hL, ↓reduceIte]
    simp only [mem_cutEdges_iff, midSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hL
    have hHit : pairSpokeHit i s₁ u v ∨ pairSpokeHit i s₂ u v := by
      rcases hL with ⟨⟨hcu, hu1, hu2⟩, hv_not⟩ | ⟨⟨hcv, hv1, hv2⟩, hu_not⟩
      · by_cases hcv : prism3Col L₀ L₁ L₂ v = i
        · by_cases hv1 : prism3Pos L₀ L₁ L₂ v ≤ s₁
          · exact Or.inl (Or.inl ⟨hcu, hcv, Or.inr ⟨hv1, hu1⟩⟩)
          · have hv2 : s₂ < prism3Pos L₀ L₁ L₂ v := by omega
            exact Or.inr (Or.inl ⟨hcu, hcv, Or.inl ⟨hu2, hv2⟩⟩)
        · have hcol : prism3Col L₀ L₁ L₂ u ≠ prism3Col L₀ L₁ L₂ v := fun e => hcv (e.symm.trans hcu)
          by_cases htop : alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v ≤ 1
          · exact Or.inl (Or.inr (Or.inl ⟨⟨hcol, htop⟩, Or.inl ⟨hcu, hu1⟩⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨⟨hcol, htop⟩, Or.inl ⟨hcu, hu2⟩⟩))
      · by_cases hcu : prism3Col L₀ L₁ L₂ u = i
        · by_cases hu1 : prism3Pos L₀ L₁ L₂ u ≤ s₁
          · exact Or.inl (Or.inl ⟨hcu, hcv, Or.inl ⟨hu1, hv1⟩⟩)
          · have hu2 : s₂ < prism3Pos L₀ L₁ L₂ u := by omega
            exact Or.inr (Or.inl ⟨hcu, hcv, Or.inr ⟨hv2, hu2⟩⟩)
        · have hcol : prism3Col L₀ L₁ L₂ u ≠ prism3Col L₀ L₁ L₂ v := fun e => hcu (e.trans hcv)
          by_cases htop : alphaOf L₀ L₁ L₂ u + alphaOf L₀ L₁ L₂ v ≤ 1
          · exact Or.inl (Or.inr (Or.inl ⟨⟨hcol, htop⟩, Or.inr ⟨hcv, hv1⟩⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨⟨hcol, htop⟩, Or.inr ⟨hcv, hv2⟩⟩))
    rcases hHit with h1 | h2
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; omega
  · simp only [hL, ↓reduceIte]; exact Nat.zero_le _

private lemma pair_sum_top_eq_two {L₀ L₁ L₂ : ℕ}
    (u v : Fin (prism3Vertices L₀ L₁ L₂)) :
    (∑ i : Fin 3, if pairViaTop u v ∧ pairTouchesCol i u v then (1 : ℕ) else 0) =
      2 * (if pairViaTop u v then (1 : ℕ) else 0) := by
  rw [sum_fin3_nat]
  by_cases hVT : pairViaTop u v
  · have hne : prism3Col L₀ L₁ L₂ u ≠ prism3Col L₀ L₁ L₂ v := hVT.1
    simp only [hVT, true_and, ↓reduceIte, pairTouchesCol]
    generalize prism3Col L₀ L₁ L₂ u = cu at hne ⊢
    generalize prism3Col L₀ L₁ L₂ v = cv at hne ⊢
    fin_cases cu <;> fin_cases cv <;> (try exact absurd rfl hne) <;> decide
  · simp [hVT]

/-- **Universal Hamiltonian-Cycle Lower Bound on `𝓕₃(n)`**:
For all `L₀, L₁, L₂ ≥ 1` and every Hamiltonian cycle `w` in
`(⊤ : SimpleGraph (Fin (prism3Vertices L₀ L₁ L₂)))`,
`4 + 2 * (1 / L₀ + 1 / L₁ + 1 / L₂) ≤ tourCost (prism3Metric L₀ L₁ L₂) w`. -/
theorem four_add_two_inv_le_tourCost_prism3Metric {L₀ L₁ L₂ : ℕ}
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    {v : Fin (prism3Vertices L₀ L₁ L₂)}
    {w : (⊤ : SimpleGraph (Fin (prism3Vertices L₀ L₁ L₂))).Walk v v}
    (hw : w.IsHamiltonianCycle) :
    4 + 2 * ((1 : ℝ) / (L₀ : ℝ) + (1 : ℝ) / (L₁ : ℝ) + (1 : ℝ) / (L₂ : ℝ)) ≤
      tourCost (prism3Metric L₀ L₁ L₂) w := by
  classical
  have hn : 3 ≤ prism3Vertices L₀ L₁ L₂ := by dsimp [prism3Vertices]; omega
  obtain ⟨σ, hσ_cost⟩ := exists_equiv_of_isHamiltonianCycle hn hw
  rw [hσ_cost (prism3Metric L₀ L₁ L₂)]
  let stepU := fun k : Fin (prism3Vertices L₀ L₁ L₂) => σ k
  let stepV := fun k : Fin (prism3Vertices L₀ L₁ L₂) => σ (cycNext hn k)
  let topDeg : Fin 3 → ℕ := fun i =>
    ∑ k, if pairViaTop (stepU k) (stepV k) ∧ pairTouchesCol i (stepU k) (stepV k) then 1 else 0
  let botDeg : Fin 3 → ℕ := fun i =>
    ∑ k, if pairViaBot (stepU k) (stepV k) ∧ pairTouchesCol i (stepU k) (stepV k) then 1 else 0
  let spokeLoad : ∀ i : Fin 3, ℕ → ℕ := fun i s =>
    ∑ k, if pairSpokeHit i s (stepU k) (stepV k) then 1 else 0
  let colMult : Fin 3 → ℕ := fun i =>
    topDeg i + botDeg i + ∑ s : Fin (prism3Len L₀ L₁ L₂ i), spokeLoad i s.1
  have hCostEq :
      cycPermCost hn (prism3Metric L₀ L₁ L₂) σ =
        ∑ i : Fin 3, pCol L₀ L₁ L₂ i * (colMult i : ℝ) := by
    dsimp only [cycPermCost, prism3Metric_mk]
    calc
      (∑ k, prism3Dist L₀ L₁ L₂ (stepU k) (stepV k))
          = ∑ k, ∑ i : Fin 3, pCol L₀ L₁ L₂ i *
              ((if pairViaTop (stepU k) (stepV k) ∧ pairTouchesCol i (stepU k) (stepV k)
                  then (1 : ℝ) else 0) +
               (if pairViaBot (stepU k) (stepV k) ∧ pairTouchesCol i (stepU k) (stepV k)
                  then (1 : ℝ) else 0) +
               ∑ s : Fin (prism3Len L₀ L₁ L₂ i),
                 if pairSpokeHit i s.1 (stepU k) (stepV k) then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun k _ => prism3Dist_eq_sum_loads h₀ h₁ h₂ _ _
      _ = ∑ i : Fin 3, pCol L₀ L₁ L₂ i * (colMult i : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            have hT :
                (∑ k, if pairViaTop (stepU k) (stepV k) ∧ pairTouchesCol i (stepU k) (stepV k)
                  then (1 : ℝ) else 0) = (topDeg i : ℝ) := by
              dsimp [topDeg]; push_cast
              exact Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
            have hB :
                (∑ k, if pairViaBot (stepU k) (stepV k) ∧ pairTouchesCol i (stepU k) (stepV k)
                  then (1 : ℝ) else 0) = (botDeg i : ℝ) := by
              dsimp [botDeg]; push_cast
              exact Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
            have hS :
                (∑ k, ∑ s : Fin (prism3Len L₀ L₁ L₂ i),
                  if pairSpokeHit i s.1 (stepU k) (stepV k) then (1 : ℝ) else 0) =
                ((∑ s : Fin (prism3Len L₀ L₁ L₂ i), spokeLoad i s.1 : ℕ) : ℝ) := by
              rw [Finset.sum_comm]
              dsimp [spokeLoad]; push_cast
              exact Finset.sum_congr rfl fun s _ =>
                Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hT, hB, hS]
            dsimp [colMult]; push_cast; ring
  rw [hCostEq]
  have hColNe : ∀ i : Fin 3, (prism3ColBlock L₀ L₁ L₂ i).Nonempty :=
    fun i => ⟨prism3Top L₀ L₁ L₂ i, by simp [prism3ColBlock, prism3Top]⟩
  have hColPr : ∀ i : Fin 3, prism3ColBlock L₀ L₁ L₂ i ≠ Finset.univ := by
    intro i hU
    have hm : prism3Top L₀ L₁ L₂ (nextCol3 i) ∈ prism3ColBlock L₀ L₁ L₂ i := by
      rw [hU]; exact mem_univ _
    have hc : nextCol3 i = i := by simpa [prism3ColBlock, prism3Top] using hm
    fin_cases i <;> revert hc <;> decide
  have hUpNe : ∀ (i : Fin 3) (s : Fin (prism3Len L₀ L₁ L₂ i)),
      (upperSlice L₀ L₁ L₂ i s.1).Nonempty :=
    fun i s => ⟨prism3Top L₀ L₁ L₂ i, by simp [upperSlice, prism3Top]⟩
  have hUpPr : ∀ (i : Fin 3) (s : Fin (prism3Len L₀ L₁ L₂ i)),
      upperSlice L₀ L₁ L₂ i s.1 ≠ Finset.univ := by
    intro i s hU
    have hm : prism3Top L₀ L₁ L₂ (nextCol3 i) ∈ upperSlice L₀ L₁ L₂ i s.1 := by
      rw [hU]; exact mem_univ _
    simp only [upperSlice, Finset.mem_filter, Finset.mem_univ, true_and, prism3Top,
      prism3Col_node] at hm
    have hc := hm.1
    fin_cases i <;> revert hc <;> decide
  have hLowNe : ∀ (i : Fin 3) (s : Fin (prism3Len L₀ L₁ L₂ i)),
      (lowerSlice L₀ L₁ L₂ i s.1).Nonempty :=
    fun i s => ⟨prism3Bot L₀ L₁ L₂ i, by simp [lowerSlice, prism3Bot, s.2]⟩
  have hLowPr : ∀ (i : Fin 3) (s : Fin (prism3Len L₀ L₁ L₂ i)),
      lowerSlice L₀ L₁ L₂ i s.1 ≠ Finset.univ := by
    intro i s hU
    have hm : prism3Top L₀ L₁ L₂ (nextCol3 i) ∈ lowerSlice L₀ L₁ L₂ i s.1 := by
      rw [hU]; exact mem_univ _
    simp only [lowerSlice, Finset.mem_filter, Finset.mem_univ, true_and, prism3Top,
      prism3Col_node] at hm
    have hc := hm.1
    fin_cases i <;> revert hc <;> decide
  have hMidNe : ∀ (i : Fin 3) {s₁ s₂ : ℕ} (_h12 : s₁ < s₂) (_h2 : s₂ < prism3Len L₀ L₁ L₂ i),
      (midSlice L₀ L₁ L₂ i s₁ s₂).Nonempty :=
    fun i {s₁ s₂} h12 h2 =>
      ⟨prism3Node L₀ L₁ L₂ i (s₁ + 1) (by omega), by
        simp only [midSlice, Finset.mem_filter, Finset.mem_univ, true_and,
          prism3Col_node, prism3Pos_node]
        omega⟩
  have hMidPr : ∀ (i : Fin 3) {s₁ s₂ : ℕ},
      midSlice L₀ L₁ L₂ i s₁ s₂ ≠ Finset.univ := by
    intro i s₁ s₂ hU
    have hm : prism3Top L₀ L₁ L₂ (nextCol3 i) ∈ midSlice L₀ L₁ L₂ i s₁ s₂ := by
      rw [hU]; exact mem_univ _
    simp only [midSlice, Finset.mem_filter, Finset.mem_univ, true_and, prism3Top,
      prism3Col_node] at hm
    have hc := hm.1
    fin_cases i <;> revert hc <;> decide
  have hTopBotCut : ∀ i : Fin 3,
      topDeg i + botDeg i = (cycCutSteps hn σ (prism3ColBlock L₀ L₁ L₂ i)).card := by
    intro i
    dsimp [topDeg, botDeg, cycCutSteps]
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => pair_colBlock_eq i (stepU k) (stepV k)
  have hUpperId : ∀ (i : Fin 3) (s : Fin (prism3Len L₀ L₁ L₂ i)),
      Even (spokeLoad i s.1 + topDeg i) ∧ 2 ≤ spokeLoad i s.1 + topDeg i := by
    intro i s
    set extra : ℕ :=
      ∑ k, if pairViaTop (stepU k) (stepV k) ∧
          ((prism3Col L₀ L₁ L₂ (stepU k) = i ∧ s.1 < prism3Pos L₀ L₁ L₂ (stepU k)) ∨
           (prism3Col L₀ L₁ L₂ (stepV k) = i ∧ s.1 < prism3Pos L₀ L₁ L₂ (stepV k)))
        then 1 else 0
    have hEq :
        spokeLoad i s.1 + topDeg i =
          (cycCutSteps hn σ (upperSlice L₀ L₁ L₂ i s.1)).card + 2 * extra := by
      dsimp [spokeLoad, topDeg, cycCutSteps, extra]
      rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => pair_upperSlice_eq i s.1 (stepU k) (stepV k)
    have hEvCut := even_card_cycCutSteps hn σ (upperSlice L₀ L₁ L₂ i s.1)
    have hGe2 := two_le_card_cycCutSteps hn σ (hUpNe i s) (hUpPr i s)
    rcases hEvCut with ⟨r, hr⟩
    refine ⟨⟨r + extra, by omega⟩, by omega⟩
  have hLowerGe2 : ∀ (i : Fin 3) (s : Fin (prism3Len L₀ L₁ L₂ i)),
      2 ≤ spokeLoad i s.1 + botDeg i := by
    intro i s
    have hGe := two_le_card_cycCutSteps hn σ (hLowNe i s) (hLowPr i s)
    have hLe :
        (cycCutSteps hn σ (lowerSlice L₀ L₁ L₂ i s.1)).card ≤ spokeLoad i s.1 + botDeg i := by
      dsimp [spokeLoad, botDeg, cycCutSteps]
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => pair_lowerSlice_le i s.1 (stepU k) (stepV k)
    omega
  have hMidGe2 : ∀ (i : Fin 3) (s₁ s₂ : Fin (prism3Len L₀ L₁ L₂ i)), s₁ ≠ s₂ →
      2 ≤ spokeLoad i s₁.1 + spokeLoad i s₂.1 := by
    intro i s₁ s₂ hne
    by_cases hlt : s₁.1 < s₂.1
    · have hGe := two_le_card_cycCutSteps hn σ (hMidNe i hlt s₂.2) (hMidPr i)
      have hLe :
          (cycCutSteps hn σ (midSlice L₀ L₁ L₂ i s₁.1 s₂.1)).card ≤
            spokeLoad i s₁.1 + spokeLoad i s₂.1 := by
        dsimp [spokeLoad, cycCutSteps]
        rw [Finset.card_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => pair_midSlice_le i hlt (stepU k) (stepV k)
      omega
    · have hgt : s₂.1 < s₁.1 := by
        have hval_ne : s₁.1 ≠ s₂.1 := fun h => hne (Fin.ext h)
        omega
      have hGe := two_le_card_cycCutSteps hn σ (hMidNe i hgt s₁.2) (hMidPr i)
      have hLe :
          (cycCutSteps hn σ (midSlice L₀ L₁ L₂ i s₂.1 s₁.1)).card ≤
            spokeLoad i s₂.1 + spokeLoad i s₁.1 := by
        dsimp [spokeLoad, cycCutSteps]
        rw [Finset.card_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => pair_midSlice_le i hgt (stepU k) (stepV k)
      omega
  have hColEven : ∀ i : Fin 3, Even (topDeg i) →
      2 * prism3Len L₀ L₁ L₂ i + 2 ≤ colMult i := by
    intro i hEv
    have hLi : 1 ≤ prism3Len L₀ L₁ L₂ i := by
      fin_cases i <;> dsimp [prism3Len] <;> omega
    by_cases hZeroEx : ∃ s₀ : Fin (prism3Len L₀ L₁ L₂ i), spokeLoad i s₀.1 = 0
    · rcases hZeroEx with ⟨s₀, hs₀⟩
      have hT2 : 2 ≤ topDeg i := by have := (hUpperId i s₀).2; omega
      have hB2 : 2 ≤ botDeg i := by have := hLowerGe2 i s₀; omega
      have hOther2 : ∀ s ∈ Finset.univ.erase s₀, 2 ≤ spokeLoad i s.1 := by
        intro s hs
        have hne : s ≠ s₀ := (mem_erase.mp hs).1
        have := hMidGe2 i s s₀ hne
        omega
      have hSumSp :
          2 * (prism3Len L₀ L₁ L₂ i - 1) ≤
            ∑ s : Fin (prism3Len L₀ L₁ L₂ i), spokeLoad i s.1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (mem_univ s₀)]
        have h1 :
            ∑ s ∈ Finset.univ.erase s₀, 2 ≤
              ∑ s ∈ Finset.univ.erase s₀, spokeLoad i s.1 :=
          Finset.sum_le_sum hOther2
        simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ s₀),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        omega
      dsimp [colMult]; omega
    · simp only [not_exists] at hZeroEx
      have hTB2 : 2 ≤ topDeg i + botDeg i := by
        rw [hTopBotCut i]
        exact two_le_card_cycCutSteps hn σ (hColNe i) (hColPr i)
      have hAll2 : ∀ s ∈ (Finset.univ : Finset (Fin (prism3Len L₀ L₁ L₂ i))),
          2 ≤ spokeLoad i s.1 := by
        intro s _
        have hne0 := hZeroEx s
        rcases (hUpperId i s).1 with ⟨r₁, hr₁⟩
        rcases hEv with ⟨r₂, hr₂⟩
        omega
      have hSumSp :
          2 * prism3Len L₀ L₁ L₂ i ≤ ∑ s : Fin (prism3Len L₀ L₁ L₂ i), spokeLoad i s.1 := by
        have h1 := Finset.sum_le_sum hAll2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        omega
      dsimp [colMult]; omega
  have hColOdd : ∀ i : Fin 3, prism3Len L₀ L₁ L₂ i + 2 ≤ colMult i := by
    intro i
    by_cases hEv : Even (topDeg i)
    · have h2 := hColEven i hEv
      omega
    · have hT1 : 1 ≤ topDeg i := by
        by_contra h0
        have hz : topDeg i = 0 := by omega
        exact hEv ⟨0, by omega⟩
      have hEvTB : Even (topDeg i + botDeg i) := by
        rw [hTopBotCut i]
        exact even_card_cycCutSteps hn σ (prism3ColBlock L₀ L₁ L₂ i)
      have hB1 : 1 ≤ botDeg i := by
        by_contra h0
        have hz : botDeg i = 0 := by omega
        rw [hz, add_zero] at hEvTB
        exact hEv hEvTB
      have hAll1 : ∀ s ∈ (Finset.univ : Finset (Fin (prism3Len L₀ L₁ L₂ i))),
          1 ≤ spokeLoad i s.1 := by
        intro s _
        by_contra h0
        have hz : spokeLoad i s.1 = 0 := by omega
        have hEvU := (hUpperId i s).1
        rw [hz, zero_add] at hEvU
        exact hEv hEvU
      have hSumSp :
          prism3Len L₀ L₁ L₂ i ≤ ∑ s : Fin (prism3Len L₀ L₁ L₂ i), spokeLoad i s.1 := by
        have h1 := Finset.sum_le_sum hAll1
        simpa using h1
      dsimp [colMult]; omega
  have hSumTopEven : Even (topDeg 0 + topDeg 1 + topDeg 2) := by
    have hEq :
        topDeg 0 + topDeg 1 + topDeg 2 =
          2 * ∑ k, if pairViaTop (stepU k) (stepV k) then 1 else 0 := by
      rw [← sum_fin3_nat topDeg]
      dsimp [topDeg]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => pair_sum_top_eq_two (stepU k) (stepV k)
    exact ⟨∑ k, if pairViaTop (stepU k) (stepV k) then 1 else 0, by omega⟩
  have hExistsEven : Even (topDeg 0) ∨ Even (topDeg 1) ∨ Even (topDeg 2) := by
    by_contra hAllOdd
    simp only [not_or, Nat.not_even_iff_odd] at hAllOdd
    rcases hAllOdd with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    rcases hSumTopEven with ⟨d, hd⟩
    omega
  have hRealOdd : ∀ i : Fin 3,
      1 + 2 * pCol L₀ L₁ L₂ i ≤ pCol L₀ L₁ L₂ i * (colMult i : ℝ) := by
    intro i
    have hnat : ((prism3Len L₀ L₁ L₂ i + 2 : ℕ) : ℝ) ≤ (colMult i : ℝ) :=
      Nat.cast_le.mpr (hColOdd i)
    have hmul := mul_le_mul_of_nonneg_left hnat (le_of_lt (pCol_pos h₀ h₁ h₂ i))
    have hlen := len_mul_pCol h₀ h₁ h₂ i
    push_cast at hmul
    linarith
  have hRealEven : ∀ i : Fin 3, Even (topDeg i) →
      2 + 2 * pCol L₀ L₁ L₂ i ≤ pCol L₀ L₁ L₂ i * (colMult i : ℝ) := by
    intro i hEv
    have hnat : ((2 * prism3Len L₀ L₁ L₂ i + 2 : ℕ) : ℝ) ≤ (colMult i : ℝ) :=
      Nat.cast_le.mpr (hColEven i hEv)
    have hmul := mul_le_mul_of_nonneg_left hnat (le_of_lt (pCol_pos h₀ h₁ h₂ i))
    have hlen := len_mul_pCol h₀ h₁ h₂ i
    push_cast at hmul
    linarith
  rw [sum_fin3]
  have b0 := hRealOdd 0
  have b1 := hRealOdd 1
  have b2 := hRealOdd 2
  rcases hExistsEven with hE0 | hE1 | hE2
  · have e0 := hRealEven 0 hE0
    dsimp [pCol, prism3Len] at e0 b1 b2 ⊢; linarith
  · have e1 := hRealEven 1 hE1
    dsimp [pCol, prism3Len] at b0 e1 b2 ⊢; linarith
  · have e2 := hRealEven 2 hE2
    dsimp [pCol, prism3Len] at b0 b1 e2 ⊢; linarith

/-- Matching ratio form of the lower bound: every Hamiltonian cycle `w` satisfies
`prism3GapRatio L₀ L₁ L₂ * lpCost (prism3Metric L₀ L₁ L₂) (prism3Point L₀ L₁ L₂) ≤
  tourCost (prism3Metric L₀ L₁ L₂) w`. -/
theorem prism3GapRatio_mul_lpCost_le_tourCost {L₀ L₁ L₂ : ℕ}
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    {v : Fin (prism3Vertices L₀ L₁ L₂)}
    {w : (⊤ : SimpleGraph (Fin (prism3Vertices L₀ L₁ L₂))).Walk v v}
    (hw : w.IsHamiltonianCycle) :
    prism3GapRatio L₀ L₁ L₂ *
        lpCost (prism3Metric L₀ L₁ L₂) (prism3Point L₀ L₁ L₂) ≤
      tourCost (prism3Metric L₀ L₁ L₂) w := by
  set S : ℝ := (1 : ℝ) / (L₀ : ℝ) + (1 : ℝ) / (L₁ : ℝ) + (1 : ℝ) / (L₂ : ℝ)
  have hp₀ : 0 < (1 : ℝ) / (L₀ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hp₁ : 0 < (1 : ℝ) / (L₁ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hp₂ : 0 < (1 : ℝ) / (L₂ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hden : 0 < 3 + 2 * S := by dsimp [S]; linarith
  have hProd :
      prism3GapRatio L₀ L₁ L₂ *
          lpCost (prism3Metric L₀ L₁ L₂) (prism3Point L₀ L₁ L₂) =
        4 + 2 * S := by
    rw [lpCost_prism3Metric_prism3Point h₀ h₁ h₂]
    change ((4 + 2 * S) / (3 + 2 * S)) * (3 + 2 * S) = 4 + 2 * S
    exact div_mul_cancel₀ (4 + 2 * S) (ne_of_gt hden)
  rw [hProd]
  exact four_add_two_inv_le_tourCost_prism3Metric h₀ h₁ h₂ hw

/-- **Master Exact Integrality-Gap Profile Theorem on Subdivided Triangular Prisms `𝓕₃(n)`**:
For every unequal spoke-length triple `(L₀, L₁, L₂) ∈ ℕ_{≥ 1}^3` (`n = L₀ + L₁ + L₂ + 3 ≥ 6`):
1. `prism3Point L₀ L₁ L₂ ∈ subtourLP n` and `prism3GapRatio L₀ L₁ L₂ < 4 / 3`.
2. For **every** metric `IsMetric c`, there exists a Hamiltonian cycle of cost at most
   `prism3GapRatio L₀ L₁ L₂ * lpCost c (prism3Point L₀ L₁ L₂)`.
3. Under the metric `c₀ = prism3Metric L₀ L₁ L₂`, `prism3Point L₀ L₁ L₂` is an **optimal**
   subtour-LP solution (`0 < lpCost c₀ (prism3Point L₀ L₁ L₂)`) and **every** Hamiltonian cycle has
   cost at least `prism3GapRatio L₀ L₁ L₂ * lpCost c₀ (prism3Point L₀ L₁ L₂)`. -/
theorem exact_subtour_gap_profile_prism3 {L₀ L₁ L₂ : ℕ}
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) :
    prism3Point L₀ L₁ L₂ ∈ subtourLP (prism3Vertices L₀ L₁ L₂) ∧
    prism3GapRatio L₀ L₁ L₂ < (4 : ℝ) / 3 ∧
    (∀ c : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ, IsMetric c →
      ∃ (v : Fin (prism3Vertices L₀ L₁ L₂))
        (w : (⊤ : SimpleGraph (Fin (prism3Vertices L₀ L₁ L₂))).Walk v v),
        w.IsHamiltonianCycle ∧
        tourCost c w ≤ prism3GapRatio L₀ L₁ L₂ * lpCost c (prism3Point L₀ L₁ L₂)) ∧
    (∃ c₀ : Sym2 (Fin (prism3Vertices L₀ L₁ L₂)) → ℝ,
      IsMetric c₀ ∧
      0 < lpCost c₀ (prism3Point L₀ L₁ L₂) ∧
      (∀ y ∈ subtourLP (prism3Vertices L₀ L₁ L₂),
        lpCost c₀ (prism3Point L₀ L₁ L₂) ≤ lpCost c₀ y) ∧
      (∀ (v : Fin (prism3Vertices L₀ L₁ L₂))
         (w : (⊤ : SimpleGraph (Fin (prism3Vertices L₀ L₁ L₂))).Walk v v),
        w.IsHamiltonianCycle →
        prism3GapRatio L₀ L₁ L₂ * lpCost c₀ (prism3Point L₀ L₁ L₂) ≤ tourCost c₀ w)) := by
  refine ⟨prism3Point_mem_subtourLP h₀ h₁ h₂,
    prism3GapRatio_lt_four_thirds h₀ h₁ h₂,
    fun c hc => exists_hamiltonianCycle_le_prism3GapRatio h₀ h₁ h₂ c hc,
    ⟨prism3Metric L₀ L₁ L₂, isMetric_prism3Metric h₀ h₁ h₂, ?_,
      fun y hy => lpCost_prism3Metric_le_of_mem_subtourLP h₀ h₁ h₂ hy,
      fun _ _ hw => prism3GapRatio_mul_lpCost_le_tourCost h₀ h₁ h₂ hw⟩⟩
  rw [lpCost_prism3Metric_prism3Point h₀ h₁ h₂]
  have hp₀ : 0 < (1 : ℝ) / (L₀ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hp₁ : 0 < (1 : ℝ) / (L₁ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hp₂ : 0 < (1 : ℝ) / (L₂ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  linarith

end TruthMines.MetricTSPFourThirds
