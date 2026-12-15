import TruthMines.RealGrothendieckConstant.HeadContractionQuarticAlgebra

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36
  allInnerEvenRows36 allInnerOddRows36
  uePackedRows36 uoPackedRows36 vePackedRows36 voPackedRows36
  auxDegreeBox hadEvenPoly hadOddPoly

def exactRowVecEven (nA q : ℕ) : Polynomial ℝ :=
  ∑ nB ∈ Finset.Ico nA 633, Polynomial.C (outerVeCoeff q nB) * quarticEvenPoly nA nB

def exactRowVecOdd (nA q : ℕ) : Polynomial ℝ :=
  ∑ nB ∈ Finset.Ico nA 633, Polynomial.C (outerVoCoeff q nB) * quarticOddPoly nA nB

def exactBandPolyEven (nLo count a : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range count,
    Polynomial.C (outerEvenMatrix a (nLo + r)) *
      ∑ q ∈ Finset.range 104, Polynomial.C (outerUeCoeff a q) * exactRowVecEven (nLo + r) q

def exactBandPolyOdd (nLo count a : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range count,
    Polynomial.C (outerOddMatrix a (nLo + r)) *
      ∑ q ∈ Finset.range 104, Polynomial.C (outerUoCoeff a q) * exactRowVecOdd (nLo + r) q

def exactMiniBandPoly (nLo count : ℕ) : Polynomial ℝ :=
  ∑ a ∈ Finset.range 1472,
    Polynomial.X ^ a *
      (exactBandPolyOdd nLo count a * pengCompressedPoly ^ (2 * a + 1) -
       exactBandPolyEven nLo count a * pengCompressedPoly ^ (2 * a))

private lemma sum_box_sq_abstract
    (N R idx : ℕ) (subbox : Finset (Fin 4 → ℕ))
    (Ma : ℕ → ℝ) (Ua : ℕ → ℝ) (V : ℕ → ℕ → ℝ)
    (hM : ∀ n, Ma n = ∑ q ∈ Finset.range R, Ua q * V q n)
    (T : ℕ × (Fin 4 → ℕ) → ℝ) (W : ℕ → (Fin 4 → ℕ) → ℝ)
    (hT : ∀ β, T (idx, β) = ∑ n ∈ Finset.range N, Ma n * W n β)
    (Q : ℕ → ℕ → Polynomial ℝ) (d : ℕ)
    (hQ : ∀ nA nB,
      (if nB = nA then (1 : ℝ) else 2) * (∑ β ∈ subbox, W nA β * W nB β) =
        (Q nA nB).coeff d)
    (rhsVal : ℝ)
    (hBand : rhsVal =
      ∑ nA ∈ Finset.range N,
        Ma nA * ∑ q ∈ Finset.range R, Ua q * ∑ nB ∈ Finset.Ico nA N, V q nB * (Q nA nB).coeff d) :
    (∑ β ∈ subbox, (T (idx, β)) ^ 2) = rhsVal := by
  have hexp : ∀ β ∈ subbox,
      (T (idx, β)) ^ 2 =
        ∑ nA ∈ Finset.range N, ∑ nB ∈ Finset.Ico nA N,
          (if nB = nA then (1 : ℝ) else 2) * (Ma nA * Ma nB * (W nA β * W nB β)) := by
    intro β _
    rw [hT β, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsym : ∀ nA nB, (Ma nA * W nA β) * (Ma nB * W nB β) =
        Ma nA * Ma nB * (W nA β * W nB β) := fun _ _ => by ring
    simp_rw [hsym]
    exact bilinear_symm_upper_triangle N _ (fun nA nB => by ring)
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, hBand]
  simp_rw [Finset.sum_comm (s := subbox)]
  refine Finset.sum_congr rfl fun nA _ => ?_
  have hrhs :
      Ma nA *
        (∑ q ∈ Finset.range R, Ua q * ∑ nB ∈ Finset.Ico nA N, V q nB * (Q nA nB).coeff d) =
      ∑ nB ∈ Finset.Ico nA N, Ma nA * Ma nB * (Q nA nB).coeff d := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range R)]
    refine Finset.sum_congr rfl fun nB _ => ?_
    rw [← Finset.mul_sum]
    calc Ma nA * (∑ q ∈ Finset.range R, Ua q * (V q nB * (Q nA nB).coeff d))
        = Ma nA * ((∑ q ∈ Finset.range R, Ua q * V q nB) * (Q nA nB).coeff d) := by
          congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
      _ = Ma nA * Ma nB * (Q nA nB).coeff d := by rw [← hM nB]; ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun nB _ => ?_
  have hpull :
      (∑ β ∈ subbox,
        (if nB = nA then (1 : ℝ) else 2) * (Ma nA * Ma nB * (W nA β * W nB β))) =
      Ma nA * Ma nB *
        ((if nB = nA then (1 : ℝ) else 2) * ∑ β ∈ subbox, W nA β * W nB β) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [hpull, hQ nA nB]

private lemma bandPoly_zero_coeff_abstract
    (N R : ℕ) (Ma Ua : ℕ → ℝ) (V : ℕ → ℕ → ℝ) (Q : ℕ → ℕ → Polynomial ℝ) (d : ℕ) :
    (∑ r ∈ Finset.range N,
      Polynomial.C (Ma (0 + r)) *
        ∑ q ∈ Finset.range R, Polynomial.C (Ua q) *
          ∑ nB ∈ Finset.Ico (0 + r) N, Polynomial.C (V q nB) * Q (0 + r) nB).coeff d =
      ∑ nA ∈ Finset.range N,
        Ma nA * ∑ q ∈ Finset.range R, Ua q * ∑ nB ∈ Finset.Ico nA N, V q nB * (Q nA nB).coeff d := by
  simp only [zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]

attribute [local irreducible] quarticEvenPoly quarticOddPoly in
private lemma exactBandPolyEven_zero_coeff (a d : ℕ) :
    (exactBandPolyEven 0 633 a).coeff d =
      ∑ nA ∈ Finset.range 633,
        outerEvenMatrix a nA *
          ∑ q ∈ Finset.range 104, outerUeCoeff a q *
            ∑ nB ∈ Finset.Ico nA 633, outerVeCoeff q nB * (quarticEvenPoly nA nB).coeff d := by
  rw [exactBandPolyEven]
  have hcongr :
      (∑ r ∈ Finset.range 633, Polynomial.C (outerEvenMatrix a (0 + r)) *
        ∑ q ∈ Finset.range 104, Polynomial.C (outerUeCoeff a q) * exactRowVecEven (0 + r) q) =
      (∑ r ∈ Finset.range 633, Polynomial.C (outerEvenMatrix a (0 + r)) *
        ∑ q ∈ Finset.range 104, Polynomial.C (outerUeCoeff a q) *
          ∑ nB ∈ Finset.Ico (0 + r) 633, Polynomial.C (outerVeCoeff q nB) * quarticEvenPoly (0 + r) nB) :=
    Finset.sum_congr rfl fun r _ => congrArg _ (Finset.sum_congr rfl fun q _ => by rw [exactRowVecEven])
  rw [hcongr]
  exact bandPoly_zero_coeff_abstract 633 104 (outerEvenMatrix a) (outerUeCoeff a) outerVeCoeff quarticEvenPoly d

attribute [local irreducible] quarticEvenPoly quarticOddPoly in
private lemma exactBandPolyOdd_zero_coeff (a d : ℕ) :
    (exactBandPolyOdd 0 633 a).coeff d =
      ∑ nA ∈ Finset.range 633,
        outerOddMatrix a nA *
          ∑ q ∈ Finset.range 104, outerUoCoeff a q *
            ∑ nB ∈ Finset.Ico nA 633, outerVoCoeff q nB * (quarticOddPoly nA nB).coeff d := by
  rw [exactBandPolyOdd]
  have hcongr :
      (∑ r ∈ Finset.range 633, Polynomial.C (outerOddMatrix a (0 + r)) *
        ∑ q ∈ Finset.range 104, Polynomial.C (outerUoCoeff a q) * exactRowVecOdd (0 + r) q) =
      (∑ r ∈ Finset.range 633, Polynomial.C (outerOddMatrix a (0 + r)) *
        ∑ q ∈ Finset.range 104, Polynomial.C (outerUoCoeff a q) *
          ∑ nB ∈ Finset.Ico (0 + r) 633, Polynomial.C (outerVoCoeff q nB) * quarticOddPoly (0 + r) nB) :=
    Finset.sum_congr rfl fun r _ => congrArg _ (Finset.sum_congr rfl fun q _ => by rw [exactRowVecOdd])
  rw [hcongr]
  exact bandPoly_zero_coeff_abstract 633 104 (outerOddMatrix a) (outerUoCoeff a) outerVoCoeff quarticOddPoly d

lemma sum_auxDegreeBox_tableHermiteApprox_sq_even (a d : ℕ) :
    (∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1),
      (tableHermiteApprox (2 * a, β)) ^ 2) =
      (exactBandPolyEven 0 633 a).coeff d := by
  have hT : ∀ β, tableHermiteApprox (2 * a, β) =
      ∑ n ∈ Finset.range 633, outerEvenMatrix a n * (∏ r : Fin 4, innerQuantComplex n (β r)).im := by
    intro β
    unfold tableHermiteApprox
    have hev : (2 * a) % 2 = 0 := by omega
    have hdiv : (2 * a) / 2 = a := by omega
    simp only [hev, hdiv, ↓reduceIte]
  have hQ : ∀ nA nB,
      (if nB = nA then (1 : ℝ) else 2) *
        (∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1),
          (∏ r : Fin 4, innerQuantComplex nA (β r)).im *
            (∏ r : Fin 4, innerQuantComplex nB (β r)).im) =
      (quarticEvenPoly nA nB).coeff d := by
    intro nA nB
    rw [(auxDegreeBox_quartic_coeffs nA nB d).1]
    unfold quarticEvenPoly
    dsimp only
    rw [Polynomial.coeff_C_mul, mul_comm _ (Polynomial.C (4 : ℝ)), Polynomial.coeff_C_mul]
    split_ifs <;> ring
  exact sum_box_sq_abstract 633 104 (2 * a)
    (auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1))
    (outerEvenMatrix a) (outerUeCoeff a) outerVeCoeff (fun _ => rfl)
    tableHermiteApprox (fun n β => (∏ r : Fin 4, innerQuantComplex n (β r)).im) hT
    quarticEvenPoly d hQ
    ((exactBandPolyEven 0 633 a).coeff d) (exactBandPolyEven_zero_coeff a d)

lemma sum_auxDegreeBox_tableHermiteApprox_sq_odd (a d : ℕ) :
    (∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d),
      (tableHermiteApprox (2 * a + 1, β)) ^ 2) =
      (exactBandPolyOdd 0 633 a).coeff d := by
  have hT : ∀ β, tableHermiteApprox (2 * a + 1, β) =
      ∑ n ∈ Finset.range 633, outerOddMatrix a n * (∏ r : Fin 4, innerQuantComplex n (β r)).re := by
    intro β
    unfold tableHermiteApprox
    have hod : (2 * a + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * a + 1) / 2 = a := by omega
    simp only [hod, hdiv, ↓reduceIte]
  have hQ : ∀ nA nB,
      (if nB = nA then (1 : ℝ) else 2) *
        (∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d),
          (∏ r : Fin 4, innerQuantComplex nA (β r)).re *
            (∏ r : Fin 4, innerQuantComplex nB (β r)).re) =
      (quarticOddPoly nA nB).coeff d := by
    intro nA nB
    rw [(auxDegreeBox_quartic_coeffs nA nB d).2]
    unfold quarticOddPoly
    dsimp only
    rw [Polynomial.coeff_C_mul]
  exact sum_box_sq_abstract 633 104 (2 * a + 1)
    (auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d))
    (outerOddMatrix a) (outerUoCoeff a) outerVoCoeff (fun _ => rfl)
    tableHermiteApprox (fun n β => (∏ r : Fin 4, innerQuantComplex n (β r)).re) hT
    quarticOddPoly d hQ
    ((exactBandPolyOdd 0 633 a).coeff d) (exactBandPolyOdd_zero_coeff a d)

end

end TruthMines.RealGrothendieckConstant
