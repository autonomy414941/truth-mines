module

public import Mathlib.NumberTheory.Real.Irrational
public import TruthMines.Results.UnitDistanceDensity4D.SpectralDual
public import TruthMines.Results.UnitDistanceDensity4D.SixHundredCellCert

/-!
# Soundness of the 120-Vertex Regular 600-Cell Unit-Distance Independence Cut (`α = 26`)

Connects the pure-kernel bitmask/algebra certificate in `SixHundredCellCert.lean` to Euclidean
4-space `Space4 = ℝ⁴` and exports the centered 121-point 600-cell shell cut (`sixHundredCellCut`)
as a verified `ValidAvoidingCut` with exact radial response
`R(t) = 26 - 120 * Ω₄((1 / √3) * t)`.
-/

set_option autoImplicit false

noncomputable section

@[expose] public section

namespace TruthMines.UnitDistanceDensity4D

/-! ## Primitive-Operator Normalization & Arithmetic Unpacking Lemmas -/

private lemma nat_add_def (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_def (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_def (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_land_def (a b : Nat) : Nat.land a b = a &&& b := rfl
private lemma nat_lor_def (a b : Nat) : Nat.lor a b = a ||| b := rfl
private lemma nat_xor_def (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_shl_def (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_shr_def (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

private lemma sccBoolEq_eq_true (a b : Bool) :
    sccBoolEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [sccBoolEq]

private lemma sccAbsDiff_sq_cast (a b : Nat) :
    ((Nat.mul (sccAbsDiff a b) (sccAbsDiff a b) : Nat) : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  change (((a - b + (b - a)) * (a - b + (b - a)) : Nat) : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2
  rcases le_total a b with hab | hba
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le hab
    rw [h1, zero_add]
    push_cast [Nat.cast_sub hab]
    ring
  · have h2 : b - a = 0 := Nat.sub_eq_zero_of_le hba
    rw [h2, add_zero]
    push_cast [Nat.cast_sub hba]
    ring

private lemma signedProdShift4_eq (x y : Nat) :
    (((signedProdShift4 x y).1 : Nat) : ℝ) - (((signedProdShift4 x y).2 : Nat) : ℝ) =
      ((x : ℝ) - 4) * ((y : ℝ) - 4) := by
  dsimp [signedProdShift4]
  change ((x * y + 16 : Nat) : ℝ) - ((4 * (x + y) : Nat) : ℝ) = _
  push_cast
  ring

private lemma signedDiffProd_eq (x1 x2 y1 y2 : Nat) :
    (((signedDiffProd x1 x2 y1 y2).1 : Nat) : ℝ) -
      (((signedDiffProd x1 x2 y1 y2).2 : Nat) : ℝ) =
      ((x1 : ℝ) - (x2 : ℝ)) * ((y1 : ℝ) - (y2 : ℝ)) := by
  dsimp [signedDiffProd]
  change ((x1 * y1 + x2 * y2 : Nat) : ℝ) - ((x1 * y2 + x2 * y1 : Nat) : ℝ) = _
  push_cast
  ring

/-! ## Euclidean Coordinates of the 120 Vertices of the Regular 600-Cell Shell -/

/-- Shifted integer coordinate `A_k ∈ [-4, 4]` of vertex `i` in coordinate `k ∈ Fin 4`. -/
def sccCoordA (i : Fin 120) (k : Fin 4) : ℝ :=
  ((unpackNibble (sccVertPacked i.1) (2 * k.1) : Nat) : ℝ) - 4

/-- Shifted `√5`-coefficient `B_k ∈ [-4, 4]` of vertex `i` in coordinate `k ∈ Fin 4`. -/
def sccCoordB (i : Fin 120) (k : Fin 4) : ℝ :=
  ((unpackNibble (sccVertPacked i.1) (2 * k.1 + 1) : Nat) : ℝ) - 4

/-- The 120 vertices of the regular 600-cell inscribed in the sphere of radius `1 / √3` in `ℝ⁴`. -/
def sccPoint (i : Fin 120) : Space4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k =>
    (sccCoordA i k + sccCoordB i k * Real.sqrt 5) / (4 * Real.sqrt 3)

@[simp] private lemma sccPoint_ofLp (i : Fin 120) (k : Fin 4) :
    (sccPoint i).ofLp k = (sccCoordA i k + sccCoordB i k * Real.sqrt 5) / (4 * Real.sqrt 3) := rfl

private lemma checkAllVertsNorm_forall (i : Fin 120) :
    checkVertNorm16 (sccVertPacked i.1) = true := by
  have hstep : ∀ n, checkAllVertsNorm n = true →
      ∀ j ≤ n, checkVertNorm16 (sccVertPacked j) = true := by
    intro n
    induction n with
    | zero =>
      intro h j hj
      obtain rfl := Nat.le_zero.mp hj
      exact h
    | succ k ih =>
      simp only [checkAllVertsNorm, Bool.and_eq_true, nat_add_def]
      intro ⟨hk1, hk⟩ j hj
      rcases Nat.of_le_succ hj with hjk | rfl
      · exact ih hk j hjk
      · exact hk1
  exact hstep 119 sccVertsNorm_valid i.1 (Nat.lt_succ_iff.mp i.2)

private lemma checkVertNorm16_packed_sound {packed : Nat} (hv : checkVertNorm16 packed = true) :
    let A (k : Fin 4) : ℝ := ((unpackNibble packed (2 * k.1) : Nat) : ℝ) - 4
    let B (k : Fin 4) : ℝ := ((unpackNibble packed (2 * k.1 + 1) : Nat) : ℝ) - 4
    ((A 0 ^ 2 + 5 * B 0 ^ 2) + (A 1 ^ 2 + 5 * B 1 ^ 2) +
     (A 2 ^ 2 + 5 * B 2 ^ 2) + (A 3 ^ 2 + 5 * B 3 ^ 2) = 16) ∧
    (A 0 * B 0 + A 1 * B 1 + A 2 * B 2 + A 3 * B 3 = 0) := by
  dsimp only [checkVertNorm16] at hv
  simp only [Bool.and_eq_true, Nat.beq_eq] at hv
  have hsq' := congrArg (fun n : Nat => (n : ℝ)) hv.1.2
  simp only [nat_add_def] at hsq'
  have hmul5 : ∀ x : Nat, ((Nat.mul 5 x : Nat) : ℝ) = 5 * (x : ℝ) := fun x => by
    rw [nat_mul_def]; push_cast; rfl
  push_cast at hsq'
  simp only [hmul5, sccAbsDiff_sq_cast] at hsq'
  norm_num at hsq'
  have hcr' := congrArg (fun n : Nat => (n : ℝ)) hv.2
  simp only [nat_add_def] at hcr'
  push_cast at hcr'
  have p0 := signedProdShift4_eq (unpackNibble packed 0) (unpackNibble packed 1)
  have p1 := signedProdShift4_eq (unpackNibble packed 2) (unpackNibble packed 3)
  have p2 := signedProdShift4_eq (unpackNibble packed 4) (unpackNibble packed 5)
  have p3 := signedProdShift4_eq (unpackNibble packed 6) (unpackNibble packed 7)
  dsimp only
  change (((unpackNibble packed 0 : ℝ) - 4) ^ 2 + 5 * ((unpackNibble packed 1 : ℝ) - 4) ^ 2 +
          (((unpackNibble packed 2 : ℝ) - 4) ^ 2 + 5 * ((unpackNibble packed 3 : ℝ) - 4) ^ 2) +
          (((unpackNibble packed 4 : ℝ) - 4) ^ 2 + 5 * ((unpackNibble packed 5 : ℝ) - 4) ^ 2) +
          (((unpackNibble packed 6 : ℝ) - 4) ^ 2 + 5 * ((unpackNibble packed 7 : ℝ) - 4) ^ 2) = 16) ∧
         (((unpackNibble packed 0 : ℝ) - 4) * ((unpackNibble packed 1 : ℝ) - 4) +
          ((unpackNibble packed 2 : ℝ) - 4) * ((unpackNibble packed 3 : ℝ) - 4) +
          ((unpackNibble packed 4 : ℝ) - 4) * ((unpackNibble packed 5 : ℝ) - 4) +
          ((unpackNibble packed 6 : ℝ) - 4) * ((unpackNibble packed 7 : ℝ) - 4) = 0)
  exact ⟨by linarith, by linarith⟩

theorem norm_sccPoint (i : Fin 120) : ‖sccPoint i‖ = 1 / Real.sqrt 3 := by
  obtain ⟨hsqR, hcrR⟩ := checkVertNorm16_packed_sound (checkAllVertsNorm_forall i)
  change ((sccCoordA i 0 ^ 2 + 5 * sccCoordB i 0 ^ 2) +
          (sccCoordA i 1 ^ 2 + 5 * sccCoordB i 1 ^ 2) +
          (sccCoordA i 2 ^ 2 + 5 * sccCoordB i 2 ^ 2) +
          (sccCoordA i 3 ^ 2 + 5 * sccCoordB i 3 ^ 2) = 16) at hsqR
  change (sccCoordA i 0 * sccCoordB i 0 + sccCoordA i 1 * sccCoordB i 1 +
          sccCoordA i 2 * sccCoordB i 2 + sccCoordA i 3 * sccCoordB i 3 = 0) at hcrR
  have hnorm_sq : ‖sccPoint i‖ ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, sccPoint_ofLp, Real.norm_eq_abs, sq_abs]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hden : (4 * Real.sqrt 3) ^ 2 = 48 := by
      calc (4 * Real.sqrt 3) ^ 2 = 16 * Real.sqrt 3 ^ 2 := by ring
        _ = 48 := by rw [hs3]; norm_num
    have hrhs : (1 / Real.sqrt 3) ^ 2 = (1 : ℝ) / 3 := by
      rw [div_pow, hs3]; norm_num
    simp only [div_pow, hden, hrhs]
    calc (((sccCoordA i 0 + sccCoordB i 0 * Real.sqrt 5) ^ 2) / 48 +
          ((sccCoordA i 1 + sccCoordB i 1 * Real.sqrt 5) ^ 2) / 48 +
          ((sccCoordA i 2 + sccCoordB i 2 * Real.sqrt 5) ^ 2) / 48 +
          ((sccCoordA i 3 + sccCoordB i 3 * Real.sqrt 5) ^ 2) / 48)
      _ = (((sccCoordA i 0) ^ 2 + (sccCoordB i 0) ^ 2 * Real.sqrt 5 ^ 2) +
           ((sccCoordA i 1) ^ 2 + (sccCoordB i 1) ^ 2 * Real.sqrt 5 ^ 2) +
           ((sccCoordA i 2) ^ 2 + (sccCoordB i 2) ^ 2 * Real.sqrt 5 ^ 2) +
           ((sccCoordA i 3) ^ 2 + (sccCoordB i 3) ^ 2 * Real.sqrt 5 ^ 2) +
           2 * Real.sqrt 5 * (sccCoordA i 0 * sccCoordB i 0 + sccCoordA i 1 * sccCoordB i 1 +
             sccCoordA i 2 * sccCoordB i 2 + sccCoordA i 3 * sccCoordB i 3)) / 48 := by ring
      _ = (1 : ℝ) / 3 := by rw [hs5, hcrR]; linarith [hsqR]
  have hpos : 0 ≤ 1 / Real.sqrt 3 := by positivity
  nlinarith [norm_nonneg (sccPoint i), sq_nonneg (‖sccPoint i‖ - 1 / Real.sqrt 3)]

private lemma checkAdjMatchesCoords_forall (i j : Fin 120) :
    Nat.testBit (sccAdjMask i.1) j.1 =
      isUnitDistPacked (sccVertPacked i.1) (sccVertPacked j.1) := by
  have hrow_all : ∀ r, checkAdjMatchesCoords r = true →
      ∀ a ≤ r, checkAdjRow (sccVertPacked a) (sccAdjMask a) 119 = true := by
    intro r
    induction r with
    | zero =>
      intro h a ha; obtain rfl := Nat.le_zero.mp ha; exact h
    | succ k ih =>
      simp only [checkAdjMatchesCoords, Bool.and_eq_true, nat_add_def]
      intro ⟨hk1, hk⟩ a ha
      rcases Nat.of_le_succ ha with hak | rfl
      · exact ih hk a hak
      · exact hk1
  have hcol_all : ∀ vi mi c, checkAdjRow vi mi c = true →
      ∀ b ≤ c, Nat.testBit mi b = isUnitDistPacked vi (sccVertPacked b) := by
    intro vi mi c
    induction c with
    | zero =>
      intro h b hb; obtain rfl := Nat.le_zero.mp hb
      exact (sccBoolEq_eq_true _ _).mp h
    | succ k ih =>
      simp only [checkAdjRow, Bool.and_eq_true, nat_add_def]
      intro ⟨hk1, hk⟩ b hb
      rcases Nat.of_le_succ hb with hbk | rfl
      · exact ih hk b hbk
      · exact (sccBoolEq_eq_true _ _).mp hk1
  exact hcol_all _ _ 119
    (hrow_all 119 sccAdjCoords_valid i.1 (Nat.lt_succ_iff.mp i.2))
    j.1 (Nat.lt_succ_iff.mp j.2)

/-- Exact equivalence between `Nat.testBit (sccAdjMask i) j = true` and Euclidean unit distance
`dist (sccPoint i) (sccPoint j) = 1`. -/
theorem sccAdjMask_testBit_iff_dist_eq_one (i j : Fin 120) :
    Nat.testBit (sccAdjMask i.1) j.1 = true ↔ dist (sccPoint i) (sccPoint j) = 1 := by
  rw [checkAdjMatchesCoords_forall i j]
  let pu := sccVertPacked i.1
  let pv := sccVertPacked j.1
  change isUnitDistPacked pu pv = true ↔ dist (sccPoint i) (sccPoint j) = 1
  dsimp only [isUnitDistPacked]
  simp only [Bool.and_eq_true, Nat.beq_eq]
  let S_sq : ℝ :=
    ((sccCoordA i 0 - sccCoordA j 0) ^ 2 + 5 * (sccCoordB i 0 - sccCoordB j 0) ^ 2) +
    ((sccCoordA i 1 - sccCoordA j 1) ^ 2 + 5 * (sccCoordB i 1 - sccCoordB j 1) ^ 2) +
    ((sccCoordA i 2 - sccCoordA j 2) ^ 2 + 5 * (sccCoordB i 2 - sccCoordB j 2) ^ 2) +
    ((sccCoordA i 3 - sccCoordA j 3) ^ 2 + 5 * (sccCoordB i 3 - sccCoordB j 3) ^ 2)
  let S_cr : ℝ :=
    (sccCoordA i 0 - sccCoordA j 0) * (sccCoordB i 0 - sccCoordB j 0) +
    (sccCoordA i 1 - sccCoordA j 1) * (sccCoordB i 1 - sccCoordB j 1) +
    (sccCoordA i 2 - sccCoordA j 2) * (sccCoordB i 2 - sccCoordB j 2) +
    (sccCoordA i 3 - sccCoordA j 3) * (sccCoordB i 3 - sccCoordB j 3)
  have hdiff_ofLp : ∀ k : Fin 4,
      (sccPoint i - sccPoint j).ofLp k =
        ((sccCoordA i k - sccCoordA j k) + (sccCoordB i k - sccCoordB j k) * Real.sqrt 5) /
          (4 * Real.sqrt 3) := by
    intro k
    change (sccPoint i).ofLp k - (sccPoint j).ofLp k = _
    simp only [sccPoint_ofLp]
    ring
  have hdist_sq : dist (sccPoint i) (sccPoint j) ^ 2 = (S_sq + 2 * Real.sqrt 5 * S_cr) / 48 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, hdiff_ofLp, Real.norm_eq_abs, sq_abs]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hden : (4 * Real.sqrt 3) ^ 2 = 48 := by
      calc (4 * Real.sqrt 3) ^ 2 = 16 * Real.sqrt 3 ^ 2 := by ring
        _ = 48 := by rw [hs3]; norm_num
    simp only [div_pow, hden]
    dsimp only [S_sq, S_cr]
    calc (((sccCoordA i 0 - sccCoordA j 0 + (sccCoordB i 0 - sccCoordB j 0) * Real.sqrt 5) ^ 2) / 48 +
          ((sccCoordA i 1 - sccCoordA j 1 + (sccCoordB i 1 - sccCoordB j 1) * Real.sqrt 5) ^ 2) / 48 +
          ((sccCoordA i 2 - sccCoordA j 2 + (sccCoordB i 2 - sccCoordB j 2) * Real.sqrt 5) ^ 2) / 48 +
          ((sccCoordA i 3 - sccCoordA j 3 + (sccCoordB i 3 - sccCoordB j 3) * Real.sqrt 5) ^ 2) / 48)
      _ = (((sccCoordA i 0 - sccCoordA j 0) ^ 2 + (sccCoordB i 0 - sccCoordB j 0) ^ 2 * Real.sqrt 5 ^ 2) +
           ((sccCoordA i 1 - sccCoordA j 1) ^ 2 + (sccCoordB i 1 - sccCoordB j 1) ^ 2 * Real.sqrt 5 ^ 2) +
           ((sccCoordA i 2 - sccCoordA j 2) ^ 2 + (sccCoordB i 2 - sccCoordB j 2) ^ 2 * Real.sqrt 5 ^ 2) +
           ((sccCoordA i 3 - sccCoordA j 3) ^ 2 + (sccCoordB i 3 - sccCoordB j 3) ^ 2 * Real.sqrt 5 ^ 2) +
           2 * Real.sqrt 5 * ((sccCoordA i 0 - sccCoordA j 0) * (sccCoordB i 0 - sccCoordB j 0) +
             (sccCoordA i 1 - sccCoordA j 1) * (sccCoordB i 1 - sccCoordB j 1) +
             (sccCoordA i 2 - sccCoordA j 2) * (sccCoordB i 2 - sccCoordB j 2) +
             (sccCoordA i 3 - sccCoordA j 3) * (sccCoordB i 3 - sccCoordB j 3))) / 48 := by ring
      _ = _ := by rw [hs5]; ring
  let natSq :=
    Nat.add
      (Nat.add
        (Nat.add (Nat.mul (sccAbsDiff (unpackNibble pu 0) (unpackNibble pv 0))
                          (sccAbsDiff (unpackNibble pu 0) (unpackNibble pv 0)))
                 (Nat.mul 5 (Nat.mul (sccAbsDiff (unpackNibble pu 1) (unpackNibble pv 1))
                                     (sccAbsDiff (unpackNibble pu 1) (unpackNibble pv 1)))))
        (Nat.add (Nat.mul (sccAbsDiff (unpackNibble pu 2) (unpackNibble pv 2))
                          (sccAbsDiff (unpackNibble pu 2) (unpackNibble pv 2)))
                 (Nat.mul 5 (Nat.mul (sccAbsDiff (unpackNibble pu 3) (unpackNibble pv 3))
                                     (sccAbsDiff (unpackNibble pu 3) (unpackNibble pv 3))))))
      (Nat.add
        (Nat.add (Nat.mul (sccAbsDiff (unpackNibble pu 4) (unpackNibble pv 4))
                          (sccAbsDiff (unpackNibble pu 4) (unpackNibble pv 4)))
                 (Nat.mul 5 (Nat.mul (sccAbsDiff (unpackNibble pu 5) (unpackNibble pv 5))
                                     (sccAbsDiff (unpackNibble pu 5) (unpackNibble pv 5)))))
        (Nat.add (Nat.mul (sccAbsDiff (unpackNibble pu 6) (unpackNibble pv 6))
                          (sccAbsDiff (unpackNibble pu 6) (unpackNibble pv 6)))
                 (Nat.mul 5 (Nat.mul (sccAbsDiff (unpackNibble pu 7) (unpackNibble pv 7))
                                     (sccAbsDiff (unpackNibble pu 7) (unpackNibble pv 7))))))
  have hmul5 : ∀ x : Nat, ((Nat.mul 5 x : Nat) : ℝ) = 5 * (x : ℝ) := fun x => by
    rw [nat_mul_def]; push_cast; rfl
  have hnatSq_eq : (natSq : ℝ) = S_sq := by
    dsimp only [natSq, S_sq, sccCoordA, sccCoordB, pu, pv]
    simp only [nat_add_def]
    push_cast
    simp only [hmul5, sccAbsDiff_sq_cast]
    change ((unpackNibble (sccVertPacked i.1) 0 : ℝ) - (unpackNibble (sccVertPacked j.1) 0 : ℝ)) ^ 2 +
            5 * ((unpackNibble (sccVertPacked i.1) 1 : ℝ) - (unpackNibble (sccVertPacked j.1) 1 : ℝ)) ^ 2 +
           (((unpackNibble (sccVertPacked i.1) 2 : ℝ) - (unpackNibble (sccVertPacked j.1) 2 : ℝ)) ^ 2 +
            5 * ((unpackNibble (sccVertPacked i.1) 3 : ℝ) - (unpackNibble (sccVertPacked j.1) 3 : ℝ)) ^ 2) +
          ((((unpackNibble (sccVertPacked i.1) 4 : ℝ) - (unpackNibble (sccVertPacked j.1) 4 : ℝ)) ^ 2 +
            5 * ((unpackNibble (sccVertPacked i.1) 5 : ℝ) - (unpackNibble (sccVertPacked j.1) 5 : ℝ)) ^ 2) +
           (((unpackNibble (sccVertPacked i.1) 6 : ℝ) - (unpackNibble (sccVertPacked j.1) 6 : ℝ)) ^ 2 +
            5 * ((unpackNibble (sccVertPacked i.1) 7 : ℝ) - (unpackNibble (sccVertPacked j.1) 7 : ℝ)) ^ 2)) =
          ((unpackNibble (sccVertPacked i.1) 0 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 0 : ℝ) - 4)) ^ 2 +
            5 * ((unpackNibble (sccVertPacked i.1) 1 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 1 : ℝ) - 4)) ^ 2 +
          (((unpackNibble (sccVertPacked i.1) 2 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 2 : ℝ) - 4)) ^ 2 +
            5 * ((unpackNibble (sccVertPacked i.1) 3 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 3 : ℝ) - 4)) ^ 2) +
          (((unpackNibble (sccVertPacked i.1) 4 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 4 : ℝ) - 4)) ^ 2 +
            5 * ((unpackNibble (sccVertPacked i.1) 5 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 5 : ℝ) - 4)) ^ 2) +
          (((unpackNibble (sccVertPacked i.1) 6 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 6 : ℝ) - 4)) ^ 2 +
            5 * ((unpackNibble (sccVertPacked i.1) 7 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 7 : ℝ) - 4)) ^ 2)
    ring
  let posCr :=
    Nat.add
      (Nat.add (signedDiffProd (unpackNibble pu 0) (unpackNibble pv 0) (unpackNibble pu 1) (unpackNibble pv 1)).1
               (signedDiffProd (unpackNibble pu 2) (unpackNibble pv 2) (unpackNibble pu 3) (unpackNibble pv 3)).1)
      (Nat.add (signedDiffProd (unpackNibble pu 4) (unpackNibble pv 4) (unpackNibble pu 5) (unpackNibble pv 5)).1
               (signedDiffProd (unpackNibble pu 6) (unpackNibble pv 6) (unpackNibble pu 7) (unpackNibble pv 7)).1)
  let negCr :=
    Nat.add
      (Nat.add (signedDiffProd (unpackNibble pu 0) (unpackNibble pv 0) (unpackNibble pu 1) (unpackNibble pv 1)).2
               (signedDiffProd (unpackNibble pu 2) (unpackNibble pv 2) (unpackNibble pu 3) (unpackNibble pv 3)).2)
      (Nat.add (signedDiffProd (unpackNibble pu 4) (unpackNibble pv 4) (unpackNibble pu 5) (unpackNibble pv 5)).2
               (signedDiffProd (unpackNibble pu 6) (unpackNibble pv 6) (unpackNibble pu 7) (unpackNibble pv 7)).2)
  have hcr_eq : (posCr : ℝ) - (negCr : ℝ) = S_cr := by
    dsimp only [posCr, negCr, S_cr, sccCoordA, sccCoordB, pu, pv]
    simp only [nat_add_def]
    push_cast
    have d0 := signedDiffProd_eq (unpackNibble (sccVertPacked i.1) 0) (unpackNibble (sccVertPacked j.1) 0)
                                 (unpackNibble (sccVertPacked i.1) 1) (unpackNibble (sccVertPacked j.1) 1)
    have d1 := signedDiffProd_eq (unpackNibble (sccVertPacked i.1) 2) (unpackNibble (sccVertPacked j.1) 2)
                                 (unpackNibble (sccVertPacked i.1) 3) (unpackNibble (sccVertPacked j.1) 3)
    have d2 := signedDiffProd_eq (unpackNibble (sccVertPacked i.1) 4) (unpackNibble (sccVertPacked j.1) 4)
                                 (unpackNibble (sccVertPacked i.1) 5) (unpackNibble (sccVertPacked j.1) 5)
    have d3 := signedDiffProd_eq (unpackNibble (sccVertPacked i.1) 6) (unpackNibble (sccVertPacked j.1) 6)
                                 (unpackNibble (sccVertPacked i.1) 7) (unpackNibble (sccVertPacked j.1) 7)
    change ((signedDiffProd (unpackNibble (sccVertPacked i.1) 0) (unpackNibble (sccVertPacked j.1) 0)
                            (unpackNibble (sccVertPacked i.1) 1) (unpackNibble (sccVertPacked j.1) 1)).1 : ℝ) +
           ((signedDiffProd (unpackNibble (sccVertPacked i.1) 2) (unpackNibble (sccVertPacked j.1) 2)
                            (unpackNibble (sccVertPacked i.1) 3) (unpackNibble (sccVertPacked j.1) 3)).1 : ℝ) +
           (((signedDiffProd (unpackNibble (sccVertPacked i.1) 4) (unpackNibble (sccVertPacked j.1) 4)
                             (unpackNibble (sccVertPacked i.1) 5) (unpackNibble (sccVertPacked j.1) 5)).1 : ℝ) +
            ((signedDiffProd (unpackNibble (sccVertPacked i.1) 6) (unpackNibble (sccVertPacked j.1) 6)
                             (unpackNibble (sccVertPacked i.1) 7) (unpackNibble (sccVertPacked j.1) 7)).1 : ℝ)) -
           (((signedDiffProd (unpackNibble (sccVertPacked i.1) 0) (unpackNibble (sccVertPacked j.1) 0)
                             (unpackNibble (sccVertPacked i.1) 1) (unpackNibble (sccVertPacked j.1) 1)).2 : ℝ) +
            ((signedDiffProd (unpackNibble (sccVertPacked i.1) 2) (unpackNibble (sccVertPacked j.1) 2)
                             (unpackNibble (sccVertPacked i.1) 3) (unpackNibble (sccVertPacked j.1) 3)).2 : ℝ) +
            (((signedDiffProd (unpackNibble (sccVertPacked i.1) 4) (unpackNibble (sccVertPacked j.1) 4)
                              (unpackNibble (sccVertPacked i.1) 5) (unpackNibble (sccVertPacked j.1) 5)).2 : ℝ) +
             ((signedDiffProd (unpackNibble (sccVertPacked i.1) 6) (unpackNibble (sccVertPacked j.1) 6)
                              (unpackNibble (sccVertPacked i.1) 7) (unpackNibble (sccVertPacked j.1) 7)).2 : ℝ))) =
           ((unpackNibble (sccVertPacked i.1) 0 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 0 : ℝ) - 4)) *
             ((unpackNibble (sccVertPacked i.1) 1 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 1 : ℝ) - 4)) +
           ((unpackNibble (sccVertPacked i.1) 2 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 2 : ℝ) - 4)) *
             ((unpackNibble (sccVertPacked i.1) 3 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 3 : ℝ) - 4)) +
           ((unpackNibble (sccVertPacked i.1) 4 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 4 : ℝ) - 4)) *
             ((unpackNibble (sccVertPacked i.1) 5 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 5 : ℝ) - 4)) +
           ((unpackNibble (sccVertPacked i.1) 6 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 6 : ℝ) - 4)) *
             ((unpackNibble (sccVertPacked i.1) 7 : ℝ) - 4 - ((unpackNibble (sccVertPacked j.1) 7 : ℝ) - 4))
    linarith
  change (natSq = 48 ∧ posCr = negCr) ↔ dist (sccPoint i) (sccPoint j) = 1
  constructor
  · rintro ⟨h1, h2⟩
    have hS1 : S_sq = 48 := by rw [← hnatSq_eq, h1]; norm_num
    have hS2 : S_cr = 0 := by rw [← hcr_eq, h2, sub_self]
    have hdsq : dist (sccPoint i) (sccPoint j) ^ 2 = 1 := by
      rw [hdist_sq, hS1, hS2]; norm_num
    nlinarith [dist_nonneg (x := sccPoint i) (y := sccPoint j)]
  · intro hd1
    have hdsq : S_sq + 2 * Real.sqrt 5 * S_cr = 48 := by
      have : dist (sccPoint i) (sccPoint j) ^ 2 = 1 := by rw [hd1]; norm_num
      linarith [hdist_sq]
    have hirr : Irrational (Real.sqrt 5) :=
      Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
    have hcr0 : posCr = negCr := by
      by_contra hne
      have hcr_ne : S_cr ≠ 0 := by
        rw [← hcr_eq, sub_ne_zero]
        exact Nat.cast_injective.ne hne
      let q : ℚ := ((48 : ℚ) - (natSq : ℚ)) / (2 * ((posCr : ℚ) - (negCr : ℚ)))
      have hq : (q : ℝ) = Real.sqrt 5 := by
        dsimp only [q]
        push_cast
        rw [hnatSq_eq, hcr_eq]
        field_simp [hcr_ne]
        linarith
      exact hirr ⟨q, hq⟩
    refine ⟨?_, hcr0⟩
    have hS2 : S_cr = 0 := by rw [← hcr_eq, hcr0, sub_self]
    have hS1 : (natSq : ℝ) = ((48 : Nat) : ℝ) := by
      rw [hnatSq_eq]; rw [hS2, mul_zero, add_zero] at hdsq; push_cast; linarith
    exact Nat.cast_injective hS1

/-! ## Automorphisms and Orbit-Clique-Cover Refutation Soundness (`α ≤ 26`) -/

/-- Graph-theoretic independence predicate on the 120-vertex 600-cell unit-distance graph. -/
def IsSCCIndep (S : Finset (Fin 120)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Nat.testBit (sccAdjMask u.1) v.1 = false

/-- Bitmask inclusion predicate for vertex subsets `S ⊆ Fin 120`. -/
def SubMask (S : Finset (Fin 120)) (m : Nat) : Prop :=
  ∀ u ∈ S, Nat.testBit m u.1 = true

private lemma testBit_fullMask {i : Nat} (hi : i < 120) :
    Nat.testBit SCC_FULL_MASK i = true := by
  have h1 : SCC_FULL_MASK = 2 ^ 120 - 1 := by decide
  rw [h1, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hi

private lemma checkSingleAut_all {aid : Nat} (haid : aid < SCC_NUM_AUTS) :
    checkSingleAut aid = true := by
  have hrange : ∀ start cnt, checkAutRange start cnt = true →
      ∀ x, start ≤ x → x < start + cnt → checkSingleAut x = true := by
    intro start cnt
    induction cnt generalizing start with
    | zero => intro _ x hx1 hx2; omega
    | succ c ih =>
      simp only [checkAutRange, Bool.and_eq_true, nat_add_def]
      intro ⟨hs, hrest⟩ x hx1 hx2
      rcases eq_or_lt_of_le hx1 with rfl | hgt
      · exact hs
      · exact ih (start + 1) hrest x hgt (by omega)
  have h175 : SCC_NUM_AUTS = 175 := rfl
  rw [h175] at haid
  by_cases h0 : aid < 25
  · exact hrange 0 25 sccAuts_chunk0 aid (Nat.zero_le _) h0
  · by_cases h1 : aid < 50
    · exact hrange 25 25 sccAuts_chunk1 aid (by omega) h1
    · by_cases h2 : aid < 75
      · exact hrange 50 25 sccAuts_chunk2 aid (by omega) h2
      · by_cases h3 : aid < 100
        · exact hrange 75 25 sccAuts_chunk3 aid (by omega) h3
        · by_cases h4 : aid < 125
          · exact hrange 100 25 sccAuts_chunk4 aid (by omega) h4
          · by_cases h5 : aid < 150
            · exact hrange 125 25 sccAuts_chunk5 aid (by omega) h5
            · exact hrange 150 25 sccAuts_chunk6 aid (by omega) (by omega)

private lemma checkNbrPackedMatchesMasks_all (u : Fin 120) :
    unpack20ToMask 20 (sccNbrPacked u.1) 0 = sccAdjMask u.1 := by
  have hall : ∀ n, checkNbrPackedMatchesMasks n = true →
      ∀ i ≤ n, unpack20ToMask 20 (sccNbrPacked i) 0 = sccAdjMask i := by
    intro n
    induction n with
    | zero =>
      simp only [checkNbrPackedMatchesMasks, Nat.beq_eq]
      intro h i hi; obtain rfl := Nat.le_zero.mp hi; exact h
    | succ k ih =>
      simp only [checkNbrPackedMatchesMasks, Bool.and_eq_true, Nat.beq_eq, nat_add_def]
      intro ⟨hk1, hk⟩ i hi
      rcases Nat.of_le_succ hi with hik | rfl
      · exact ih hk i hik
      · exact hk1
  exact hall 119 sccNbrLists_valid u.1 (Nat.lt_succ_iff.mp u.2)

private lemma unpack20_preserves_adj {packedPerm targetMask : Nat} :
    ∀ (k packed acc v : Nat),
      checkMapped20Nbrs packedPerm targetMask k packed = true →
      Nat.testBit (unpack20ToMask k packed acc) v = true →
      Nat.testBit acc v = true ∨ Nat.testBit targetMask (sccPermAt packedPerm v) = true := by
  intro k
  induction k with
  | zero =>
    intro packed acc v _ hbit
    exact Or.inl hbit
  | succ k ih =>
    intro packed acc v hchk hbit
    simp only [checkMapped20Nbrs, Bool.and_eq_true] at hchk
    dsimp only [unpack20ToMask] at hbit
    rcases ih (Nat.shiftRight packed 7) (Nat.lor acc (Nat.shiftLeft 1 (Nat.land packed 127)))
        v hchk.2 hbit with hacc' | hmap
    · simp only [nat_lor_def, nat_shl_def, nat_land_def, Nat.testBit_or, Bool.or_eq_true] at hacc'
      rcases hacc' with ha | hsingle
      · exact Or.inl ha
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hsingle
        rw [← hsingle, ← nat_land_def]
        exact Or.inr hchk.1
    · exact Or.inr hmap

private lemma checkAutLoop_invariant {p : Nat} :
    ∀ (k u curPerm seen : Nat),
      curPerm = Nat.shiftRight p (7 * u) →
      checkAutLoop p k u curPerm seen = true →
      (∀ idx < k,
        sccPermAt p (u + idx) < 120 ∧
        checkMapped20Nbrs p (sccAdjMask (sccPermAt p (u + idx))) 20 (sccNbrPacked (u + idx)) = true) ∧
      (∀ y < 120, Nat.testBit seen y = true ∨ ∃ idx < k, sccPermAt p (u + idx) = y) := by
  intro k
  induction k with
  | zero =>
    intro u curPerm seen _ hchk
    simp only [checkAutLoop, Nat.beq_eq] at hchk
    refine ⟨fun _ h => by omega, fun y hy => Or.inl ?_⟩
    rw [hchk]
    exact testBit_fullMask hy
  | succ k ih =>
    intro u curPerm seen hcur hchk
    simp only [checkAutLoop, checkAutVertex, Bool.and_eq_true, Nat.ble_eq, nat_add_def] at hchk
    rcases hchk with ⟨⟨hpu_lt, hmap⟩, hrest⟩
    have hpu_eq : Nat.land curPerm 127 = sccPermAt p u := by
      rw [hcur]; rfl
    have hnext : Nat.shiftRight curPerm 7 = Nat.shiftRight p (7 * (u + 1)) := by
      rw [hcur]
      simp only [nat_shr_def, ← Nat.shiftRight_add]
      congr 1
    obtain ⟨h1, h2⟩ := ih (u + 1) (Nat.shiftRight curPerm 7)
      (Nat.lor seen (Nat.shiftLeft 1 (Nat.land curPerm 127))) hnext hrest
    refine ⟨?_, ?_⟩
    · intro idx hidx
      rcases idx with _ | idx'
      · simp only [Nat.add_zero]
        rw [← hpu_eq]
        exact ⟨by omega, hmap⟩
      · have hidx' : idx' < k := by omega
        have heq : u + (idx' + 1) = (u + 1) + idx' := by omega
        rw [heq]
        exact h1 idx' hidx'
    · intro y hy
      rcases h2 y hy with hseen' | ⟨idx', hidx', hy_eq⟩
      · simp only [nat_lor_def, nat_shl_def, Nat.testBit_or, Bool.or_eq_true] at hseen'
        rcases hseen' with hs | hsingle
        · exact Or.inl hs
        · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, hpu_eq] at hsingle
          exact Or.inr ⟨0, Nat.zero_lt_succ k, hsingle⟩
      · exact Or.inr ⟨idx' + 1, Nat.succ_lt_succ hidx', by simpa [Nat.add_assoc, Nat.add_comm 1] using hy_eq⟩

private lemma boolRel_iff_of_injective {α : Type} [Fintype α] [DecidableEq α]
    (rel : α → α → Bool) (π : α → α) (hinj : Function.Injective π)
    (hfwd : ∀ a b : α, rel a b = true → rel (π a) (π b) = true) (u v : α) :
    rel (π u) (π v) = rel u v := by
  let E : Finset (α × α) := Finset.univ.filter fun q => rel q.1 q.2
  let Φ : α × α → α × α := fun q => (π q.1, π q.2)
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    rcases Prod.mk.inj hab with ⟨h1, h2⟩
    exact Prod.ext (hinj h1) (hinj h2)
  have hsub : E.image Φ ⊆ E := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hq0 ⊢
    exact hfwd q0.1 q0.2 hq0
  have hE_eq : E.image Φ = E :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective E hΦ_inj])
  cases hbit : rel u v
  · by_contra hne
    have htrue : rel (π u) (π v) = true := Bool.eq_true_of_not_eq_false hne
    have hmem : Φ (u, v) ∈ E := by
      simp only [E, Φ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact htrue
    rw [← hE_eq, Finset.mem_image] at hmem
    rcases hmem with ⟨q0, hq0, heq⟩
    have hq0_eq := hΦ_inj heq
    subst hq0_eq
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hq0
    rw [hbit] at hq0
    contradiction
  · exact hfwd u v hbit

private lemma runCheckAut_sound {p : Nat} (hsingle : runCheckAut p = true) :
    ∃ π : Fin 120 → Fin 120,
      Function.Injective π ∧
      (∀ u : Fin 120, (π u).1 = sccPermAt p u.1) ∧
      (∀ u v : Fin 120,
        Nat.testBit (sccAdjMask (π u).1) (π v).1 = Nat.testBit (sccAdjMask u.1) v.1) := by
  dsimp only [runCheckAut] at hsingle
  split at hsingle
  · contradiction
  · obtain ⟨hverts, hsurj_raw⟩ := checkAutLoop_invariant 120 0 p 0 (by simp) hsingle
    let π : Fin 120 → Fin 120 := fun u => ⟨sccPermAt p u.1, by
      simpa using (hverts u.1 u.2).1⟩
    have hsurj : Function.Surjective π := by
      intro y
      rcases hsurj_raw y.1 y.2 with h0 | ⟨idx, hidx, heq⟩
      · simp at h0
      · refine ⟨⟨idx, hidx⟩, Fin.ext ?_⟩
        simpa [π] using heq
    have hinj : Function.Injective π := Finite.injective_iff_surjective.mpr hsurj
    have hfwd : ∀ u v : Fin 120,
        Nat.testBit (sccAdjMask u.1) v.1 = true →
        Nat.testBit (sccAdjMask (π u).1) (π v).1 = true := by
      intro u v hadj
      rw [← checkNbrPackedMatchesMasks_all u] at hadj
      have hm := (hverts u.1 u.2).2
      simp only [zero_add] at hm
      rcases unpack20_preserves_adj 20 (sccNbrPacked u.1) 0 v.1 hm hadj with h0 | hok
      · simp at h0
      · exact hok
    exact ⟨π, hinj, fun _ => rfl,
      boolRel_iff_of_injective (fun a b : Fin 120 => Nat.testBit (sccAdjMask a.1) b.1) π hinj hfwd⟩

/-- Any verified automorphism ID `aid < 175` defines an adjacency-preserving bijection on `Fin 120`. -/
private lemma aut_sound {aid : Nat} (haid : aid < SCC_NUM_AUTS) :
    ∃ π : Fin 120 → Fin 120,
      Function.Injective π ∧
      (∀ u : Fin 120, (π u).1 = sccPermAt (sccAutPacked aid) u.1) ∧
      (∀ u v : Fin 120,
        Nat.testBit (sccAdjMask (π u).1) (π v).1 = Nat.testBit (sccAdjMask u.1) v.1) :=
  runCheckAut_sound (checkSingleAut_all haid)

private lemma checkMaskImageSub_sound {candMask p : Nat} :
    ∀ (k idx curPerm : Nat),
      curPerm = Nat.shiftRight p (7 * idx) →
      checkMaskImageSub candMask k idx curPerm = true →
      ∀ i < k, Nat.testBit candMask (idx + i) = true →
        Nat.testBit candMask (sccPermAt p (idx + i)) = true := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hi; omega
  | succ k ih =>
    intro idx curPerm hcur hchk i hi hbit
    simp only [checkMaskImageSub, Bool.and_eq_true, nat_add_def] at hchk
    rcases i with _ | i'
    · simp only [Nat.add_zero] at hbit ⊢
      have hpi : Nat.land curPerm 127 = sccPermAt p idx := by rw [hcur]; rfl
      rw [← hpi]
      simpa [hbit] using hchk.1
    · have hnext : Nat.shiftRight curPerm 7 = Nat.shiftRight p (7 * (idx + 1)) := by
        rw [hcur]
        simp only [nat_shr_def, ← Nat.shiftRight_add]
        congr 1
      have heq : idx + (i' + 1) = (idx + 1) + i' := by omega
      rw [heq] at hbit ⊢
      exact ih (idx + 1) (Nat.shiftRight curPerm 7) hnext hchk.2 i' (by omega) hbit

private lemma cliqueSpecMask_card_le_one {S : Finset (Fin 120)} (hS : IsSCCIndep S)
    {c : CliqueSpec} {cm : Nat} (hc : cliqueSpecMask c = some cm) :
    (S.filter fun u => Nat.testBit cm u.1).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  simp only [Finset.mem_filter] at hu hv
  by_contra huv
  have huv_val : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
  cases c with
  | single a =>
    dsimp only [cliqueSpecMask] at hc
    injection hc with hcm; subst hcm
    have h1 := hu.2; have h2 := hv.2
    rw [nat_shl_def, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h1 h2
    exact huv_val (h1.symm.trans h2)
  | edge a b =>
    dsimp only [cliqueSpecMask] at hc
    split at hc
    · rename_i hadj_ab
      injection hc with hcm; subst hcm
      have h1 := hu.2; have h2 := hv.2
      simp only [nat_lor_def, nat_shl_def, Nat.testBit_or, Bool.or_eq_true,
        Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h1 h2
      rcases h1 with hu_eq | hu_eq <;> rcases h2 with hv_eq | hv_eq
      · exact huv_val (hu_eq.symm.trans hv_eq)
      · have := hS u hu.1 v hv.1; rw [← hu_eq, ← hv_eq, hadj_ab] at this; contradiction
      · have := hS v hv.1 u hu.1; rw [← hu_eq, ← hv_eq, hadj_ab] at this; contradiction
      · exact huv_val (hu_eq.symm.trans hv_eq)
    · contradiction
  | tri a b d =>
    dsimp only [cliqueSpecMask] at hc
    split at hc
    · rename_i hadj3
      simp only [Bool.and_eq_true] at hadj3
      rcases hadj3 with ⟨⟨hab, hbd⟩, had⟩
      injection hc with hcm; subst hcm
      have h1 := hu.2; have h2 := hv.2
      simp only [nat_lor_def, nat_shl_def, Nat.testBit_or, Bool.or_eq_true,
        Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h1 h2
      rcases h1 with (hu_eq | hu_eq) | hu_eq <;> rcases h2 with (hv_eq | hv_eq) | hv_eq
      · exact huv_val (hu_eq.symm.trans hv_eq)
      · have := hS u hu.1 v hv.1; rw [← hu_eq, ← hv_eq, hab] at this; contradiction
      · have := hS u hu.1 v hv.1; rw [← hu_eq, ← hv_eq, had] at this; contradiction
      · have := hS v hv.1 u hu.1; rw [← hu_eq, ← hv_eq, hab] at this; contradiction
      · exact huv_val (hu_eq.symm.trans hv_eq)
      · have := hS u hu.1 v hv.1; rw [← hu_eq, ← hv_eq, hbd] at this; contradiction
      · have := hS v hv.1 u hu.1; rw [← hu_eq, ← hv_eq, had] at this; contradiction
      · have := hS v hv.1 u hu.1; rw [← hu_eq, ← hv_eq, hbd] at this; contradiction
      · exact huv_val (hu_eq.symm.trans hv_eq)
    · contradiction

private lemma unionCliqueSpecs_sound {S : Finset (Fin 120)} (hS : IsSCCIndep S) :
    ∀ (specs : List CliqueSpec) (cnt₀ acc₀ cnt covMask : Nat),
      unionCliqueSpecs specs cnt₀ acc₀ = some (cnt, covMask) →
      (S.filter fun u => !Nat.testBit acc₀ u.1).card + cnt₀ ≤
        (S.filter fun u => !Nat.testBit covMask u.1).card + cnt := by
  intro specs
  induction specs with
  | nil =>
    intro cnt₀ acc₀ cnt covMask h
    dsimp only [unionCliqueSpecs] at h
    injection h with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact le_rfl
  | cons c cs ih =>
    intro cnt₀ acc₀ cnt covMask h
    dsimp only [unionCliqueSpecs] at h
    cases hcm : cliqueSpecMask c with
    | none => rw [hcm] at h; contradiction
    | some cm =>
      rw [hcm] at h
      simp only [nat_add_def] at h
      have hstep := ih (cnt₀ + 1) (Nat.lor acc₀ cm) cnt covMask h
      have hsub : (S.filter fun u => !Nat.testBit acc₀ u.1) ⊆
          (S.filter fun u => !Nat.testBit (Nat.lor acc₀ cm) u.1) ∪
          (S.filter fun u => Nat.testBit cm u.1) := by
        intro u hu
        simp only [Finset.mem_union, Finset.mem_filter, nat_lor_def, Nat.testBit_or] at hu ⊢
        cases hbit : Nat.testBit cm u.1
        · left; exact ⟨hu.1, by simp [hu.2]⟩
        · right; exact ⟨hu.1, rfl⟩
      have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 := cliqueSpecMask_card_le_one hS hcm
      omega

private lemma checkOrbitList_sound {rep candMask : Nat} :
    ∀ (orb : List (Nat × Nat)) (acc orbMask u : Nat),
      checkOrbitList rep candMask orb acc = some orbMask →
      Nat.testBit orbMask u = true →
      Nat.testBit acc u = true ∨
        ∃ aid < SCC_NUM_AUTS,
          sccPermAt (sccAutPacked aid) u = rep ∧
          checkMaskImageSub candMask 120 0 (sccAutPacked aid) = true := by
  intro orb
  induction orb with
  | nil =>
    intro acc orbMask u h hbit
    dsimp only [checkOrbitList] at h
    injection h with h1; subst h1
    exact Or.inl hbit
  | cons p rest ih =>
    rcases p with ⟨w, aid⟩
    intro acc orbMask u h hbit
    dsimp only [checkOrbitList] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_def] at hcond
      rcases hcond with ⟨⟨⟨_, haid⟩, hrep_eq⟩, hsub⟩
      rcases ih (Nat.lor acc (Nat.shiftLeft 1 w)) orbMask u h hbit with hacc' | hex
      · simp only [nat_lor_def, nat_shl_def, Nat.testBit_or, Bool.or_eq_true] at hacc'
        rcases hacc' with ha | hw
        · exact Or.inl ha
        · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hw
          subst hw
          exact Or.inr ⟨aid, by omega, hrep_eq, hsub⟩
      · exact Or.inr hex
    · contradiction

private lemma checkSCCRefute_sound :
    ∀ (t : SCCRefuteTree) (candMask need : Nat),
      checkSCCRefute candMask need t = true →
      ∀ S : Finset (Fin 120), IsSCCIndep S → SubMask S candMask → S.card < need := by
  intro t
  induction t with
  | cover specs =>
    intro candMask need hchk S hS hSub
    dsimp only [checkSCCRefute] at hchk
    cases hu : unionCliqueSpecs specs 0 0 with
    | none => rw [hu] at hchk; contradiction
    | some pair =>
      rcases pair with ⟨cnt, covMask⟩
      rw [hu] at hchk
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_def, nat_land_def] at hchk
      rcases hchk with ⟨hcnt_lt, hcov⟩
      have hcard := unionCliqueSpecs_sound hS specs 0 0 cnt covMask hu
      have hzero : (S.filter fun u => !Nat.testBit (0 : Nat) u.1) = S := by
        ext u; simp
      have hempty : (S.filter fun u => !Nat.testBit covMask u.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u huS
        have hc : Nat.testBit candMask u.1 = true := hSub u huS
        have hcov_u : Nat.testBit (candMask &&& covMask) u.1 = true := by
          rw [hcov]; exact hc
        rw [Nat.testBit_and, hc, Bool.true_and] at hcov_u
        simp [hcov_u]
      rw [hzero, hempty, Finset.card_empty] at hcard
      omega
  | branch v tIn tOut ihIn ihOut =>
    intro candMask need hchk S hS hSub
    simp only [checkSCCRefute, Bool.and_eq_true, Nat.ble_eq, nat_add_def, nat_sub_def] at hchk
    rcases hchk with ⟨⟨⟨hv_lt, hneed_pos⟩, hIn⟩, hOut⟩
    let vf : Fin 120 := ⟨v, by omega⟩
    by_cases hvf : vf ∈ S
    · let S' := S.erase vf
      have hS'_ind : IsSCCIndep S' := fun u hu w hw =>
        hS u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
      have hS'_sub : SubMask S'
          (Nat.land candMask (Nat.xor SCC_FULL_MASK (Nat.lor (Nat.shiftLeft 1 v) (sccAdjMask v)))) := by
        intro u hu
        rcases Finset.mem_erase.mp hu with ⟨hne, huS⟩
        have hcand : Nat.testBit candMask u.1 = true := hSub u huS
        have hfull : Nat.testBit SCC_FULL_MASK u.1 = true := testBit_fullMask u.2
        have hne_val : v ≠ u.1 := fun h => hne (Fin.ext h.symm)
        have hnot_v : Nat.testBit (1 <<< v) u.1 = false := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false_iff_not]
          exact hne_val
        have hnot_adj : Nat.testBit (sccAdjMask v) u.1 = false := hS vf hvf u huS
        simp only [nat_land_def, nat_xor_def, nat_lor_def, nat_shl_def,
          Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, hcand, hfull, hnot_v, hnot_adj]
        rfl
      have hlt := ihIn _ _ hIn S' hS'_ind hS'_sub
      have hcard : S.card = S'.card + 1 := (Finset.card_erase_add_one hvf).symm
      omega
    · have hS_sub : SubMask S (Nat.land candMask (Nat.xor SCC_FULL_MASK (Nat.shiftLeft 1 v))) := by
        intro u huS
        have hcand : Nat.testBit candMask u.1 = true := hSub u huS
        have hfull : Nat.testBit SCC_FULL_MASK u.1 = true := testBit_fullMask u.2
        have hne_val : v ≠ u.1 := fun h => hvf (by convert huS; exact Fin.ext h)
        have hnot_v : Nat.testBit (1 <<< v) u.1 = false := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false_iff_not]
          exact hne_val
        simp only [nat_land_def, nat_xor_def, nat_shl_def,
          Nat.testBit_and, Nat.testBit_xor, hcand, hfull, hnot_v]
        rfl
      exact ihOut _ _ hOut S hS hS_sub
  | orbit rep orb tIn tOut ihIn ihOut =>
    intro candMask need hchk S hS hSub
    dsimp only [checkSCCRefute] at hchk
    cases horb : checkOrbitList rep candMask orb 0 with
    | none =>
      rw [horb] at hchk
      simp at hchk
    | some orbMask =>
      rw [horb] at hchk
      simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def, nat_sub_def] at hchk
      rcases hchk with ⟨⟨⟨hrep_lt, hneed_pos⟩, hrep_cand⟩, hIn, hOut⟩
      by_cases hhit : ∃ u₀ ∈ S, Nat.testBit orbMask u₀.1 = true
      · rcases hhit with ⟨u₀, hu₀S, hu₀_orb⟩
        rcases checkOrbitList_sound orb 0 orbMask u₀.1 horb hu₀_orb with h0 | ⟨aid, haid, hmap_rep, hmask_sub⟩
        · simp at h0
        · obtain ⟨π, hπ_inj, hπ_val, hπ_adj⟩ := aut_sound haid
          let S_img := S.image π
          have hS_img_ind : IsSCCIndep S_img := by
            intro a ha b hb
            rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
            rw [hπ_adj u v]
            exact hS u hu v hv
          have hS_img_sub : SubMask S_img candMask := by
            intro a ha
            rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
            rw [hπ_val u]
            have hstep := checkMaskImageSub_sound (candMask := candMask) (p := sccAutPacked aid)
              120 0 (sccAutPacked aid) (by simp) hmask_sub
              u.1 u.2 (by simpa using hSub u hu)
            simpa using hstep
          let repF : Fin 120 := ⟨rep, by omega⟩
          have hπ_u0 : π u₀ = repF := Fin.ext ((hπ_val u₀).trans hmap_rep)
          have hrep_mem : repF ∈ S_img := hπ_u0 ▸ Finset.mem_image_of_mem π hu₀S
          let S' := S_img.erase repF
          have hS'_ind : IsSCCIndep S' := fun u hu w hw =>
            hS_img_ind u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
          have hS'_sub : SubMask S'
              (Nat.land candMask (Nat.xor SCC_FULL_MASK (Nat.lor (Nat.shiftLeft 1 rep) (sccAdjMask rep)))) := by
            intro u hu
            rcases Finset.mem_erase.mp hu with ⟨hne, huS⟩
            have hcand : Nat.testBit candMask u.1 = true := hS_img_sub u huS
            have hfull : Nat.testBit SCC_FULL_MASK u.1 = true := testBit_fullMask u.2
            have hne_val : rep ≠ u.1 := fun h => hne (Fin.ext h.symm)
            have hnot_v : Nat.testBit (1 <<< rep) u.1 = false := by
              rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false_iff_not]
              exact hne_val
            have hnot_adj : Nat.testBit (sccAdjMask rep) u.1 = false :=
              hS_img_ind repF hrep_mem u huS
            simp only [nat_land_def, nat_xor_def, nat_lor_def, nat_shl_def,
              Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, hcand, hfull, hnot_v, hnot_adj]
            rfl
          have hlt := ihIn _ _ hIn S' hS'_ind hS'_sub
          have hcard1 : S_img.card = S.card := Finset.card_image_of_injective S hπ_inj
          have hcard2 : S_img.card = S'.card + 1 := (Finset.card_erase_add_one hrep_mem).symm
          omega
      · simp only [not_exists, not_and, Bool.not_eq_true] at hhit
        have hS_sub : SubMask S (Nat.land candMask (Nat.xor SCC_FULL_MASK orbMask)) := by
          intro u huS
          have hcand : Nat.testBit candMask u.1 = true := hSub u huS
          have hfull : Nat.testBit SCC_FULL_MASK u.1 = true := testBit_fullMask u.2
          have horb_f : Nat.testBit orbMask u.1 = false := hhit u huS
          simp only [nat_land_def, nat_xor_def, Nat.testBit_and, Nat.testBit_xor,
            hcand, hfull, horb_f]
          rfl
        exact ihOut _ _ hOut S hS hS_sub

/-- **600-Cell Unit-Distance Independence Upper Bound (`α ≤ 26`)**:
Every subset of the 120 vertices of the regular 600-cell of squared radius `1 / 3` in `ℝ⁴`
that avoids unit Euclidean distance has cardinality at most `26`. -/
theorem sixHundredCell_unitDistanceAvoiding_card_le_26
    (S : Finset (Fin 120))
    (havoid : ∀ i ∈ S, ∀ j ∈ S, dist (sccPoint i) (sccPoint j) ≠ 1) :
    S.card ≤ 26 := by
  have hInd : IsSCCIndep S := by
    intro u hu v hv
    by_contra hne
    have htrue := Bool.eq_true_of_not_eq_false hne
    exact havoid u hu v hv ((sccAdjMask_testBit_iff_dist_eq_one u v).mp htrue)
  have hSub : SubMask S SCC_FULL_MASK := fun u _ => testBit_fullMask u.2
  have hlt : S.card < 27 :=
    checkSCCRefute_sound sccRootTree SCC_FULL_MASK 27 sccRefute27_valid S hInd hSub
  omega

/-- **Exactness Witness (`α ≥ 26`)**: explicit 26-vertex unit-distance-avoiding subset of the
120-vertex regular 600-cell shell. -/
theorem exists_sixHundredCell_unitDistanceAvoiding_card_26 :
    ∃ S : Finset (Fin 120),
      S.card = 26 ∧ ∀ i ∈ S, ∀ j ∈ S, dist (sccPoint i) (sccPoint j) ≠ 1 := by
  let S : Finset (Fin 120) := Finset.univ.filter fun u => Nat.testBit sccWitness26Mask u.1
  have hloop : ∀ k ≤ 119, ∀ cnt, checkIndepMask sccWitness26Mask k cnt = true →
      (∀ i ≤ k, Nat.testBit sccWitness26Mask i = true →
        Nat.land sccWitness26Mask (sccAdjMask i) = 0) ∧
      ((Finset.univ.filter fun u : Fin 120 =>
          u.1 ≤ k ∧ Nat.testBit sccWitness26Mask u.1 = true).card + cnt = 26) := by
    intro k
    induction k with
    | zero =>
      intro _ cnt hchk
      dsimp only [checkIndepMask] at hchk
      simp only [Bool.and_eq_true, Nat.beq_eq, nat_add_def] at hchk
      refine ⟨?_, ?_⟩
      · intro i hi hbit
        obtain rfl := Nat.le_zero.mp hi
        simpa [hbit] using hchk.1
      · have hfilt : (Finset.univ.filter fun u : Fin 120 =>
            u.1 ≤ 0 ∧ Nat.testBit sccWitness26Mask u.1 = true) =
            if Nat.testBit sccWitness26Mask 0 then {⟨0, by decide⟩} else ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero]
          split_ifs with h0
          · simp only [Finset.mem_singleton]
            exact ⟨fun ⟨hu, _⟩ => Fin.ext hu, fun hu => ⟨by rw [hu], by rw [hu]; exact h0⟩⟩
          · simp only [Finset.notMem_empty, iff_false, not_and]
            intro hu; rw [hu]; exact h0
        rw [hfilt]
        cases h0 : Nat.testBit sccWitness26Mask 0 <;> simp [h0] at hchk ⊢ <;> omega
    | succ k ih =>
      intro hk119 cnt hchk
      dsimp only [checkIndepMask] at hchk
      simp only [Bool.and_eq_true, nat_add_def] at hchk
      obtain ⟨h1, h2⟩ := ih (by omega)
        (if Nat.testBit sccWitness26Mask (k + 1) then cnt + 1 else cnt) hchk.2
      refine ⟨?_, ?_⟩
      · intro i hi hbit
        rcases Nat.of_le_succ hi with hik | rfl
        · exact h1 i hik hbit
        · simpa [hbit, Nat.beq_eq] using hchk.1
      · let uk1 : Fin 120 := ⟨k + 1, by omega⟩
        have hsplit : (Finset.univ.filter fun u : Fin 120 =>
            u.1 ≤ k + 1 ∧ Nat.testBit sccWitness26Mask u.1 = true) =
            if Nat.testBit sccWitness26Mask (k + 1) then
              insert uk1 (Finset.univ.filter fun u : Fin 120 =>
                u.1 ≤ k ∧ Nat.testBit sccWitness26Mask u.1 = true)
            else
              (Finset.univ.filter fun u : Fin 120 =>
                u.1 ≤ k ∧ Nat.testBit sccWitness26Mask u.1 = true) := by
          ext u
          split_ifs with hb
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hle, hbu⟩
              rcases Nat.of_le_succ hle with hlek | heq
              · exact Or.inr ⟨hlek, hbu⟩
              · exact Or.inl (Fin.ext heq)
            · rintro (rfl | ⟨hlek, hbu⟩)
              · exact ⟨le_rfl, hb⟩
              · exact ⟨Nat.le_succ_of_le hlek, hbu⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hle, hbu⟩
              rcases Nat.of_le_succ hle with hlek | heq
              · exact ⟨hlek, hbu⟩
              · rw [heq] at hbu; exact absurd hbu hb
            · rintro ⟨hlek, hbu⟩
              exact ⟨Nat.le_succ_of_le hlek, hbu⟩
        have hnotmem : uk1 ∉ (Finset.univ.filter fun u : Fin 120 =>
            u.1 ≤ k ∧ Nat.testBit sccWitness26Mask u.1 = true) := by
          simp [uk1]
        rw [hsplit]
        cases hb : Nat.testBit sccWitness26Mask (k + 1)
        · simpa [hb] using h2
        · simp only [hb, ↓reduceIte, Finset.card_insert_of_notMem hnotmem] at h2 ⊢
          omega
  obtain ⟨hdisj, hcard_raw⟩ := hloop 119 le_rfl 0 sccWitness26_valid
  have hS_eq : S = (Finset.univ.filter fun u : Fin 120 =>
      u.1 ≤ 119 ∧ Nat.testBit sccWitness26Mask u.1 = true) := by
    ext u; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨Nat.lt_succ_iff.mp u.2, h⟩, fun h => h.2⟩
  refine ⟨S, ?_, ?_⟩
  · rw [hS_eq]; omega
  · intro i hi j hj hdist
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hadj := (sccAdjMask_testBit_iff_dist_eq_one i j).mpr hdist
    have h0 := hdisj i.1 (Nat.lt_succ_iff.mp i.2) hi
    have hbit0 : Nat.testBit (sccWitness26Mask &&& sccAdjMask i.1) j.1 = false := by
      rw [← nat_land_def, h0]; simp
    rw [Nat.testBit_and, hj, hadj] at hbit0
    contradiction

/-! ## Centered 121-Point 600-Cell `ValidAvoidingCut` and Exact Radial Response -/

/-- The 121-point centered 600-cell configuration: index `0` at the origin `0 ∈ ℝ⁴`, followed
by the 120 vertices `sccPoint k` on the sphere of radius `1 / √3`. -/
def sixHundredCellPts (i : Fin 121) : Space4 :=
  Fin.cases 0 sccPoint i

/-- Upper-triangular quadratic coefficients `26 x₀² - ∑_{k=0}^{119} x₀ x_{k+1}` of the
centered 600-cell shell independence inequality. -/
def sixHundredCellCoeff (i j : Fin 121) : ℝ :=
  Fin.cases (Fin.cases (26 : ℝ) (fun _ => (-1 : ℝ)) j) (fun _ => (0 : ℝ)) i

/-- Verified `ValidAvoidingCut` for the centered 121-point 600-cell shell with weight `w ≥ 0`. -/
def sixHundredCellCut (w : ℝ) (hw : 0 ≤ w) : ValidAvoidingCut where
  arity := 121
  pts := sixHundredCellPts
  coeff := sixHundredCellCoeff
  weight := w
  weight_nonneg := hw
  pointwise_nonneg := by
    intro x havoid
    rw [Fin.sum_univ_succ]
    have htail : ∑ k : Fin 120, ∑ j : Fin 121,
        (if x k.succ && x j then sixHundredCellCoeff k.succ j else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
      simp [sixHundredCellCoeff]
    rw [htail, add_zero, Fin.sum_univ_succ]
    cases hx0 : x 0
    · simp
    · simp only [Bool.true_and, ↓reduceIte, sixHundredCellCoeff, Fin.cases_zero, Fin.cases_succ]
      let S : Finset (Fin 120) := Finset.univ.filter fun k => x k.succ = true
      have hsum_S : (∑ k : Fin 120, if x k.succ = true then (-1 : ℝ) else 0) = -(S.card : ℝ) := by
        rw [← Finset.sum_filter]
        change (∑ _ ∈ S, (-1 : ℝ)) = -(S.card : ℝ)
        simp
      have hconv : (∑ k : Fin 120, if x k.succ then (-1 : ℝ) else 0) =
          (∑ k : Fin 120, if x k.succ = true then (-1 : ℝ) else 0) := rfl
      rw [hconv, hsum_S]
      have hS_avoid : ∀ a ∈ S, ∀ b ∈ S, dist (sccPoint a) (sccPoint b) ≠ 1 := by
        intro a ha b hb
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simpa [sixHundredCellPts] using havoid a.succ b.succ ha hb
      have hcard : (S.card : ℝ) ≤ 26 := by
        exact_mod_cast sixHundredCell_unitDistanceAvoiding_card_le_26 S hS_avoid
      linarith

theorem sixHundredCellCut_response (w : ℝ) (hw : 0 ≤ w) (t : ℝ) :
    (sixHundredCellCut w hw).response t = 26 - 120 * omega4 ((1 / Real.sqrt 3) * t) := by
  unfold ValidAvoidingCut.response sixHundredCellCut
  dsimp only
  rw [Fin.sum_univ_succ]
  have htail : ∑ k : Fin 120, ∑ j : Fin 121,
      sixHundredCellCoeff k.succ j *
        omega4 (‖sixHundredCellPts j - sixHundredCellPts k.succ‖ * t) = 0 := by
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
    simp [sixHundredCellCoeff]
  rw [htail, add_zero, Fin.sum_univ_succ]
  simp only [sixHundredCellCoeff, sixHundredCellPts, Fin.cases_zero, Fin.cases_succ,
    sub_zero, norm_zero, zero_mul, omega4_zero, mul_one]
  have hshell : ∑ k : Fin 120, (-1 : ℝ) * omega4 (‖sccPoint k‖ * t) =
      -120 * omega4 ((1 / Real.sqrt 3) * t) := by
    have hcongr : ∀ k : Fin 120,
        (-1 : ℝ) * omega4 (‖sccPoint k‖ * t) = -omega4 ((1 / Real.sqrt 3) * t) := by
      intro k
      rw [norm_sccPoint k]
      ring
    simp_rw [hcongr]
    simp
  linarith

end TruthMines.UnitDistanceDensity4D

end
