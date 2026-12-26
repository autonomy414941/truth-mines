module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Orbits9
import Mathlib.Tactic.FinCases

/-! # Kernel checks of the projective equivalences -/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

private def permMask (p : ℕ) : ℕ :=
  (1 <<< (orbitDigit p 0 % 8)) ||| (1 <<< (orbitDigit p 1 % 8)) |||
  (1 <<< (orbitDigit p 2 % 8)) ||| (1 <<< (orbitDigit p 3 % 8)) |||
  (1 <<< (orbitDigit p 4 % 8)) ||| (1 <<< (orbitDigit p 5 % 8)) |||
  (1 <<< (orbitDigit p 6 % 8)) ||| (1 <<< (orbitDigit p 7 % 8))

private def frameCode (L : List K9Point) (i j : ℕ) : ℕ :=
  if i < 5 then (if i == j then 1 else 0)
  else if i == 5 then 1
  else if i == 6 then (L[j]!).1.val
  else (L[j]!).2.val

private def dotCode (rep : List K9Point) (amb : ℕ) (r j : ℕ) : ℕ :=
  if r < 5 then
    orbitDigit amb (5 * r + j)
  else if r == 5 then
    addCode9Nat (orbitDigit amb j)
      (addCode9Nat (orbitDigit amb (5 + j))
        (addCode9Nat (orbitDigit amb (10 + j))
          (addCode9Nat (orbitDigit amb (15 + j)) (orbitDigit amb (20 + j)))))
  else if r == 6 then
    addCode9Nat (mulCode9Nat (rep[0]!).1.val (orbitDigit amb j))
      (addCode9Nat (mulCode9Nat (rep[1]!).1.val (orbitDigit amb (5 + j)))
        (addCode9Nat (mulCode9Nat (rep[2]!).1.val (orbitDigit amb (10 + j)))
          (addCode9Nat (mulCode9Nat (rep[3]!).1.val (orbitDigit amb (15 + j)))
            (mulCode9Nat (rep[4]!).1.val (orbitDigit amb (20 + j))))))
  else
    addCode9Nat (mulCode9Nat (rep[0]!).2.val (orbitDigit amb j))
      (addCode9Nat (mulCode9Nat (rep[1]!).2.val (orbitDigit amb (5 + j)))
        (addCode9Nat (mulCode9Nat (rep[2]!).2.val (orbitDigit amb (10 + j)))
          (addCode9Nat (mulCode9Nat (rep[3]!).2.val (orbitDigit amb (15 + j)))
            (mulCode9Nat (rep[4]!).2.val (orbitDigit amb (20 + j))))))

private def allLt9 (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (orbitDigit n k < 9) && allLt9 n k

private def allScalarsOk (s : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (0 < orbitDigit s k && orbitDigit s k < 9) && allScalarsOk s k

private def rowMatch (d : K9Orbit) (rep : List K9Point) (i : ℕ) : Bool :=
  let r := orbitDigit d.perm i % 8
  let s := orbitDigit d.scalars i
  (mulCode9Nat s (dotCode rep d.ambient r 0) == frameCode d.key i 0) &&
  (mulCode9Nat s (dotCode rep d.ambient r 1) == frameCode d.key i 1) &&
  (mulCode9Nat s (dotCode rep d.ambient r 2) == frameCode d.key i 2) &&
  (mulCode9Nat s (dotCode rep d.ambient r 3) == frameCode d.key i 3) &&
  (mulCode9Nat s (dotCode rep d.ambient r 4) == frameCode d.key i 4)

private def orbitPassesFast (d : K9Orbit) : Bool :=
  let rep := orbitRep d.representative
  (permMask d.perm == 255) &&
  allScalarsOk d.scalars 8 &&
  allLt9 d.ambient 25 &&
  rowMatch d rep 0 && rowMatch d rep 1 && rowMatch d rep 2 && rowMatch d rep 3 &&
  rowMatch d rep 4 && rowMatch d rep 5 && rowMatch d rep 6 && rowMatch d rep 7

private theorem allLt9_spec {n m : ℕ} (h : allLt9 n m = true) :
    ∀ k < m, orbitDigit n k < 9 := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [allLt9, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    by_cases he : k = m
    · exact he ▸ h.1
    · exact ih h.2 k (by omega)

private theorem allScalarsOk_spec {s m : ℕ} (h : allScalarsOk s m = true) :
    ∀ k < m, 0 < orbitDigit s k ∧ orbitDigit s k < 9 := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [allScalarsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    by_cases he : k = m
    · exact he ▸ h.1
    · exact ih h.2 k (by omega)

private theorem testBit_one_shiftLeft (a k : ℕ) : (1 <<< a).testBit k = decide (a = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private theorem permMask_injective {d : K9Orbit} (h : permMask d.perm = 255) :
    Function.Injective (orbitLabel d) := by
  apply Finite.injective_iff_surjective.mpr
  intro k
  have hbit : (permMask d.perm).testBit k.val = true := by
    rw [h]
    fin_cases k <;> decide
  simp only [permMask, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
    decide_eq_true_eq] at hbit
  rcases hbit with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact ⟨0, Fin.ext h0⟩
  · exact ⟨1, Fin.ext h1⟩
  · exact ⟨2, Fin.ext h2⟩
  · exact ⟨3, Fin.ext h3⟩
  · exact ⟨4, Fin.ext h4⟩
  · exact ⟨5, Fin.ext h5⟩
  · exact ⟨6, Fin.ext h6⟩
  · exact ⟨7, Fin.ext h7⟩

private theorem decodeK9_frameCode (L : List K9Point) (i : Fin 8) (j : Fin 5) :
    decodeK9 (frameCode L i.val j.val) = orbitFrame L i j := by
  unfold frameCode orbitFrame systematicArc
  simp only [Matrix.of_apply]
  by_cases h5 : i.val < 5
  · simp only [h5, ↓reduceIte]
    by_cases hij : i.val = j.val
    · simp [hij, Matrix.one_apply]; rfl
    · simp [hij, Fin.ext_iff]; rfl
  · simp only [h5, ↓reduceIte]
    have hi : i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
    rcases hi with h | h | h
    · have : i = 5 := Fin.ext h; simp [this]; rfl
    · have : i = 6 := Fin.ext h; simp [this]
    · have hne5 : i ≠ 5 := fun e => by rw [e] at h; omega
      have hne6 : i ≠ 6 := fun e => by rw [e] at h; omega
      simp [h, hne5, hne6]

private theorem dotCode_lt9 {amb : ℕ} (hamb : ∀ k < 25, orbitDigit amb k < 9)
    (rep : List K9Point) (r : Fin 8) (j : Fin 5) :
    dotCode rep amb r.val j.val < 9 := by
  unfold dotCode
  split_ifs
  · exact hamb _ (by omega)
  · exact addCode9Nat_lt _ _
  · exact addCode9Nat_lt _ _
  · exact addCode9Nat_lt _ _

private theorem decodeK9_dotCode {amb : ℕ} (hamb : ∀ k < 25, orbitDigit amb k < 9)
    (rep : List K9Point) (r : Fin 8) (j : Fin 5) :
    decodeK9 (dotCode rep amb r.val j.val) =
      ∑ k : Fin 5, orbitFrame rep r k * decodeK9 (orbitDigit amb (5 * k.val + j.val)) := by
  have ha0 : orbitDigit amb j.val < 9 := hamb j.val (by omega)
  have ha1 : orbitDigit amb (5 + j.val) < 9 := hamb (5 + j.val) (by omega)
  have ha2 : orbitDigit amb (10 + j.val) < 9 := hamb (10 + j.val) (by omega)
  have ha3 : orbitDigit amb (15 + j.val) < 9 := hamb (15 + j.val) (by omega)
  have ha4 : orbitDigit amb (20 + j.val) < 9 := hamb (20 + j.val) (by omega)
  rw [Fin.sum_univ_five]
  unfold dotCode
  by_cases h5 : r.val < 5
  · simp only [h5, ↓reduceIte]
    have hrow (k : Fin 5) : orbitFrame rep r k = if r.val = k.val then 1 else 0 := by
      simp [orbitFrame, systematicArc, h5, Matrix.one_apply, Fin.ext_iff]
    simp only [hrow]
    have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by omega
    rcases hr with h | h | h | h | h <;> simp [h]
  · simp only [h5, ↓reduceIte]
    have hr : r.val = 5 ∨ r.val = 6 ∨ r.val = 7 := by omega
    rcases hr with h | h | h
    · have hr5 : r = 5 := Fin.ext h
      have hrow (k : Fin 5) : orbitFrame rep r k = 1 := by
        simp [orbitFrame, systematicArc, hr5]
      simp only [h, beq_self_eq_true, ↓reduceIte, hrow, one_mul]
      rw [decodeK9_addCode9Nat ha0 (addCode9Nat_lt _ _),
          decodeK9_addCode9Nat ha1 (addCode9Nat_lt _ _),
          decodeK9_addCode9Nat ha2 (addCode9Nat_lt _ _),
          decodeK9_addCode9Nat ha3 ha4]
      simp [add_assoc]
    · have hr6 : r = 6 := Fin.ext h
      have hrow (k : Fin 5) : orbitFrame rep r k = decodeK9 (rep[k.val]!).1.val := by
        simp [orbitFrame, systematicArc, hr6]
      simp only [h, show (6 == 5) = false by decide, Bool.false_eq_true, beq_self_eq_true,
        ↓reduceIte, hrow]
      rw [decodeK9_addCode9Nat (mulCode9Nat_lt _ _) (addCode9Nat_lt _ _),
          decodeK9_addCode9Nat (mulCode9Nat_lt _ _) (addCode9Nat_lt _ _),
          decodeK9_addCode9Nat (mulCode9Nat_lt _ _) (addCode9Nat_lt _ _),
          decodeK9_addCode9Nat (mulCode9Nat_lt _ _) (mulCode9Nat_lt _ _),
          decodeK9_mulCode9Nat (rep[0]!).1.isLt ha0,
          decodeK9_mulCode9Nat (rep[1]!).1.isLt ha1,
          decodeK9_mulCode9Nat (rep[2]!).1.isLt ha2,
          decodeK9_mulCode9Nat (rep[3]!).1.isLt ha3,
          decodeK9_mulCode9Nat (rep[4]!).1.isLt ha4]
      simp [add_assoc]
    · have hne5 : r ≠ 5 := fun e => by rw [e] at h; omega
      have hne6 : r ≠ 6 := fun e => by rw [e] at h; omega
      have hrow (k : Fin 5) : orbitFrame rep r k = decodeK9 (rep[k.val]!).2.val := by
        simp [orbitFrame, systematicArc, h5, hne5, hne6]
      simp only [h, show (7 == 5) = false by decide, show (7 == 6) = false by decide,
        Bool.false_eq_true, ↓reduceIte, hrow]
      rw [decodeK9_addCode9Nat (mulCode9Nat_lt _ _) (addCode9Nat_lt _ _),
          decodeK9_addCode9Nat (mulCode9Nat_lt _ _) (addCode9Nat_lt _ _),
          decodeK9_addCode9Nat (mulCode9Nat_lt _ _) (addCode9Nat_lt _ _),
          decodeK9_addCode9Nat (mulCode9Nat_lt _ _) (mulCode9Nat_lt _ _),
          decodeK9_mulCode9Nat (rep[0]!).2.isLt ha0,
          decodeK9_mulCode9Nat (rep[1]!).2.isLt ha1,
          decodeK9_mulCode9Nat (rep[2]!).2.isLt ha2,
          decodeK9_mulCode9Nat (rep[3]!).2.isLt ha3,
          decodeK9_mulCode9Nat (rep[4]!).2.isLt ha4]
      simp [add_assoc]

private theorem orbitPassesFast_sound (d : K9Orbit) (h : orbitPassesFast d = true) :
    orbitPasses d = true := by
  simp only [orbitPassesFast, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hperm, hsc⟩, hamb⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩ := h
  have hinj := permMask_injective hperm
  have hsc' := allScalarsOk_spec hsc
  have hamb' := allLt9_spec hamb
  simp only [orbitPasses, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun i j he => hinj he, fun i => ?_, fun i j => ?_⟩
  · have ⟨hpos, hlt⟩ := hsc' i.val i.isLt
    intro hz
    have h0 := congrArg encodeK9 hz
    unfold orbitScalar at h0
    rw [encodeK9_decodeK9 ⟨orbitDigit d.scalars i.val, hlt⟩] at h0
    have h0' : orbitDigit d.scalars i.val = 0 := congrArg Fin.val h0
    omega
  · have hrow : rowMatch d (orbitRep d.representative) i.val = true := by
      fin_cases i
      · exact hr0
      · exact hr1
      · exact hr2
      · exact hr3
      · exact hr4
      · exact hr5
      · exact hr6
      · exact hr7
    simp only [rowMatch, Bool.and_eq_true, beq_iff_eq] at hrow
    have hcol : mulCode9Nat (orbitDigit d.scalars i.val)
        (dotCode (orbitRep d.representative) d.ambient (orbitDigit d.perm i.val % 8) j.val) =
        frameCode d.key i.val j.val := by
      fin_cases j
      · exact hrow.1.1.1.1
      · exact hrow.1.1.1.2
      · exact hrow.1.1.2
      · exact hrow.1.2
      · exact hrow.2
    have htr : orbitTransform d i j =
        decodeK9 (mulCode9Nat (orbitDigit d.scalars i.val)
          (dotCode (orbitRep d.representative) d.ambient (orbitLabel d i).val j.val)) := by
      rw [decodeK9_mulCode9Nat (hsc' i.val i.isLt).2
        (dotCode_lt9 hamb' (orbitRep d.representative) (orbitLabel d i) j),
        decodeK9_dotCode hamb' (orbitRep d.representative) (orbitLabel d i) j]
      simp [orbitTransform, changeRepresentatives, orbitScalar, orbitAmbient,
        Matrix.mul_apply, Matrix.submatrix_apply]
    have hlbl : (orbitLabel d i).val = orbitDigit d.perm i.val % 8 := rfl
    rw [htr, hlbl, hcol, decodeK9_frameCode]

private theorem checked_0 : (orbits9Blocks[0]!).all orbitPassesFast = true := by decide
private theorem checked_1 : (orbits9Blocks[1]!).all orbitPassesFast = true := by decide
private theorem checked_2 : (orbits9Blocks[2]!).all orbitPassesFast = true := by decide
private theorem checked_3 : (orbits9Blocks[3]!).all orbitPassesFast = true := by decide
private theorem checked_4 : (orbits9Blocks[4]!).all orbitPassesFast = true := by decide
private theorem checked_5 : (orbits9Blocks[5]!).all orbitPassesFast = true := by decide
private theorem checked_6 : (orbits9Blocks[6]!).all orbitPassesFast = true := by decide
private theorem checked_7 : (orbits9Blocks[7]!).all orbitPassesFast = true := by decide
private theorem checked_8 : (orbits9Blocks[8]!).all orbitPassesFast = true := by decide
private theorem checked_9 : (orbits9Blocks[9]!).all orbitPassesFast = true := by decide
private theorem checked_10 : (orbits9Blocks[10]!).all orbitPassesFast = true := by decide
private theorem checked_11 : (orbits9Blocks[11]!).all orbitPassesFast = true := by decide
private theorem checked_12 : (orbits9Blocks[12]!).all orbitPassesFast = true := by decide
private theorem checked_13 : (orbits9Blocks[13]!).all orbitPassesFast = true := by decide
private theorem checked_14 : (orbits9Blocks[14]!).all orbitPassesFast = true := by decide
private theorem checked_15 : (orbits9Blocks[15]!).all orbitPassesFast = true := by decide
private theorem checked_16 : (orbits9Blocks[16]!).all orbitPassesFast = true := by decide
private theorem checked_17 : (orbits9Blocks[17]!).all orbitPassesFast = true := by decide
private theorem checked_18 : (orbits9Blocks[18]!).all orbitPassesFast = true := by decide
private theorem checked_19 : (orbits9Blocks[19]!).all orbitPassesFast = true := by decide
private theorem checked_20 : (orbits9Blocks[20]!).all orbitPassesFast = true := by decide
private theorem checked_21 : (orbits9Blocks[21]!).all orbitPassesFast = true := by decide
private theorem checked_22 : (orbits9Blocks[22]!).all orbitPassesFast = true := by decide
private theorem checked_23 : (orbits9Blocks[23]!).all orbitPassesFast = true := by decide

/-- Every row of the projective-equivalence table satisfies its matrix equation. -/
theorem orbits9_checked : ∀ d ∈ orbits9, orbitPasses d := by
  intro d hd
  apply orbitPassesFast_sound
  apply List.all_eq_true.mp _ d hd
  rw [orbits9, List.all_flatten]
  have hblocks : orbits9Blocks =
      [orbits9Blocks[0]!, orbits9Blocks[1]!, orbits9Blocks[2]!, orbits9Blocks[3]!,
       orbits9Blocks[4]!, orbits9Blocks[5]!, orbits9Blocks[6]!, orbits9Blocks[7]!,
       orbits9Blocks[8]!, orbits9Blocks[9]!, orbits9Blocks[10]!, orbits9Blocks[11]!,
       orbits9Blocks[12]!, orbits9Blocks[13]!, orbits9Blocks[14]!, orbits9Blocks[15]!,
       orbits9Blocks[16]!, orbits9Blocks[17]!, orbits9Blocks[18]!, orbits9Blocks[19]!,
       orbits9Blocks[20]!, orbits9Blocks[21]!, orbits9Blocks[22]!, orbits9Blocks[23]!] := rfl
  rw [hblocks]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    checked_0, checked_1, checked_2, checked_3, checked_4, checked_5,
    checked_6, checked_7, checked_8, checked_9, checked_10, checked_11,
    checked_12, checked_13, checked_14, checked_15, checked_16, checked_17,
    checked_18, checked_19, checked_20, checked_21, checked_22, checked_23]

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
