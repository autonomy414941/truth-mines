import TruthMines.MulticolorRamsey.SubBoundReductions

/-!
# Interpolation for three-color star certificates

For degree caps `c` and total deficit `D`, the degree vector is a weighted average of
the three vectors obtained by placing all the deficit on a single color. Give the
three ordered neighbors of a star *independent* degree arguments, with the usual
corrections for previously used neighbors. The resulting functional is affine in
each argument as long as every corner has all coordinates at least two.

This reduces a sufficient test for the degree part of a four-vertex certificate to
27 comparisons, independent of the order of the complete graph. All arithmetic
below is over the naturals, keeping the positive and negative weights separate.
-/

set_option autoImplicit false

namespace TruthMines.MulticolorRamsey

namespace StarProfiles

abbrev Weights := Quad (Quad (Quad ℕ))

def corner (c : Fin 3 → ℕ) (D : ℕ) (a i : Fin 3) : ℕ :=
  c i - if a = i then D else 0

def mixedStar (s : Weights) (A B C : Fin 3 → ℕ) : ℕ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    (((s.get i.val).get j.val).get k.val) *
      (A i * (B j - (if i = j then 1 else 0)) *
        (C k - ((if i = k then 1 else 0) + (if j = k then 1 else 0))))

private theorem diagonal (s : Weights) (d : Fin 3 → ℕ) :
    mixedStar s d d d = evalFlatQuad s (d 0) (d 1) (d 2) 0 := by
  rw [← sum_tripleColorMult_three]
  unfold mixedStar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  congr 1
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k <;> simp [tripleColorMult, hik]
  · by_cases hik : i = k
    · subst k
      simp [tripleColorMult, hij, Ne.symm hij]
      ring
    · by_cases hjk : j = k
      · subst k
        simp [tripleColorMult, hij]
        ring
      · simp [tripleColorMult, hij, hik, hjk]

variable {c x : Fin 3 → ℕ} {D : ℕ}

private theorem coordinate (hx : ∑ a, x a = D) (hc : ∀ i, D + 2 ≤ c i)
    (i : Fin 3) (t : ℕ) (ht : t ≤ 2) :
    ∑ a, x a * (corner c D a i - t) = D * (c i - x i - t) := by
  have xi : x i ≤ D := hx ▸ Finset.single_le_sum (f := x) (by intros; omega) (Finset.mem_univ i)
  have ci := hc i
  apply Nat.add_right_cancel (m := D * (x i + t))
  have hcorr : ∑ a, x a * ((if a = i then D else 0) + t) = D * (x i + t) := by
    simp [mul_add, mul_ite, Finset.sum_add_distrib, ← Finset.sum_mul, hx, mul_comm (x i) D]
  conv_lhs => rhs; rw [← hcorr]
  rw [← Finset.sum_add_distrib, ← Nat.mul_add, show c i - x i - t + (x i + t) = c i by omega,
    ← hx, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Nat.mul_add, hx]
  congr 1
  unfold corner
  split <;> omega

private theorem distribute (x : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ) :
    ∑ a, x a * (∑ i, ∑ j, ∑ k, f a i j k) =
      ∑ i, ∑ j, ∑ k, ∑ a, x a * f a i j k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_comm

private theorem interpolate (hx : ∑ a, x a = D) (hc : ∀ i, D + 2 ≤ c i)
    (s : Weights) (A B C : Fin 3 → ℕ) :
    let d := fun i => c i - x i
    (∑ a, x a * mixedStar s (corner c D a) B C = D * mixedStar s d B C) ∧
    (∑ a, x a * mixedStar s A (corner c D a) C = D * mixedStar s A d C) ∧
    (∑ a, x a * mixedStar s A B (corner c D a) = D * mixedStar s A B d) := by
  dsimp only
  unfold mixedStar
  refine ⟨?_, ?_, ?_⟩ <;> rw [distribute] <;> simp only [Finset.mul_sum] <;>
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
  · have h := coordinate hx hc i 0 (by decide)
    simp only [Nat.sub_zero] at h
    simp only [mul_left_comm (x _) (((s.get _).get _).get _), ← Finset.mul_sum,
      ← mul_assoc (x _) _ (C _ - _), ← mul_assoc (x _) _ (B _ - _), ← Finset.sum_mul, h]
    ring
  · have h := coordinate hx hc j (if i = j then 1 else 0) (by split <;> decide)
    simp only [mul_left_comm (x _) (((s.get _).get _).get _), ← Finset.mul_sum,
      ← mul_assoc (x _) _ (C _ - _), mul_left_comm (x _) (A _), ← Finset.sum_mul, h]
    ring
  · have h := coordinate hx hc k ((if i = k then 1 else 0) + (if j = k then 1 else 0))
      (by split_ifs <;> decide)
    simp only [mul_left_comm (x _) (((s.get _).get _).get _),
      mul_left_comm (x _) (A _ * _), ← Finset.mul_sum, h]
    ring

def mixedTest (p q : Weights) (c : Fin 3 → ℕ) (D : ℕ) : Prop :=
  ∀ a b e : Fin 3, mixedStar p (corner c D a) (corner c D b) (corner c D e) ≤
    mixedStar q (corner c D a) (corner c D b) (corner c D e)

instance (p q : Weights) (c : Fin 3 → ℕ) (D : ℕ) : Decidable (mixedTest p q c D) := by
  unfold mixedTest
  infer_instance

private theorem weighted {p q : ℕ} {f g : Fin 3 → ℕ} (hD : 0 < D)
    (hp : ∑ a, x a * f a = D * p) (hq : ∑ a, x a * g a = D * q)
    (h : ∀ a, f a ≤ g a) : p ≤ q := by
  apply Nat.le_of_mul_le_mul_left _ hD
  rw [← hp, ← hq]
  exact Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (h a)

private theorem test_sound {p q : Weights} (hD : 0 < D) (hc : ∀ i, D + 2 ≤ c i)
    (ht : mixedTest p q c D) (hx : ∑ a, x a = D) :
    let d := fun i => c i - x i
    evalFlatQuad p (d 0) (d 1) (d 2) 0 ≤ evalFlatQuad q (d 0) (d 1) (d 2) 0 := by
  intro d
  rw [← diagonal, ← diagonal]
  have hi := interpolate hx hc
  refine weighted hD (hi p d d d).1 (hi q d d d).1 fun a => ?_
  refine weighted hD (hi p (corner c D a) d d).2.1 (hi q (corner c D a) d d).2.1 fun b => ?_
  exact weighted hD (hi p (corner c D a) (corner c D b) d).2.2
    (hi q (corner c D a) (corner c D b) d).2.2 (ht a b)

private theorem min_le (a b : ℕ) : natMin a b ≤ a := by
  unfold natMin
  simp only [Nat.ble_eq]
  split <;> omega

theorem checkProfiles_of_mixed {p q : Weights} {u v w D : ℕ}
    (hD : 0 < D) (hc : ∀ i : Fin 3, D + 2 ≤ ![u, v, w] i)
    (ht : mixedTest p q ![u, v, w] D) :
    checkProfilesQuad p q u v w 0 D = true := by
  unfold checkProfilesQuad
  simp only [allRange_iff, Nat.sub_eq, Nat.ble_eq, Nat.zero_sub]
  intro a ha b hb e he
  split
  · have ha' := ha.trans (min_le _ _)
    have hb' := hb.trans (min_le _ _)
    have he' := he.trans (min_le _ _)
    apply Nat.ble_eq.mpr
    apply test_sound (x := ![a, b, e]) hD hc ht
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    simp
    omega
  · rfl

/-- Pad an integer row of a three-color edge flag for the four-vertex engine. -/
private def row (a b c : ℤ) : Quad SignedNat :=
  let entry (x : ℤ) : SignedNat := ⟨decide (x < 0), x.natAbs⟩
  ⟨entry a, entry b, entry c, ⟨false, 0⟩⟩

/-- An edge square of weight one, in row-major order of the two incident colors. -/
def square (a b c d e f g h i : ℤ) : SqNat :=
  ⟨1, ⟨row a b c, row d e f, row g h i, row 0 0 0⟩⟩

def certificate (p q : Weights) (caps : Quad (Quad (Quad (List CapNat))))
    (sqs : Quad (List SqNat)) (cols : List (Quad ℕ)) (reps : List RawPat)
    (grid : Quad (Quad (Quad (Quad ℕ)))) : FourVertexCertData :=
  ⟨p, q, caps, sqs, cols, reps, buildBinLookupAux ⟨0, 0, 0, 0, 0, 0⟩ 8 reps,
    buildBinLookupAux ⟨0, 1, 2, 3⟩ 4 cols, grid⟩

/-- Apply the four-vertex engine with the mixed test in place of profile enumeration. -/
theorem ramseyUpperBound_of_mixedCert {k n u v w : ℕ} (hn : 4 ≤ n) {t : Fin 3 → ℕ}
    (hDegCap : ∀ i, RamseyUpperBound (decrementAt t i) (![u, v, w] i + 1))
    {subs : Fin k → (Fin 3 → ℕ) × ℕ}
    (hSub : ∀ j, RamseyUpperBound (subs j).1 (subs j).2)
    (cert : FourVertexCertData)
    (hMeta : checkCertMeta n t ![u, v, w] subs cert = true)
    (hD : 0 < u + v + w - (n - 1))
    (hc : ∀ i : Fin 3, u + v + w - (n - 1) + 2 ≤ ![u, v, w] i)
    (ht : mixedTest cert.sPos cert.sNeg ![u, v, w] (u + v + w - (n - 1)))
    (hOrb : checkOrbitsFast (n - 3) cert.sPos cert.sNeg cert.caps cert.sqs
      cert.cols allRawVps cert.reps = true)
    (hWit : checkAllPatsQuad t cert.reps.length cert.cols.length
      cert.repsTree cert.colsTree allRawVpsTree cert.witGrid = true) :
    RamseyUpperBound t n :=
  ramseyUpperBound_of_fourVertexCert (Or.inl rfl) hn hDegCap hSub cert u v w 0
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) hMeta (checkProfiles_of_mixed hD hc ht) hOrb hWit

end StarProfiles

end TruthMines.MulticolorRamsey
