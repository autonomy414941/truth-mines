module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHexProjection

/-!
# Small periods in the hexagonal lattice

A rotation and a reflection reduce a shortest period to a nonnegative
coordinate pair. The four- and eight-cycle templates then handle norms two
and three, while larger periods preserve the sixteen-cycle template.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

structure HexCoordinateChange where
  point : HexPoint → HexPoint
  vec : (ℤ × ℤ) → (ℤ × ℤ)
  color_eq : ∀ p q, (point p).color = (point q).color ↔ p.color = q.color
  delta_eq : ∀ p q, p.color = q.color → (point q).xy - (point p).xy = vec (q.xy - p.xy)
  norm_eq : ∀ z, hexNorm (vec z) = hexNorm z
  adj : ∀ p q, HexAdjacent p q → HexAdjacent (point p) (point q)

def HexCoordinateChange.ident : HexCoordinateChange where
  point := id
  vec := id
  color_eq _ _ := Iff.rfl
  delta_eq _ _ _ := rfl
  norm_eq _ := rfl
  adj _ _ := id

def HexCoordinateChange.comp (A B : HexCoordinateChange) : HexCoordinateChange where
  point := A.point ∘ B.point
  vec := A.vec ∘ B.vec
  color_eq p q := (A.color_eq _ _).trans (B.color_eq p q)
  delta_eq p q h := by
    change (A.point (B.point q)).xy - (A.point (B.point p)).xy = A.vec (B.vec (q.xy - p.xy))
    rw [A.delta_eq _ _ ((B.color_eq _ _).2 h), B.delta_eq _ _ h]
  norm_eq z := (A.norm_eq (B.vec z)).trans (B.norm_eq z)
  adj p q h := A.adj _ _ (B.adj p q h)

def hexRotateVec (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, -p.1)
def hexFlipVec (p : ℤ × ℤ) : ℤ × ℤ := (p.2, p.1)

def hexRotatePoint (p : HexPoint) : HexPoint :=
  ⟨!p.color, hexRotateVec p.xy + (if p.color then 0 else (1, 0))⟩

def hexFlipPoint (p : HexPoint) : HexPoint := ⟨p.color, hexFlipVec p.xy⟩

def hexRotation : HexCoordinateChange where
  point := hexRotatePoint
  vec := hexRotateVec
  color_eq p q := by
    cases hp : p.color <;> cases hq : q.color <;> simp [hexRotatePoint, hp, hq]
  delta_eq p q h := by
    rcases p with ⟨c, x, y⟩
    rcases q with ⟨d, u, v⟩
    change c = d at h
    subst d
    cases c <;> apply Prod.ext <;>
      simp [hexRotatePoint, hexRotateVec] <;> omega
  norm_eq p := by
    obtain ⟨x, y⟩ := p
    have h : x + y + -x = y := by omega
    simp [hexRotateVec, hexNorm, h, max_comm, max_left_comm]
  adj p q he := by
    rcases p with ⟨c, x, y⟩
    rcases q with ⟨d, u, v⟩
    cases c <;> cases d <;>
      simp [HexAdjacent, HexOffset, hexRotatePoint, hexRotateVec, Prod.mk.injEq] at he ⊢ <;> omega

def hexFlip : HexCoordinateChange where
  point := hexFlipPoint
  vec := hexFlipVec
  color_eq _ _ := Iff.rfl
  delta_eq _ _ _ := rfl
  norm_eq p := by
    obtain ⟨x, y⟩ := p
    simp [hexFlipVec, hexNorm, add_comm, max_left_comm]
  adj p q he := by
    rcases p with ⟨c, x, y⟩
    rcases q with ⟨d, u, v⟩
    cases c <;> cases d <;>
      simp [HexAdjacent, HexOffset, hexFlipPoint, hexFlipVec, Prod.mk.injEq] at he ⊢ <;> omega

def hexRotationPow : ℕ → HexCoordinateChange
  | 0 => HexCoordinateChange.ident
  | n + 1 => hexRotation.comp (hexRotationPow n)

theorem hex_sector (x y : ℤ) :
    ∃ (a b : ℤ) (k : ℕ), 0 ≤ a ∧ 0 ≤ b ∧ (hexRotationPow k).vec (a, b) = (x, y) := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · exact ⟨x, y, 0, hx, hy, rfl⟩
  · by_cases hs : 0 ≤ x + y
    · refine ⟨-y, x + y, 1, by omega, hs, ?_⟩
      change (-y + (x + y), -(-y)) = (x, y)
      apply Prod.ext <;> dsimp <;> omega
    · refine ⟨-(x + y), x, 2, by omega, hx, ?_⟩
      change (-(x + y) + x + -(-(x + y)), -(-(x + y) + x)) = (x, y)
      apply Prod.ext <;> dsimp <;> omega
  · by_cases hs : 0 ≤ x + y
    · refine ⟨x + y, -x, 5, hs, by omega, ?_⟩
      simp [hexRotationPow, HexCoordinateChange.comp, HexCoordinateChange.ident, hexRotation,
        hexRotateVec]
    · refine ⟨y, -(x + y), 4, hy, by omega, ?_⟩
      simp [hexRotationPow, HexCoordinateChange.comp, HexCoordinateChange.ident, hexRotation,
        hexRotateVec]
  · refine ⟨-x, -y, 3, by omega, by omega, ?_⟩
    simp [hexRotationPow, HexCoordinateChange.comp, HexCoordinateChange.ident, hexRotation,
      hexRotateVec]

theorem hex_sorted_sector (p : ℤ × ℤ) :
    ∃ (a b : ℤ) (S : HexCoordinateChange), 0 ≤ b ∧ b ≤ a ∧ S.vec (a, b) = p := by
  obtain ⟨a, b, k, ha, hb, h⟩ := hex_sector p.1 p.2
  by_cases hab : b ≤ a
  · exact ⟨a, b, hexRotationPow k, hb, hab, h⟩
  · exact ⟨b, a, (hexRotationPow k).comp hexFlip, ha, by omega, h⟩

theorem hex_norm_eq_zero_iff {p : ℤ × ℤ} : hexNorm p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have ha : p.1.natAbs ≤ hexNorm p := le_max_left _ _
    have hb : p.2.natAbs ≤ hexNorm p := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [h] at ha hb
    apply Prod.ext
    · exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    · exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
  · rintro rfl
    decide

theorem hexNorm_nonnegative_pair {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (hexNorm (a, b) : ℤ) = a + b := by
  have hs : 0 ≤ a + b := by omega
  have hax : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha
  have hbx : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb
  have hsx : ((a + b).natAbs : ℤ) = a + b := Int.natAbs_of_nonneg hs
  change ((max a.natAbs (max b.natAbs (a + b).natAbs) : ℕ) : ℤ) = a + b
  rw [max_eq_right (show b.natAbs ≤ (a + b).natAbs by omega),
    max_eq_right (show a.natAbs ≤ (a + b).natAbs by omega), hsx]

def HexProjection.precomp {V : Type*} {G : SimpleGraph V} (Q : HexProjection G)
    (S : HexCoordinateChange) : HexProjection G where
  point := Q.point ∘ S.point
  periods := {z | S.vec z ∈ Q.periods}
  point_eq_iff p q := by
    change Q.point (S.point p) = Q.point (S.point q) ↔
      p.color = q.color ∧ S.vec (q.xy - p.xy) ∈ Q.periods
    rw [Q.point_eq_iff, S.color_eq]
    constructor
    · rintro ⟨h, hv⟩
      exact ⟨h, S.delta_eq _ _ h ▸ hv⟩
    · rintro ⟨h, hv⟩
      exact ⟨h, (S.delta_eq _ _ h).symm ▸ hv⟩
  adj p q h := Q.adj _ _ (S.adj p q h)

theorem HexProjection.precomp_gap {V : Type*} {G : SimpleGraph V} (Q : HexProjection G)
    (S : HexCoordinateChange) {n : ℕ} (hgap : ∀ p ∈ Q.periods, p ≠ 0 → n ≤ hexNorm p)
    (p : ℤ × ℤ) (hp : p ∈ (Q.precomp S).periods) (hne : p ≠ 0) : n ≤ hexNorm p := by
  have hVec : S.vec p ≠ 0 := by
    intro h
    have hn := S.norm_eq p
    rw [h, hex_norm_eq_zero_iff.mpr rfl] at hn
    exact hne (hex_norm_eq_zero_iff.mp hn.symm)
  rw [← S.norm_eq p]
  exact hgap _ hp hVec

theorem hex_projection_has_short_dyadic {V : Type*} {G : SimpleGraph V} (Q : HexProjection G)
    (hg2 : ∀ p ∈ Q.periods, p ≠ 0 → 2 ≤ hexNorm p) : HasShortDyadicCycle G := by
  classical
  by_cases hg4 : ∀ p ∈ Q.periods, p ≠ 0 → 4 ≤ hexNorm p
  · exact Or.inr (Or.inr (hex_projection_has_C16_of_large_periods Q hg4))
  have hsmall : ∃ p, p ∈ Q.periods ∧ p ≠ 0 ∧ hexNorm p < 4 := by
    by_contra h
    apply hg4
    intro q hq hnq
    by_contra hn
    exact h ⟨q, hq, hnq, by omega⟩
  obtain ⟨q, hq, hnq, hq4⟩ := hsmall
  let P := fun n : ℕ => ∃ p, p ∈ Q.periods ∧ p ≠ 0 ∧ hexNorm p = n
  have hExists : ∃ n, P n := ⟨hexNorm q, q, hq, hnq, rfl⟩
  let n := Nat.find hExists
  obtain ⟨p, hp, hnp, hpn⟩ : P n := Nat.find_spec hExists
  have hgap : ∀ p ∈ Q.periods, p ≠ 0 → n ≤ hexNorm p := by
    intro p hp hnp
    exact Nat.find_min' hExists (show P (hexNorm p) from ⟨p, hp, hnp, rfl⟩)
  have hn := hg2 p hp hnp
  have hn' := hgap q hq hnq
  obtain ⟨a, b, S, hb, hab, hS⟩ := hex_sorted_sector p
  have ha : 0 ≤ a := le_trans hb hab
  have hNorm := (S.norm_eq (a, b)).symm
  rw [hS, hpn] at hNorm
  have hsum : (n : ℤ) = a + b :=
    (congrArg Int.ofNat hNorm.symm).trans (hexNorm_nonnegative_pair ha hb)
  let Q' := Q.precomp S
  have hmem : (a, b) ∈ Q'.periods := by change S.vec (a, b) ∈ Q.periods; rwa [hS]
  have hgap' := Q.precomp_gap S hgap
  by_cases h2 : n = 2
  · left
    have ha' : (a, b) = normTwoPeriod (decide (b = 1)) := by
      by_cases hB : b = 1
      · simp [normTwoPeriod, hB, Prod.mk.injEq]; omega
      · simp [normTwoPeriod, hB, Prod.mk.injEq]; omega
    exact hex_projection_has_C4_of_norm_two_normal_form Q' (decide (b = 1)) (ha' ▸ hmem)
      (by simpa only [h2] using hgap')
  · right; left
    have h3 : n = 3 := by omega
    have ha' : (a, b) = normThreePeriod (decide (b = 1)) := by
      by_cases hB : b = 1
      · simp [normThreePeriod, hB, Prod.mk.injEq]; omega
      · simp [normThreePeriod, hB, Prod.mk.injEq]; omega
    exact hex_projection_has_C8_of_norm_three_normal_form Q' (decide (b = 1)) (ha' ▸ hmem)
      (by simpa only [h3] using hgap')

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
