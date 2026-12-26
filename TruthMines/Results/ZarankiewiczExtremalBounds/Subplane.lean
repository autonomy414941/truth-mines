module

public import TruthMines.Results.ZarankiewiczExtremalBounds.PlaneDeletions

/-!
# An exact family with unbounded deficit

For `s = pᵃ`, `q = pᵇ`, and `a ∣ b`, delete the embedded subplane of
order `s` from the plane of order `q`. When `t = s²+s+1` and `t² ≤ q`,
the construction meets the transferred bound.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open Finset Sum

namespace PlaneDeletion

noncomputable section

open scoped Classical

variable {K L : Type} [Field K] [Field L] (f : L →+* K)

private def includeIndex : Index L ↪ Index K :=
  let e : L ↪ K := ⟨f, f.injective⟩
  ((e.prodMap e).sumMap e).optionMap

private theorem entry_include (r c : Index L) :
    entry (includeIndex f r) (includeIndex f c) = entry r c := by
  have he : inc (includeIndex f r) (includeIndex f c) ↔ inc r c := by
    rcases r with _ | (⟨x, y⟩ | a) <;> rcases c with _ | (⟨m, b⟩ | t) <;>
      try first | exact Iff.rfl | exact f.injective.eq_iff
    change f y + f b = f x * f m ↔ y + b = x * m
    rw [← map_add, ← map_mul, f.injective.eq_iff]
  simp only [entry, he]

variable [Fintype L] [Fintype K]

include f in
/-- Delete a subplane except for `r` points and `r` lines. Only the
incidences within the restored block `A × B` enter the correction term. -/
theorem subplane_except {q s r t z : ℕ} (hq : Fintype.card K = q) (hs : Fintype.card L = s)
    (hsize : t+r = s^2+s+1) (hl : 2*t ≤ q^2+q+1)
    (A B : Finset (Index L)) (ha : A.card = r) (hb : B.card = r)
    (hz : z + 2*r*(s+1) = (s+1)*(s^2+s+1) + block A B) :
    ZarankiewiczRectangleFreeLower (q^2+q+1-t) ((q+1)*(q^2+q+1-2*t)+z) := by
  let R := univ \ A
  let C := univ \ B
  have hr : R.card = t := by
    rw [show R = univ \ A from rfl, card_sdiff_of_subset (subset_univ _), size, hs, ha]
    omega
  have hc : C.card = t := by
    rw [show C = univ \ B from rfl, card_sdiff_of_subset (subset_univ _), size, hs, hb]
    omega
  have hu : block (R.map (includeIndex f)) (C.map (includeIndex f)) = block R C := by
    simp only [block, sum_map, entry_include]
  apply delete hq hl (R.map (includeIndex f)) (C.map (includeIndex f))
    (by rwa [card_map]) (by rwa [card_map])
  rw [hu]
  have he := complement A B
  rw [hs, ha, hb, ← two_mul, mul_comm (s^2+s+1)] at he
  change block R C + _ = _ at he
  omega

include f in
theorem subplane {q s : ℕ} (hq : Fintype.card K = q) (hs : Fintype.card L = s)
    (hl : 2*(s^2+s+1) ≤ q^2+q+1) :
    let t := s^2+s+1
    ZarankiewiczRectangleFreeLower (q^2+q+1-t) ((q+1)*(q^2+q+1-2*t)+(s+1)*t) := by
  exact subplane_except f hq hs (r := 0) (by simp) hl ∅ ∅ rfl rfl (by simp [block])

end

end PlaneDeletion

/-- Deleting all points and lines of a subfield plane is extremal among
all rectangle-free matrices of the resulting order. -/
theorem zarankiewicz_subplane_exact {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ∣ b) (hl : ((p^a)^2+p^a+1)^2 ≤ p^b) :
    let q := p^b
    let s := p^a
    let t := s^2+s+1
    ZarankiewiczRectangleFreeLower (q^2+q+1-t) ((q+1)*(q^2+q+1-2*t)+(s+1)*t) ∧
    ZarankiewiczRectangleFreeUpper (q^2+q+1-t) ((q+1)*(q^2+q+1-2*t)+(s+1)*t) := by
  intro q s t
  have hs : 2 ≤ s := Nat.one_lt_pow ha.ne' hp.one_lt
  have ht : 4 ≤ t := by unfold t; nlinarith
  have hq : t^2 ≤ q := hl
  constructor
  · let : Fact p.Prime := ⟨hp⟩
    let := Fintype.ofFinite (GaloisField p a)
    let := Fintype.ofFinite (GaloisField p b)
    have hd : Module.finrank (ZMod p) (GaloisField p a) ∣
        Module.finrank (ZMod p) (GaloisField p b) := by
      rwa [GaloisField.finrank p ha.ne', GaloisField.finrank p hb.ne']
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
    exact PlaneDeletion.subplane f.toRingHom
      (Fintype.card_eq_nat_card.trans (GaloisField.card p b hb.ne'))
      (Fintype.card_eq_nat_card.trans (GaloisField.card p a ha.ne'))
      (show 2*t ≤ q^2+q+1 by nlinarith)
  · have hh : t*(s^2+3*s+t+1)/(2*(s+1)) = (s+1)*t := by
      apply Nat.div_eq_of_eq_mul_left (by omega)
      unfold t
      ring
    rw [← hh]
    exact zarankiewicz_below_plane ht hq (by omega) le_rfl (by unfold t; omega)

end TruthMines.Results.ZarankiewiczExtremalBounds
