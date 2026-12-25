module

public import TruthMines.Results.PairCoveringBounds.Bound
public import TruthMines.Results.PairCoveringBounds.CoveringNumber
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Fintype.Option
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# An exact interval from affine planes

For prime powers `q` and `s ≥ q+1`, the interval from `sq²-q+1` through
`sq²` has constant pair covering number `q²+q` at block size `sq`.
The bottom endpoint uses the partition bound with `s` classes.
-/

@[expose] public section

namespace TruthMines.Results.PairCoveringBounds

open Finset

variable {v k b q s : ℕ}

/-- Restrict to any `v` points and fill out the blocks again. -/
private lemma restrict_pairs {X I : Type} [Fintype X] [Fintype I] (B : I → Finset X)
    (hv : v ≤ Fintype.card X) (hk : k ≤ v) (hb : Fintype.card I = b)
    (size : ∀ i, (B i).card ≤ k) (cover : ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) :
    coveringNumber v k 2 ≤ b := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin v) (β := X) (by simpa using hv)
  let e := Fintype.equivFinOfCardEq hb
  let A (i : I) := univ.filter (fun x => f x ∈ B i)
  have small (i : I) : (A i).card ≤ k := by
    have h : (A i).map f ⊆ B i := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      exact (mem_filter.mp hx).2
    rw [← card_map f]
    exact (card_le_card h).trans (size i)
  choose C hC hsize using fun i => exists_superset_card_eq (small i) (by simpa using hk)
  apply coveringNumber_le (B := fun j => C (e.symm j))
  apply pair_iff.mpr
  refine ⟨fun _ => hsize _, ?_⟩
  intro x y hxy
  obtain ⟨i, hx, hy⟩ := cover _ _ (f.injective.ne hxy)
  apply card_pos.mpr
  refine ⟨e i, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  simp only [Equiv.symm_apply_apply]
  exact ⟨hC i (mem_filter.mpr ⟨mem_univ _, hx⟩), hC i (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩

theorem pair_mono {w : ℕ} (ht : 2 ≤ k) (hk : k ≤ v) (hv : v ≤ w) :
    coveringNumber v k 2 ≤ coveringNumber w k 2 := by
  obtain ⟨B, h⟩ := attained ht (hk.trans hv)
  apply restrict_pairs B (by simpa using hv) hk (Fintype.card_fin _) (fun i => (h.1 i).le)
  intro x y hxy
  obtain ⟨i, hi⟩ := h.2 {x, y} (card_pair hxy)
  exact ⟨i, hi (by simp), hi (by simp)⟩

/-- The order need not be a prime power for the lower bound. -/
theorem affine_lower (hq : 2 ≤ q) (hs : q + 1 ≤ s) (hv : s*q^2 - q + 1 ≤ v) :
    q^2 + q ≤ coveringNumber v (s*q) 2 := by
  have hk : 2 ≤ s*q := by nlinarith
  have hsub : s*q - 1 + 1 = s*q := by omega
  have hpoint : q * (s*q - 1) + q = s*q^2 := by
    nlinarith only [congrArg (fun x => q * x) hsub]
  have hsize : s*q ≤ q * (s*q - 1) + 1 := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ s*q)]
  apply le_trans _ (pair_mono hk hsize (by omega : q * (s*q - 1) + 1 ≤ v))
  obtain ⟨B, h⟩ := attained hk hsize
  have H := partition_bound (pair_iff.mp h) (by omega : 2 ≤ s) (r := q) (d := 0)
    (by rw [Nat.add_sub_cancel, one_mul]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    (by simp) (by omega) (by rw [zero_mul]; exact Nat.mul_pos (by omega) (by omega))
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]; omega)
  by_contra! hlt
  have hb := Nat.mul_le_mul_left (s + (s - 1) * (s*q)) hlt
  have hs' : s - 1 + 1 = s := by omega
  have gap := Nat.mul_le_mul_right (q*(s-1)+2) hs
  have eval := congrArg (fun x => (s + (s - 1)*q)*x) hpoint
  nlinarith only [H, hb, gap, eval,
    congrArg (fun x => (q^2 + q)*x) hs',
    congrArg (fun x => q*s*x) hs']

private lemma affine_upper_field (F : Type) [Field F] [Fintype F] (hF : Fintype.card F = q)
    (hk : s*q ≤ v) (hv : v ≤ s*q^2) : coveringNumber v (s*q) 2 ≤ q^2 + q := by
  classical
  let line (i : Option F × F) (z : F × Fin s) : F × F × Fin s :=
    match i.1 with
    | none => (i.2, z.1, z.2)
    | some m => (z.1, m*z.1 + i.2, z.2)
  let B (i : Option F × F) := univ.image (line i)
  apply restrict_pairs B _ hk
  · rw [Fintype.card_prod, Fintype.card_option, hF]
    ring
  · intro i
    apply card_image_le.trans
    simp [Fintype.card_prod, hF, mul_comm]
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _
    by_cases h : x' = x
    · subst x'
      exact ⟨(none, x), mem_image.mpr ⟨(y,z), mem_univ _, rfl⟩,
        mem_image.mpr ⟨(y',z'), mem_univ _, rfl⟩⟩
    · let m := (y' - y) / (x' - x)
      have hm : m * (x' - x) = y' - y := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
      refine ⟨(some m, y - m*x), mem_image.mpr ⟨(x,z), mem_univ _, ?_⟩,
        mem_image.mpr ⟨(x',z'), mem_univ _, ?_⟩⟩
      · simp [line]
      · simp only [line, Prod.mk.injEq, true_and, and_true]
        rw [show m*x' + (y - m*x) = m*(x' - x) + y by ring, hm, sub_add_cancel]
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hF]
    exact hv.trans_eq (by ring)

/-- Blow up each point of the affine plane into `s` points, then restrict. -/
theorem affine_upper (hq : IsPrimePow q) (hk : s*q ≤ v) (hv : v ≤ s*q^2) :
    coveringNumber v (s*q) 2 ≤ q^2 + q := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p n)
  exact affine_upper_field (GaloisField p n)
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']) hk hv

/-- Exact interval reaching the drop in the counting bound already at `s = q+1`. -/
theorem affine_exact (hq : IsPrimePow q) (hs : q + 1 ≤ s)
    (lo : s*q^2 - q + 1 ≤ v) (hi : v ≤ s*q^2) :
    coveringNumber v (s*q) 2 = q^2 + q := by
  have hq' := hq.two_le
  have hk : s*q ≤ v := by
    have := Nat.mul_le_mul_left (s*q) hq'
    have h : s*q + q ≤ s*q^2 := by nlinarith
    omega
  exact le_antisymm (affine_upper hq hk hi) (affine_lower hq' hs lo)

/-- At the bottom endpoint with `s = q+1`, the rounded expression of
Horsley's Theorem 14(a) falls strictly short, for every `q ≥ 2`. -/
theorem affine_endpoint_gap (hq : 2 ≤ q) :
    ((2*q + 1) * ((q+1)*q^2 - q + 1) + (2*q^2 + q)) / (2*q^2 + q + 1) <
      coveringNumber ((q+1)*q^2 - q + 1) ((q+1)*q) 2 := by
  apply lt_of_lt_of_le _ (affine_lower hq le_rfl le_rfl)
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have h : q ≤ (q+1)*q^2 := by nlinarith
  nlinarith only [hq, congrArg (fun x => (2*q + 1) * x) (Nat.sub_add_cancel h)]

end TruthMines.Results.PairCoveringBounds
