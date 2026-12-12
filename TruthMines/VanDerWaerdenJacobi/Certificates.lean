module

public import TruthMines.VanDerWaerdenJacobi.Product
public import TruthMines.VanDerWaerden17.Threshold

/-!
# Five two-colour interval certificates

The generator produces just the square mask. The kernel checks the rows,
their behaviour under dilation, the primitive roots, and both kinds of
window coverage. For the larger products, prove each chunk separately
so the kernel can release the intermediate bit strings.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenJacobi

open VanDerWaerden17

private def rows (p squares c : ℕ) :=
  if c = 0 then squares else squares ^^^ (low p - 1)

private theorem more {f : ℕ → Bool} {n : ℕ} (h : f n = true) (prev : allBelow f n = true) :
    allBelow f (n+1) = true := by rw [allBelow, h, prev, Bool.and_true]

private def left14 := rows 59
  (by_elab return Lean.mkRawNatLit (residueRow 59 2 0 2))

private def right14 := rows 4967
  (by_elab return Lean.mkRawNatLit (residueRow 4967 2 0 5))

private theorem paired_14 : Paired 59 4967 left14 right14 1 14 := by
  have tests : allBelow (fun a =>
      chunk 59 4967 left14 right14 1 14 (a*293053) 293053) 1 = true := by
    decide +kernel
  exact paired_of_chunks (width := 293053) (count := 1)
    (by decide) (by decide) (by decide) (by decide) tests

theorem two_colours_14 : 3809690 < W 2 14 :=
  lt_W_iff.mpr (product_base
    (check_sound (n := 6) (g := 2) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 13) (g := 5) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    paired_14 (by decide) (by decide) (by decide) (by decide))

private def left17 := rows 1069
  (by_elab return Lean.mkRawNatLit (residueRow 1069 2 0 6))

private def right17 := rows 2791
  (by_elab return Lean.mkRawNatLit (residueRow 2791 2 0 6))

private theorem paired_17 : Paired 1069 2791 left17 right17 1 17 := by
  have tests : allBelow (fun a =>
      chunk 1069 2791 left17 right17 1 17 (a*2983579) 2983579) 1 = true := by
    decide +kernel
  exact paired_of_chunks (width := 2983579) (count := 1)
    (by decide) (by decide) (by decide) (by decide) tests

theorem two_colours_17 : 47737265 < W 2 17 :=
  lt_W_iff.mpr (product_base
    (check_sound (n := 11) (g := 6) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 12) (g := 6) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    paired_17 (by decide) (by decide) (by decide) (by decide))

private def left20 := rows 1511
  (by_elab return Lean.mkRawNatLit (residueRow 1511 2 0 11))

private def right20 := rows 9631
  (by_elab return Lean.mkRawNatLit (residueRow 9631 2 0 3))

private theorem paired_20 : Paired 1511 9631 left20 right20 2 20 := by
  have tests : allBelow (fun a =>
      chunk 1511 9631 left20 right20 2 20 (a*14552441) 14552441) 1 = true := by
    decide +kernel
  exact paired_of_chunks (width := 14552441) (count := 1)
    (by decide) (by decide) (by decide) (by decide) tests

theorem two_colours_20 : 552992759 < W 2 20 :=
  lt_W_iff.mpr (product_base
    (check_sound (n := 11) (g := 11) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 14) (g := 3) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    paired_20 (by decide) (by decide) (by decide) (by decide))

private def left24 := rows 17627
  (by_elab return Lean.mkRawNatLit (residueRow 17627 2 0 2))

private def right24 := rows 29531
  (by_elab return Lean.mkRawNatLit (residueRow 29531 2 0 2))

private theorem paired_24 : Paired 17627 29531 left24 right24 1 24 := by
  have tests : allBelow (fun a =>
      chunk 17627 29531 left24 right24 1 24 (a*32533934) 32533934) 16 = true := by
    iterate 16 (refine more ?_ ?_; · decide +kernel)
    rfl
  exact paired_of_chunks (width := 32533934) (count := 16)
    (by decide) (by decide) (by decide) (by decide) tests

theorem two_colours_24 : 11972487552 < W 2 24 :=
  lt_W_iff.mpr (product_base
    (check_sound (n := 15) (g := 2) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 15) (g := 2) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    paired_24 (by decide) (by decide) (by decide) (by decide))

private def left28 := rows 94993
  (by_elab return Lean.mkRawNatLit (residueRow 94993 2 0 10))

private def right28 := rows 96749
  (by_elab return Lean.mkRawNatLit (residueRow 96749 2 0 2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem paired_28 : Paired 94993 96749 left28 right28 1 28 := by
  have tests : allBelow (fun a =>
      chunk 94993 96749 left28 right28 1 28 (a*47867072) 47867072) 192 = true := by
    iterate 192 (refine more ?_ ?_; · decide +kernel)
    rfl
  exact paired_of_chunks (width := 47867072) (count := 192)
    (by decide) (by decide) (by decide) (by decide) tests

theorem two_colours_28 : 248142899440 < W 2 28 :=
  lt_W_iff.mpr (product_base
    (check_sound (n := 17) (g := 10) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    (check_sound (n := 17) (g := 2) (by decide) (by decide +kernel))
    (certify (by decide) (by decide +kernel) (by decide +kernel))
    paired_28 (by decide) (by decide) (by decide) (by decide))

end TruthMines.VanDerWaerdenJacobi
