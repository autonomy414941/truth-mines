module

public import TruthMines.Geometry.SimplexLatticeCoverings.Statement
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer certificates for lattice coverings of simplices

A grid cover gives short nonnegative representatives of *all* residue classes.
Rounding down loses less than one in each coordinate, so this also certifies
coverage of real space. The lattice index is the covolume in grid units.
-/

namespace TruthMines.Geometry.SimplexLatticeCoverings
open Finset Matrix

variable {d : ℕ}

theorem GridCover.real {L : AddSubgroup (Grid d)} {k : ℤ} (h : GridCover L k) :
    SimplexCover L (k + d) := by
  intro x
  obtain ⟨l, hl, hle, hsum⟩ := h (fun i => ⌊x i⌋)
  refine ⟨l, hl, fun i => le_trans ?_ (Int.floor_le _), ?_⟩
  · exact_mod_cast hle i
  calc
    _ ≤ ∑ i, (((⌊x i⌋ - l i : ℤ) : ℝ) + 1) := by
      apply sum_le_sum
      intro i _
      push_cast
      linarith [Int.lt_floor_add_one (x i)]
    _ ≤ (↑(k + (d : ℤ)) : ℝ) := by
      rw [sum_add_distrib, ← Int.cast_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      push_cast
      exact add_le_add_left (by exact_mod_cast hsum) _

/-- In a minimum-weight nonnegative representative, no positive-weight lattice
move can be subtracted while staying in the orthant. -/
def Reduced (L : AddSubgroup (Grid d)) (y : Grid d) : Prop :=
  ∀ w ∈ L, w ≤ y → ∑ i, w i ≤ 0

theorem gridCover_of_reduced {L : AddSubgroup (Grid d)} {k : ℤ} (hi : L.index ≠ 0)
    (bound : ∀ y, 0 ≤ y → Reduced L y → ∑ i, y i ≤ k) : GridCover L k := by
  classical
  intro x
  let P (n : ℕ) := ∃ l ∈ L, l ≤ x ∧ ∑ i, (x i - l i) = (n : ℤ)
  have nonneg (l : Grid d) (hle : l ≤ x) : 0 ≤ ∑ i, (x i - l i) :=
    sum_nonneg fun i _ => sub_nonneg.mpr (hle i)
  have existsRep : ∃ n, P n := by
    let l := L.index • (fun i => x i / (L.index : ℤ))
    have hle : l ≤ x := by
      intro i
      change L.index • (x i / (L.index : ℤ)) ≤ x i
      rw [nsmul_eq_mul]
      have h := Int.emod_nonneg (x i) (by exact_mod_cast hi : (L.index : ℤ) ≠ 0)
      linarith [Int.emod_add_mul_ediv (x i) L.index]
    exact ⟨_, l, L.nsmul_index_mem _, hle, (Int.toNat_of_nonneg (nonneg l hle)).symm⟩
  obtain ⟨l, hl, hle, hs⟩ := Nat.find_spec existsRep
  refine ⟨l, hl, hle, bound (x - l) (sub_nonneg.mpr hle) ?_⟩
  intro w hw hwy
  have hwle : l + w ≤ x := by
    rw [add_comm]
    exact le_sub_iff_add_le.mp hwy
  have hm := Nat.find_min' existsRep
    (show P (∑ i, (x i - (l + w) i)).toNat from
      ⟨l + w, L.add_mem hl hw, hwle, (Int.toNat_of_nonneg (nonneg _ hwle)).symm⟩)
  have hcast := Int.ofNat_le.mpr hm
  rw [Int.toNat_of_nonneg (nonneg _ hwle)] at hcast
  simp only [Pi.add_apply, sum_sub_distrib, sum_add_distrib] at hcast hs
  linarith

/-- Integer column span as an additive subgroup. -/
def columns (A : Matrix (Fin d) (Fin d) ℤ) : AddSubgroup (Grid d) :=
  A.mulVecLin.toAddMonoidHom.range

theorem columns_index {A : Matrix (Fin d) (Fin d) ℤ} (ha : A.det ≠ 0) :
    (columns A).index = A.det.natAbs := by
  have inj : Function.Injective A.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero ha
  have h := Submodule.natAbs_det_equiv A.mulVecLin.range
    (LinearEquiv.ofInjective A.mulVecLin inj)
  change (LinearMap.det A.mulVecLin).natAbs = (columns A).index at h
  rw [← h]
  exact congrArg Int.natAbs (LinearMap.det_toLin' A)

end TruthMines.Geometry.SimplexLatticeCoverings

end

@[expose] public section

/-!
# A scaled dual root lattice

This is the starting lattice of Dougherty and Faber and of Aguiló, Fiol
and Pérez. We use its action on *coefficient vectors* to pass to sublattices.
-/

namespace TruthMines.Geometry.SimplexLatticeCoverings
open Finset Matrix

variable {d : ℕ}

def ones (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  of (fun _ _ => 1)

/-- The scaled dual root basis in simplex coordinates. -/
def rootBasis (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  ((d : ℤ) + 1) • (1 : Matrix (Fin d) (Fin d) ℤ) - ones d

def rootMap (d : ℕ) : Grid d →+ Grid d :=
  (rootBasis d).mulVecLin.toAddMonoidHom

theorem rootMap_apply (z : Grid d) (i : Fin d) :
    rootMap d z i = (d + 1 : ℤ) * z i - ∑ j, z j := by
  change (rootBasis d *ᵥ z) i = _
  rw [rootBasis, sub_mulVec, smul_mulVec, one_mulVec]
  simp [mulVec, dotProduct, ones]

theorem rootMap_sum (z : Grid d) : ∑ i, rootMap d z i = ∑ i, z i := by
  simp only [rootMap_apply, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem rootBasis_det (hd : 0 < d) : (rootBasis d).det = (d + 1 : ℤ) ^ (d - 1) := by
  have prod : rootBasis d * (1 + ones d) = ((d : ℤ) + 1) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    have ho : ones d * ones d = (d : ℤ) • ones d := by
      ext i j
      simp [ones, Matrix.mul_apply]
    rw [rootBasis, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, ho]
    simp only [add_smul, one_smul]
    abel
  have addDet : (1 + ones d).det = (d : ℤ) + 1 := by
    have h := det_one_add_replicateCol_mul_replicateRow (ι := Unit)
      (fun _ : Fin d => (1 : ℤ)) (fun _ => 1)
    have hJ : replicateCol Unit (fun _ : Fin d => (1 : ℤ)) *
        replicateRow Unit (fun _ : Fin d => (1 : ℤ)) = ones d := by
      ext i j
      simp [Matrix.mul_apply, ones]
    rw [hJ] at h
    simpa [dotProduct, add_comm] using h
  have h := congrArg Matrix.det prod
  rw [det_mul, addDet, det_smul, det_one, mul_one, Fintype.card_fin] at h
  apply mul_right_cancel₀ (show (d : ℤ) + 1 ≠ 0 by omega)
  rw [h, ← pow_succ, Nat.sub_add_cancel hd]

theorem rootMap_index (hd : 0 < d) : (rootMap d).range.index = (d + 1) ^ (d - 1) := by
  change (columns (rootBasis d)).index = _
  have hn : (rootBasis d).det ≠ 0 := by
    rw [rootBasis_det hd]
    exact pow_ne_zero _ (by omega)
  rw [columns_index hn, rootBasis_det hd]
  exact_mod_cast Int.natAbs_natCast ((d + 1) ^ (d - 1))

/-- The superlevel sets of a reduced grid point fit under a staircase.
If too many entries exceed `k`, subtract the sum of those columns. -/
private theorem level_bound {y : Grid d} (hy : 0 ≤ y)
    (hr : Reduced (rootMap d).range y) {k : ℕ} (hk : k < d) :
    #{i | k < (y i).toNat} ≤ d - 1 - k := by
  let S := univ.filter (fun i => k < (y i).toNat)
  let z : Grid d := fun i => if i ∈ S then 1 else 0
  have hz : ∑ i, z i = (S.card : ℤ) := by simp [z]
  change S.card ≤ _
  by_contra! h
  have he : rootMap d z ≤ y := by
    intro i
    rw [rootMap_apply, hz]
    have hn : 0 ≤ y i := hy i
    by_cases hm : i ∈ S
    · have hlt : k < (y i).toNat := (mem_filter.mp hm).2
      simp [z, hm]
      omega
    · simp [z, hm]
      omega
  have hh := hr _ ⟨z, rfl⟩ he
  rw [rootMap_sum, hz] at hh
  omega

/-- Grid fundamental representatives for the starting lattice. -/
theorem rootMap_cover (hd : 0 < d) :
    GridCover (rootMap d).range (↑(d * (d - 1) / 2 : ℕ)) := by
  apply gridCover_of_reduced (by rw [rootMap_index hd]; exact pow_ne_zero _ (by omega))
  intro y hy hr
  have small (i : Fin d) : (y i).toNat ≤ d := by
    have h := level_bound hy hr (Nat.sub_lt hd (by decide : 0 < 1))
    by_contra! he
    have hn : 0 < #{j | d - 1 < (y j).toNat} :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    omega
  have layer (i : Fin d) : (y i).toNat = ∑ k ∈ range d, if k < (y i).toNat then 1 else 0 := by
    rw [← card_filter]
    have he : (range d).filter (fun k => k < (y i).toNat) = range (y i).toNat := by
      ext k
      simp only [mem_filter, mem_range]
      exact and_iff_right_of_imp fun h => h.trans_le (small i)
    rw [he, card_range]
  have estimate : ∑ i, (y i).toNat ≤ d * (d - 1) / 2 := by
    rw [show (∑ i, (y i).toNat) = ∑ i, ∑ k ∈ range d, (if k < (y i).toNat then 1 else 0)
          from sum_congr rfl fun i _ => layer i, sum_comm]
    calc
      _ ≤ ∑ k ∈ range d, (d - 1 - k) := by
        apply sum_le_sum
        intro k hk
        rw [← card_filter]
        exact level_bound hy hr (mem_range.mp hk)
      _ = _ := (sum_range_reflect (fun j => j) d).trans (sum_range_id d)
  have he := Int.ofNat_le.mpr estimate
  rw [Nat.cast_sum] at he
  have eqy (i : Fin d) : ((y i).toNat : ℤ) = y i := Int.toNat_of_nonneg (hy i)
  simpa only [eqy] using he

end TruthMines.Geometry.SimplexLatticeCoverings

end

@[expose] public section

/-!
# Passing to a sublattice by correcting a syndrome

Use the quotient on the coefficient side of the root basis. Reserving one
unit of slack in every coordinate allows both a positive unit vector and
the negative all-ones vector as corrections. Their images in the quotient
sum to zero. This supplies one more generator than just the coordinate
directions, and the same argument works for sums of several corrections.
-/

namespace TruthMines.Geometry.SimplexLatticeCoverings
open Finset Matrix

variable {d : ℕ} {G : Type*} [AddCommGroup G]

def syndrome (g : Fin d → G) : Grid d →+ G where
  toFun z := ∑ i, z i • g i
  map_zero' := by simp
  map_add' u v := by simp [add_smul, sum_add_distrib]

private def step : Option (Fin d) → Grid d
  | none => fun _ => -1
  | some j => fun i => if i = j then 1 else 0

private theorem syndrome_step (g : Fin d → G) (j : Option (Fin d)) :
    syndrome g (step j) = directions g j := by
  cases j with
  | none => simp [syndrome, step, directions]
  | some j => simp [syndrome, step, directions, ite_smul]

private theorem step_bounds (j : Option (Fin d)) :
    (∀ i, -1 ≤ rootMap d (step j) i) ∧ (∑ i, step j i) ≤ 1 := by
  cases j with
  | none =>
    simp [rootMap_apply, step]
  | some j =>
    simp [rootMap_apply, step]
    intro i
    split <;> omega

private theorem correction (g : Fin d → G) {r : ℕ} {a : G} (h : Reaches (directions g) r a) :
    ∃ w, syndrome g w = a ∧ (∀ i, -(r : ℤ) ≤ rootMap d w i) ∧ ∑ i, w i ≤ (r : ℤ) := by
  obtain ⟨l, hl, rfl⟩ := h
  induction l generalizing r with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | cons j l ih =>
    cases r with
    | zero => simp at hl
    | succ r =>
      obtain ⟨w, hw, hwle, hsum⟩ := ih (by simpa using hl)
      obtain ⟨he, ht⟩ := step_bounds j
      refine ⟨step j + w, by simp [syndrome_step, hw], ?_, ?_⟩
      · intro i
        rw [map_add, Pi.add_apply]
        have := he i
        have := hwle i
        omega
      · simp only [Pi.add_apply, sum_add_distrib]
        omega

/-- Lift a diameter bound for a zero-sum generating tuple in a finite
abelian group to a simplex covering, retaining the group order as an
index factor. The corresponding real radius is `(d+1)(d/2+r)`. -/
theorem lift_cover_proof [Fintype G] (hd : 0 < d) (r : ℕ) (g : Fin d → G)
    (reach : ∀ a, Reaches (directions g) r a) :
    ∃ L : AddSubgroup (Grid d), L.index = Fintype.card G * (d + 1) ^ (d - 1) ∧
      GridCover L (gridRadius d r) ∧ SimplexCover L (gridRadius d r + d) := by
  let L := (syndrome g).ker.map (rootMap d)
  have hi : L.index = Fintype.card G * (d + 1) ^ (d - 1) := by
    have surj : Function.Surjective (syndrome g) := by
      intro a
      obtain ⟨w, hw, _⟩ := correction g (reach a)
      exact ⟨w, hw⟩
    have hinj : Function.Injective (rootMap d) := by
      apply Matrix.mulVec_injective_of_det_ne_zero (M := rootBasis d)
      rw [rootBasis_det hd]
      exact pow_ne_zero _ (by omega)
    unfold L
    rw [AddSubgroup.index_map_of_injective _ hinj, rootMap_index hd,
      AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr surj,
      AddSubgroup.card_top, Nat.card_eq_fintype_card]
  have hc : GridCover L (gridRadius d r) := by
    intro x
    obtain ⟨_, ⟨z, rfl⟩, hle, hs⟩ := rootMap_cover hd (fun i => x i - r)
    obtain ⟨w, hw, hwle, hsum⟩ := correction g (reach (syndrome g z))
    refine ⟨rootMap d (z - w), ⟨z - w, ?_, rfl⟩, ?_, ?_⟩
    · change syndrome g (z - w) = 0
      rw [map_sub, hw, sub_self]
    · intro i
      rw [map_sub, Pi.sub_apply]
      have hzi : rootMap d z i ≤ x i - r := hle i
      linarith [hwle i]
    · simp only [map_sub, Pi.sub_apply, sum_sub_distrib, rootMap_sum,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs ⊢
      unfold gridRadius
      linarith
  exact ⟨L, hi, hc, hc.real⟩

end TruthMines.Geometry.SimplexLatticeCoverings

end

@[expose] public section

/-!
# One correction in every dimension

The ordinary labels exhaust the nonzero elements of a group of order
`d+1`. We can instead get order `d+2` when the nonzero elements of that
group sum to zero. The last, implicit label then supplies the missing
element. Odd cyclic groups and products of two even cyclic groups suffice.
-/

namespace TruthMines.Geometry.SimplexLatticeCoverings
open Finset

variable {d : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
private theorem reaches_one (g : Fin d → G) (a : G)
    (h : a = 0 ∨ ∃ j, directions g j = a) : Reaches (directions g) 1 a := by
  rcases h with rfl | ⟨j, rfl⟩
  · exact ⟨[], by simp, by simp⟩
  · exact ⟨[j], by simp, by simp⟩

private theorem labels {ι : Type*} [Fintype ι] (hc : Fintype.card G = Fintype.card ι + 1) :
    ∃ e : Option ι ≃ G, e none = 0 := by
  classical
  let e : Option ι ≃ G := Fintype.equivOfCardEq (by rw [Fintype.card_option, hc])
  exact ⟨e.trans (Equiv.swap (e none) 0), Equiv.swap_apply_left _ _⟩

private theorem ordinary_labels (hc : Fintype.card G = d + 1) :
    ∃ g : Fin d → G, ∀ a, Reaches (directions g) 1 a := by
  obtain ⟨e, he⟩ := labels (G := G) (ι := Fin d) (by simpa using hc)
  refine ⟨fun i => e (some i), fun a => reaches_one _ _ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective a
  cases j with
  | none => exact Or.inl he
  | some i => exact Or.inr ⟨some i, rfl⟩

private theorem extra_label (hc : Fintype.card G = d + 2) (hs : ∑ a : G, a = 0) :
    ∃ g : Fin d → G, ∀ a, Reaches (directions g) 1 a := by
  obtain ⟨e, he⟩ := labels (G := G) (ι := Option (Fin d)) (by simpa using hc)
  have heq : ∑ i, e i = 0 := (Fintype.sum_equiv e e id (fun _ => rfl)).trans hs
  rw [Fintype.sum_option, he, zero_add, Fintype.sum_option] at heq
  refine ⟨fun i => e (some (some i)), fun a => reaches_one _ _ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective a
  rcases j with _ | (_ | i)
  · exact Or.inl he
  · exact Or.inr ⟨none, (eq_neg_of_add_eq_zero_left heq).symm⟩
  · exact Or.inr ⟨some i, rfl⟩

private theorem twice_sum_zero (H : Type*) [AddCommGroup H] [Fintype H] :
    (2 : ℕ) • ∑ a : H, a = 0 := by
  have he : (∑ a : H, -a) = ∑ a : H, a :=
    Fintype.sum_equiv (Equiv.neg H) (fun a => -a) id (fun _ => rfl)
  rw [sum_neg_distrib] at he
  rw [two_nsmul]
  exact neg_eq_iff_add_eq_zero.mp he

private theorem odd_sum {n : ℕ} [NeZero n] (ho : n % 2 = 1) :
    ∑ a : ZMod n, a = 0 := by
  let s := ∑ a : ZMod n, a
  have h : n • s = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h2 : (2 : ℕ) • s = 0 := twice_sum_zero _
  conv_lhs at h => lhs; rw [show n = n / 2 * 2 + 1 by omega]
  rw [add_smul, mul_smul, h2, smul_zero, zero_add,
    one_smul] at h
  exact h

private theorem double_sum {m : ℕ} [NeZero m] (he : m % 2 = 0) :
    ∑ a : ZMod 2 × ZMod m, a = 0 := by
  apply Prod.ext
  · rw [Prod.fst_sum, Fintype.sum_prod_type, sum_comm]
    simp only [sum_const, card_univ, ZMod.card, Prod.fst_zero]
    conv_lhs => lhs; rw [show m = m / 2 * 2 by omega]
    rw [mul_smul, twice_sum_zero, smul_zero]
  · rw [Prod.snd_sum, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, ZMod.card, Prod.snd_zero]
    exact twice_sum_zero _

/-- Index and covering radius over both the grid and the reals. -/
theorem one_correction_cover (hd : 0 < d) :
    ∃ L : AddSubgroup (Grid d), L.index = quotientOrder d * (d + 1) ^ (d - 1) ∧
      GridCover L (gridRadius d 1) ∧ SimplexCover L (gridRadius d 1 + d) := by
  unfold quotientOrder
  split
  · obtain ⟨g, hg⟩ := ordinary_labels (G := ZMod (d + 1)) (ZMod.card (d + 1))
    simpa only [ZMod.card] using lift_cover_proof hd 1 g hg
  · rename_i h
    by_cases hodd : (d + 2) % 2 = 1
    · obtain ⟨g, hg⟩ := extra_label (G := ZMod (d + 2)) (ZMod.card (d + 2)) (odd_sum hodd)
      simpa only [ZMod.card] using lift_cover_proof hd 1 g hg
    · let m := (d + 2) / 2
      have : NeZero m := ⟨by unfold m; omega⟩
      have hc : Fintype.card (ZMod 2 × ZMod m) = d + 2 := by
        rw [Fintype.card_prod, ZMod.card, ZMod.card]
        unfold m
        omega
      obtain ⟨g, hg⟩ := extra_label hc (double_sum (by unfold m; omega))
      simpa only [hc] using lift_cover_proof hd 1 g hg

end TruthMines.Geometry.SimplexLatticeCoverings

end

@[expose] public section

/-!
# A lattice of index 2255 covering by the 4-simplex of radius 20

The basis is obtained by deleting the last row and column of a circulant
with first column (7, 2, -4, -1, -4). The certificate lists coefficient
vectors, so membership of every move in the column lattice is automatic.
-/

namespace TruthMines.Geometry.SimplexLatticeCoverings
open Finset Matrix

variable {d : ℕ}

/-- Remove the upper orthant based at each positive-weight move. A box
missing a move can pass to the next one unchanged. Otherwise we retain
the subboxes lying strictly below one of the positive coordinates. -/
private def checkBoxes (k : ℤ) : List (Grid d) → Grid d → Bool
  | [], b => decide ((∑ i, b i) ≤ k)
  | w :: ws, b =>
    if w ≤ b ∧ 0 < ∑ i, w i then
      (List.finRange d).all fun j => decide (w j ≤ 0) ||
        checkBoxes k ws (Function.update b j (w j - 1))
    else checkBoxes k ws b

private theorem boxes_sound (k : ℤ) (L : AddSubgroup (Grid d)) (y : Grid d)
    (hy : 0 ≤ y) (hr : Reduced L y) (ws : List (Grid d)) (hw : ∀ w ∈ ws, w ∈ L)
    (b : Grid d) (hb : y ≤ b) (ok : checkBoxes k ws b = true) : ∑ i, y i ≤ k := by
  induction ws generalizing b with
  | nil =>
    simp only [checkBoxes, decide_eq_true_eq] at ok
    exact (sum_le_sum (fun i _ => hb i)).trans ok
  | cons w ws ih =>
    have htail : ∀ v ∈ ws, v ∈ L := fun v h => hw v (List.mem_cons_of_mem _ h)
    rw [checkBoxes] at ok
    split at ok
    · rename_i h
      have hn : ¬ (∀ i, w i ≤ y i) :=
        fun he => (hr w (hw w (by simp)) he).not_gt h.2
      obtain ⟨j, hj⟩ := not_forall.mp hn
      have hp : 0 < w j := lt_of_le_of_lt (hy j) (not_le.mp hj)
      have branch := List.all_eq_true.mp ok j (List.mem_finRange j)
      simp only [decide_eq_false hp.not_ge, Bool.false_or] at branch
      refine ih htail _ ?_ branch
      intro i
      by_cases he : i = j
      · subst i
        rw [Function.update_self]
        exact Int.le_sub_one_of_lt (not_le.mp hj)
      · rw [Function.update_of_ne he]
        exact hb i
    · exact ih htail b hb ok

private theorem cover_of_moves (A : Matrix (Fin d) (Fin d) ℤ) (ha : A.det ≠ 0)
    (k : ℕ) (moves : List (Grid d))
    (ok : checkBoxes (k : ℤ) (moves.map A.mulVec) (fun _ => k + 1) = true) :
    GridCover (columns A) k := by
  apply gridCover_of_reduced (by rw [columns_index ha]; exact Int.natAbs_ne_zero.mpr ha)
  intro y hy hr
  let b : Grid d := fun _ => k + 1
  let u := y ⊓ b
  have hu : 0 ≤ u := le_inf hy (fun i => by change (0 : ℤ) ≤ k + 1; omega)
  have hur : Reduced (columns A) u :=
    fun w hw he => hr w hw (he.trans inf_le_left)
  have hm : ∀ w ∈ moves.map A.mulVec, w ∈ columns A := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨z, rfl⟩
  have hs := boxes_sound k _ u hu hur _ hm b inf_le_right ok
  have heq : y = u := by
    funext i
    have hle := (single_le_sum (s := univ) (f := u) (fun j _ => hu j) (mem_univ i)).trans hs
    change min (y i) (↑k + 1) ≤ ↑k at hle
    change y i = min (y i) (↑k + 1)
    omega
  rwa [heq]

def pentagonalBasis : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 7, -4, -1, -4;
      2,  7, -4, -1;
     -4,  2,  7, -4;
     -1, -4,  2,  7]

private def moves : List (Grid 4) :=
  [![-1, -1, 1, -1], ![2, 0, 1, 0], ![1, 0, 1, 2],
   ![1, 2, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0],
   ![1, 0, 0, 0], ![0, -1, 0, -1], ![1, 0, 1, 1],
   ![1, 1, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 0],
   ![1, 1, 0, 0], ![2, 1, 2, 2], ![0, -1, 1, 1],
   ![0, 0, 1, -1], ![1, -1, 0, 0], ![1, 1, 1, 2],
   ![2, 2, 1, 1], ![0, -1, 1, -1], ![1, 1, 0, 2],
   ![2, 0, 1, 1], ![0, 0, 0, -1], ![1, 1, 1, 1],
   ![1, 0, 0, 1], ![1, 0, 1, 0], ![0, 1, 1, 1],
   ![1, 1, 1, 0], ![0, -1, 1, 0], ![1, 1, 2, 0],
   ![2, 1, 1, 1], ![1, -1, 1, 0], ![2, 1, 1, 2]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem pentagonal_cover :
    (columns pentagonalBasis).index = 2255 ∧ GridCover (columns pentagonalBasis) 16 ∧
    SimplexCover (columns pentagonalBasis) 20 := by
  have hd : pentagonalBasis.det = 2255 := by decide +kernel
  have hn : pentagonalBasis.det ≠ 0 := by rw [hd]; decide
  have grid : GridCover (columns pentagonalBasis) 16 :=
    cover_of_moves pentagonalBasis hn 16 moves (by decide +kernel)
  exact ⟨by rw [columns_index hn, hd]; decide, grid, grid.real⟩

end TruthMines.Geometry.SimplexLatticeCoverings

end
