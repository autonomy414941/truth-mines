import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import TruthMines.ZarankiewiczExtremalBounds.TwoSidedBrackets

set_option autoImplicit false

/-!
# Circulant Construction Obstructions for `z(n; 2)` and Prime-Order `z(29; 3)`

Formalizes two families of structural obstructions to circulant constructions for Zarankiewicz's
problem:

1. **Cyclic Difference-Packing Obstruction for `z(n; 2)`**:
   A circulant matrix over `ZMod n` with connection set `S` is rectangle-free (`K_{2,2}`-free) if
   and only if `S` is a cyclic difference packing (`a - b = c - d` for `a ≠ b` in `S` implies
   `a = c ∧ b = d`). Consequently `|S|(|S| - 1) ≤ n - 1`, forcing `|S| ≤ 6` and total weight at
   most `6 n` across the entire interval `1 ≤ n ≤ 42`. Pairing this upper bound with our certified
   non-circulant witnesses in `TwoSidedBrackets` proves strict separation between general
   rectangle-free matrices and circulant rectangle-free matrices at every order `n ∈ {35, 36, 37, 38}`
   (`210 < 213`, `216 < 221`, `222 < 228`, `228 < 238`).

2. **Prime-Order Circulant Obstructions for `z(29; 3)`**:
   - **Unconditional Degree-Twelve Obstruction (`|S| ≤ 11`, weight `≤ 319`)**: Using a division-free
     discrete cubic secant bound `36 d ≤ d(d - 1)(d - 2) + 120` (tangent at `d ∈ {4, 5}`) summed
     over all `28` nonzero cyclic shifts in `ZMod 29`, we prove that **every** `K_{3,3}`-free
     circulant `29 × 29` matrix—without any symmetry assumption—has degree at most `11` (`4752 > 4680`
     refutes `|S| ≥ 12`), ruling out circulant matrices of weight `≥ 320`.
   - **Complete Reflection-Symmetric / Hankel Degree-Eleven Obstruction (`|S| ≤ 10`, weight `≤ 290 < 318`)**:
     Every reflection-invariant subset `S ⊆ ZMod 29` (`∃ c, ∀ x ∈ S, c - x ∈ S`, encompassing all
     transpose-symmetric circulants `Mᵀ = M` and all Hankel circulants) of size `≥ 11` normalizes
     under affine translation and prime-field scaling in `ZMod 29` to one of `C(13, 4) = 715`
     negation-invariant sets containing `{0, 1, -1}`, all `715` of which are hit by a `26`-element
     explicit family of `3 × 3` all-ones blocks (`710` principal non-sum-free blocks plus `5`
     sum-free dilate-interval blocks). Hence every reflection-symmetric or Hankel circulant
     `K_{3,3}`-free `29 × 29` matrix has weight at most `290`, falling `28` ones below the best
     known non-circulant construction of weight `318`.
-/

namespace TruthMines.ZarankiewiczExtremalBounds

open Finset

/-- Canonical bijection between `Fin n` and `ZMod n` for `n ≠ 0`. -/
def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.1 : ZMod n)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)
  right_inv z := ZMod.natCast_zmod_val z

/-- The `n × n` circulant binary matrix associated to a cyclic connection set `S ⊆ ZMod n`,
with `(r, c)` entry `true` iff `(c - r : ZMod n) ∈ S`. -/
def circulantMatrix (n : ℕ) (S : Finset (ZMod n)) : BinaryMatrix n :=
  fun r c => decide (((c.1 : ZMod n) - (r.1 : ZMod n)) ∈ S)

theorem rowSupport_circulantMatrix {n : ℕ} [NeZero n] (S : Finset (ZMod n)) (r : Fin n) :
    rowSupport (circulantMatrix n S) r =
      S.image (fun s => (finEquivZMod n).symm (s + (r.1 : ZMod n))) := by
  ext c
  simp only [rowSupport, circulantMatrix, mem_filter, mem_univ, true_and,
    decide_eq_true_eq, mem_image]
  constructor
  · intro hc
    refine ⟨(c.1 : ZMod n) - (r.1 : ZMod n), hc, ?_⟩
    have hsum : ((c.1 : ZMod n) - (r.1 : ZMod n)) + (r.1 : ZMod n) = finEquivZMod n c := by
      change ((c.1 : ZMod n) - (r.1 : ZMod n)) + (r.1 : ZMod n) = (c.1 : ZMod n)
      ring
    rw [hsum, Equiv.symm_apply_apply]
  · rintro ⟨s, hs, rfl⟩
    have hcval : (((finEquivZMod n).symm (s + (r.1 : ZMod n))).1 : ZMod n) =
        s + (r.1 : ZMod n) := by
      change finEquivZMod n ((finEquivZMod n).symm (s + (r.1 : ZMod n))) = s + (r.1 : ZMod n)
      exact Equiv.apply_symm_apply _ _
    have hsub : (((finEquivZMod n).symm (s + (r.1 : ZMod n))).1 : ZMod n) - (r.1 : ZMod n) = s := by
      rw [hcval]; ring
    rw [hsub]
    exact hs

theorem rowDeg_circulantMatrix {n : ℕ} [NeZero n] (S : Finset (ZMod n)) (r : Fin n) :
    rowDeg (circulantMatrix n S) r = S.card := by
  unfold rowDeg
  rw [rowSupport_circulantMatrix, card_image_of_injective]
  intro sA sB h
  have h' := congrArg (finEquivZMod n) h
  simp only [Equiv.apply_symm_apply] at h'
  exact add_right_cancel h'

theorem totalOnes_circulantMatrix {n : ℕ} [NeZero n] (S : Finset (ZMod n)) :
    totalOnes (circulantMatrix n S) = n * S.card := by
  rw [← sum_rowDeg_eq_totalOnes]
  simp [rowDeg_circulantMatrix]

/-- A subset `S ⊆ ZMod n` is a cyclic difference packing (cyclic Sidon / Golomb ruler modulo `n`)
if all nonzero differences `a - b` (`a ≠ b` in `S`) are pairwise distinct. -/
def IsCyclicDifferencePacking {n : ℕ} (S : Finset (ZMod n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a - b = c - d → a = c ∧ b = d

/-- Exact equivalence between rectangle-freeness of `circulantMatrix n S` and the cyclic
difference-packing property of `S`. -/
theorem rectangleFree_circulantMatrix_iff {n : ℕ} [NeZero n] (S : Finset (ZMod n)) :
    RectangleFree (circulantMatrix n S) ↔ IsCyclicDifferencePacking S := by
  constructor
  · intro hM a ha b hb c hc d hd hab hdiff
    by_cases hac : a = c
    · subst hac
      have hbd : b = d := by
        calc b = a - (a - b) := by ring
          _ = a - (a - d) := by rw [hdiff]
          _ = d := by ring
      exact ⟨rfl, hbd⟩
    · exfalso
      let rZero : Fin n := (finEquivZMod n).symm 0
      let rShift : Fin n := (finEquivZMod n).symm (a - c)
      let cFirst : Fin n := (finEquivZMod n).symm a
      let cSecond : Fin n := (finEquivZMod n).symm b
      have hrne : rZero ≠ rShift := by
        intro h
        have h' := congrArg (finEquivZMod n) h
        simp only [rZero, rShift, Equiv.apply_symm_apply] at h'
        exact hac (sub_eq_zero.mp h'.symm)
      have hcne : cFirst ≠ cSecond := by
        intro h
        have h' := congrArg (finEquivZMod n) h
        simp only [cFirst, cSecond, Equiv.apply_symm_apply] at h'
        exact hab h'
      have hval : ∀ z : ZMod n, (((finEquivZMod n).symm z).1 : ZMod n) = z := fun z =>
        Equiv.apply_symm_apply (finEquivZMod n) z
      apply hM rZero rShift hrne cFirst cSecond hcne
      simp only [circulantMatrix, rZero, rShift, cFirst, cSecond, hval, decide_eq_true_eq]
      refine ⟨by simpa using ha, by simpa using hb, ?_, ?_⟩
      · have hca : a - (a - c) = c := by ring
        rw [hca]; exact hc
      · have hdb : b - (a - c) = d := by
          calc b - (a - c) = c - (a - b) := by ring
            _ = c - (c - d) := by rw [hdiff]
            _ = d := by ring
        rw [hdb]; exact hd
  · intro hS rA rB hrne cA cB hcne ⟨hAA, hAB, hBA, hBB⟩
    simp only [circulantMatrix, decide_eq_true_eq] at hAA hAB hBA hBB
    have hcab : (cA.1 : ZMod n) - (rA.1 : ZMod n) ≠ (cB.1 : ZMod n) - (rA.1 : ZMod n) := by
      intro h
      have h' : finEquivZMod n cA = finEquivZMod n cB := by
        change (cA.1 : ZMod n) = (cB.1 : ZMod n)
        exact sub_left_inj.mp h
      exact hcne ((finEquivZMod n).injective h')
    have hdiff : ((cA.1 : ZMod n) - (rA.1 : ZMod n)) - ((cB.1 : ZMod n) - (rA.1 : ZMod n)) =
        ((cA.1 : ZMod n) - (rB.1 : ZMod n)) - ((cB.1 : ZMod n) - (rB.1 : ZMod n)) := by
      ring
    have heq := (hS _ hAA _ hAB _ hBA _ hBB hcab hdiff).1
    have hr' : finEquivZMod n rA = finEquivZMod n rB := by
      change (rA.1 : ZMod n) = (rB.1 : ZMod n)
      calc (rA.1 : ZMod n) = (cA.1 : ZMod n) - ((cA.1 : ZMod n) - (rA.1 : ZMod n)) := by ring
        _ = (cA.1 : ZMod n) - ((cA.1 : ZMod n) - (rB.1 : ZMod n)) := by rw [heq]
        _ = (rB.1 : ZMod n) := by ring
    exact hrne ((finEquivZMod n).injective hr')

/-- Every cyclic difference packing `S ⊆ ZMod n` satisfies `|S|(|S| - 1) ≤ n - 1`. -/
theorem cyclicDifferencePacking_degree_bound {n : ℕ} [NeZero n] {S : Finset (ZMod n)}
    (hS : IsCyclicDifferencePacking S) : S.card * (S.card - 1) ≤ n - 1 := by
  have hinj : Set.InjOn (fun p : ZMod n × ZMod n => p.1 - p.2)
      (S.offDiag : Set (ZMod n × ZMod n)) := by
    intro p hp q hq hdiff
    simp only [mem_coe, mem_offDiag] at hp hq
    have hpq := hS p.1 hp.1 p.2 hp.2.1 q.1 hq.1 q.2 hq.2.1 hp.2.2 hdiff
    exact Prod.ext hpq.1 hpq.2
  have hsub : S.offDiag.image (fun p => p.1 - p.2) ⊆ (univ : Finset (ZMod n)).erase 0 := by
    intro z hz
    rcases mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases mem_offDiag.mp hp with ⟨_, _, hne⟩
    exact mem_erase.mpr ⟨sub_ne_zero.mpr hne, mem_univ _⟩
  have hle := card_le_card hsub
  rw [card_image_of_injOn hinj, offDiag_card, card_erase_of_mem (mem_univ (0 : ZMod n)),
    card_univ, ZMod.card n] at hle
  have hmul : S.card * (S.card - 1) = S.card * S.card - S.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

theorem circulant_rectangleFree_degree_bound {n : ℕ} [NeZero n] {S : Finset (ZMod n)}
    (hM : RectangleFree (circulantMatrix n S)) : S.card * (S.card - 1) ≤ n - 1 :=
  cyclicDifferencePacking_degree_bound ((rectangleFree_circulantMatrix_iff S).mp hM)

/-- Across the entire regime `1 ≤ n ≤ 42`, every rectangle-free circulant `n × n` matrix has
degree at most `6` and total weight at most `6 * n`. -/
theorem circulant_rectangleFree_weight_le_six_mul {n : ℕ} [NeZero n] (hn : n ≤ 42)
    {S : Finset (ZMod n)} (hM : RectangleFree (circulantMatrix n S)) :
    totalOnes (circulantMatrix n S) ≤ 6 * n := by
  have hdeg := circulant_rectangleFree_degree_bound hM
  have hcard : S.card ≤ 6 := by
    by_contra hgt
    have hge : 7 ≤ S.card := by omega
    have hprod : 42 ≤ S.card * (S.card - 1) := by
      have hsub : 6 ≤ S.card - 1 := by omega
      exact Nat.mul_le_mul hge hsub
    omega
  rw [totalOnes_circulantMatrix]
  nlinarith

/-- **Strict Non-Circulant Gain at `n = 35` (`210 < 213`)**: every `35 × 35` circulant
rectangle-free matrix has at most `210` ones, whereas a certified non-circulant `35 × 35`
rectangle-free matrix achieves `213` ones. -/
theorem circulant_strict_gap_thirtyFive :
    (∀ S : Finset (ZMod 35), RectangleFree (circulantMatrix 35 S) →
      totalOnes (circulantMatrix 35 S) ≤ 210) ∧
    ZarankiewiczRectangleFreeLower 35 213 :=
  ⟨fun _ hM => by
    have h := circulant_rectangleFree_weight_le_six_mul (by decide : (35 : ℕ) ≤ 42) hM
    omega,
   zarankiewicz_thirtyFive_lower_witness⟩

/-- **Strict Non-Circulant Gain at `n = 36` (`216 < 221`)**. -/
theorem circulant_strict_gap_thirtySix :
    (∀ S : Finset (ZMod 36), RectangleFree (circulantMatrix 36 S) →
      totalOnes (circulantMatrix 36 S) ≤ 216) ∧
    ZarankiewiczRectangleFreeLower 36 221 :=
  ⟨fun _ hM => by
    have h := circulant_rectangleFree_weight_le_six_mul (by decide : (36 : ℕ) ≤ 42) hM
    omega,
   zarankiewicz_thirtySix_lower_witness⟩

/-- **Strict Non-Circulant Gain at `n = 37` (`222 < 228`)**. -/
theorem circulant_strict_gap_thirtySeven :
    (∀ S : Finset (ZMod 37), RectangleFree (circulantMatrix 37 S) →
      totalOnes (circulantMatrix 37 S) ≤ 222) ∧
    ZarankiewiczRectangleFreeLower 37 228 :=
  ⟨fun _ hM => by
    have h := circulant_rectangleFree_weight_le_six_mul (by decide : (37 : ℕ) ≤ 42) hM
    omega,
   zarankiewicz_thirtySeven_lower_witness⟩

/-- **Strict Non-Circulant Gain at `n = 38` (`228 < 238`)**. -/
theorem circulant_strict_gap_thirtyEight :
    (∀ S : Finset (ZMod 38), RectangleFree (circulantMatrix 38 S) →
      totalOnes (circulantMatrix 38 S) ≤ 228) ∧
    ZarankiewiczRectangleFreeLower 38 238 :=
  ⟨fun _ hM => by
    have h := circulant_rectangleFree_weight_le_six_mul (by decide : (38 : ℕ) ≤ 42) hM
    omega,
   zarankiewicz_thirtyEight_lower_witness⟩

/-! ## Prime-Order `n = 29` Circulant `K_{3,3}`-Free Obstructions -/

/-- Helper constructing an explicit `3 × 3` all-`true` submatrix in `circulantMatrix 29 S`
from three distinct row residues and three distinct column residues in `ZMod 29`. -/
theorem not_threeByThreeFree_of_residues {S : Finset (ZMod 29)}
    (rZero rOne rTwo cZero cOne cTwo : ZMod 29)
    (hrZO : rZero ≠ rOne) (hrZT : rZero ≠ rTwo) (hrOT : rOne ≠ rTwo)
    (hcZO : cZero ≠ cOne) (hcZT : cZero ≠ cTwo) (hcOT : cOne ≠ cTwo)
    (hmem : ∀ r ∈ ({rZero, rOne, rTwo} : Finset (ZMod 29)),
            ∀ c ∈ ({cZero, cOne, cTwo} : Finset (ZMod 29)), c - r ∈ S) :
    ¬ThreeByThreeFree (circulantMatrix 29 S) := by
  intro hfree
  apply hfree
  let R : Finset (Fin 29) := ({rZero, rOne, rTwo} : Finset (ZMod 29)).image (finEquivZMod 29).symm
  let C : Finset (Fin 29) := ({cZero, cOne, cTwo} : Finset (ZMod 29)).image (finEquivZMod 29).symm
  have hRcard : R.card = 3 := by
    dsimp [R]
    rw [card_image_of_injective _ (finEquivZMod 29).symm.injective]
    have hnotZ : rZero ∉ ({rOne, rTwo} : Finset (ZMod 29)) := by
      simp [hrZO, hrZT]
    have hnotO : rOne ∉ ({rTwo} : Finset (ZMod 29)) := by
      simp [hrOT]
    rw [card_insert_of_notMem hnotZ, card_insert_of_notMem hnotO, card_singleton]
  have hCcard : C.card = 3 := by
    dsimp [C]
    rw [card_image_of_injective _ (finEquivZMod 29).symm.injective]
    have hnotZ : cZero ∉ ({cOne, cTwo} : Finset (ZMod 29)) := by
      simp [hcZO, hcZT]
    have hnotO : cOne ∉ ({cTwo} : Finset (ZMod 29)) := by
      simp [hcOT]
    rw [card_insert_of_notMem hnotZ, card_insert_of_notMem hnotO, card_singleton]
  refine ⟨R, C, hRcard, hCcard, ?_⟩
  intro r hr c hc
  rcases mem_image.mp hr with ⟨rz, hrz, rfl⟩
  rcases mem_image.mp hc with ⟨cz, hcz, rfl⟩
  simp only [circulantMatrix, decide_eq_true_eq]
  have hrz_val : (((finEquivZMod 29).symm rz).1 : ZMod 29) = rz :=
    Equiv.apply_symm_apply (finEquivZMod 29) rz
  have hcz_val : (((finEquivZMod 29).symm cz).1 : ZMod 29) = cz :=
    Equiv.apply_symm_apply (finEquivZMod 29) cz
  rw [hcz_val, hrz_val]
  exact hmem rz hrz cz hcz

theorem threeByThreeFree_circulant_mono {T S : Finset (ZMod 29)} (hsub : T ⊆ S)
    (hfree : ThreeByThreeFree (circulantMatrix 29 S)) :
    ThreeByThreeFree (circulantMatrix 29 T) := by
  intro ⟨R, C, hR, hC, hall⟩
  apply hfree
  refine ⟨R, C, hR, hC, fun r hr c hc => ?_⟩
  have hT := hall r hr c hc
  simp only [circulantMatrix, decide_eq_true_eq] at hT ⊢
  exact hsub hT

/-- Shifted self-intersection `{x ∈ T | x - r ∈ T}` in `ZMod 29`. -/
def shiftInter (T : Finset (ZMod 29)) (r : ZMod 29) : Finset (ZMod 29) :=
  T.filter (fun x => x - r ∈ T)

/-- All `28` nonzero residues in `ZMod 29`. -/
def nonzeroResiduesTwentyNine : Finset (ZMod 29) :=
  (univ : Finset (ZMod 29)).erase 0

theorem sum_shiftInter_card_twentyNine (T : Finset (ZMod 29)) :
    (∑ r ∈ nonzeroResiduesTwentyNine, (shiftInter T r).card) = T.card * (T.card - 1) := by
  have hswap : (∑ r ∈ nonzeroResiduesTwentyNine, (shiftInter T r).card) =
      ∑ x ∈ T, (nonzeroResiduesTwentyNine.filter (fun r => x - r ∈ T)).card := by
    simp only [shiftInter, card_eq_sum_ones, sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hfiber : ∀ x ∈ T,
      (nonzeroResiduesTwentyNine.filter (fun r => x - r ∈ T)).card = T.card - 1 := by
    intro x hx
    have heq : nonzeroResiduesTwentyNine.filter (fun r => x - r ∈ T) =
        (T.erase x).image (fun y => x - y) := by
      ext r
      simp only [nonzeroResiduesTwentyNine, mem_filter, mem_erase, mem_univ, and_true, mem_image]
      constructor
      · rintro ⟨hr0, hxr⟩
        refine ⟨x - r, ⟨?_, hxr⟩, by ring⟩
        intro hyx
        apply hr0
        calc r = x - (x - r) := by ring
          _ = x - x := by rw [hyx]
          _ = 0 := by ring
      · rintro ⟨y, ⟨hyx, hyT⟩, rfl⟩
        refine ⟨sub_ne_zero.mpr (Ne.symm hyx), ?_⟩
        have hxy : x - (x - y) = y := by ring
        rw [hxy]; exact hyT
    rw [heq, card_image_of_injective, card_erase_of_mem hx]
    intro yA yB h
    dsimp only at h
    calc yA = x - (x - yA) := by ring
      _ = x - (x - yB) := by rw [h]
      _ = yB := by ring
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul]

/-- Ordered triples of pairwise distinct elements drawn from `A ⊆ ZMod 29`. -/
def orderedTriples (A : Finset (ZMod 29)) : Finset ((ZMod 29 × ZMod 29) × ZMod 29) :=
  A.biUnion (fun a => (A.erase a).biUnion (fun b =>
    ((A.erase a).erase b).image (fun c => ((a, b), c))))

theorem mem_orderedTriples (A : Finset (ZMod 29)) (t : (ZMod 29 × ZMod 29) × ZMod 29) :
    t ∈ orderedTriples A ↔
      t.1.1 ∈ A ∧ t.1.2 ∈ A ∧ t.2 ∈ A ∧ t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 := by
  rcases t with ⟨⟨u, v⟩, w⟩
  simp only [orderedTriples, mem_biUnion, mem_erase, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hba, hb⟩, c, ⟨hcb, hca, hc⟩, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨ha, hb, hc, Ne.symm hba, Ne.symm hca, Ne.symm hcb⟩
  · rintro ⟨hu, hv, hw, huv, huw, hvw⟩
    exact ⟨u, hu, v, ⟨Ne.symm huv, hv⟩, w, ⟨Ne.symm hvw, Ne.symm huw, hw⟩, ⟨rfl, rfl⟩, rfl⟩

theorem card_orderedTriples (A : Finset (ZMod 29)) :
    (orderedTriples A).card = A.card * (A.card - 1) * (A.card - 2) := by
  unfold orderedTriples
  have hdisj_outer : (A : Set (ZMod 29)).PairwiseDisjoint
      (fun a => (A.erase a).biUnion (fun b =>
        ((A.erase a).erase b).image (fun c => ((a, b), c)))) := by
    intro aA _ aB _ hne
    change Disjoint _ _; rw [disjoint_left]
    intro t htA htB
    simp only [mem_biUnion, mem_image] at htA htB
    rcases htA with ⟨_, _, _, _, haA⟩
    rcases htB with ⟨_, _, _, _, haB⟩
    have hfst : t.1.1 = aA := by rw [← haA]
    have hfst' : t.1.1 = aB := by rw [← haB]
    exact hne (hfst.symm.trans hfst')
  rw [card_biUnion hdisj_outer]
  have houter : ∀ a ∈ A,
      ((A.erase a).biUnion (fun b =>
        ((A.erase a).erase b).image (fun c => ((a, b), c)))).card =
        (A.card - 1) * (A.card - 2) := by
    intro a ha
    have hdisj_inner : ((A.erase a : Finset (ZMod 29)) : Set (ZMod 29)).PairwiseDisjoint
        (fun b => ((A.erase a).erase b).image (fun c => ((a, b), c))) := by
      intro bA _ bB _ hne
      change Disjoint _ _; rw [disjoint_left]
      intro t htA htB
      simp only [mem_image] at htA htB
      rcases htA with ⟨_, _, hbA⟩
      rcases htB with ⟨_, _, hbB⟩
      have hsnd : t.1.2 = bA := by rw [← hbA]
      have hsnd' : t.1.2 = bB := by rw [← hbB]
      exact hne (hsnd.symm.trans hsnd')
    rw [card_biUnion hdisj_inner]
    have hinner : ∀ b ∈ A.erase a,
        (((A.erase a).erase b).image (fun c => ((a, b), c))).card = A.card - 2 := by
      intro b hb
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        card_erase_of_mem hb, card_erase_of_mem ha]
      omega
    rw [sum_congr rfl hinner, sum_const, card_erase_of_mem ha, smul_eq_mul]
  rw [sum_congr rfl houter, sum_const, smul_eq_mul, Nat.mul_assoc]

/-- Under `ThreeByThreeFree (circulantMatrix 29 T)`, the ordered triple sets of `shiftInter T r`
are pairwise disjoint across `r ∈ nonzeroResiduesTwentyNine`. -/
theorem sum_falling_three_shiftInter_le {T : Finset (ZMod 29)}
    (hfree : ThreeByThreeFree (circulantMatrix 29 T)) :
    (∑ r ∈ nonzeroResiduesTwentyNine,
      (shiftInter T r).card * ((shiftInter T r).card - 1) * ((shiftInter T r).card - 2)) ≤
      T.card * (T.card - 1) * (T.card - 2) := by
  have hdisj : (nonzeroResiduesTwentyNine : Set (ZMod 29)).PairwiseDisjoint
      (fun r => orderedTriples (shiftInter T r)) := by
    intro rA hrA rB hrB hrne
    change Disjoint _ _; rw [disjoint_left]
    intro t htA htB
    rcases t with ⟨⟨cA, cB⟩, cC⟩
    rw [mem_orderedTriples] at htA htB
    simp only [nonzeroResiduesTwentyNine, mem_coe, mem_erase, mem_univ, and_true] at hrA hrB
    simp only [shiftInter, mem_filter] at htA htB
    apply not_threeByThreeFree_of_residues 0 rA rB cA cB cC
      (Ne.symm hrA) (Ne.symm hrB) hrne htA.2.2.2.1 htA.2.2.2.2.1 htA.2.2.2.2.2
    · intro r hr c hc
      simp only [mem_insert, mem_singleton] at hr hc
      rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
      · simpa using htA.1.1
      · simpa using htA.2.1.1
      · simpa using htA.2.2.1.1
      · exact htA.1.2
      · exact htA.2.1.2
      · exact htA.2.2.1.2
      · exact htB.1.2
      · exact htB.2.1.2
      · exact htB.2.2.1.2
    · exact hfree
  have hsub : nonzeroResiduesTwentyNine.biUnion (fun r => orderedTriples (shiftInter T r)) ⊆
      orderedTriples T := by
    intro t ht
    rw [mem_biUnion] at ht
    rcases ht with ⟨r, _, htr⟩
    rw [mem_orderedTriples] at htr ⊢
    simp only [shiftInter, mem_filter] at htr
    exact ⟨htr.1.1, htr.2.1.1, htr.2.2.1.1, htr.2.2.2⟩
  have hle := card_le_card hsub
  rw [card_biUnion hdisj, card_orderedTriples] at hle
  simpa only [card_orderedTriples] using hle

/-- Division-free discrete cubic secant inequality `36 d ≤ d(d - 1)(d - 2) + 120`, tangent at
`d = 4` and `d = 5`. -/
theorem cubic_secant_nat_bound (d : ℕ) : 36 * d ≤ d * (d - 1) * (d - 2) + 120 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 => omega
  | k + 5 =>
      have hid : (k + 5) * (k + 4) * (k + 3) + 120 =
          36 * (k + 5) + (k * k * k + 12 * k * k + 11 * k) := by ring
      change 36 * (k + 5) ≤ (k + 5) * (k + 4) * (k + 3) + 120
      omega

/-- **Unconditional Degree-Twelve Circulant Obstruction for `z(29; 3)`**:
every `K_{3,3}`-free circulant `29 × 29` matrix—even asymmetric—has degree `|S| ≤ 11`. -/
theorem circulant_twentyNine_threeByThreeFree_degree_le_eleven {S : Finset (ZMod 29)}
    (hfree : ThreeByThreeFree (circulantMatrix 29 S)) : S.card ≤ 11 := by
  by_contra hgt
  have hge : 12 ≤ S.card := by omega
  rcases exists_subset_card_eq hge with ⟨T, hTS, hTcard⟩
  have hfreeT := threeByThreeFree_circulant_mono hTS hfree
  have hsum1 := sum_shiftInter_card_twentyNine T
  have hsum3 := sum_falling_three_shiftInter_le hfreeT
  have hsec : (∑ r ∈ nonzeroResiduesTwentyNine, 36 * (shiftInter T r).card) ≤
      ∑ r ∈ nonzeroResiduesTwentyNine,
        ((shiftInter T r).card * ((shiftInter T r).card - 1) * ((shiftInter T r).card - 2) + 120) :=
    sum_le_sum (fun r _ => cubic_secant_nat_bound _)
  rw [← mul_sum, hsum1, sum_add_distrib, sum_const, smul_eq_mul] at hsec
  have hcard28 : nonzeroResiduesTwentyNine.card = 28 := by decide
  rw [hTcard] at hsec hsum3
  rw [hcard28] at hsec
  omega

/-- Every `K_{3,3}`-free circulant `29 × 29` binary matrix has total weight at most `319`
(refuting all circulant candidates of weight `≥ 320`). -/
theorem circulant_twentyNine_threeByThreeFree_weight_le {S : Finset (ZMod 29)}
    (hfree : ThreeByThreeFree (circulantMatrix 29 S)) :
    totalOnes (circulantMatrix 29 S) ≤ 319 := by
  have hdeg := circulant_twentyNine_threeByThreeFree_degree_le_eleven hfree
  rw [totalOnes_circulantMatrix]
  omega

/-! ## Reflection-Symmetric and Hankel Circulant Obstruction (`|S| ≤ 10`, Weight `≤ 290`) -/

/-- A cyclic connection set `S ⊆ ZMod n` is reflection-invariant if there exists a center `c`
such that `x ∈ S → c - x ∈ S` (covering both negation-invariant transpose-symmetric circulants
with `c = 0` and general Hankel circulants). -/
def IsReflectionInvariant {n : ℕ} (S : Finset (ZMod n)) : Prop :=
  ∃ center : ZMod n, ∀ x ∈ S, center - x ∈ S

/-- Every transpose-symmetric circulant matrix (`Mᵀ = M`) has a reflection-invariant connection
set (with `center = 0`, i.e., `S = -S`). -/
theorem isReflectionInvariant_of_transpose_eq {n : ℕ} [NeZero n] {S : Finset (ZMod n)}
    (hsym : transposeMatrix (circulantMatrix n S) = circulantMatrix n S) :
    IsReflectionInvariant S := by
  refine ⟨0, fun x hx => ?_⟩
  let r : Fin n := (finEquivZMod n).symm 0
  let c : Fin n := (finEquivZMod n).symm x
  have hrc : circulantMatrix n S r c = true := by
    simp only [circulantMatrix, r, c, decide_eq_true_eq]
    have h0 : (((finEquivZMod n).symm 0).1 : ZMod n) = 0 :=
      Equiv.apply_symm_apply (finEquivZMod n) 0
    have hx' : (((finEquivZMod n).symm x).1 : ZMod n) = x :=
      Equiv.apply_symm_apply (finEquivZMod n) x
    rw [hx', h0, sub_zero]
    exact hx
  have hcr : circulantMatrix n S c r = true := by
    have htr : transposeMatrix (circulantMatrix n S) r c = circulantMatrix n S r c :=
      congrFun (congrFun hsym r) c
    exact htr.trans hrc
  simp only [circulantMatrix, r, c, decide_eq_true_eq] at hcr
  have h0 : (((finEquivZMod n).symm 0).1 : ZMod n) = 0 :=
    Equiv.apply_symm_apply (finEquivZMod n) 0
  have hx' : (((finEquivZMod n).symm x).1 : ZMod n) = x :=
    Equiv.apply_symm_apply (finEquivZMod n) x
  rw [h0, hx'] at hcr
  exact hcr

theorem threeByThreeFree_circulant_translate (S : Finset (ZMod 29)) (t : ZMod 29)
    (hfree : ThreeByThreeFree (circulantMatrix 29 S)) :
    ThreeByThreeFree (circulantMatrix 29 (S.image (fun x => x - t))) := by
  intro ⟨R, C, hR, hC, hall⟩
  apply hfree
  let φ : Fin 29 → Fin 29 := fun c => (finEquivZMod 29).symm ((finEquivZMod 29) c + t)
  have hφ_inj : Function.Injective φ := by
    intro cA cB h
    have h' := congrArg (finEquivZMod 29) h
    simp only [φ, Equiv.apply_symm_apply] at h'
    exact (finEquivZMod 29).injective (add_right_cancel h')
  refine ⟨R, C.image φ, hR, by rw [card_image_of_injective _ hφ_inj, hC], ?_⟩
  intro r hr c' hc'
  rcases mem_image.mp hc' with ⟨c, hc, rfl⟩
  have hmem := hall r hr c hc
  simp only [circulantMatrix, decide_eq_true_eq, mem_image] at hmem ⊢
  rcases hmem with ⟨x, hxS, hxt⟩
  have hφc : ((φ c).1 : ZMod 29) = (c.1 : ZMod 29) + t :=
    Equiv.apply_symm_apply (finEquivZMod 29) ((c.1 : ZMod 29) + t)
  have heq : ((φ c).1 : ZMod 29) - (r.1 : ZMod 29) = x := by
    rw [hφc]
    calc ((c.1 : ZMod 29) + t) - (r.1 : ZMod 29)
        = ((c.1 : ZMod 29) - (r.1 : ZMod 29)) + t := by ring
      _ = (x - t) + t := by rw [← hxt]
      _ = x := by ring
  rw [heq]
  exact hxS

theorem threeByThreeFree_circulant_scale (S : Finset (ZMod 29)) {u v : ZMod 29}
    (huv : u * v = 1) (hfree : ThreeByThreeFree (circulantMatrix 29 S)) :
    ThreeByThreeFree (circulantMatrix 29 (S.image (fun x => v * x))) := by
  intro ⟨R, C, hR, hC, hall⟩
  apply hfree
  let ψ : Fin 29 → Fin 29 := fun i => (finEquivZMod 29).symm (u * (finEquivZMod 29) i)
  have hψ_inj : Function.Injective ψ := by
    intro iA iB h
    have h' := congrArg (finEquivZMod 29) h
    simp only [ψ, Equiv.apply_symm_apply] at h'
    apply (finEquivZMod 29).injective
    calc finEquivZMod 29 iA = (v * u) * finEquivZMod 29 iA := by rw [mul_comm v u, huv, one_mul]
      _ = v * (u * finEquivZMod 29 iA) := by ring
      _ = v * (u * finEquivZMod 29 iB) := by rw [h']
      _ = (v * u) * finEquivZMod 29 iB := by ring
      _ = finEquivZMod 29 iB := by rw [mul_comm v u, huv, one_mul]
  refine ⟨R.image ψ, C.image ψ,
    by rw [card_image_of_injective _ hψ_inj, hR],
    by rw [card_image_of_injective _ hψ_inj, hC], ?_⟩
  intro r' hr' c' hc'
  rcases mem_image.mp hr' with ⟨r, hr, rfl⟩
  rcases mem_image.mp hc' with ⟨c, hc, rfl⟩
  have hmem := hall r hr c hc
  simp only [circulantMatrix, decide_eq_true_eq, mem_image] at hmem ⊢
  rcases hmem with ⟨x, hxS, hvx⟩
  have hψr : ((ψ r).1 : ZMod 29) = u * (r.1 : ZMod 29) :=
    Equiv.apply_symm_apply (finEquivZMod 29) (u * (r.1 : ZMod 29))
  have hψc : ((ψ c).1 : ZMod 29) = u * (c.1 : ZMod 29) :=
    Equiv.apply_symm_apply (finEquivZMod 29) (u * (c.1 : ZMod 29))
  have heq : ((ψ c).1 : ZMod 29) - ((ψ r).1 : ZMod 29) = x := by
    rw [hψc, hψr]
    calc u * (c.1 : ZMod 29) - u * (r.1 : ZMod 29)
        = u * ((c.1 : ZMod 29) - (r.1 : ZMod 29)) := by ring
      _ = u * (v * x) := by rw [← hvx]
      _ = (u * v) * x := by ring
      _ = x := by rw [huv, one_mul]
  rw [heq]
  exact hxS

/-- Positive half `{1, ..., 14}` of `ZMod 29 \ {0}`. -/
def posHalfTwentyNine : Finset (ZMod 29) :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14}

theorem zero_mem_of_neg_invariant_eleven {S : Finset (ZMod 29)}
    (hneg : ∀ x ∈ S, -x ∈ S) (hcard : S.card = 11) : (0 : ZMod 29) ∈ S := by
  by_contra hnot
  let P : Finset (ZMod 29) := S ∩ posHalfTwentyNine
  let N : Finset (ZMod 29) := P.image (fun x => -x)
  have hpart : ∀ x : ZMod 29, x = 0 ∨ x ∈ posHalfTwentyNine ∨ (-x) ∈ posHalfTwentyNine := by
    decide
  have hdisj_half : Disjoint posHalfTwentyNine (posHalfTwentyNine.image (fun x => -x)) := by
    decide
  have hdisj : Disjoint P N :=
    Disjoint.mono inter_subset_right (image_subset_image inter_subset_right) hdisj_half
  have hunion : S = P ∪ N := by
    ext x
    simp only [P, N, mem_union, mem_inter, mem_image]
    constructor
    · intro hx
      rcases hpart x with rfl | hpos | hneg_pos
      · exact False.elim (hnot hx)
      · exact Or.inl ⟨hx, hpos⟩
      · exact Or.inr ⟨-x, ⟨hneg x hx, hneg_pos⟩, neg_neg x⟩
    · rintro (⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
      · exact hx
      · exact hneg y hy
  have hNcard : N.card = P.card := card_image_of_injective _ neg_injective
  have hScard : S.card = P.card + P.card := by
    rw [hunion, card_union_of_disjoint hdisj, hNcard]
  omega

/-- The `13` positive core indices `[2, ..., 14]` parameterizing normalized symmetric `11`-sets
in `ZMod 29` containing `{0, 1, -1}`. -/
def maskIndicesTwentyNine : List (ZMod 29) :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

def maskOfSymSet (S : Finset (ZMod 29)) : List Bool :=
  maskIndicesTwentyNine.map (fun z => decide (z ∈ S))

def listGetZModTwentyNine : List (ZMod 29) → ℕ → ZMod 29
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => listGetZModTwentyNine as k

theorem rowTrueCount_map_mem :
    ∀ (l : List (ZMod 29)), l.Nodup →
      ∀ (S : Finset (ZMod 29)),
        rowTrueCount (l.map (fun z => decide (z ∈ S))) = (S ∩ l.toFinset).card
  | [], _, _ => by simp [rowTrueCount]
  | z :: zs, hnd, S => by
      rw [List.nodup_cons] at hnd
      have ih := rowTrueCount_map_mem zs hnd.2 S
      simp only [List.map_cons, List.toFinset_cons]
      by_cases hz : z ∈ S
      · have hnot : z ∉ S ∩ zs.toFinset := by
          simp [List.mem_toFinset, hnd.1]
        have hins : S ∩ insert z zs.toFinset = insert z (S ∩ zs.toFinset) := by
          ext x
          simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hxS, hxz⟩ => hxz.elim (fun h => Or.inl h) (fun h => Or.inr ⟨hxS, h⟩),
            fun h => h.elim (fun h => ⟨h ▸ hz, Or.inl h⟩) (fun ⟨hxS, hxz⟩ => ⟨hxS, Or.inr hxz⟩)⟩
        simp only [hz, decide_true, rowTrueCount, ih, hins, card_insert_of_notMem hnot]; omega
      · have hins : S ∩ insert z zs.toFinset = S ∩ zs.toFinset := by
          ext x
          simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hxS, hxz⟩ => ⟨hxS, hxz.resolve_left (fun h => hz (h ▸ hxS))⟩,
            fun ⟨hxS, hxz⟩ => ⟨hxS, Or.inr hxz⟩⟩
        simp only [hz, decide_false, rowTrueCount, ih, hins]

theorem rowTrueCount_maskOfSymSet_eq_four {S : Finset (ZMod 29)}
    (hzero : (0 : ZMod 29) ∈ S) (hone : (1 : ZMod 29) ∈ S)
    (hneg : ∀ x ∈ S, -x ∈ S) (hcard : S.card = 11) :
    rowTrueCount (maskOfSymSet S) = 4 := by
  unfold maskOfSymSet
  rw [rowTrueCount_map_mem maskIndicesTwentyNine (by decide : maskIndicesTwentyNine.Nodup) S]
  let Cpos : Finset (ZMod 29) := maskIndicesTwentyNine.toFinset
  let Q : Finset (ZMod 29) := S ∩ Cpos
  let Qneg : Finset (ZMod 29) := Q.image (fun x => -x)
  have huniv : ∀ x : ZMod 29, x = 0 ∨ x = 1 ∨ x = -1 ∨ x ∈ Cpos ∨ (-x) ∈ Cpos := by decide
  have hdisj_core : Disjoint Cpos (Cpos.image (fun x => -x)) := by decide
  have hdisj : Disjoint Q Qneg :=
    Disjoint.mono inter_subset_right (image_subset_image inter_subset_right) hdisj_core
  have hdecomp : S = insert 0 (insert 1 (insert (-1) (Q ∪ Qneg))) := by
    ext x
    simp only [Q, Qneg, mem_insert, mem_union, mem_inter, mem_image]
    constructor
    · intro hx
      rcases huniv x with rfl | rfl | rfl | hc | hnc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hc⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨-x, ⟨hneg x hx, hnc⟩, neg_neg x⟩)))
    · rintro (rfl | rfl | rfl | ⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
      · exact hzero
      · exact hone
      · exact hneg 1 hone
      · exact hx
      · exact hneg y hy
  have hm_out : (-1 : ZMod 29) ∉ Q ∪ Qneg := by
    have hcore : (-1 : ZMod 29) ∉ Cpos ∧ (-1 : ZMod 29) ∉ Cpos.image (fun x => -x) := by decide
    intro hm
    rcases mem_union.mp hm with hQ | hQn
    · exact hcore.1 (mem_inter.mp hQ).2
    · exact hcore.2 (image_subset_image inter_subset_right hQn)
  have ho_out : (1 : ZMod 29) ∉ insert (-1) (Q ∪ Qneg) := by
    have hcore : (1 : ZMod 29) ≠ -1 ∧ (1 : ZMod 29) ∉ Cpos ∧
        (1 : ZMod 29) ∉ Cpos.image (fun x => -x) := by decide
    intro hm
    rcases mem_insert.mp hm with heq | hu
    · exact hcore.1 heq
    · rcases mem_union.mp hu with hQ | hQn
      · exact hcore.2.1 (mem_inter.mp hQ).2
      · exact hcore.2.2 (image_subset_image inter_subset_right hQn)
  have hz_out : (0 : ZMod 29) ∉ insert 1 (insert (-1) (Q ∪ Qneg)) := by
    have hcore : (0 : ZMod 29) ≠ 1 ∧ (0 : ZMod 29) ≠ -1 ∧ (0 : ZMod 29) ∉ Cpos ∧
        (0 : ZMod 29) ∉ Cpos.image (fun x => -x) := by decide
    intro hm
    rcases mem_insert.mp hm with heq | hm'
    · exact hcore.1 heq
    · rcases mem_insert.mp hm' with heq' | hu
      · exact hcore.2.1 heq'
      · rcases mem_union.mp hu with hQ | hQn
        · exact hcore.2.2.1 (mem_inter.mp hQ).2
        · exact hcore.2.2.2 (image_subset_image inter_subset_right hQn)
  have hQneg_card : Qneg.card = Q.card := card_image_of_injective _ neg_injective
  have hScard : S.card = 3 + (Q.card + Q.card) := by
    rw [hdecomp, card_insert_of_notMem hz_out, card_insert_of_notMem ho_out,
      card_insert_of_notMem hm_out, card_union_of_disjoint hdisj, hQneg_card]
    omega
  change Q.card = 4
  omega

def diffModTwentyNine (c r : ℕ) : ℕ :=
  (c + 29 - r) % 29

def symMaskMem (mask : List Bool) (d : ℕ) : Bool :=
  if d == 0 || d == 1 || d == 28 then true
  else if d ≤ 14 then listGetBool mask (d - 2)
  else listGetBool mask (27 - d)

def tupleHitsMask (mask : List Bool) (w : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let rA := w.1
  let rB := w.2.1
  let cA := w.2.2.1
  let cB := w.2.2.2.1
  let cC := w.2.2.2.2
  decide (0 < rA ∧ rA < rB ∧ rB < 29 ∧ cA < cB ∧ cB < cC ∧ cC < 29) &&
  symMaskMem mask (diffModTwentyNine cA 0) &&
  symMaskMem mask (diffModTwentyNine cB 0) &&
  symMaskMem mask (diffModTwentyNine cC 0) &&
  symMaskMem mask (diffModTwentyNine cA rA) &&
  symMaskMem mask (diffModTwentyNine cB rA) &&
  symMaskMem mask (diffModTwentyNine cC rA) &&
  symMaskMem mask (diffModTwentyNine cA rB) &&
  symMaskMem mask (diffModTwentyNine cB rB) &&
  symMaskMem mask (diffModTwentyNine cC rB)

/-- Explicit `26`-element hitting family of `3 × 3` submatrix coordinates `(rA, rB, cA, cB, cC)`
(representing rows `{0, rA, rB}` and columns `{cA, cB, cC}`) covering all `C(13, 4) = 715`
normalized reflection-symmetric `11`-element subsets of `ZMod 29`. -/
def symmetricWitnessTuplesTwentyNine : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1, 2, 0, 1, 2),
  (1, 15, 0, 1, 15),
  (1, 4, 0, 1, 4),
  (1, 6, 0, 1, 6),
  (1, 8, 0, 1, 8),
  (1, 10, 0, 1, 10),
  (1, 12, 0, 1, 12),
  (3, 16, 0, 3, 16),
  (1, 5, 0, 1, 5),
  (1, 7, 0, 1, 7),
  (8, 16, 0, 8, 16),
  (9, 18, 0, 9, 18),
  (1, 11, 0, 1, 11),
  (5, 17, 0, 5, 17),
  (6, 12, 0, 6, 12),
  (2, 4, 1, 3, 5),
  (4, 8, 0, 4, 8),
  (1, 13, 0, 1, 13),
  (3, 6, 0, 3, 6),
  (7, 17, 1, 13, 23),
  (3, 12, 16, 25, 28),
  (2, 8, 1, 7, 24),
  (4, 9, 1, 12, 21),
  (3, 8, 4, 7, 25),
  (2, 6, 3, 9, 28),
  (3, 10, 0, 3, 10)
]

def checkMaskWithWitnesses (mask : List Bool) : Bool :=
  symmetricWitnessTuplesTwentyNine.any (tupleHitsMask mask)

def allFixedWeightMasks : ℕ → ℕ → (List Bool → Bool) → Bool
  | 0, 0, k => k []
  | 0, _ + 1, _ => true
  | rem + 1, 0, k => allFixedWeightMasks rem 0 (fun tl => k (false :: tl))
  | rem + 1, need + 1, k =>
      allFixedWeightMasks rem (need + 1) (fun tl => k (false :: tl)) &&
      allFixedWeightMasks rem need (fun tl => k (true :: tl))

theorem allFixedWeightMasks_twentyNine_cert :
    allFixedWeightMasks 13 4 checkMaskWithWitnesses = true := rfl

theorem allFixedWeightMasks_sound :
    ∀ (rem need : ℕ) (k : List Bool → Bool),
      allFixedWeightMasks rem need k = true →
      ∀ (mask : List Bool), mask.length = rem → rowTrueCount mask = need →
        k mask = true
  | 0, 0, _, h, [], _, _ => h
  | 0, 0, _, _, _ :: _, hlen, _ => by simp at hlen
  | 0, _ + 1, _, _, [], _, hwt => by simp [rowTrueCount] at hwt
  | 0, _ + 1, _, _, _ :: _, hlen, _ => by simp at hlen
  | _ + 1, 0, _, _, [], hlen, _ => by simp at hlen
  | rem + 1, 0, k, h, false :: tl, hlen, hwt =>
      allFixedWeightMasks_sound rem 0 (fun s => k (false :: s)) h tl
        (Nat.succ.inj hlen) hwt
  | _ + 1, 0, _, _, true :: _, _, hwt => by simp [rowTrueCount] at hwt
  | _ + 1, _ + 1, _, _, [], hlen, _ => by simp at hlen
  | rem + 1, need + 1, k, h, false :: tl, hlen, hwt => by
      simp only [allFixedWeightMasks, Bool.and_eq_true] at h
      exact allFixedWeightMasks_sound rem (need + 1) (fun s => k (false :: s)) h.1 tl
        (Nat.succ.inj hlen) hwt
  | rem + 1, need + 1, k, h, true :: tl, hlen, hwt => by
      simp only [allFixedWeightMasks, Bool.and_eq_true] at h
      simp only [rowTrueCount] at hwt
      exact allFixedWeightMasks_sound rem need (fun s => k (true :: s)) h.2 tl
        (Nat.succ.inj hlen) (by omega)

theorem listGetBool_map_zmod_true (f : ZMod 29 → Bool) :
    ∀ (l : List (ZMod 29)) (k : ℕ),
      k < l.length → listGetBool (l.map f) k = true → f (listGetZModTwentyNine l k) = true
  | [], _, hk, _ => by simp at hk
  | _ :: _, 0, _, h => h
  | _ :: as, k + 1, hk, h =>
      listGetBool_map_zmod_true f as k (Nat.lt_of_succ_lt_succ hk) h

theorem symMaskMem_sound {S : Finset (ZMod 29)}
    (hzero : (0 : ZMod 29) ∈ S) (hone : (1 : ZMod 29) ∈ S)
    (hneg : ∀ x ∈ S, -x ∈ S) {d : ℕ} (hd : d < 29)
    (hmem : symMaskMem (maskOfSymSet S) d = true) :
    (d : ZMod 29) ∈ S := by
  unfold symMaskMem at hmem
  by_cases hspecial : (d == 0 || d == 1 || d == 28) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at hspecial
    rcases hspecial with (rfl | rfl) | rfl
    · simpa using hzero
    · simpa using hone
    · have h28 : ((28 : ℕ) : ZMod 29) = -1 := by decide
      rw [h28]
      exact hneg 1 hone
  · simp only [hspecial] at hmem
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hspecial
    by_cases hle : d ≤ 14
    · simp only [hle, ↓reduceIte] at hmem
      have hk : d - 2 < maskIndicesTwentyNine.length := by
        have hlen : maskIndicesTwentyNine.length = 13 := rfl
        omega
      have hf := listGetBool_map_zmod_true (fun z => decide (z ∈ S))
        maskIndicesTwentyNine (d - 2) hk hmem
      simp only [decide_eq_true_eq] at hf
      have hidx : ∀ m ∈ Icc 2 14,
          listGetZModTwentyNine maskIndicesTwentyNine (m - 2) = (m : ZMod 29) := by decide
      have hd_icc : d ∈ Icc 2 14 := mem_Icc.mpr ⟨by omega, hle⟩
      rw [hidx d hd_icc] at hf
      exact hf
    · simp only [hle, ↓reduceIte] at hmem
      have hk : 27 - d < maskIndicesTwentyNine.length := by
        have hlen : maskIndicesTwentyNine.length = 13 := rfl
        omega
      have hf := listGetBool_map_zmod_true (fun z => decide (z ∈ S))
        maskIndicesTwentyNine (27 - d) hk hmem
      simp only [decide_eq_true_eq] at hf
      have hidx : ∀ m ∈ Icc 15 27,
          listGetZModTwentyNine maskIndicesTwentyNine (27 - m) = -(m : ZMod 29) := by decide
      have hd_icc : d ∈ Icc 15 27 := mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hidx d hd_icc] at hf
      have hneg_neg := hneg (-(d : ZMod 29)) hf
      simpa using hneg_neg

theorem tupleHitsMask_sound {S : Finset (ZMod 29)}
    (hzero : (0 : ZMod 29) ∈ S) (hone : (1 : ZMod 29) ∈ S)
    (hneg : ∀ x ∈ S, -x ∈ S) {w : ℕ × ℕ × ℕ × ℕ × ℕ}
    (hhit : tupleHitsMask (maskOfSymSet S) w = true) :
    ¬ThreeByThreeFree (circulantMatrix 29 S) := by
  rcases w with ⟨rA, rB, cA, cB, cC⟩
  unfold tupleHitsMask at hhit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit
  rcases hhit with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbds, hZA⟩, hZB⟩, hZC⟩, hAA⟩, hAB⟩, hAC⟩, hBA⟩, hBB⟩, hBC⟩
  rcases hbds with ⟨hrA0, hrAB, hrB29, hcAB, hcBC, hcC29⟩
  have hcast_ne : ∀ {x y : ℕ}, x < y → y < 29 → (x : ZMod 29) ≠ (y : ZMod 29) := by
    intro x y hxy hy h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (Nat.lt_trans hxy hy), ZMod.val_natCast_of_lt hy] at hv
    omega
  have hdiff_eq : ∀ c ∈ range 29, ∀ r ∈ range 29,
      ((diffModTwentyNine c r : ℕ) : ZMod 29) = (c : ZMod 29) - (r : ZMod 29) := by decide
  have hmem_pair : ∀ {c r : ℕ}, c < 29 → r < 29 →
      symMaskMem (maskOfSymSet S) (diffModTwentyNine c r) = true →
      (c : ZMod 29) - (r : ZMod 29) ∈ S := by
    intro c r hc hr hm
    have hd_lt : diffModTwentyNine c r < 29 := Nat.mod_lt _ (by decide)
    have hS := symMaskMem_sound hzero hone hneg hd_lt hm
    rw [hdiff_eq c (mem_range.mpr hc) r (mem_range.mpr hr)] at hS
    exact hS
  apply not_threeByThreeFree_of_residues
    (0 : ZMod 29) (rA : ZMod 29) (rB : ZMod 29)
    (cA : ZMod 29) (cB : ZMod 29) (cC : ZMod 29)
    (by simpa using hcast_ne hrA0 (Nat.lt_trans hrAB hrB29))
    (by simpa using hcast_ne (Nat.lt_trans hrA0 hrAB) hrB29)
    (hcast_ne hrAB hrB29)
    (hcast_ne hcAB (Nat.lt_trans hcBC hcC29))
    (hcast_ne (Nat.lt_trans hcAB hcBC) hcC29)
    (hcast_ne hcBC hcC29)
  intro r hr c hc
  simp only [mem_insert, mem_singleton] at hr hc
  have hcA29 : cA < 29 := Nat.lt_trans (Nat.lt_trans hcAB hcBC) hcC29
  have hcB29 : cB < 29 := Nat.lt_trans hcBC hcC29
  have hrA29 : rA < 29 := Nat.lt_trans hrAB hrB29
  rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
  · simpa using hmem_pair hcA29 (by decide) hZA
  · simpa using hmem_pair hcB29 (by decide) hZB
  · simpa using hmem_pair hcC29 (by decide) hZC
  · exact hmem_pair hcA29 hrA29 hAA
  · exact hmem_pair hcB29 hrA29 hAB
  · exact hmem_pair hcC29 hrA29 hAC
  · exact hmem_pair hcA29 hrB29 hBA
  · exact hmem_pair hcB29 hrB29 hBB
  · exact hmem_pair hcC29 hrB29 hBC

/-- **Complete Reflection-Symmetric / Hankel Degree-Eleven Obstruction for `z(29; 3)`**:
every `K_{3,3}`-free circulant `29 × 29` matrix whose connection set is reflection-invariant
(`∃ c, ∀ x ∈ S, c - x ∈ S`, including all transpose-symmetric circulants `Mᵀ = M` and all
Hankel circulants) satisfies `|S| ≤ 10`. -/
theorem reflectionSymmetric_circulant_twentyNine_degree_le_ten {S : Finset (ZMod 29)}
    (hrefl : IsReflectionInvariant S)
    (hfree : ThreeByThreeFree (circulantMatrix 29 S)) : S.card ≤ 10 := by
  have hle11 := circulant_twentyNine_threeByThreeFree_degree_le_eleven hfree
  by_contra hgt
  have hcard : S.card = 11 := by omega
  rcases hrefl with ⟨center, hcenter⟩
  let shift : ZMod 29 := (15 : ZMod 29) * center
  have hshift_two : shift + shift = center := by
    dsimp [shift]
    calc (15 : ZMod 29) * center + (15 : ZMod 29) * center
        = ((15 + 15 : ZMod 29)) * center := by ring
      _ = 1 * center := by rw [(by decide : (15 + 15 : ZMod 29) = 1)]
      _ = center := one_mul center
  let Scen : Finset (ZMod 29) := S.image (fun x => x - shift)
  have hScen_card : Scen.card = 11 := by
    dsimp [Scen]
    rw [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hcard]
  have hScen_neg : ∀ y ∈ Scen, -y ∈ Scen := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, hxS, rfl⟩
    refine mem_image.mpr ⟨center - x, hcenter x hxS, ?_⟩
    rw [← hshift_two]
    ring
  have hScen_free : ThreeByThreeFree (circulantMatrix 29 Scen) :=
    threeByThreeFree_circulant_translate S shift hfree
  have hzero_cen : (0 : ZMod 29) ∈ Scen :=
    zero_mem_of_neg_invariant_eleven hScen_neg hScen_card
  have hnonempty : (Scen.erase 0).Nonempty := by
    rw [← card_pos, card_erase_of_mem hzero_cen, hScen_card]
    omega
  rcases hnonempty with ⟨u, hu_mem⟩
  rcases mem_erase.mp hu_mem with ⟨hu_ne, hu_Scen⟩
  have hinv_all : ∀ z : ZMod 29, z ≠ 0 → ∃ v : ZMod 29, z * v = 1 := by decide
  rcases hinv_all u hu_ne with ⟨v, huv⟩
  let Snorm : Finset (ZMod 29) := Scen.image (fun x => v * x)
  have hv_inj : Function.Injective (fun x : ZMod 29 => v * x) := by
    intro xA xB h
    dsimp only at h
    calc xA = (u * v) * xA := by rw [huv, one_mul]
      _ = u * (v * xA) := by ring
      _ = u * (v * xB) := by rw [h]
      _ = (u * v) * xB := by ring
      _ = xB := by rw [huv, one_mul]
  have hSnorm_card : Snorm.card = 11 := by
    dsimp [Snorm]
    rw [card_image_of_injective _ hv_inj, hScen_card]
  have hSnorm_zero : (0 : ZMod 29) ∈ Snorm :=
    mem_image.mpr ⟨0, hzero_cen, mul_zero v⟩
  have hSnorm_one : (1 : ZMod 29) ∈ Snorm :=
    mem_image.mpr ⟨u, hu_Scen, by rw [mul_comm, huv]⟩
  have hSnorm_neg : ∀ y ∈ Snorm, -y ∈ Snorm := by
    intro y hy
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    exact mem_image.mpr ⟨-x, hScen_neg x hx, by ring⟩
  have hSnorm_free : ThreeByThreeFree (circulantMatrix 29 Snorm) :=
    threeByThreeFree_circulant_scale Scen huv hScen_free
  have hmask_len : (maskOfSymSet Snorm).length = 13 := rfl
  have hmask_wt : rowTrueCount (maskOfSymSet Snorm) = 4 :=
    rowTrueCount_maskOfSymSet_eq_four hSnorm_zero hSnorm_one hSnorm_neg hSnorm_card
  have hcheck := allFixedWeightMasks_sound 13 4 checkMaskWithWitnesses
    allFixedWeightMasks_twentyNine_cert (maskOfSymSet Snorm) hmask_len hmask_wt
  unfold checkMaskWithWitnesses at hcheck
  rcases List.any_eq_true.mp hcheck with ⟨w, _, hw_hit⟩
  exact tupleHitsMask_sound hSnorm_zero hSnorm_one hSnorm_neg hw_hit hSnorm_free

/-- Every reflection-symmetric or Hankel circulant `K_{3,3}`-free `29 × 29` matrix has total
weight at most `290` (`28` ones below the best known `29 × 29` `K_{3,3}`-free construction
of weight `318`). -/
theorem reflectionSymmetric_circulant_twentyNine_weight_le {S : Finset (ZMod 29)}
    (hrefl : IsReflectionInvariant S)
    (hfree : ThreeByThreeFree (circulantMatrix 29 S)) :
    totalOnes (circulantMatrix 29 S) ≤ 290 := by
  have hdeg := reflectionSymmetric_circulant_twentyNine_degree_le_ten hrefl hfree
  rw [totalOnes_circulantMatrix]
  omega

/-- Corollary for transpose-symmetric (`Mᵀ = M`) `K_{3,3}`-free circulant `29 × 29` matrices:
every such matrix has total weight at most `290`. -/
theorem transposeSymmetric_circulant_twentyNine_weight_le {S : Finset (ZMod 29)}
    (hsym : transposeMatrix (circulantMatrix 29 S) = circulantMatrix 29 S)
    (hfree : ThreeByThreeFree (circulantMatrix 29 S)) :
    totalOnes (circulantMatrix 29 S) ≤ 290 :=
  reflectionSymmetric_circulant_twentyNine_weight_le
    (isReflectionInvariant_of_transpose_eq hsym) hfree

end TruthMines.ZarankiewiczExtremalBounds
