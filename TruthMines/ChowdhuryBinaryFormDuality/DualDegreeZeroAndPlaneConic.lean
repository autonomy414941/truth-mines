import Mathlib.Algebra.CharP.Two
import TruthMines.ChowdhuryBinaryFormDuality.LocalBinaryFormDuality

/-!
# All-Field Dual-Degree-Zero Classification and Projective-Plane Conic Duality at Dual Degree One

Applying the characteristic-free local GRS binary-form duality and overlapping-center plane
reciprocity from `LocalBinaryFormDuality.lean`, this module establishes:

1. **Dual degree zero (`d = 0`, `m = b + e + 1`) — complete all-field classification**:
   - Over every field `F` with `(2 : F) ≠ 0` and every projective dimension `b ≥ 2`, `chowdhury v e`
     has trivial left kernel on every arc `v` (`chowdhury_dualDegreeZero_fullRowRank_of_two_ne_zero`).
   - Over every field `F` of characteristic `2` (`[CharP F 2]`) and every `b ≥ 1`, the left kernel
     of `chowdhury v e` on every arc `v` is `1`-dimensional and spanned by the nowhere-zero vector
     `C ↦ (complementMinorProd v C)⁻¹` (`chowdhury_dualDegreeZero_charTwo_leftKernel_iff`).
2. **Dual degree one (`d = 1`, `m = b + e + 2`) — sign-free local linear-form duality**:
   - Local degree-`1` quotient binary forms along `S` coincide with ambient linear forms on
     `F^{b+1}` vanishing on `{v s | s ∈ S}`, and all insertion signs square to `+1`
     (`isQuotientBinaryForm_one_iff`, `chowdhury_dualDegreeOne_leftKernel_iff_local_linearForms`).
3. **Projective plane (`b = 2`, `m = e + 4`) — symmetric bilinear & conic duality**:
   - Over any field `F`, the left kernel of `chowdhury v e` on any `(e + 4)`-arc `v` in `PG(2, F)`
     is canonically `F`-linearly isomorphic to the space of symmetric `3 × 3` matrices `M`
     satisfying `v_iᵀ M v_i = 0` for all `i` (`chowdhury_plane_dualDegreeOne_conic_linearEquiv`).
   - In characteristic `2` (`[CharP F 2]`), cross terms `2 M_{jk} x_j x_k` vanish identically in
     `xᵀ M x`, so `ArcConicMatrix v M` collapses to the `3`-dimensional space of zero-diagonal
     symmetric (alternating) `3 × 3` bilinear forms (whose quadratic polynomial `xᵀ M x ≡ 0` is the
     zero polynomial rather than a projective conic), making `ker((chowdhury v e)ᵀ)` `3`-dimensional
     (`≃ₗ[F] (Fin 3 → F)`) on *every* `(e + 4)`-arc (`chowdhury_plane_dualDegreeOne_charTwo_linearEquiv`).
   - When `(2 : F) ≠ 0` and `e = 1` (`5`-arcs in `PG(2, F)`), the left kernel is `1`-dimensional
     (`≃ₗ[F] F`) on every `5`-arc (reverse Cayley–Bacharach at `(3, 1, 5)`,
     `chowdhury_plane_fiveArc_leftKernel_linearEquiv`).
   - When `(2 : F) ≠ 0`, symmetric `3 × 3` matrices biject with `6`-coefficient homogeneous ternary
     quadratic polynomials (`evalTernaryQuadForm`), so `chowdhury v e` on a planar `(e + 4)`-arc
     admits a nonzero left-kernel vector if and only if all `e + 4` arc points lie on a genuine
     nonzero projective plane conic (`LiesOnPlaneConic v`,
     `chowdhury_plane_dualDegreeOne_nonzero_leftKernel_iff_liesOnPlaneConic`).
-/

set_option autoImplicit false

namespace TruthMines.ChowdhuryBinaryFormDuality

open Finset Matrix TruthMines.ArcMatrix

theorem forall_fin_two {P : Fin 2 → Prop} (hZero : P 0) (hOne : P 1) : ∀ i : Fin 2, P i :=
  Fin.cases hZero (Fin.cases hOne fun i => i.elim0)

theorem forall_fin_three {P : Fin 3 → Prop} (hZero : P 0) (hOne : P 1) (hTwo : P 2) :
    ∀ i : Fin 3, P i :=
  Fin.cases hZero (Fin.cases hOne (Fin.cases hTwo fun i => i.elim0))

theorem forall_fin_five {P : Fin 5 → Prop}
    (hZero : P 0) (hOne : P 1) (hTwo : P 2) (hThree : P 3) (hFour : P 4) :
    ∀ i : Fin 5, P i :=
  Fin.cases hZero (Fin.cases hOne (Fin.cases hTwo (Fin.cases hThree
    (Fin.cases hFour fun i => i.elim0))))

theorem injective_vecThree {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  refine forall_fin_three ?_ ?_ ?_
  · exact forall_fin_three (fun _ => rfl) (fun h => absurd h hab) (fun h => absurd h hac)
  · exact forall_fin_three (fun h => absurd h.symm hab) (fun _ => rfl) (fun h => absurd h hbc)
  · exact forall_fin_three (fun h => absurd h.symm hac) (fun h => absurd h.symm hbc) (fun _ => rfl)

section DualDegreeZero

/-- Every quotient frame along `S` vanishes on `{v s | s ∈ S}`. -/
theorem isQuotientFrame_vanish_mem {F : Type*} [Field F] {m b : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {S : Finset (Fin m)} (hS : S.card + 1 = b)
    {ξ η : (Fin (b + 1) → F) →ₗ[F] F} (hFrame : IsQuotientFrame v hS ξ η)
    {s : Fin m} (hs : s ∈ S) :
    ξ (v s) = 0 ∧ η (v s) = 0 := by
  have hmLe : b + 1 ≤ m := hv.1
  have hComplCard : 1 < Sᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨pLeft, hpLeft, pRight, hpRight, hpq⟩ := Finset.one_lt_card.mp hComplCard
  let Δ : F := quotientBracket v hS (v pLeft) (v pRight)
  have hΔNe : Δ ≠ 0 :=
    quotientBracket_arc_ne_zero hv hS (mem_compl.mp hpLeft) (mem_compl.mp hpRight) hpq
  have hEqP : ξ (v s) * η (v pLeft) - ξ (v pLeft) * η (v s) = 0 := by
    rw [hFrame (v s) (v pLeft), quotientBracket_mem_left v hS hs]
  have hEqQ : ξ (v s) * η (v pRight) - ξ (v pRight) * η (v s) = 0 := by
    rw [hFrame (v s) (v pRight), quotientBracket_mem_left v hS hs]
  have hDetFrame : ξ (v pLeft) * η (v pRight) - ξ (v pRight) * η (v pLeft) = Δ :=
    hFrame (v pLeft) (v pRight)
  have hξZero : ξ (v s) = 0 := by
    apply mul_left_cancel₀ hΔNe
    calc
      Δ * ξ (v s)
        = (ξ (v pLeft) * η (v pRight) - ξ (v pRight) * η (v pLeft)) * ξ (v s) := by
            rw [hDetFrame]
      _ = ξ (v pLeft) * (ξ (v s) * η (v pRight) - ξ (v pRight) * η (v s)) -
            ξ (v pRight) * (ξ (v s) * η (v pLeft) - ξ (v pLeft) * η (v s)) := by ring
      _ = Δ * 0 := by rw [hEqQ, hEqP]; ring
  have hηZero : η (v s) = 0 := by
    rw [hξZero, zero_mul, zero_sub, neg_eq_zero] at hEqP hEqQ
    apply mul_left_cancel₀ hΔNe
    calc
      Δ * η (v s)
        = (ξ (v pLeft) * η (v pRight) - ξ (v pRight) * η (v pLeft)) * η (v s) := by
            rw [hDetFrame]
      _ = η (v pRight) * (ξ (v pLeft) * η (v s)) -
            η (v pLeft) * (ξ (v pRight) * η (v s)) := by ring
      _ = Δ * 0 := by rw [hEqP, hEqQ]; ring
  exact ⟨hξZero, hηZero⟩

/-- Degree-`0` quotient binary forms are exactly constant functions on `F^{b+1}`. -/
theorem isQuotientBinaryForm_zero_iff {F : Type*} [Field F] {m b : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {S : Finset (Fin m)} (hS : S.card + 1 = b) (g : (Fin (b + 1) → F) → F) :
    IsQuotientBinaryForm v hS 0 g ↔ ∃ κ : F, ∀ w : Fin (b + 1) → F, g w = κ := by
  constructor
  · intro hg
    obtain ⟨ξ, η, hFrame⟩ := exists_isQuotientFrame hv hS
    obtain ⟨c, hc⟩ := hg hFrame
    refine ⟨c 0, fun w => ?_⟩
    rw [hc w]
    simp [evalBinaryForm]
  · rintro ⟨κ, hκ⟩ ξ η _
    refine ⟨fun _ => κ, fun w => ?_⟩
    rw [hκ w]
    simp [evalBinaryForm]

/-- **Dual-degree-zero full row rank in characteristic `≠ 2`**: for every field `F` with
`(2 : F) ≠ 0`, every projective dimension `b ≥ 2`, `m = b + e + 1`, and every arc `v`, Chowdhury's
matrix `chowdhury v e` has trivial left kernel. -/
theorem chowdhury_dualDegreeZero_fullRowRank_of_two_ne_zero {F : Type*} [Field F] {m b e : ℕ}
    (hb : 2 ≤ b) (hm : m = b + e + 1) (hTwo : (2 : F) ≠ 0)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F) :
    (chowdhury v e)ᵀ.mulVec y = 0 ↔ y = 0 := by
  constructor
  · intro hKer
    have hLocal := (chowdhury_leftKernel_iff_local_binaryForm (d := 0) (by omega) hv y).mp hKer
    ext C
    simp only [Pi.zero_apply]
    apply mul_right_cancel₀ (complementMinorProd_ne_zero (by omega) hv C)
    rw [zero_mul]
    change rescaledWeight v y C = 0
    have hNonemptyP : C.val.Nonempty := card_pos.mp (by rw [C.property]; omega)
    obtain ⟨p, hpC⟩ := hNonemptyP
    have hNonemptyQ : (C.val.erase p).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem hpC, C.property]; omega)
    obtain ⟨q, hqErase⟩ := hNonemptyQ
    have hqp : q ≠ p := (mem_erase.mp hqErase).1
    have hqC : q ∈ C.val := (mem_erase.mp hqErase).2
    let T : Finset (Fin m) := (C.val.erase p).erase q
    have hTCard : T.card + 2 = b := by
      rw [card_erase_of_mem hqErase, card_erase_of_mem hpC, C.property]
      omega
    have hpNotT : p ∉ T := fun hpT => (mem_erase.mp (mem_erase.mp hpT).2).1 rfl
    have hqNotT : q ∉ T := notMem_erase q (C.val.erase p)
    have hComplNonempty : C.valᶜ.Nonempty := by
      apply card_pos.mp
      rw [card_compl, Fintype.card_fin, C.property]
      omega
    obtain ⟨r, hrCompl⟩ := hComplNonempty
    have hrNotC : r ∉ C.val := mem_compl.mp hrCompl
    have hrNotT : r ∉ T := fun hrT => hrNotC (erase_subset p C.val (erase_subset q _ hrT))
    have hpr : p ≠ r := fun hEq => hrNotC (hEq ▸ hpC)
    have hqr : q ≠ r := fun hEq => hrNotC (hEq ▸ hqC)
    let Sp : Finset (Fin m) := insert p T
    let Sq : Finset (Fin m) := insert q T
    let Sr : Finset (Fin m) := insert r T
    have hSp : Sp.card + 1 = b := by rw [card_insert_of_notMem hpNotT]; omega
    have hSq : Sq.card + 1 = b := by rw [card_insert_of_notMem hqNotT]; omega
    have hSr : Sr.card + 1 = b := by rw [card_insert_of_notMem hrNotT]; omega
    obtain ⟨gp, ⟨hgpForm, hgpEval⟩, _⟩ := hLocal Sp hSp
    obtain ⟨gq, ⟨hgqForm, hgqEval⟩, _⟩ := hLocal Sq hSq
    obtain ⟨gr, ⟨hgrForm, hgrEval⟩, _⟩ := hLocal Sr hSr
    obtain ⟨κp, hκp⟩ := (isQuotientBinaryForm_zero_iff hv hSp gp).mp hgpForm
    obtain ⟨κq, hκq⟩ := (isQuotientBinaryForm_zero_iff hv hSq gq).mp hgqForm
    obtain ⟨κr, hκr⟩ := (isQuotientBinaryForm_zero_iff hv hSr gr).mp hgrForm
    have hqNotSp : q ∉ Sp := by simp [Sp, hqNotT, hqp]
    have hrNotSp : r ∉ Sp := by simp [Sp, hrNotT, hpr.symm]
    have hpNotSq : p ∉ Sq := by simp [Sq, hpNotT, hqp.symm]
    have hrNotSq : r ∉ Sq := by simp [Sq, hrNotT, hqr.symm]
    have hpNotSr : p ∉ Sr := by simp [Sr, hpNotT, hpr]
    have hqNotSr : q ∉ Sr := by simp [Sr, hqNotT, hqr]
    have hRecPQ := local_binaryForm_plane_reciprocity (d := 0) v y hTCard hpNotT hqNotT hqp.symm
      (hgpEval q hqNotSp) (hgqEval p hpNotSq)
    have hRecQR := local_binaryForm_plane_reciprocity (d := 0) v y hTCard hqNotT hrNotT hqr
      (hgqEval r hrNotSq) (hgrEval q hqNotSr)
    have hRecPR := local_binaryForm_plane_reciprocity (d := 0) v y hTCard hpNotT hrNotT hpr
      (hgpEval r hrNotSp) (hgrEval p hpNotSr)
    simp only [zero_add, pow_one, hκp, hκq, hκr] at hRecPQ hRecQR hRecPR
    have hTwoMul : (2 : F) * (insertSign F T p * κp) = 0 := by
      calc
        (2 : F) * (insertSign F T p * κp)
          = (insertSign F T p * κp) + (insertSign F T p * κp) := two_mul _
        _ = (-1 : F) * (insertSign F T q * κq) + (-1 : F) * (insertSign F T r * κr) :=
              congrArg₂ (· + ·) hRecPQ hRecPR
        _ = (-1 : F) * ((-1 : F) * (insertSign F T r * κr)) +
              (-1 : F) * (insertSign F T r * κr) := by
              rw [hRecQR]
        _ = 0 := by ring
    have hSignKappaZero : insertSign F T p * κp = 0 :=
      (mul_eq_zero.mp hTwoMul).resolve_left hTwo
    have hKappaPZero : κp = 0 :=
      (mul_eq_zero.mp hSignKappaZero).resolve_left (insertSign_ne_zero T p)
    have hCEq : C = ⟨insert q Sp, by rw [card_insert_of_notMem hqNotSp, hSp]⟩ := by
      apply Subtype.ext
      dsimp [Sp, T]
      rw [insert_comm q p, insert_erase hqErase, insert_erase hpC]
    rw [hCEq, hgpEval q hqNotSp, zero_add, pow_one, hκp (v q), hKappaPZero, mul_zero]
  · rintro rfl
    simp

theorem charTwo_insertSign_eq_one {m : ℕ} (F : Type*) [Field F] [CharP F 2]
    (S : Finset (Fin m)) (i : Fin m) :
    insertSign F S i = 1 := by
  unfold insertSign
  have hNegOne : (-1 : F) = 1 := CharTwo.neg_eq _
  rw [hNegOne, one_pow]

/-- **Dual-degree-zero characteristic-`2` exact `1`-dimensional left kernel**: over every field `F`
of characteristic `2` (`[CharP F 2]`), for `b ≥ 1`, `m = b + e + 1`, and every arc `v`, the left
kernel of `chowdhury v e` is `1`-dimensional and spanned by the nowhere-zero vector
`C ↦ (complementMinorProd v C)⁻¹`. -/
theorem chowdhury_dualDegreeZero_charTwo_leftKernel_iff {F : Type*} [Field F] [CharP F 2]
    {m b e : ℕ} (hb : 1 ≤ b) (hm : m = b + e + 1)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F) :
    (chowdhury v e)ᵀ.mulVec y = 0 ↔
      ∃ κ : F, ∀ C : Row m b, y C = κ * (complementMinorProd v C)⁻¹ := by
  rw [chowdhury_leftKernel_iff_local_binaryForm (d := 0) (by omega) hv y]
  constructor
  · intro hLocal
    have hStep : ∀ (CLeft CRight : Row m b), (CLeft.val \ CRight.val).card ≤ 1 →
        rescaledWeight v y CLeft = rescaledWeight v y CRight := by
      intro CLeft CRight hLeOne
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hLeOne with hZero | hOne
      · have hSub : CLeft.val ⊆ CRight.val := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hZero)
        have hEq : CLeft = CRight :=
          Subtype.ext (eq_of_subset_of_card_le hSub (by rw [CLeft.property, CRight.property]))
        rw [hEq]
      · obtain ⟨i, hiEq⟩ := card_eq_one.mp hOne
        have hiMem : i ∈ CLeft.val \ CRight.val := hiEq ▸ mem_singleton_self i
        have hiLeft : i ∈ CLeft.val := (mem_sdiff.mp hiMem).1
        have hiNotRight : i ∉ CRight.val := (mem_sdiff.mp hiMem).2
        let S : Finset (Fin m) := CLeft.val ∩ CRight.val
        have hLeftUnion : CLeft.val = insert i S := by
          ext x
          simp only [S, mem_insert, mem_inter]
          constructor
          · intro hxL
            by_cases hxR : x ∈ CRight.val
            · exact Or.inr ⟨hxL, hxR⟩
            · have hxDiff : x ∈ CLeft.val \ CRight.val := mem_sdiff.mpr ⟨hxL, hxR⟩
              rw [hiEq, mem_singleton] at hxDiff
              exact Or.inl hxDiff
          · rintro (rfl | ⟨hxL, _⟩)
            · exact hiLeft
            · exact hxL
        have hiNotS : i ∉ S := fun hiS => hiNotRight (mem_inter.mp hiS).2
        have hSCard : S.card + 1 = b := by
          have hCardL := CLeft.property
          rw [hLeftUnion, card_insert_of_notMem hiNotS] at hCardL
          exact hCardL
        have hRightDiffCard : (CRight.val \ S).card = 1 := by
          rw [card_sdiff_of_subset inter_subset_right, CRight.property]
          dsimp only [S] at hSCard ⊢
          omega
        obtain ⟨j, hjEq⟩ := card_eq_one.mp hRightDiffCard
        have hjMem : j ∈ CRight.val \ S := hjEq ▸ mem_singleton_self j
        have hjNotS : j ∉ S := (mem_sdiff.mp hjMem).2
        have hRightUnion : CRight.val = insert j S := by
          calc
            CRight.val = (CRight.val \ S) ∪ S := (sdiff_union_of_subset inter_subset_right).symm
            _ = insert j S := by rw [hjEq, singleton_union]
        obtain ⟨g, ⟨hgForm, hgEval⟩, _⟩ := hLocal S hSCard
        obtain ⟨κ, hκ⟩ := (isQuotientBinaryForm_zero_iff hv hSCard g).mp hgForm
        have hCL : CLeft = ⟨insert i S, by rw [card_insert_of_notMem hiNotS, hSCard]⟩ :=
          Subtype.ext hLeftUnion
        have hCR : CRight = ⟨insert j S, by rw [card_insert_of_notMem hjNotS, hSCard]⟩ :=
          Subtype.ext hRightUnion
        rw [hCL, hCR, hgEval i hiNotS, hgEval j hjNotS]
        simp [charTwo_insertSign_eq_one, hκ]
    have hConn : ∀ (k : ℕ) (CLeft CRight : Row m b), (CLeft.val \ CRight.val).card ≤ k →
        rescaledWeight v y CLeft = rescaledWeight v y CRight := by
      intro k
      induction k with
      | zero =>
        intro CLeft CRight hk
        exact hStep CLeft CRight (Nat.le_trans hk (Nat.zero_le 1))
      | succ k ih =>
        intro CLeft CRight hk
        by_cases hLeOne : (CLeft.val \ CRight.val).card ≤ 1
        · exact hStep CLeft CRight hLeOne
        · have hPosL : (CLeft.val \ CRight.val).Nonempty := card_pos.mp (by omega)
          obtain ⟨i, hiDiff⟩ := hPosL
          have hiL : i ∈ CLeft.val := (mem_sdiff.mp hiDiff).1
          have hCardRL : (CRight.val \ CLeft.val).card = (CLeft.val \ CRight.val).card := by
            have hL := card_sdiff_add_card_inter CLeft.val CRight.val
            have hR := card_sdiff_add_card_inter CRight.val CLeft.val
            rw [inter_comm] at hR
            rw [CLeft.property] at hL
            rw [CRight.property] at hR
            omega
          have hPosR : (CRight.val \ CLeft.val).Nonempty := card_pos.mp (by omega)
          obtain ⟨j, hjDiff⟩ := hPosR
          have hjR : j ∈ CRight.val := (mem_sdiff.mp hjDiff).1
          have hjNotL : j ∉ CLeft.val := (mem_sdiff.mp hjDiff).2
          have hjNotErase : j ∉ CLeft.val.erase i := fun hjE => hjNotL (mem_erase.mp hjE).2
          let CMid : Row m b := ⟨insert j (CLeft.val.erase i), by
            rw [card_insert_of_notMem hjNotErase, card_erase_of_mem hiL, CLeft.property]
            omega⟩
          have hStepLeft : (CLeft.val \ CMid.val).card ≤ 1 := by
            have hSubSingleton : CLeft.val \ CMid.val ⊆ {i} := by
              intro x hx
              have ⟨hxL, hxNotMid⟩ := mem_sdiff.mp hx
              rw [mem_singleton]
              by_contra hxi
              exact hxNotMid (mem_insert_of_mem (mem_erase.mpr ⟨hxi, hxL⟩))
            exact le_trans (card_le_card hSubSingleton) (by simp)
          have hDiffMid : CMid.val \ CRight.val = (CLeft.val \ CRight.val).erase i := by
            ext x
            simp only [CMid, mem_sdiff, mem_insert, mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxi, hxL⟩, hxNotR⟩
              · exact absurd hjR hxNotR
              · exact ⟨hxi, hxL, hxNotR⟩
            · rintro ⟨hxi, hxL, hxNotR⟩
              exact ⟨Or.inr ⟨hxi, hxL⟩, hxNotR⟩
          have hMidCard : (CMid.val \ CRight.val).card ≤ k := by
            rw [hDiffMid, card_erase_of_mem hiDiff]
            omega
          exact (hStep CLeft CMid hStepLeft).trans (ih CMid CRight hMidCard)
    let CBase : Finset (Fin m) :=
      (univ : Finset (Fin b)).map (Fin.castLEEmb (by omega : b ≤ m))
    let rBase : Row m b := ⟨CBase, by simp [CBase]⟩
    refine ⟨rescaledWeight v y rBase, fun C => ?_⟩
    have hEqWeight : rescaledWeight v y C = rescaledWeight v y rBase :=
      hConn b C rBase (by
        calc
          (C.val \ rBase.val).card ≤ C.val.card := card_le_card sdiff_subset
          _ = b := C.property)
    change y C * complementMinorProd v C = rescaledWeight v y rBase at hEqWeight
    apply mul_right_cancel₀ (complementMinorProd_ne_zero hb hv C)
    rw [hEqWeight, mul_assoc, inv_mul_cancel₀ (complementMinorProd_ne_zero hb hv C), mul_one]
  · rintro ⟨κ, hκ⟩ S hS
    refine ⟨fun _ => κ, ⟨(isQuotientBinaryForm_zero_iff hv hS _).mpr ⟨κ, fun _ => rfl⟩, ?_⟩, ?_⟩
    · intro i hi
      let C : Row m b := ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩
      change rescaledWeight v y C = (insertSign F S i) ^ 1 * κ
      unfold rescaledWeight
      rw [hκ C, mul_assoc, inv_mul_cancel₀ (complementMinorProd_ne_zero hb hv C), mul_one,
        pow_one, charTwo_insertSign_eq_one, one_mul]
    · rintro gOther ⟨hgOtherForm, hgOtherEval⟩
      obtain ⟨κOther, hκOther⟩ := (isQuotientBinaryForm_zero_iff hv hS gOther).mp hgOtherForm
      have hComplPos : Sᶜ.Nonempty := by
        apply card_pos.mp
        rw [card_compl, Fintype.card_fin]
        omega
      obtain ⟨i, hiCompl⟩ := hComplPos
      have hiNotS : i ∉ S := mem_compl.mp hiCompl
      let C : Row m b := ⟨insert i S, by rw [card_insert_of_notMem hiNotS, hS]⟩
      have hAt := hgOtherEval i hiNotS
      change rescaledWeight v y C = (insertSign F S i) ^ 1 * gOther (v i) at hAt
      unfold rescaledWeight at hAt
      rw [hκ C, mul_assoc, inv_mul_cancel₀ (complementMinorProd_ne_zero hb hv C), mul_one,
        pow_one, charTwo_insertSign_eq_one, one_mul, hκOther (v i)] at hAt
      ext w
      rw [hκOther w, hAt.symm]

end DualDegreeZero

section DualDegreeOnePlaneConic

/-- Degree-`1` quotient binary forms along `S` are exactly ambient linear functionals on `F^{b+1}`
that vanish on `{v s | s ∈ S}`. -/
theorem isQuotientBinaryForm_one_iff {F : Type*} [Field F] {m b : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {S : Finset (Fin m)} (hS : S.card + 1 = b) (g : (Fin (b + 1) → F) → F) :
    IsQuotientBinaryForm v hS 1 g ↔
      ∃ L : (Fin (b + 1) → F) →ₗ[F] F, (∀ s ∈ S, L (v s) = 0) ∧ ∀ w, g w = L w := by
  constructor
  · intro hg
    obtain ⟨ξ, η, hFrame⟩ := exists_isQuotientFrame hv hS
    obtain ⟨c, hc⟩ := hg hFrame
    let L : (Fin (b + 1) → F) →ₗ[F] F := c 0 • η + c 1 • ξ
    refine ⟨L, ?_, ?_⟩
    · intro s hs
      have ⟨hξS, hηS⟩ := isQuotientFrame_vanish_mem hv hS hFrame hs
      simp [L, hξS, hηS]
    · intro w
      rw [hc w]
      unfold evalBinaryForm
      rw [Fin.sum_univ_two]
      simp [L, Fin.rev]
  · rintro ⟨L, hLS, hLg⟩
    obtain ⟨ξ, η, hFrame⟩ := exists_isQuotientFrame hv hS
    have hmLe : b + 1 ≤ m := hv.1
    have hComplCard : 1 < Sᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨pLeft, hpLeft, pRight, hpRight, hpq⟩ := Finset.one_lt_card.mp hComplCard
    have hpNotS : pLeft ∉ S := mem_compl.mp hpLeft
    have hqNotS : pRight ∉ S := mem_compl.mp hpRight
    let B : Matrix (Fin (b + 1)) (Fin (b + 1)) F := quotientRows v S hS (v pLeft) (v pRight)
    let Δ : F := quotientBracket v hS (v pLeft) (v pRight)
    have hΔNe : Δ ≠ 0 := quotientBracket_arc_ne_zero hv hS hpNotS hqNotS hpq
    have hDetBt : Bᵀ.det ≠ 0 := by rw [det_transpose]; exact hΔNe
    have hDetFrame : ξ (v pLeft) * η (v pRight) - ξ (v pRight) * η (v pLeft) = Δ :=
      hFrame (v pLeft) (v pRight)
    let aCoeff : F := Δ⁻¹ * (L (v pLeft) * η (v pRight) - L (v pRight) * η (v pLeft))
    let bCoeff : F := Δ⁻¹ * (ξ (v pLeft) * L (v pRight) - ξ (v pRight) * L (v pLeft))
    let c : Fin 2 → F := ![bCoeff, aCoeff]
    apply isQuotientBinaryForm_of_frame hv hS hFrame (c := c)
    intro w
    rw [hLg w]
    have hEvalLin : evalBinaryForm c (ξ w) (η w) = (aCoeff • ξ + bCoeff • η) w := by
      unfold evalBinaryForm
      rw [Fin.sum_univ_two]
      simp [c, Fin.rev, add_comm]
    rw [hEvalLin]
    have hAtP : L (v pLeft) = aCoeff * ξ (v pLeft) + bCoeff * η (v pLeft) := by
      apply mul_left_cancel₀ hΔNe
      dsimp [aCoeff, bCoeff]
      calc
        Δ * L (v pLeft)
          = (ξ (v pLeft) * η (v pRight) - ξ (v pRight) * η (v pLeft)) * L (v pLeft) := by
              rw [hDetFrame]
        _ = (Δ * Δ⁻¹) * ((L (v pLeft) * η (v pRight) - L (v pRight) * η (v pLeft)) * ξ (v pLeft) +
              (ξ (v pLeft) * L (v pRight) - ξ (v pRight) * L (v pLeft)) * η (v pLeft)) := by
              rw [mul_inv_cancel₀ hΔNe]; ring
        _ = _ := by ring
    have hAtQ : L (v pRight) = aCoeff * ξ (v pRight) + bCoeff * η (v pRight) := by
      apply mul_left_cancel₀ hΔNe
      dsimp [aCoeff, bCoeff]
      calc
        Δ * L (v pRight)
          = (ξ (v pLeft) * η (v pRight) - ξ (v pRight) * η (v pLeft)) * L (v pRight) := by
              rw [hDetFrame]
        _ = (Δ * Δ⁻¹) * ((L (v pLeft) * η (v pRight) - L (v pRight) * η (v pLeft)) * ξ (v pRight) +
              (ξ (v pLeft) * L (v pRight) - ξ (v pRight) * L (v pLeft)) * η (v pRight)) := by
              rw [mul_inv_cancel₀ hΔNe]; ring
        _ = _ := by ring
    let ψ : (Fin (b + 1) → F) →ₗ[F] F := L - (aCoeff • ξ + bCoeff • η)
    suffices ψ w = 0 by
      simp only [ψ, LinearMap.sub_apply] at this
      exact sub_eq_zero.mp this
    obtain ⟨cVec, hcVec⟩ := exists_mulVec_eq_of_det_ne_zero hDetBt w
    let eCast : Fin (S.card + 1 + 1) ≃ Fin (b + 1) :=
      (Fin.castOrderIso (by omega : S.card + 1 + 1 = b + 1)).toEquiv
    let rowTuple : Fin (S.card + 1 + 1) → Fin (b + 1) → F :=
      @Fin.cons (S.card + 1) (fun _ => Fin (b + 1) → F) (v pLeft)
        (@Fin.cons S.card (fun _ => Fin (b + 1) → F) (v pRight)
          (fun j => v (S.orderEmbOfFin rfl j)))
    have hwSum : w = ∑ t : Fin (S.card + 1 + 1), cVec (eCast t) • rowTuple t := by
      ext col
      have hAt := congrFun hcVec col
      simp only [mulVec, dotProduct, transpose_apply] at hAt
      rw [← hAt, ← eCast.sum_comp, Finset.sum_apply]
      refine sum_congr rfl fun t _ => ?_
      have hCastId : Fin.cast (by omega : b + 1 = S.card + 1 + 1) (eCast t) = t := by
        ext; rfl
      have hB : B (eCast t) col = rowTuple t col := by
        simp only [B, quotientRows, of_apply, hCastId, rowTuple]
      simp only [Pi.smul_apply, smul_eq_mul, hB]
      ring
    rw [hwSum, map_sum]
    refine sum_eq_zero fun t _ => ?_
    rw [map_smul]
    refine Fin.cases ?_ (fun t₁ => Fin.cases ?_ (fun j => ?_) t₁) t
    · simp [ψ, rowTuple, hAtP]
    · simp [ψ, rowTuple, hAtQ]
    · have hs : S.orderEmbOfFin rfl j ∈ S := Finset.orderEmbOfFin_mem S rfl j
      have ⟨hξS, hηS⟩ := isQuotientFrame_vanish_mem hv hS hFrame hs
      simp [ψ, rowTuple, hLS _ hs, hξS, hηS]

/-- Sign-free dual-degree-one left-kernel characterization: at `m = b + e + 2`, `y` lies in the left
kernel of `chowdhury v e` if and only if for every `(b - 1)`-subset `S`, there exists a unique
ambient linear form `L_S : (Fin (b + 1) → F) →ₗ[F] F` vanishing on `{v s | s ∈ S}` such that
`rescaledWeight v y (S ∪ {i}) = L_S (v i)` for every `i ∉ S`. -/
theorem chowdhury_dualDegreeOne_leftKernel_iff_local_linearForms {F : Type*} [Field F]
    {m b e : ℕ} (hm : m = b + e + 2)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F) :
    (chowdhury v e)ᵀ.mulVec y = 0 ↔
      ∀ (S : Finset (Fin m)) (hS : S.card + 1 = b),
        ∃! L : (Fin (b + 1) → F) →ₗ[F] F,
          (∀ s ∈ S, L (v s) = 0) ∧
            ∀ (i : Fin m) (hi : i ∉ S),
              rescaledWeight v y ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ = L (v i) := by
  rw [chowdhury_leftKernel_iff_local_binaryForm (d := 1) (by omega) hv y]
  constructor
  · intro hLocal S hS
    obtain ⟨g, ⟨hgForm, hgEval⟩, hgUnique⟩ := hLocal S hS
    obtain ⟨L, hLS, hLg⟩ := (isQuotientBinaryForm_one_iff hv hS g).mp hgForm
    refine ⟨L, ⟨hLS, fun i hi => ?_⟩, ?_⟩
    · have hAt := hgEval i hi
      simpa [insertSign_sq, hLg (v i)] using hAt
    · rintro LOther ⟨hLOtherS, hLOtherEval⟩
      have hFunEq : (fun w => LOther w) = g := by
        apply hgUnique
        refine ⟨(isQuotientBinaryForm_one_iff hv hS _).mpr ⟨LOther, hLOtherS, fun _ => rfl⟩, ?_⟩
        intro i hi
        simpa [insertSign_sq] using hLOtherEval i hi
      exact LinearMap.ext fun w => (congrFun hFunEq w).trans (hLg w)
  · intro hLin S hS
    obtain ⟨L, ⟨hLS, hLEval⟩, _⟩ := hLin S hS
    refine ⟨fun w => L w,
      ⟨(isQuotientBinaryForm_one_iff hv hS _).mpr ⟨L, hLS, fun _ => rfl⟩, fun i hi => ?_⟩, ?_⟩
    · simpa [insertSign_sq] using hLEval i hi
    · rintro gOther ⟨hgOtherForm, hgOtherEval⟩
      exact isQuotientBinaryForm_ext_on_complement hv (by omega) hS hgOtherForm
        ((isQuotientBinaryForm_one_iff hv hS _).mpr ⟨L, hLS, fun _ => rfl⟩) fun i hi => by
          have h₁ := hgOtherEval i hi
          have h₂ := hLEval i hi
          simpa [insertSign_sq, h₂] using h₁.symm

/-- Predicate that a `3 × 3` matrix `M` is symmetric and its diagonal evaluation `w ↦ wᵀ M w`
vanishes on every point of a planar arc `v : Matrix (Fin m) (Fin 3) F`. When `(2 : F) ≠ 0`, nonzero
solutions correspond bijectively to `6`-coefficient projective conics passing through `v`
(see `exists_arcConicMatrix_iff_liesOnPlaneConic`); when `char(F) = 2`, solutions are precisely the
zero-diagonal symmetric (alternating) `3 × 3` bilinear forms. -/
def ArcConicMatrix {F : Type*} [CommRing F] {m : ℕ}
    (v : Matrix (Fin m) (Fin 3) F) (M : Matrix (Fin 3) (Fin 3) F) : Prop :=
  M.IsSymm ∧ ∀ i : Fin m, dotProduct (v i) (M.mulVec (v i)) = 0

/-- Left-kernel vector on `Row m 2` canonically induced by a `3 × 3` symmetric bilinear-form
matrix `M` satisfying `ArcConicMatrix v M`. -/
def conicKernelVec {F : Type*} [Field F] {m : ℕ}
    (v : Matrix (Fin m) (Fin 3) F) (M : Matrix (Fin 3) (Fin 3) F) (C : Row m 2) : F :=
  dotProduct (v (C.val.orderEmbOfFin C.property 0))
    (M.mulVec (v (C.val.orderEmbOfFin C.property 1))) * (complementMinorProd (b := 2) v C)⁻¹

theorem conicKernelVec_in_leftKernel {F : Type*} [Field F] {m e : ℕ}
    (hm : m = e + 4) {v : Matrix (Fin m) (Fin 3) F} (hv : IsArc v)
    {M : Matrix (Fin 3) (Fin 3) F} (hM : ArcConicMatrix v M) :
    (chowdhury (b := 2) v e)ᵀ.mulVec (conicKernelVec v M) = 0 := by
  rw [chowdhury_dualDegreeOne_leftKernel_iff_local_linearForms (b := 2) (by omega) hv]
  intro S hS
  have hSOne : S.card = 1 := by omega
  obtain ⟨p, rfl⟩ := card_eq_one.mp hSOne
  let Lp : (Fin 3 → F) →ₗ[F] F :=
    { toFun := fun w => dotProduct (v p) (M.mulVec w)
      map_add' := fun x y => by simp [mulVec_add, dotProduct_add]
      map_smul' := fun a x => by simp [mulVec_smul, dotProduct_smul, smul_eq_mul] }
  have hEvalRow : ∀ (q : Fin m) (hq : q ∉ ({p} : Finset (Fin m))),
      rescaledWeight (b := 2) v (conicKernelVec v M)
        ⟨insert q {p}, by rw [card_insert_of_notMem hq, card_singleton]⟩ =
        dotProduct (v p) (M.mulVec (v q)) := by
    intro q hq
    let C : Row m 2 := ⟨insert q {p}, by rw [card_insert_of_notMem hq, card_singleton]⟩
    change rescaledWeight (b := 2) v (conicKernelVec v M) C = dotProduct (v p) (M.mulVec (v q))
    unfold rescaledWeight conicKernelVec
    rw [mul_assoc, inv_mul_cancel₀ (complementMinorProd_ne_zero (by decide) hv C), mul_one]
    let eC := C.val.orderEmbOfFin C.property
    have hMemZero : eC 0 ∈ ({q, p} : Finset (Fin m)) := Finset.orderEmbOfFin_mem C.val C.property 0
    have hMemOne : eC 1 ∈ ({q, p} : Finset (Fin m)) := Finset.orderEmbOfFin_mem C.val C.property 1
    have hNeZeroOne : eC 0 ≠ eC 1 := eC.injective.ne (by decide)
    have hSymmBil : ∀ x y : Fin 3 → F, dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
      intro x y
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hM.1.eq]
    rcases mem_insert.mp hMemZero with hZ | hZ
    · rcases mem_insert.mp hMemOne with hO | hO
      · exact absurd (hZ.trans hO.symm) hNeZeroOne
      · rw [mem_singleton.mp hO, hZ, hSymmBil]
    · rw [mem_singleton] at hZ
      rcases mem_insert.mp hMemOne with hO | hO
      · rw [hZ, hO]
      · rw [mem_singleton] at hO
        exact absurd (hZ.trans hO.symm) hNeZeroOne
  refine ⟨Lp, ⟨fun s hs => ?_, hEvalRow⟩, ?_⟩
  · rw [mem_singleton.mp hs]
    exact hM.2 p
  · rintro LOther ⟨hLOtherS, hLOtherEval⟩
    have hEqFun : (fun w => LOther w) = (fun w => Lp w) :=
      isQuotientBinaryForm_ext_on_complement (b := 2) (d := 1) hv (by omega) hS
        ((isQuotientBinaryForm_one_iff hv hS _).mpr ⟨LOther, hLOtherS, fun _ => rfl⟩)
        ((isQuotientBinaryForm_one_iff hv hS _).mpr ⟨Lp, fun s hs => by
          rw [mem_singleton.mp hs]; exact hM.2 p, fun _ => rfl⟩)
        fun q hq => (hLOtherEval q hq).symm.trans (hEvalRow q hq)
    exact LinearMap.ext fun w => congrFun hEqFun w

/-- Submodule of symmetric `3 × 3` bilinear-form matrices `M` whose diagonal evaluation `w ↦ wᵀ M w`
vanishes on a planar arc `v`. -/
def arcConicSubmodule {F : Type*} [Field F] {m : ℕ}
    (v : Matrix (Fin m) (Fin 3) F) : Submodule F (Matrix (Fin 3) (Fin 3) F) where
  carrier := {M | ArcConicMatrix v M}
  zero_mem' := ⟨isSymm_zero, fun _ => by simp⟩
  add_mem' := fun {M₁ M₂} h₁ h₂ =>
    ⟨h₁.1.add h₂.1, fun i => by simp [add_mulVec, dotProduct_add, h₁.2 i, h₂.2 i]⟩
  smul_mem' := fun a {M} h =>
    ⟨h.1.smul a, fun i => by simp [smul_mulVec, dotProduct_smul, smul_eq_mul, h.2 i]⟩

/-- Submodule of left-kernel vectors of `chowdhury v e`. -/
def chowdhuryLeftKernelSubmodule {F : Type*} [Field F] {m b e : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) : Submodule F (Row m b → F) where
  carrier := {y | (chowdhury v e)ᵀ.mulVec y = 0}
  zero_mem' := by simp
  add_mem' := fun {y₁ y₂} h₁ h₂ => by
    change (chowdhury v e)ᵀ.mulVec (y₁ + y₂) = 0
    rw [mulVec_add, h₁, h₂, add_zero]
  smul_mem' := fun a {y} h => by
    change (chowdhury v e)ᵀ.mulVec (a • y) = 0
    rw [mulVec_smul, h, smul_zero]

/-- **Projective Plane (`b = 2`, `m = e + 4`) Dual-Degree-One Symmetric-Bilinear Linear Equivalence**:
over any field `F` and for any `(e + 4)`-arc `v` in `PG(2, F)`, the left kernel of `chowdhury v e`
is canonically `F`-linearly isomorphic to `arcConicSubmodule v` (symmetric `3 × 3` matrices `M`
satisfying `v_iᵀ M v_i = 0` for all `i`). When `(2 : F) ≠ 0`, this space identifies with projective
conics passing through `v`; when `char(F) = 2`, it is the `3`-dimensional space of alternating
bilinear forms (`chowdhury_plane_dualDegreeOne_charTwo_linearEquiv`). -/
noncomputable def chowdhury_plane_dualDegreeOne_conic_linearEquiv {F : Type*} [Field F] {m e : ℕ}
    (hm : m = e + 4) {v : Matrix (Fin m) (Fin 3) F} (hv : IsArc v) :
    arcConicSubmodule v ≃ₗ[F] chowdhuryLeftKernelSubmodule (b := 2) (e := e) v := by
  let f : arcConicSubmodule v →ₗ[F] chowdhuryLeftKernelSubmodule (b := 2) (e := e) v :=
    { toFun := fun M => ⟨conicKernelVec v M.1, conicKernelVec_in_leftKernel hm hv M.2⟩
      map_add' := fun M₁ M₂ => by
        apply Subtype.ext
        ext C
        simp [conicKernelVec, add_mulVec, dotProduct_add, add_mul]
      map_smul' := fun a M => by
        apply Subtype.ext
        ext C
        simp [conicKernelVec, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc] }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro M₁ M₂ hEq
    have hDiff : f (M₁ - M₂) = 0 := by rw [map_sub, hEq, sub_self]
    suffices M₁ - M₂ = 0 from sub_eq_zero.mp this
    let M : Matrix (Fin 3) (Fin 3) F := (M₁ - M₂).1
    have hMSymm : M.IsSymm := (M₁ - M₂).2.1
    have hMDiag : ∀ i : Fin m, dotProduct (v i) (M.mulVec (v i)) = 0 := (M₁ - M₂).2.2
    have hMVecZero : conicKernelVec v M = 0 := congrArg Subtype.val hDiff
    let embThree : Fin 3 ↪ Fin m := Fin.castLEEmb (by omega : 3 ≤ m)
    let VBase : Matrix (Fin 3) (Fin 3) F := v.submatrix embThree id
    have hDetV : VBase.det ≠ 0 := hv.2 embThree
    have hDetVt : VBaseᵀ.det ≠ 0 := by rw [det_transpose]; exact hDetV
    have hQuadZero : VBase * M * VBaseᵀ = 0 := by
      ext a b
      have hEntry : (VBase * M * VBaseᵀ) a b =
          dotProduct (v (embThree a)) (M.mulVec (v (embThree b))) := by
        simp only [mul_apply, transpose_apply, VBase, submatrix_apply, id_eq, dotProduct, mulVec,
          Fin.sum_univ_three]
        ring
      rw [hEntry]
      by_cases hab : a = b
      · subst hab
        exact hMDiag (embThree a)
      · have hEmbNe : embThree a ≠ embThree b := embThree.injective.ne hab
        let C : Row m 2 := ⟨{embThree a, embThree b}, card_pair hEmbNe⟩
        have hAtC : conicKernelVec v M C = 0 := congrFun hMVecZero C
        unfold conicKernelVec at hAtC
        have hDotZero : dotProduct (v (C.val.orderEmbOfFin C.property 0))
            (M.mulVec (v (C.val.orderEmbOfFin C.property 1))) = 0 :=
          (mul_eq_zero.mp hAtC).resolve_right
            (inv_ne_zero (complementMinorProd_ne_zero (by decide) hv C))
        let eC := C.val.orderEmbOfFin C.property
        have hZ : eC 0 ∈ ({embThree a, embThree b} : Finset (Fin m)) :=
          Finset.orderEmbOfFin_mem C.val C.property 0
        have hO : eC 1 ∈ ({embThree a, embThree b} : Finset (Fin m)) :=
          Finset.orderEmbOfFin_mem C.val C.property 1
        have hNeZO : eC 0 ≠ eC 1 := eC.injective.ne (by decide)
        have hSymmBil : ∀ x y : Fin 3 → F,
            dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
          intro x y
          rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hMSymm.eq]
        rcases mem_insert.mp hZ with hZa | hZb
        · rcases mem_insert.mp hO with hOa | hOb
          · exact absurd (hZa.trans hOa.symm) hNeZO
          · rw [mem_singleton] at hOb
            rw [← hZa, ← hOb]
            exact hDotZero
        · rw [mem_singleton] at hZb
          rcases mem_insert.mp hO with hOa | hOb
          · rw [hSymmBil, ← hZb, ← hOa]
            exact hDotZero
          · rw [mem_singleton] at hOb
            exact absurd (hZb.trans hOb.symm) hNeZO
    have hMZero : M = 0 := by
      have hRight : (VBase * M * VBaseᵀ) * VBaseᵀ.adjugate = 0 := by rw [hQuadZero, zero_mul]
      rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at hRight
      have hVMZero : VBase * M = 0 := by
        ext r s
        exact (mul_eq_zero.mp (congrFun (congrFun hRight r) s)).resolve_left hDetVt
      have hLeft : VBase.adjugate * (VBase * M) = 0 := by rw [hVMZero, mul_zero]
      rw [← Matrix.mul_assoc, adjugate_mul, smul_mul, one_mul] at hLeft
      ext j k
      exact (mul_eq_zero.mp (congrFun (congrFun hLeft j) k)).resolve_left hDetV
    exact Subtype.ext hMZero
  · rintro ⟨y, hy⟩
    have hLin :=
      (chowdhury_dualDegreeOne_leftKernel_iff_local_linearForms (b := 2) (by omega) hv y).mp hy
    choose L hL using fun p : Fin m =>
      hLin {p} (by rw [card_singleton])
    have hLVanish : ∀ p : Fin m, L p (v p) = 0 := fun p => (hL p).1.1 p (mem_singleton_self p)
    have hLEval : ∀ (p q : Fin m) (hqp : q ≠ p),
        rescaledWeight (b := 2) v y
          ⟨insert q {p}, by rw [card_insert_of_notMem (by simp [hqp]), card_singleton]⟩ =
          L p (v q) :=
      fun p q hqp => (hL p).1.2 q (by simp [hqp])
    have hLSymm : ∀ p q : Fin m, L p (v q) = L q (v p) := by
      intro p q
      by_cases hpq : p = q
      · subst hpq; rfl
      · have hRowEq :
            (⟨insert q {p}, by rw [card_insert_of_notMem (by simp [Ne.symm hpq]), card_singleton]⟩ : Row m 2) =
            ⟨insert p {q}, by rw [card_insert_of_notMem (by simp [hpq]), card_singleton]⟩ :=
          Subtype.ext (pair_comm q p)
        rw [← hLEval p q (Ne.symm hpq), ← hLEval q p hpq, hRowEq]
    let embThree : Fin 3 ↪ Fin m := Fin.castLEEmb (by omega : 3 ≤ m)
    let VBase : Matrix (Fin 3) (Fin 3) F := v.submatrix embThree id
    have hDetV : VBase.det ≠ 0 := hv.2 embThree
    have hDetVt : VBaseᵀ.det ≠ 0 := by rw [det_transpose]; exact hDetV
    let R : Matrix (Fin 3) (Fin 3) F :=
      Matrix.of fun a j => L (embThree a) (Pi.single j 1)
    have hRMulVec : ∀ (a : Fin 3) (w : Fin 3 → F), (R.mulVec w) a = L (embThree a) w := by
      intro a w
      have hwBasis : w = ∑ j : Fin 3, w j • Pi.single j (1 : F) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hwBasis]
      rw [map_sum]
      simp only [mulVec, dotProduct, R, of_apply, map_smul, smul_eq_mul, mul_comm (L _ _)]
    let M : Matrix (Fin 3) (Fin 3) F := VBase.det⁻¹ • (VBase.adjugate * R)
    have hVM : VBase * M = R := by
      dsimp [M]
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate, smul_mul, one_mul,
        inv_smul_smul₀ hDetV]
    have hBaseDot : ∀ (a : Fin 3) (w : Fin 3 → F),
        dotProduct (v (embThree a)) (M.mulVec w) = L (embThree a) w := by
      intro a w
      have hMulVec : ((VBase * M).mulVec w) a = dotProduct (v (embThree a)) (M.mulVec w) := by
        rw [← mulVec_mulVec]
        rfl
      rw [← hMulVec, hVM, hRMulVec]
    have hMSymm : M.IsSymm := by
      have hProdSymm : (VBase * M * VBaseᵀ)ᵀ = VBase * M * VBaseᵀ := by
        ext a b
        have hEntry : ∀ r s : Fin 3,
            (VBase * M * VBaseᵀ) r s =
              dotProduct (v (embThree r)) (M.mulVec (v (embThree s))) := by
          intro r s
          simp only [mul_apply, transpose_apply, VBase, submatrix_apply, id_eq, dotProduct, mulVec,
            Fin.sum_univ_three]
          ring
        rw [transpose_apply, hEntry b a, hEntry a b, hBaseDot, hBaseDot, hLSymm]
      have hTransEq : (VBase * M * VBaseᵀ)ᵀ = VBase * Mᵀ * VBaseᵀ := by
        rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [hTransEq] at hProdSymm
      have hDiffZero : VBase * (Mᵀ - M) * VBaseᵀ = 0 := by
        calc
          VBase * (Mᵀ - M) * VBaseᵀ = VBase * Mᵀ * VBaseᵀ - VBase * M * VBaseᵀ := by
            rw [mul_sub, sub_mul]
          _ = 0 := sub_eq_zero.mpr hProdSymm
      have hRight : (VBase * (Mᵀ - M) * VBaseᵀ) * VBaseᵀ.adjugate = 0 := by
        rw [hDiffZero, zero_mul]
      rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at hRight
      have hMid : VBase * (Mᵀ - M) = 0 := by
        ext r s
        exact (mul_eq_zero.mp (congrFun (congrFun hRight r) s)).resolve_left hDetVt
      have hLeft : VBase.adjugate * (VBase * (Mᵀ - M)) = 0 := by rw [hMid, mul_zero]
      rw [← Matrix.mul_assoc, adjugate_mul, smul_mul, one_mul] at hLeft
      apply Matrix.IsSymm.ext_iff.mpr
      intro r s
      have hSubZ : (Mᵀ - M) r s = 0 :=
        (mul_eq_zero.mp (congrFun (congrFun hLeft r) s)).resolve_left hDetV
      exact sub_eq_zero.mp hSubZ
    have hAllDot : ∀ (i : Fin m) (w : Fin 3 → F), dotProduct (v i) (M.mulVec w) = L i w := by
      intro i w
      obtain ⟨cVec, hcVec⟩ := exists_mulVec_eq_of_det_ne_zero hDetVt w
      have hwComb : w = ∑ a : Fin 3, cVec a • v (embThree a) := by
        ext col
        have hAt := congrFun hcVec col
        simp only [mulVec, dotProduct, transpose_apply, VBase, submatrix_apply, id_eq] at hAt
        rw [← hAt, Finset.sum_apply]
        refine sum_congr rfl fun a _ => by simp [smul_eq_mul, mul_comm]
      have hSymmBil : ∀ x z : Fin 3 → F,
          dotProduct x (M.mulVec z) = dotProduct z (M.mulVec x) := by
        intro x z
        rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hMSymm.eq]
      rw [hwComb, map_sum]
      simp only [mulVec_sum, dotProduct_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mulVec_smul, dotProduct_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hSymmBil (v i) (v (embThree a)), hBaseDot a (v i), hLSymm (embThree a) i]
    have hMConic : ArcConicMatrix v M :=
      ⟨hMSymm, fun i => by rw [hAllDot i (v i), hLVanish i]⟩
    refine ⟨⟨M, hMConic⟩, ?_⟩
    apply Subtype.ext
    ext C
    change conicKernelVec v M C = y C
    unfold conicKernelVec
    let eC := C.val.orderEmbOfFin C.property
    have hNeZO : eC 0 ≠ eC 1 := eC.injective.ne (by decide)
    have hCEq : C = ⟨insert (eC 1) {eC 0}, by
        rw [card_insert_of_notMem (by simp [hNeZO.symm]), card_singleton]⟩ := by
      apply Subtype.ext
      have hUnivTwo : (univ : Finset (Fin 2)) = {0, 1} := by
        ext t
        exact forall_fin_two (P := fun t => t ∈ (univ : Finset (Fin 2)) ↔ t ∈ ({0, 1} : Finset (Fin 2)))
          (by simp) (by simp) t
      calc
        C.val = univ.map eC.toEmbedding := (Finset.map_orderEmbOfFin_univ C.val C.property).symm
        _ = ({0, 1} : Finset (Fin 2)).map eC.toEmbedding := by rw [hUnivTwo]
        _ = insert (eC 1) {eC 0} := by simp [pair_comm]
    rw [hAllDot (eC 0) (v (eC 1)), ← hLEval (eC 0) (eC 1) hNeZO.symm, ← hCEq]
    unfold rescaledWeight
    rw [mul_assoc, mul_inv_cancel₀ (complementMinorProd_ne_zero (by decide) hv C), mul_one]

/-- **Projective Plane (`b = 2`, `m = e + 4`) Characteristic-`2` Exact `3`-Dimensional Kernel**:
over any field `F` of characteristic `2`, the left kernel of `chowdhury v e` on any `(e + 4)`-arc
in `PG(2, F)` is `F`-linearly isomorphic to `Fin 3 → F`. -/
noncomputable def chowdhury_plane_dualDegreeOne_charTwo_linearEquiv {F : Type*} [Field F]
    [CharP F 2] {m e : ℕ} (hm : m = e + 4) {v : Matrix (Fin m) (Fin 3) F} (hv : IsArc v) :
    (Fin 3 → F) ≃ₗ[F] chowdhuryLeftKernelSubmodule (b := 2) (e := e) v := by
  let offDiag : (Fin 3 → F) →ₗ[F] arcConicSubmodule v :=
    { toFun := fun u =>
        ⟨Matrix.of ![![0, u 2, u 1], ![u 2, 0, u 0], ![u 1, u 0, 0]], by
          refine ⟨?_, ?_⟩
          · apply Matrix.IsSymm.ext_iff.mpr
            exact forall_fin_three
              (forall_fin_three rfl rfl rfl)
              (forall_fin_three rfl rfl rfl)
              (forall_fin_three rfl rfl rfl)
          · intro i
            simp only [dotProduct, mulVec, Fin.sum_univ_three]
            dsimp
            have hTwoZ : (2 : F) = 0 := CharP.cast_eq_zero F 2
            calc
              v i 0 * (0 * v i 0 + u 2 * v i 1 + u 1 * v i 2) +
                  v i 1 * (u 2 * v i 0 + 0 * v i 1 + u 0 * v i 2) +
                  v i 2 * (u 1 * v i 0 + u 0 * v i 1 + 0 * v i 2)
                = (2 : F) * (u 0 * v i 1 * v i 2 + u 1 * v i 0 * v i 2 + u 2 * v i 0 * v i 1) := by
                    ring
              _ = 0 := by rw [hTwoZ, zero_mul]⟩
      map_add' := fun u₁ u₂ => by
        apply Subtype.ext
        ext i j
        revert i j
        exact forall_fin_three
          (forall_fin_three (by simp) (by simp) (by simp))
          (forall_fin_three (by simp) (by simp) (by simp))
          (forall_fin_three (by simp) (by simp) (by simp))
      map_smul' := fun a u => by
        apply Subtype.ext
        ext i j
        revert i j
        exact forall_fin_three
          (forall_fin_three (by simp) (by simp) (by simp))
          (forall_fin_three (by simp) (by simp) (by simp))
          (forall_fin_three (by simp) (by simp) (by simp)) }
  have hBij : Function.Bijective offDiag := by
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ hEq
      have hMat := congrArg Subtype.val hEq
      ext k
      revert k
      exact forall_fin_three
        (congrFun (congrFun hMat 1) 2)
        (congrFun (congrFun hMat 0) 2)
        (congrFun (congrFun hMat 0) 1)
    · rintro ⟨M, hMSymm, hMDiag⟩
      have hTwoZ : (2 : F) = 0 := CharP.cast_eq_zero F 2
      have hQuadDiag : ∀ w : Fin 3 → F,
          dotProduct w (M.mulVec w) =
            M 0 0 * (w 0) ^ 2 + M 1 1 * (w 1) ^ 2 + M 2 2 * (w 2) ^ 2 := by
        intro w
        have hM10 : M 1 0 = M 0 1 := hMSymm.apply 0 1
        have hM20 : M 2 0 = M 0 2 := hMSymm.apply 0 2
        have hM21 : M 2 1 = M 1 2 := hMSymm.apply 1 2
        simp only [dotProduct, mulVec, Fin.sum_univ_three]
        rw [hM10, hM20, hM21]
        calc
          w 0 * (M 0 0 * w 0 + M 0 1 * w 1 + M 0 2 * w 2) +
              w 1 * (M 0 1 * w 0 + M 1 1 * w 1 + M 1 2 * w 2) +
              w 2 * (M 0 2 * w 0 + M 1 2 * w 1 + M 2 2 * w 2)
            = M 0 0 * w 0 ^ 2 + M 1 1 * w 1 ^ 2 + M 2 2 * w 2 ^ 2 +
                (2 : F) * (M 0 1 * w 0 * w 1 + M 0 2 * w 0 * w 2 + M 1 2 * w 1 * w 2) := by ring
          _ = M 0 0 * w 0 ^ 2 + M 1 1 * w 1 ^ 2 + M 2 2 * w 2 ^ 2 := by
                rw [hTwoZ, zero_mul, add_zero]
      have hQuadAdd : ∀ x y : Fin 3 → F,
          dotProduct (x + y) (M.mulVec (x + y)) =
            dotProduct x (M.mulVec x) + dotProduct y (M.mulVec y) := by
        intro x y
        rw [hQuadDiag (x + y), hQuadDiag x, hQuadDiag y]
        simp only [Pi.add_apply]
        calc
          M 0 0 * (x 0 + y 0) ^ 2 + M 1 1 * (x 1 + y 1) ^ 2 + M 2 2 * (x 2 + y 2) ^ 2
            = (M 0 0 * x 0 ^ 2 + M 1 1 * x 1 ^ 2 + M 2 2 * x 2 ^ 2) +
                (M 0 0 * y 0 ^ 2 + M 1 1 * y 1 ^ 2 + M 2 2 * y 2 ^ 2) +
                (2 : F) * (M 0 0 * x 0 * y 0 + M 1 1 * x 1 * y 1 + M 2 2 * x 2 * y 2) := by ring
          _ = _ := by rw [hTwoZ, zero_mul, add_zero]
      let embThree : Fin 3 ↪ Fin m := Fin.castLEEmb (by omega : 3 ≤ m)
      let VBase : Matrix (Fin 3) (Fin 3) F := v.submatrix embThree id
      have hDetVt : VBaseᵀ.det ≠ 0 := by rw [det_transpose]; exact hv.2 embThree
      have hAllZero : ∀ w : Fin 3 → F, dotProduct w (M.mulVec w) = 0 := by
        intro w
        obtain ⟨cVec, hcVec⟩ := exists_mulVec_eq_of_det_ne_zero hDetVt w
        have hwComb : w = cVec 0 • v (embThree 0) + cVec 1 • v (embThree 1) +
            cVec 2 • v (embThree 2) := by
          ext col
          have hAt := congrFun hcVec col
          simp only [mulVec, dotProduct, transpose_apply, VBase, submatrix_apply, id_eq,
            Fin.sum_univ_three] at hAt
          rw [← hAt]
          simp [smul_eq_mul, mul_comm, add_assoc]
        rw [hwComb, hQuadAdd, hQuadAdd]
        simp [mulVec_smul, dotProduct_smul, smul_eq_mul, hMDiag]
      have hM00 : M 0 0 = 0 := by
        have h := hAllZero ![1, 0, 0]
        rw [hQuadDiag] at h
        simpa using h
      have hM11 : M 1 1 = 0 := by
        have h := hAllZero ![0, 1, 0]
        rw [hQuadDiag] at h
        simpa using h
      have hM22 : M 2 2 = 0 := by
        have h := hAllZero ![0, 0, 1]
        rw [hQuadDiag] at h
        simpa using h
      refine ⟨![M 1 2, M 0 2, M 0 1], ?_⟩
      apply Subtype.ext
      ext i j
      have hM10 : M 1 0 = M 0 1 := hMSymm.apply 0 1
      have hM20 : M 2 0 = M 0 2 := hMSymm.apply 0 2
      have hM21 : M 2 1 = M 1 2 := hMSymm.apply 1 2
      revert i j
      exact forall_fin_three
        (forall_fin_three (by simp [offDiag, hM00]) (by simp [offDiag]) (by simp [offDiag]))
        (forall_fin_three (by simp [offDiag, hM10]) (by simp [offDiag, hM11]) (by simp [offDiag]))
        (forall_fin_three (by simp [offDiag, hM20]) (by simp [offDiag, hM21]) (by simp [offDiag, hM22]))
  exact (LinearEquiv.ofBijective offDiag hBij).trans
    (chowdhury_plane_dualDegreeOne_conic_linearEquiv hm hv)

/-- Every `5`-arc in `PG(2, F)` over a field with `(2 : F) ≠ 0` admits a nonzero conic matrix
`MGen` that spans the entire `arcConicSubmodule v`. -/
theorem exists_fiveArc_conic_generator {F : Type*} [Field F]
    (hTwo : (2 : F) ≠ 0) {v : Matrix (Fin 5) (Fin 3) F} (hv : IsArc v) :
    ∃ MGen : Matrix (Fin 3) (Fin 3) F,
      MGen ≠ 0 ∧ ArcConicMatrix v MGen ∧
        ∀ M : Matrix (Fin 3) (Fin 3) F, ArcConicMatrix v M → ∃ t : F, M = t • MGen := by
  let embThree : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide : 3 ≤ 5)
  let VBase : Matrix (Fin 3) (Fin 3) F := v.submatrix embThree id
  have hDetV : VBase.det ≠ 0 := hv.2 embThree
  have hDetVt : VBaseᵀ.det ≠ 0 := by rw [det_transpose]; exact hDetV
  obtain ⟨α, hαEq⟩ := exists_mulVec_eq_of_det_ne_zero hDetVt (v 3)
  obtain ⟨β, hβEq⟩ := exists_mulVec_eq_of_det_ne_zero hDetVt (v 4)
  obtain ⟨VInv, hVInvRight, hVInvLeft⟩ :
      ∃ VInv : Matrix (Fin 3) (Fin 3) F, VBase * VInv = 1 ∧ VInv * VBase = 1 := by
    refine ⟨VBase.det⁻¹ • VBase.adjugate, ?_, ?_⟩
    · rw [Matrix.mul_smul, mul_adjugate, inv_smul_smul₀ hDetV]
    · rw [smul_mul, adjugate_mul, inv_smul_smul₀ hDetV]
  have hαOneNe : α 1 ≠ 0 := by
    intro hZ
    let embAlt : Fin 3 ↪ Fin 5 :=
      ⟨![0, 3, 2], injective_vecThree (by decide) (by decide) (by decide)⟩
    have hDetAlt : (v.submatrix embAlt id)ᵀ.det ≠ 0 := by
      rw [det_transpose]; exact hv.2 embAlt
    have hDep : (v.submatrix embAlt id)ᵀ.mulVec ![α 0, -1, α 2] = 0 := by
      ext col
      have hAt := congrFun hαEq col
      simp only [mulVec, dotProduct, transpose_apply, VBase, submatrix_apply, id_eq,
        Fin.sum_univ_three] at hAt ⊢
      have hE0 : embThree 0 = 0 := rfl
      have hE1 : embThree 1 = 1 := rfl
      have hE2 : embThree 2 = 2 := rfl
      rw [hE0, hE1, hE2, hZ] at hAt
      dsimp [embAlt]
      calc
        v 0 col * α 0 + v 3 col * (-1) + v 2 col * α 2
          = (v 0 col * α 0 + v 1 col * 0 + v 2 col * α 2) - v 3 col := by ring
        _ = 0 := by rw [hAt, sub_self]
    exact neg_ne_zero.mpr one_ne_zero (congrFun (mulVec_eq_zero_of_det_ne_zero hDetAlt hDep) 1)
  have hαTwoNe : α 2 ≠ 0 := by
    intro hZ
    let embAlt : Fin 3 ↪ Fin 5 :=
      ⟨![0, 1, 3], injective_vecThree (by decide) (by decide) (by decide)⟩
    have hDetAlt : (v.submatrix embAlt id)ᵀ.det ≠ 0 := by
      rw [det_transpose]; exact hv.2 embAlt
    have hDep : (v.submatrix embAlt id)ᵀ.mulVec ![α 0, α 1, -1] = 0 := by
      ext col
      have hAt := congrFun hαEq col
      simp only [mulVec, dotProduct, transpose_apply, VBase, submatrix_apply, id_eq,
        Fin.sum_univ_three] at hAt ⊢
      have hE0 : embThree 0 = 0 := rfl
      have hE1 : embThree 1 = 1 := rfl
      have hE2 : embThree 2 = 2 := rfl
      rw [hE0, hE1, hE2, hZ] at hAt
      dsimp [embAlt]
      calc
        v 0 col * α 0 + v 1 col * α 1 + v 3 col * (-1)
          = (v 0 col * α 0 + v 1 col * α 1 + v 2 col * 0) - v 3 col := by ring
        _ = 0 := by rw [hAt, sub_self]
    exact neg_ne_zero.mpr one_ne_zero (congrFun (mulVec_eq_zero_of_det_ne_zero hDetAlt hDep) 2)
  have hβTwoNe : β 2 ≠ 0 := by
    intro hZ
    let embAlt : Fin 3 ↪ Fin 5 :=
      ⟨![0, 1, 4], injective_vecThree (by decide) (by decide) (by decide)⟩
    have hDetAlt : (v.submatrix embAlt id)ᵀ.det ≠ 0 := by
      rw [det_transpose]; exact hv.2 embAlt
    have hDep : (v.submatrix embAlt id)ᵀ.mulVec ![β 0, β 1, -1] = 0 := by
      ext col
      have hAt := congrFun hβEq col
      simp only [mulVec, dotProduct, transpose_apply, VBase, submatrix_apply, id_eq,
        Fin.sum_univ_three] at hAt ⊢
      have hE0 : embThree 0 = 0 := rfl
      have hE1 : embThree 1 = 1 := rfl
      have hE2 : embThree 2 = 2 := rfl
      rw [hE0, hE1, hE2, hZ] at hAt
      dsimp [embAlt]
      calc
        v 0 col * β 0 + v 1 col * β 1 + v 4 col * (-1)
          = (v 0 col * β 0 + v 1 col * β 1 + v 2 col * 0) - v 4 col := by ring
        _ = 0 := by rw [hAt, sub_self]
    exact neg_ne_zero.mpr one_ne_zero (congrFun (mulVec_eq_zero_of_det_ne_zero hDetAlt hDep) 2)
  have hMinorZeroOneNe : α 0 * β 1 - α 1 * β 0 ≠ 0 := by
    intro hZ
    let embAlt : Fin 3 ↪ Fin 5 :=
      ⟨![3, 4, 2], injective_vecThree (by decide) (by decide) (by decide)⟩
    have hDetAlt : (v.submatrix embAlt id)ᵀ.det ≠ 0 := by
      rw [det_transpose]; exact hv.2 embAlt
    have hDep : (v.submatrix embAlt id)ᵀ.mulVec ![-β 1, α 1, β 1 * α 2 - α 1 * β 2] = 0 := by
      ext col
      have hAt3 := congrFun hαEq col
      have hAt4 := congrFun hβEq col
      simp only [mulVec, dotProduct, transpose_apply, VBase, submatrix_apply, id_eq,
        Fin.sum_univ_three] at hAt3 hAt4 ⊢
      have hE0 : embThree 0 = 0 := rfl
      have hE1 : embThree 1 = 1 := rfl
      have hE2 : embThree 2 = 2 := rfl
      rw [hE0, hE1, hE2] at hAt3 hAt4
      dsimp [embAlt]
      rw [← hAt3, ← hAt4]
      calc
        (v 0 col * α 0 + v 1 col * α 1 + v 2 col * α 2) * (-β 1) +
            (v 0 col * β 0 + v 1 col * β 1 + v 2 col * β 2) * α 1 +
            v 2 col * (β 1 * α 2 - α 1 * β 2)
          = -v 0 col * (α 0 * β 1 - α 1 * β 0) := by ring
        _ = 0 := by rw [hZ, mul_zero]
    exact hαOneNe (congrFun (mulVec_eq_zero_of_det_ne_zero hDetAlt hDep) 1)
  let cZero : F := α 0 * β 0 * (α 2 * β 1 - α 1 * β 2)
  let cOne : F := α 1 * β 1 * (α 0 * β 2 - α 2 * β 0)
  let cTwo : F := α 2 * β 2 * (α 1 * β 0 - α 0 * β 1)
  have hcTwoNe : cTwo ≠ 0 := by
    dsimp [cTwo]
    refine mul_ne_zero (mul_ne_zero hαTwoNe hβTwoNe) ?_
    intro hDiffZ
    exact hMinorZeroOneNe (by
      calc
        α 0 * β 1 - α 1 * β 0 = -(α 1 * β 0 - α 0 * β 1) := by ring
        _ = 0 := by rw [hDiffZ, neg_zero])
  let NGen : Matrix (Fin 3) (Fin 3) F :=
    Matrix.of ![![0, cTwo, cOne], ![cTwo, 0, cZero], ![cOne, cZero, 0]]
  let MGen : Matrix (Fin 3) (Fin 3) F := VInv * NGen * VInvᵀ
  have hNGenSymm : NGen.IsSymm := by
    apply Matrix.IsSymm.ext_iff.mpr
    exact forall_fin_three
      (forall_fin_three rfl rfl rfl)
      (forall_fin_three rfl rfl rfl)
      (forall_fin_three rfl rfl rfl)
  have hMGenSymm : MGen.IsSymm := by
    dsimp [MGen]
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hNGenSymm.eq, Matrix.mul_assoc]
  have hVBaseMGen : VBase * MGen * VBaseᵀ = NGen := by
    dsimp [MGen]
    calc
      VBase * (VInv * NGen * VInvᵀ) * VBaseᵀ
        = (VBase * VInv) * NGen * (VInvᵀ * VBaseᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * NGen * 1ᵀ := by rw [← transpose_mul, hVInvRight]
      _ = NGen := by rw [transpose_one, one_mul, mul_one]
  have hQuadTransform : ∀ (M : Matrix (Fin 3) (Fin 3) F) (γ : Fin 3 → F) (w : Fin 3 → F),
      VBaseᵀ.mulVec γ = w →
        dotProduct w (M.mulVec w) = dotProduct γ ((VBase * M * VBaseᵀ).mulVec γ) := by
    intro M γ w hw
    rw [← hw]
    simp only [dotProduct, mulVec, mul_apply, transpose_apply, Fin.sum_univ_three]
    ring
  have hMGenNe : MGen ≠ 0 := by
    intro hMZ
    have hNZ : NGen = 0 := by rw [← hVBaseMGen, hMZ, Matrix.mul_zero, zero_mul]
    have hEntry := congrFun (congrFun hNZ 0) 1
    exact hcTwoNe hEntry
  have hMGenConic : ArcConicMatrix v MGen := by
    refine ⟨hMGenSymm, forall_fin_five ?_ ?_ ?_ ?_ ?_⟩
    · have h0 : VBaseᵀ.mulVec ![1, 0, 0] = v 0 := by
        ext col; simp [mulVec, dotProduct, VBase, embThree, Fin.sum_univ_three]
      rw [hQuadTransform MGen ![1, 0, 0] (v 0) h0, hVBaseMGen]
      simp [NGen, dotProduct, mulVec, Fin.sum_univ_three]
    · have h1 : VBaseᵀ.mulVec ![0, 1, 0] = v 1 := by
        ext col; simp [mulVec, dotProduct, VBase, embThree, Fin.sum_univ_three]
      rw [hQuadTransform MGen ![0, 1, 0] (v 1) h1, hVBaseMGen]
      simp [NGen, dotProduct, mulVec, Fin.sum_univ_three]
    · have h2 : VBaseᵀ.mulVec ![0, 0, 1] = v 2 := by
        ext col; simp [mulVec, dotProduct, VBase, embThree, Fin.sum_univ_three]
      rw [hQuadTransform MGen ![0, 0, 1] (v 2) h2, hVBaseMGen]
      simp [NGen, dotProduct, mulVec, Fin.sum_univ_three]
    · rw [hQuadTransform MGen α (v 3) hαEq, hVBaseMGen]
      simp only [dotProduct, mulVec, Fin.sum_univ_three]
      change α 0 * (0 * α 0 + cTwo * α 1 + cOne * α 2) +
        α 1 * (cTwo * α 0 + 0 * α 1 + cZero * α 2) +
        α 2 * (cOne * α 0 + cZero * α 1 + 0 * α 2) = 0
      dsimp [cZero, cOne, cTwo]
      ring
    · rw [hQuadTransform MGen β (v 4) hβEq, hVBaseMGen]
      simp only [dotProduct, mulVec, Fin.sum_univ_three]
      change β 0 * (0 * β 0 + cTwo * β 1 + cOne * β 2) +
        β 1 * (cTwo * β 0 + 0 * β 1 + cZero * β 2) +
        β 2 * (cOne * β 0 + cZero * β 1 + 0 * β 2) = 0
      dsimp [cZero, cOne, cTwo]
      ring
  refine ⟨MGen, hMGenNe, hMGenConic, fun M ⟨hMSymm, hMDiag⟩ => ?_⟩
  let N : Matrix (Fin 3) (Fin 3) F := VBase * M * VBaseᵀ
  have hNSymm : N.IsSymm := by
    dsimp [N]
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hMSymm.eq, Matrix.mul_assoc]
  have hN00 : N 0 0 = 0 := by
    have h0 : VBaseᵀ.mulVec ![1, 0, 0] = v 0 := by
      ext col; simp [mulVec, dotProduct, VBase, embThree, Fin.sum_univ_three]
    have h := hMDiag 0
    rw [hQuadTransform M ![1, 0, 0] (v 0) h0] at h
    simpa [N, dotProduct, mulVec, Fin.sum_univ_three] using h
  have hN11 : N 1 1 = 0 := by
    have h1 : VBaseᵀ.mulVec ![0, 1, 0] = v 1 := by
      ext col; simp [mulVec, dotProduct, VBase, embThree, Fin.sum_univ_three]
    have h := hMDiag 1
    rw [hQuadTransform M ![0, 1, 0] (v 1) h1] at h
    simpa [N, dotProduct, mulVec, Fin.sum_univ_three] using h
  have hN22 : N 2 2 = 0 := by
    have h2 : VBaseᵀ.mulVec ![0, 0, 1] = v 2 := by
      ext col; simp [mulVec, dotProduct, VBase, embThree, Fin.sum_univ_three]
    have h := hMDiag 2
    rw [hQuadTransform M ![0, 0, 1] (v 2) h2] at h
    simpa [N, dotProduct, mulVec, Fin.sum_univ_three] using h
  have hN10 : N 1 0 = N 0 1 := hNSymm.apply 0 1
  have hN20 : N 2 0 = N 0 2 := hNSymm.apply 0 2
  have hN21 : N 2 1 = N 1 2 := hNSymm.apply 1 2
  have hEqAlpha : α 1 * α 2 * N 1 2 + α 0 * α 2 * N 0 2 + α 0 * α 1 * N 0 1 = 0 := by
    have h := hMDiag 3
    rw [hQuadTransform M α (v 3) hαEq] at h
    change dotProduct α (N.mulVec α) = 0 at h
    simp only [dotProduct, mulVec, Fin.sum_univ_three, hN00, hN11, hN22, hN10, hN20, hN21] at h
    have hTwoMul : (2 : F) * (α 1 * α 2 * N 1 2 + α 0 * α 2 * N 0 2 + α 0 * α 1 * N 0 1) = 0 := by
      calc
        (2 : F) * (α 1 * α 2 * N 1 2 + α 0 * α 2 * N 0 2 + α 0 * α 1 * N 0 1)
          = α 0 * (0 * α 0 + N 0 1 * α 1 + N 0 2 * α 2) +
              α 1 * (N 0 1 * α 0 + 0 * α 1 + N 1 2 * α 2) +
              α 2 * (N 0 2 * α 0 + N 1 2 * α 1 + 0 * α 2) := by ring
        _ = 0 := h
    exact (mul_eq_zero.mp hTwoMul).resolve_left hTwo
  have hEqBeta : β 1 * β 2 * N 1 2 + β 0 * β 2 * N 0 2 + β 0 * β 1 * N 0 1 = 0 := by
    have h := hMDiag 4
    rw [hQuadTransform M β (v 4) hβEq] at h
    change dotProduct β (N.mulVec β) = 0 at h
    simp only [dotProduct, mulVec, Fin.sum_univ_three, hN00, hN11, hN22, hN10, hN20, hN21] at h
    have hTwoMul : (2 : F) * (β 1 * β 2 * N 1 2 + β 0 * β 2 * N 0 2 + β 0 * β 1 * N 0 1) = 0 := by
      calc
        (2 : F) * (β 1 * β 2 * N 1 2 + β 0 * β 2 * N 0 2 + β 0 * β 1 * N 0 1)
          = β 0 * (0 * β 0 + N 0 1 * β 1 + N 0 2 * β 2) +
              β 1 * (N 0 1 * β 0 + 0 * β 1 + N 1 2 * β 2) +
              β 2 * (N 0 2 * β 0 + N 1 2 * β 1 + 0 * β 2) := by ring
        _ = 0 := h
    exact (mul_eq_zero.mp hTwoMul).resolve_left hTwo
  let t : F := N 0 1 * cTwo⁻¹
  have hN01 : N 0 1 = t * cTwo := by
    dsimp [t]
    rw [mul_assoc, inv_mul_cancel₀ hcTwoNe, mul_one]
  have hN02 : N 0 2 = t * cOne := by
    apply mul_left_cancel₀ hcTwoNe
    have hComb :
        β 1 * β 2 * (α 1 * α 2 * N 1 2 + α 0 * α 2 * N 0 2 + α 0 * α 1 * N 0 1) -
          α 1 * α 2 * (β 1 * β 2 * N 1 2 + β 0 * β 2 * N 0 2 + β 0 * β 1 * N 0 1) = 0 := by
      rw [hEqAlpha, hEqBeta, mul_zero, mul_zero, sub_self]
    calc
      cTwo * N 0 2
        = cOne * N 0 1 -
            (β 1 * β 2 * (α 1 * α 2 * N 1 2 + α 0 * α 2 * N 0 2 + α 0 * α 1 * N 0 1) -
              α 1 * α 2 * (β 1 * β 2 * N 1 2 + β 0 * β 2 * N 0 2 + β 0 * β 1 * N 0 1)) := by
            dsimp [cOne, cTwo]; ring
      _ = cOne * (t * cTwo) - 0 := by rw [hComb, hN01]
      _ = cTwo * (t * cOne) := by ring
  have hN12 : N 1 2 = t * cZero := by
    apply mul_left_cancel₀ (mul_ne_zero hαOneNe hαTwoNe)
    calc
      α 1 * α 2 * N 1 2
        = (α 1 * α 2 * N 1 2 + α 0 * α 2 * N 0 2 + α 0 * α 1 * N 0 1) -
            α 0 * α 2 * N 0 2 - α 0 * α 1 * N 0 1 := by ring
      _ = 0 - α 0 * α 2 * (t * cOne) - α 0 * α 1 * (t * cTwo) := by
            rw [hEqAlpha, hN02, hN01]
      _ = α 1 * α 2 * (t * cZero) := by dsimp [cZero, cOne, cTwo]; ring
  have hNEq : N = t • NGen := by
    ext i j
    revert i j
    exact forall_fin_three
      (forall_fin_three (by simp [NGen, hN00]) (by simp [NGen, hN01]) (by simp [NGen, hN02]))
      (forall_fin_three (by simp [NGen, hN10, hN01]) (by simp [NGen, hN11]) (by simp [NGen, hN12]))
      (forall_fin_three (by simp [NGen, hN20, hN02]) (by simp [NGen, hN21, hN12]) (by simp [NGen, hN22]))
  refine ⟨t, ?_⟩
  calc
    M = 1 * M * 1 := by rw [one_mul, mul_one]
    _ = (VInv * VBase) * M * (VInv * VBase)ᵀ := by rw [hVInvLeft, transpose_one]
    _ = VInv * (VBase * M * VBaseᵀ) * VInvᵀ := by
          rw [transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = VInv * (t • NGen) * VInvᵀ := by change VInv * N * VInvᵀ = _; rw [hNEq]
    _ = t • MGen := by
          dsimp [MGen]
          rw [Matrix.mul_smul, smul_mul]

/-- **Projective Plane `5`-Arc Reverse Cayley–Bacharach (`(k, e, m) = (3, 1, 5)`)**:
over every field `F` with `(2 : F) ≠ 0` and every `5`-arc `v : Matrix (Fin 5) (Fin 3) F`, the left
kernel of `chowdhury v 1` is `1`-dimensional (`≃ₗ[F] F`), spanned by the unique conic passing
through all `5` arc points. -/
noncomputable def chowdhury_plane_fiveArc_leftKernel_linearEquiv {F : Type*} [Field F]
    (hTwo : (2 : F) ≠ 0) {v : Matrix (Fin 5) (Fin 3) F} (hv : IsArc v) :
    F ≃ₗ[F] chowdhuryLeftKernelSubmodule (b := 2) (e := 1) v := by
  let hEx := exists_fiveArc_conic_generator hTwo hv
  let MGen : Matrix (Fin 3) (Fin 3) F := Classical.choose hEx
  have hSpec := Classical.choose_spec hEx
  let spanMap : F →ₗ[F] arcConicSubmodule v :=
    { toFun := fun t => t • ⟨MGen, hSpec.2.1⟩
      map_add' := fun t₁ t₂ => add_smul t₁ t₂ _
      map_smul' := fun a t => by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
  have hBij : Function.Bijective spanMap := by
    refine ⟨?_, ?_⟩
    · intro t₁ t₂ hEq
      have hVal : t₁ • MGen = t₂ • MGen := congrArg Subtype.val hEq
      have hSub : (t₁ - t₂) • MGen = 0 := by rw [sub_smul, hVal, sub_self]
      by_contra hNe
      have hMZ : MGen = 0 := by
        rw [← inv_smul_smul₀ (sub_ne_zero.mpr hNe) MGen, hSub, smul_zero]
      exact hSpec.1 hMZ
    · rintro ⟨M, hMConic⟩
      obtain ⟨t, ht⟩ := hSpec.2.2 M hMConic
      exact ⟨t, Subtype.ext ht.symm⟩
  exact (LinearEquiv.ofBijective spanMap hBij).trans
    (chowdhury_plane_dualDegreeOne_conic_linearEquiv rfl hv)

/-- **Projective Plane Symmetric-Bilinear Criterion (`b = 2`, `m = e + 4`)**: over any field `F`,
`chowdhury v e` on a planar `(e + 4)`-arc `v` admits a nonzero left-kernel vector if and only if
there exists a nonzero symmetric `3 × 3` matrix `M` satisfying `ArcConicMatrix v M` (which in
characteristic `≠ 2` is a projective plane conic through `v`, whereas in characteristic `2` it is
satisfied universally by the `3`-dimensional space of alternating `3 × 3` bilinear forms). -/
theorem chowdhury_plane_dualDegreeOne_nonzero_leftKernel_iff_conic {F : Type*} [Field F]
    {m e : ℕ} (hm : m = e + 4) {v : Matrix (Fin m) (Fin 3) F} (hv : IsArc v) :
    (∃ y : Row m 2 → F, y ≠ 0 ∧ (chowdhury (b := 2) v e)ᵀ.mulVec y = 0) ↔
      ∃ M : Matrix (Fin 3) (Fin 3) F, M ≠ 0 ∧ ArcConicMatrix v M := by
  let eqv := chowdhury_plane_dualDegreeOne_conic_linearEquiv hm hv
  constructor
  · rintro ⟨y, hyNe, hyKer⟩
    let Msub := eqv.symm ⟨y, hyKer⟩
    refine ⟨Msub.1, ?_, Msub.2⟩
    intro hMZ
    apply hyNe
    have hSubZ : Msub = 0 := Subtype.ext hMZ
    have hImgZ : eqv Msub = 0 := by rw [hSubZ, map_zero]
    have hOrig : eqv Msub = ⟨y, hyKer⟩ := eqv.apply_symm_apply ⟨y, hyKer⟩
    rw [hOrig] at hImgZ
    exact congrArg Subtype.val hImgZ
  · rintro ⟨M, hMNe, hMConic⟩
    let ySub := eqv ⟨M, hMConic⟩
    refine ⟨ySub.1, ?_, ySub.2⟩
    intro hyZ
    apply hMNe
    have hSubZ : ySub = 0 := Subtype.ext hyZ
    have hPreZ : eqv.symm ySub = 0 := by rw [hSubZ, map_zero]
    have hOrig : eqv.symm ySub = ⟨M, hMConic⟩ := eqv.symm_apply_apply ⟨M, hMConic⟩
    rw [hOrig] at hPreZ
    exact congrArg Subtype.val hPreZ

/-- In characteristic `2`, every planar `(e + 4)`-arc `v` in `PG(2, F)` admits a nonzero
left-kernel vector for `chowdhury v e` (even when `m ≥ 6` points do not lie on any plane conic),
coming from the `3`-dimensional alternating bilinear-form kernel
`chowdhury_plane_dualDegreeOne_charTwo_linearEquiv`. -/
theorem chowdhury_plane_dualDegreeOne_charTwo_nonzero_leftKernel {F : Type*} [Field F]
    [CharP F 2] {m e : ℕ} (hm : m = e + 4) {v : Matrix (Fin m) (Fin 3) F} (hv : IsArc v) :
    ∃ y : Row m 2 → F, y ≠ 0 ∧ (chowdhury (b := 2) v e)ᵀ.mulVec y = 0 := by
  let eqv := chowdhury_plane_dualDegreeOne_charTwo_linearEquiv hm hv
  let u : Fin 3 → F := ![1, 0, 0]
  refine ⟨(eqv u).1, ?_, (eqv u).2⟩
  intro hZero
  have hSubZero : eqv u = 0 := Subtype.ext hZero
  have huZero : u = 0 := eqv.injective (hSubZero.trans (map_zero eqv).symm)
  exact one_ne_zero (congrFun huZero 0)

theorem forall_fin_six {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3
    (Fin.cases h4 (Fin.cases h5 fun i => i.elim0)))))

/-- Homogeneous degree-`2` polynomial evaluation of a `6`-coefficient ternary quadratic form
`c₀ X₀² + c₁ X₁² + c₂ X₂² + c₃ X₀ X₁ + c₄ X₀ X₂ + c₅ X₁ X₂` on `x : Fin 3 → F`. -/
def evalTernaryQuadForm {F : Type*} [CommRing F] (c : Fin 6 → F) (x : Fin 3 → F) : F :=
  c 0 * (x 0) ^ 2 + c 1 * (x 1) ^ 2 + c 2 * (x 2) ^ 2 +
    c 3 * x 0 * x 1 + c 4 * x 0 * x 2 + c 5 * x 1 * x 2

/-- Coordinate-true geometric predicate that all `m` points of a planar configuration
`v : Matrix (Fin m) (Fin 3) F` lie on a common projective plane conic (a nonzero `6`-coefficient
homogeneous ternary quadratic form, valid in every characteristic including characteristic `2`). -/
def LiesOnPlaneConic {F : Type*} [CommRing F] {m : ℕ}
    (v : Matrix (Fin m) (Fin 3) F) : Prop :=
  ∃ c : Fin 6 → F, c ≠ 0 ∧ ∀ i : Fin m, evalTernaryQuadForm c (v i) = 0

/-- Over any field `F` with `(2 : F) ≠ 0`, a planar configuration `v` admits a nonzero symmetric
`3 × 3` matrix satisfying `ArcConicMatrix v M` if and only if `v` lies on a genuine `6`-coefficient
projective plane conic (`LiesOnPlaneConic v`). -/
theorem exists_arcConicMatrix_iff_liesOnPlaneConic {F : Type*} [Field F]
    (hTwo : (2 : F) ≠ 0) {m : ℕ} (v : Matrix (Fin m) (Fin 3) F) :
    (∃ M : Matrix (Fin 3) (Fin 3) F, M ≠ 0 ∧ ArcConicMatrix v M) ↔ LiesOnPlaneConic v := by
  constructor
  · rintro ⟨M, hMNe, hMSymm, hMDiag⟩
    let c : Fin 6 → F := ![M 0 0, M 1 1, M 2 2, 2 * M 0 1, 2 * M 0 2, 2 * M 1 2]
    have hM10 : M 1 0 = M 0 1 := hMSymm.apply 0 1
    have hM20 : M 2 0 = M 0 2 := hMSymm.apply 0 2
    have hM21 : M 2 1 = M 1 2 := hMSymm.apply 1 2
    refine ⟨c, ?_, fun i => ?_⟩
    · intro hcZ
      apply hMNe
      have h00 : M 0 0 = 0 := congrFun hcZ 0
      have h11 : M 1 1 = 0 := congrFun hcZ 1
      have h22 : M 2 2 = 0 := congrFun hcZ 2
      have h01 : M 0 1 = 0 := (mul_eq_zero.mp (congrFun hcZ 3)).resolve_left hTwo
      have h02 : M 0 2 = 0 := (mul_eq_zero.mp (congrFun hcZ 4)).resolve_left hTwo
      have h12 : M 1 2 = 0 := (mul_eq_zero.mp (congrFun hcZ 5)).resolve_left hTwo
      ext r s
      revert r s
      exact forall_fin_three
        (forall_fin_three h00 h01 h02)
        (forall_fin_three (hM10.trans h01) h11 h12)
        (forall_fin_three (hM20.trans h02) (hM21.trans h12) h22)
    · have hQuad : evalTernaryQuadForm c (v i) = dotProduct (v i) (M.mulVec (v i)) := by
        simp only [evalTernaryQuadForm, dotProduct, mulVec, Fin.sum_univ_three, c]
        dsimp
        rw [hM10, hM20, hM21]
        ring
      rw [hQuad, hMDiag i]
  · rintro ⟨c, hcNe, hcVan⟩
    let inv2 : F := (2 : F)⁻¹
    let M : Matrix (Fin 3) (Fin 3) F :=
      Matrix.of ![![c 0, inv2 * c 3, inv2 * c 4],
                  ![inv2 * c 3, c 1, inv2 * c 5],
                  ![inv2 * c 4, inv2 * c 5, c 2]]
    have hInvNe : inv2 ≠ 0 := inv_ne_zero hTwo
    refine ⟨M, ?_, ?_, fun i => ?_⟩
    · intro hMZ
      apply hcNe
      have hc0 : c 0 = 0 := congrFun (congrFun hMZ 0) 0
      have hc1 : c 1 = 0 := congrFun (congrFun hMZ 1) 1
      have hc2 : c 2 = 0 := congrFun (congrFun hMZ 2) 2
      have hc3 : c 3 = 0 := (mul_eq_zero.mp (congrFun (congrFun hMZ 0) 1)).resolve_left hInvNe
      have hc4 : c 4 = 0 := (mul_eq_zero.mp (congrFun (congrFun hMZ 0) 2)).resolve_left hInvNe
      have hc5 : c 5 = 0 := (mul_eq_zero.mp (congrFun (congrFun hMZ 1) 2)).resolve_left hInvNe
      ext k
      revert k
      exact forall_fin_six hc0 hc1 hc2 hc3 hc4 hc5
    · apply Matrix.IsSymm.ext_iff.mpr
      exact forall_fin_three
        (forall_fin_three rfl rfl rfl)
        (forall_fin_three rfl rfl rfl)
        (forall_fin_three rfl rfl rfl)
    · have hTwoInv : (2 : F) * inv2 = 1 := mul_inv_cancel₀ hTwo
      have hQuad : dotProduct (v i) (M.mulVec (v i)) = evalTernaryQuadForm c (v i) := by
        simp only [dotProduct, mulVec, Fin.sum_univ_three, evalTernaryQuadForm, M]
        dsimp
        calc
          v i 0 * (c 0 * v i 0 + inv2 * c 3 * v i 1 + inv2 * c 4 * v i 2) +
              v i 1 * (inv2 * c 3 * v i 0 + c 1 * v i 1 + inv2 * c 5 * v i 2) +
              v i 2 * (inv2 * c 4 * v i 0 + inv2 * c 5 * v i 1 + c 2 * v i 2)
            = c 0 * (v i 0) ^ 2 + c 1 * (v i 1) ^ 2 + c 2 * (v i 2) ^ 2 +
                ((2 : F) * inv2) * (c 3 * v i 0 * v i 1 + c 4 * v i 0 * v i 2 + c 5 * v i 1 * v i 2) := by
                  ring
          _ = c 0 * (v i 0) ^ 2 + c 1 * (v i 1) ^ 2 + c 2 * (v i 2) ^ 2 +
                c 3 * v i 0 * v i 1 + c 4 * v i 0 * v i 2 + c 5 * v i 1 * v i 2 := by
                  rw [hTwoInv, one_mul]
                  ring
      rw [hQuad, hcVan i]

/-- **Projective Plane Conic Criterion (`b = 2`, `m = e + 4`, `(2 : F) ≠ 0`)**:
over every field `F` with `(2 : F) ≠ 0`, `chowdhury v e` on a planar `(e + 4)`-arc `v` in `PG(2, F)`
admits a nonzero left-kernel vector if and only if all `e + 4` points of `v` lie on a genuine
`6`-coefficient projective plane conic (`LiesOnPlaneConic v`). -/
theorem chowdhury_plane_dualDegreeOne_nonzero_leftKernel_iff_liesOnPlaneConic
    {F : Type*} [Field F] (hTwo : (2 : F) ≠ 0) {m e : ℕ} (hm : m = e + 4)
    {v : Matrix (Fin m) (Fin 3) F} (hv : IsArc v) :
    (∃ y : Row m 2 → F, y ≠ 0 ∧ (chowdhury (b := 2) v e)ᵀ.mulVec y = 0) ↔
      LiesOnPlaneConic v :=
  (chowdhury_plane_dualDegreeOne_nonzero_leftKernel_iff_conic hm hv).trans
    (exists_arcConicMatrix_iff_liesOnPlaneConic hTwo v)

end DualDegreeOnePlaneConic

end TruthMines.ChowdhuryBinaryFormDuality
