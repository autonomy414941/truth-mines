import TruthMines.Frontier
import TruthMines.ChowdhuryBinaryFormDuality.FrobeniusSlackAndThresholdExcess
import TruthMines.ChowdhuryBinaryFormDuality.HigherDimDualDegreeOneRigidity
import TruthMines.ChowdhuryBinaryFormDuality.SubArcTransferAndGeneralRigidity

/-!
# Frontier Questions on Local GRS Binary-Form Duality and Zero-Slack Chowdhury Rigidity

This module registers structural theorems of
`TruthMines.ChowdhuryBinaryFormDuality` — characteristic-free local GRS binary-form duality,
projective-plane dual-degree-one conic vs. characteristic-`2` alternating-form duality, and
universal Gale–Plücker complement-determinant left kernels paired with characteristic-free
individual-arc sub-arc/quotient transfers — together with the open characteristic-three zero-slack
normal-rational-curve rigidity conjecture (`H4*(k)` for `k ≥ 6`) in the Truth Mines frontier
registry.

Positive-characteristic full-row-rank cases already covered by Xiang Fan (*arXiv:2610.03740v2*,
Section 4.4, Theorem 4.4) and classical zero-excess subset-incidence invertibility (Gottlieb 1966;
Wilson 1990), as well as elementary integer-division corollaries of Fan's threshold gap, are proved
in the supporting modules with explicit prior-art attribution rather than registered as
`@[open_question]` frontier claims.
-/

set_option autoImplicit false

namespace TruthMines.ChowdhuryBinaryFormDuality

open Finset Matrix TruthMines.ArcMatrix TruthMines.ChowdhuryArcMatrixRankSeparation

/-- Characteristic-free local GRS binary-form duality for the left kernel of Chowdhury's lifted
arc matrix `M_v^{↑e}` across all fields, ambient dimensions, lift degrees, and dual degrees. -/
@[open_question, search_keys "Chowdhury inclusion matrix" "MDS conjecture" "generalized Reed-Solomon duality" "quotient binary form"]
def CharacteristicFreeLocalBinaryFormDuality : Prop :=
  ∀ (F : Type) [Field F] (m b e d : ℕ), m = b + e + 1 + d →
    ∀ (v : Matrix (Fin m) (Fin (b + 1)) F), IsArc v →
      ∀ y : Row m b → F,
        (chowdhury v e)ᵀ.mulVec y = 0 ↔
          ∀ (S : Finset (Fin m)) (hS : S.card + 1 = b),
            ∃! g : (Fin (b + 1) → F) → F,
              IsQuotientBinaryForm v hS d g ∧
                ∀ (i : Fin m) (hi : i ∉ S),
                  rescaledWeight v y ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ =
                    (insertSign F S i) ^ (d + 1) * g (v i)

theorem characteristicFreeLocalBinaryFormDuality_proved :
    CharacteristicFreeLocalBinaryFormDuality :=
  fun _ _ _ _ _ _ hm _ hv y => chowdhury_leftKernel_iff_local_binaryForm hm hv y

/-- Dual-degree-one (`d = 1`, `m = b + e + 2`) geometric conic criterion and small-characteristic
rank-deficiency classification strictly outside Xiang Fan's positive-characteristic full-row-rank
range (`b ≥ 3` and `(e + 1)(p - 2) ≥ 2`, *arXiv:2610.03740v2*, Theorem 4.4):
1. Below Fan's dimension threshold (`b = 2`, `m = e + 4`) over every field `F` with `(2 : F) ≠ 0`,
   `chowdhury v e` on a planar `(e + 4)`-arc `v` in `PG(2, F)` has a nonzero left-kernel vector if
   and only if all `e + 4` arc points lie on a `6`-coefficient projective plane conic
   (`LiesOnPlaneConic v`);
2. In characteristic `2` (`[CharP F 2]`, where `(e + 1)(2 - 2) = 0 < 2`), for **every** projective
   dimension `b ≥ 1` and **every** excess `e ≥ 0` (`m = b + e + 2`), every `m`-arc `v` in `PG(b, F)`
   admits a nonzero left-kernel vector (with `b + 1` linearly independent point-minor kernel
   vectors via `chowdhury_dualDegreeOne_charTwo_pointKernel_linearIndependent`);
3. At zero excess (`e = 0`, `m = b + 2`) in characteristic `3` (`[CharP F 3]`, `b ≥ 3`, where Fan's
   quantity `(0 + 1)(3 - 2) = 1 < 2` fails by `1`), the left kernel of `chowdhury v 0` is the exact
   `1`-dimensional subspace of constant vectors `C ↦ κ`. -/
@[open_question, search_keys "Chowdhury arc matrix" "Cayley-Bacharach conic" "planar arc" "characteristic two dichotomy"]
def ProjectivePlaneDualDegreeOneConicCriterion : Prop :=
  (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
    ∀ (m e : ℕ), m = e + 4 →
      ∀ (v : Matrix (Fin m) (Fin 3) F), IsArc v →
        ((∃ y : Row m 2 → F, y ≠ 0 ∧ (chowdhury (b := 2) v e)ᵀ.mulVec y = 0) ↔
          LiesOnPlaneConic v)) ∧
  (∀ (F : Type) [Field F] [CharP F 2] (m b e : ℕ), 1 ≤ b → m = b + e + 2 →
    ∀ (v : Matrix (Fin m) (Fin (b + 1)) F), IsArc v →
      ∃ y : Row m b → F, y ≠ 0 ∧ (chowdhury v e)ᵀ.mulVec y = 0) ∧
  (∀ (F : Type) [Field F] [CharP F 3] (m b : ℕ), 3 ≤ b → m = b + 2 →
    ∀ (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F),
      ((chowdhury v 0)ᵀ.mulVec y = 0 ↔ ∃ κ : F, ∀ C : Row m b, y C = κ))

theorem projectivePlaneDualDegreeOneConicCriterion_proved :
    ProjectivePlaneDualDegreeOneConicCriterion :=
  ⟨fun _ _ hTwo _ _ hm _ hv =>
      chowdhury_plane_dualDegreeOne_nonzero_leftKernel_iff_liesOnPlaneConic hTwo hm hv,
   fun _ _ _ _ _ _ hb hm _ hv =>
      chowdhury_dualDegreeOne_charTwo_nonzero_leftKernel hb hm hv,
   fun _ _ _ _ _ hb hm v y =>
      chowdhury_higherDim_dualDegreeOne_zeroExcess_charThree_leftKernel_iff hb hm v y⟩

/-- Universal all-field Gale–Plücker complement-determinant left kernel at `(b, e = 1, m = 2 b + 1)`
(`b = d + 1`, establishing sharpness of the projective-dimension threshold `b ≥ d + 2` in every
characteristic) together with characteristic-free functorial sub-arc deletion and projective
point-contraction left-kernel transfers (`subArc_leftKernel_transfer` and
`contracted_leftKernel_transfer`) over every field `F`. -/
@[open_question, search_keys "Chowdhury arc matrix" "Gale complement minor" "sub-arc left-kernel transfer" "projective quotient transfer"]
def UniversalGaleComplementKernelAndFunctorialTransfers : Prop :=
  (∀ (F : Type) [Field F] (b : ℕ), 1 ≤ b →
    ∀ (v : Matrix (Fin (2 * b + 1)) (Fin (b + 1)) F), IsArc v →
      (chowdhury v 1)ᵀ.mulVec (galeComplementKernelVec v) = 0 ∧
        ∀ C : Row (2 * b + 1) b, galeComplementKernelVec v C ≠ 0) ∧
  (∀ (F : Type) [Field F] (m mSub b e eSub d : ℕ),
    1 ≤ b → m = b + e + 1 + d → mSub = b + eSub + 1 + d →
      ∀ (v : Matrix (Fin m) (Fin (b + 1)) F), IsArc v →
        ∀ (J : Finset (Fin m)) (hJ : J.card = mSub) (y : Row m b → F),
          (chowdhury v e)ᵀ.mulVec y = 0 →
            (chowdhury (subArcMatrix v hJ) eSub)ᵀ.mulVec
              (subArcTransferredKernelVec v hJ y) = 0) ∧
  (∀ (F : Type) [Field F] (m b e d : ℕ),
    1 ≤ b → m = b + e + 1 + d →
      ∀ (v : Matrix (Fin (m + 1)) (Fin (b + 2)) F), IsArc v →
        ∀ (w : Fin (m + 1)) (cPivot : Fin (b + 2)), v w cPivot ≠ 0 →
          ∀ (y : Row (m + 1) (b + 1) → F),
            (chowdhury v e)ᵀ.mulVec y = 0 →
              (chowdhury (contractedArcMatrix v w cPivot) e)ᵀ.mulVec
                (contractedTransferredKernelVec v w cPivot d y) = 0)

theorem universalGaleComplementKernelAndFunctorialTransfers_proved :
    UniversalGaleComplementKernelAndFunctorialTransfers :=
  ⟨fun _ _ _ hb _ hv =>
      ⟨galeComplementKernelVec_in_leftKernel hb _, galeComplementKernelVec_ne_zero_of_isArc hv⟩,
   fun _ _ _ _ _ _ _ _ hb hm hmSub _ hv _ hJ _ hy =>
      subArc_leftKernel_transfer hb hm hmSub hv hJ hy,
   fun _ _ _ _ _ _ hb hm _ hv w _ hcPivot _ hy =>
      contracted_leftKernel_transfer hb hm hv w hcPivot hy⟩

/-- **Open Frontier Conjecture (Characteristic-Three Zero-Slack Rigidity for `k ≥ 6`)**:
over any field `F` of characteristic `3` and any ambient dimension `k ≥ 6` (where `b = k - 1`,
`e = k - 4`, `m = 3 k - 7`, Frobenius-socle slack is `0`, and local GRS dual degree is `d = k - 3`;
starting with `H_4^*(6)` on `11`-arcs in `PG(5, F)` at `b = 5, e = 2, d = 3`), a `(3 k - 7)`-arc `v`
in `PG(k - 1, F)` has rank-deficient `chowdhury v (k - 4)` if and only if `v` lies on a normal
rational curve (`IsNormalRationalSubarc v`).
(The base case `k = 5`, i.e. `H_4^*(5)` on `8`-arcs in `PG(4, F)`, is settled in
`TruthMines.ArcMatrixKernelRigidity.h4star5_char_three_iff`; the reverse implication for normal rational subarcs is proved for
all `k ≥ 5` in `charThree_firstOpen_level_nrc_rank_deficient`.) -/
@[open_question, search_keys "MDS conjecture characteristic three" "Chowdhury matrix rank deficiency" "normal rational curve rigidity" "zero Frobenius slack"]
def CharThreeZeroSlackNormalRationalRigidityConjecture : Prop :=
  ∀ (F : Type) [Field F] [CharP F 3] (k : ℕ), 6 ≤ k →
    ∀ (v : Matrix (Fin (3 * k - 7)) (Fin ((k - 1) + 1)) F), IsArc v →
      ((chowdhury v (k - 4)).rank < Fintype.card (Row (3 * k - 7) (k - 1)) ↔
        IsNormalRationalSubarc v)

end TruthMines.ChowdhuryBinaryFormDuality
