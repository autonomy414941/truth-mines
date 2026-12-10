import TruthMines.Frontier
import TruthMines.ArcMatrixKernelRigidity.Main

set_option autoImplicit false

/-!
# Registered Questions for `TruthMines.ArcMatrixKernelRigidity`
-/

namespace TruthMines.ArcMatrixKernelRigidity

open Matrix

/-- Complete normal-rational-curve characterization of rank deficiency in Chowdhury's lifted
arc matrix `M_v^{↑1}` on eight-arcs in `PG(4, K)` in characteristic three, together with
unconditional full row rank on all eight-arcs outside characteristics two and three. -/
@[open_question, search_keys "Chowdhury arc matrix" "normal rational quartic" "eight-arc" "MDS conjecture"]
def EightArcChowdhuryKernelRigidity : Prop :=
  (∀ (K : Type) [Field K] [CharP K 3] (v : Fin 8 → Fin 5 → K),
    TruthMines.ArcMatrix.IsArc (Matrix.of v) →
      ((∃ y : Finset (Fin 8) → K,
          (∃ C : TruthMines.ArcMatrix.Row 8 4, y C.val ≠ 0) ∧
          (TruthMines.ArcMatrix.chowdhury (Matrix.of v) 1)ᵀ.mulVec
            (fun C : TruthMines.ArcMatrix.Row 8 4 => y C.val) = 0) ↔
        LiesOnNRC v)) ∧
  (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
    ∀ (v : Fin 8 → Fin 5 → K),
      TruthMines.ArcMatrix.IsArc (Matrix.of v) →
      ∀ (y : Finset (Fin 8) → K),
        (TruthMines.ArcMatrix.chowdhury (Matrix.of v) 1)ᵀ.mulVec
          (fun C : TruthMines.ArcMatrix.Row 8 4 => y C.val) = 0 →
        ∀ C : TruthMines.ArcMatrix.Row 8 4, y C.val = 0)

theorem eightArcChowdhuryKernelRigidity_proved : EightArcChowdhuryKernelRigidity := by
  refine ⟨fun K _ _ v hv => ?_, fun K _ h2 h3 v hv y hy C => ?_⟩
  · have hv' : IsArc v := (isArc_iff_core_isArc (by decide) v).mpr hv
    rw [← h4star5_char_three_exact_characterization hv']
    constructor
    · rintro ⟨y, ⟨C, hne⟩, hmul⟩
      exact ⟨y, ⟨C.val, C.property, hne⟩,
        (inChowdhuryLeftKernel_iff_core_chowdhury v y).mpr hmul⟩
    · rintro ⟨y, ⟨C, hC, hne⟩, hker⟩
      exact ⟨y, ⟨⟨C, hC⟩, hne⟩,
        (inChowdhuryLeftKernel_iff_core_chowdhury v y).mp hker⟩
  · have hv' : IsArc v := (isArc_iff_core_isArc (by decide) v).mpr hv
    have hker : InChowdhuryLeftKernel v 1 y :=
      (inChowdhuryLeftKernel_iff_core_chowdhury v y).mpr hy
    exact h4star5_full_row_rank_outside_char_two_three h2 h3 hv' hker C.val C.property

/-- Proposed three-defect normal-rational-curve stratification for rank-deficient `M_v^{↑1}`
on twelve-arcs in `PG(6, F)`: every twelve-arc with nontrivial `M_v^{↑1}` left kernel contains
a ten-point subarc lying on a normal rational sextic curve. Refuted over `GaloisField 3 12`. -/
@[open_question, search_keys "Chowdhury arc matrix" "projected normal rational curve" "subarc rigidity" "MDS conjecture"]
def ProjectedNrcDefectStratificationThree : Prop :=
  ∀ (K : Type) [Field K] (v : Fin 12 → Fin 7 → K), IsArc v →
    (∃ y : Finset (Fin 12) → K,
      (∃ C : Finset (Fin 12), C.card = 6 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel v 1 y) →
    ∃ f : Fin 10 ↪ Fin 12, LiesOnNRC (fun i => v (f i))

theorem projectedNrcDefectStratificationThree_refuted :
    ¬ ProjectedNrcDefectStratificationThree := by
  intro hconj
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨v, hv, hker, hno⟩ := refutation_of_conjecture_D3
  obtain ⟨f, hf⟩ := hconj (GaloisField 3 12) v hv hker
  exact hno f hf

/-- Cayley–Bacharach degree-`e` hypersurface form relations induce left-kernel vectors of
Chowdhury's arc matrix `M_v^{↑e}` in all characteristics and vanish identically on projective
`m`-arcs throughout `r + 2 ≤ m ≤ e (r + 1) + 1` (yielding vanishing at the one-step `H4*`
threshold `m = 3 r - 1`, `e = r - 2` for `r ≥ 4` as a corollary). -/
@[open_question, search_keys "Chowdhury arc matrix" "Cayley-Bacharach" "hypersurface form relation" "MDS conjecture"]
def FormRelationChowdhuryKernelsAndArcVanishing : Prop :=
  (∀ (K : Type) [Field K] {m r e : ℕ} (v : Fin m → Fin (r + 2) → K),
    Even e → 0 < e → ∀ {c : Fin m → K}, IsFormRelation v e c →
      InChowdhuryLeftKernel v e (fun C => ∏ j ∈ C, c j)) ∧
  (∀ (K : Type) [Field K] {m r e : ℕ} (v : Fin m → Fin (r + 2) → K),
    Odd e → ∀ {c : Fin (r + 1) → Fin m → K}, (∀ a, IsFormRelation v e (c a)) →
      InChowdhuryLeftKernel v e (relationMinor c)) ∧
  (∀ (K : Type) [Field K] {m r e : ℕ} (v : Fin m → Fin (r + 2) → K),
    IsArc v → r + 2 ≤ m → m ≤ e * (r + 1) + 1 →
      ∀ {c : Fin m → K}, IsFormRelation v e c → c = 0) ∧
  (∀ (K : Type) [Field K] {r : ℕ}, 4 ≤ r →
    ∀ (v : Fin (3 * r - 1) → Fin (r + 2) → K), IsArc v →
      ∀ {c : Fin (3 * r - 1) → K}, IsFormRelation v (r - 2) c → c = 0)

theorem formRelationChowdhuryKernelsAndArcVanishing_proved :
    FormRelationChowdhuryKernelsAndArcVanishing := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ m r e v he hePos c hc
    exact formRelation_product_mem_chowdhuryLeftKernel v he hePos hc
  · intro K _ m r e v he c hc
    exact formRelation_minor_mem_chowdhuryLeftKernel v he hc
  · intro K _ m r e v hv hmr hm c hc
    exact formRelation_eq_zero_of_isArc v hv hmr hm hc
  · intro K _ r hr v hv c hc
    exact formRelation_eq_zero_at_h4star_level hr v hv hc

end TruthMines.ArcMatrixKernelRigidity
