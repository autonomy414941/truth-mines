module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import TruthMines.Core.Automata.Basic

/-!
# Rational Pushforward Operators and Krylov Variation Stabilization on Finite Automata

Shared rational linear-algebraic machinery for complete deterministic finite automata:
- `indicatorVec`: rational `0`/`1` indicator vector of a state subset `S ⊆ Q`.
- `Automaton.pushMap`: linear pushforward operator `P_w : (Q → ℚ) →ₗ[ℚ] (Q → ℚ)` along a word `w`,
  together with functoriality (`pushMap_nil`, `pushMap_append`), positivity (`pushMap_nonneg`),
  pushforward-preimage duality (`sum_pushMap_eq_sum_preimage`, `sum_univ_pushMap`), and indicator
  transport under subset-injective or resetting words.
- `Automaton.variations`: the rational Krylov difference-variation filtration
  `span_ℚ {P_w p - p : |w| ≤ k}`, dimension growth before stabilization (`orbit_growth`),
  full-orbit spanning within length `|Q|` (`mem_short_variations`), subspace stabilization for
  subset transversals (`subspace_stabilization_obstruction`), and preimage-sum propagation from
  short words to arbitrary words (`sum_preimage_eq_of_short`).
-/

@[expose] public section

namespace TruthMines.Core.Automata

open scoped BigOperators
open Finset Module

section Krylov

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Rational indicator vector of a state subset `S ⊆ Q`. -/
def indicatorVec (S : Finset Q) : Q → ℚ :=
  fun q => if q ∈ S then 1 else 0

namespace Automaton

/-- Linear pushforward operator `P_w : (Q → ℚ) →ₗ[ℚ] (Q → ℚ)` induced by `A.eval · w`. -/
def pushMap (A : Automaton Q α) (w : List α) : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun z dst := ∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), z src
  map_add' zL zR := by
    ext dst
    simp [Finset.sum_add_distrib]
  map_smul' scalar z := by
    ext dst
    simp [smul_eq_mul, Finset.mul_sum]

@[simp]
lemma pushMap_nil (A : Automaton Q α) (z : Q → ℚ) :
    A.pushMap [] z = z := by
  ext dst
  change (∑ src ∈ Finset.univ.filter (fun p : Q => p = dst), z src) = z dst
  rw [Finset.sum_eq_single dst]
  · intro other hMem hNe
    exact absurd (Finset.mem_filter.mp hMem).2 hNe
  · intro hNotIn
    simp at hNotIn

lemma pushMap_append (A : Automaton Q α) (firstWord secondWord : List α) (z : Q → ℚ) :
    A.pushMap (firstWord ++ secondWord) z = A.pushMap secondWord (A.pushMap firstWord z) := by
  ext finalDst
  change (∑ src ∈ Finset.univ.filter (fun p => A.eval p (firstWord ++ secondWord) = finalDst),
      z src) =
    ∑ mid ∈ Finset.univ.filter (fun m => A.eval m secondWord = finalDst),
      ∑ src ∈ Finset.univ.filter (fun p => A.eval p firstWord = mid), z src
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext src
    simp [Automaton.eval_append]
  · intro midA _ midB _ hNe
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro src hInA hInB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hInA hInB
    exact hNe (hInA.symm.trans hInB)

lemma pushMap_nonneg (A : Automaton Q α) {p : Q → ℚ} (hp : ∀ x, 0 ≤ p x)
    (w : List α) (y : Q) :
    0 ≤ A.pushMap w p y :=
  Finset.sum_nonneg fun x _ => hp x

/-- Pushforward-preimage duality: summing `A.pushMap w p` over `F` equals summing `p` over
`A.preimage F w`. -/
lemma sum_pushMap_eq_sum_preimage (A : Automaton Q α) (p : Q → ℚ) (w : List α) (F : Finset Q) :
    ∑ y ∈ F, A.pushMap w p y = ∑ x ∈ A.preimage F w, p x := by
  simp only [pushMap, LinearMap.coe_mk, AddHom.coe_mk, preimage, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- Total mass conservation under `A.pushMap w`. -/
lemma sum_univ_pushMap (A : Automaton Q α) (w : List α) (p : Q → ℚ) :
    ∑ y : Q, A.pushMap w p y = ∑ x : Q, p x :=
  Finset.sum_fiberwise Finset.univ (fun x => A.eval x w) p

lemma pushMap_indicatorVec_of_card_eq (A : Automaton Q α) (S : Finset Q) (w : List α)
    (hCard : (A.image S w).card = S.card) :
    A.pushMap w (indicatorVec S) = indicatorVec (A.image S w) := by
  have hInjOn : Set.InjOn (fun q => A.eval q w) (S : Set Q) :=
    Finset.injOn_of_card_image_eq hCard
  ext dst
  change (∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), indicatorVec S src) =
    indicatorVec (A.image S w) dst
  by_cases hInImg : dst ∈ A.image S w
  · rcases A.mem_image.mp hInImg with ⟨witness, hWitnessInS, hWitnessEval⟩
    rw [Finset.sum_eq_single witness]
    · simp [indicatorVec, hWitnessInS, hInImg]
    · intro other hOtherFilter hOtherNe
      have hOtherEval : A.eval other w = dst := (Finset.mem_filter.mp hOtherFilter).2
      have hOtherNotInS : other ∉ S := by
        intro hOtherInS
        exact hOtherNe (hInjOn hOtherInS hWitnessInS (hOtherEval.trans hWitnessEval.symm))
      simp [indicatorVec, hOtherNotInS]
    · intro hNotInFilter
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ witness, hWitnessEval⟩) hNotInFilter
  · simp only [indicatorVec, hInImg, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro src hSrcFilter
    have hSrcEval : A.eval src w = dst := (Finset.mem_filter.mp hSrcFilter).2
    have hSrcNotInS : src ∉ S :=
      fun hSrcInS => hInImg (A.mem_image.mpr ⟨src, hSrcInS, hSrcEval⟩)
    simp [hSrcNotInS]

lemma pushMap_indicatorVec_of_reset (A : Automaton Q α) (S : Finset Q) (w : List α)
    {target : Q} (hTarget : ∀ q : Q, A.eval q w = target) :
    A.pushMap w (indicatorVec S) = fun q => if q = target then (S.card : ℚ) else 0 := by
  ext dst
  change (∑ src ∈ Finset.univ.filter (fun p => A.eval p w = dst), indicatorVec S src) = _
  by_cases hEq : dst = target
  · subst hEq
    have hUniv : Finset.univ.filter (fun p : Q => A.eval p w = dst) = Finset.univ := by
      ext p
      simp [hTarget p]
    rw [hUniv]
    simp [indicatorVec, Finset.univ_inter]
  · have hEmpty : Finset.univ.filter (fun p : Q => A.eval p w = dst) = ∅ := by
      ext p
      simp [hTarget p, Ne.symm hEq]
    simp [hEmpty, hEq]

/-- Rational Krylov difference-variation subspace of `p : Q → ℚ` up to word length `k`. -/
noncomputable def variations (A : Automaton Q α) (p : Q → ℚ) (k : ℕ) : Submodule ℚ (Q → ℚ) :=
  Submodule.span ℚ {z | ∃ w : List α, w.length ≤ k ∧ z = A.pushMap w p - p}

lemma variation_mem (A : Automaton Q α) (p : Q → ℚ) {k : ℕ} (u : List α) (h : u.length ≤ k) :
    A.pushMap u p - p ∈ A.variations p k :=
  Submodule.subset_span ⟨u, h, rfl⟩

lemma variations_mono (A : Automaton Q α) (p : Q → ℚ) : Monotone (A.variations p) := by
  intro i j hij
  apply Submodule.span_mono
  rintro z ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans hij, rfl⟩

/-- If `A.variations p k` omits some difference `A.pushMap u p - p` along the orbit of `p`,
then the filtration grew strictly in dimension at each of the first `k` steps. -/
lemma orbit_growth (A : Automaton Q α) (p : Q → ℚ) (k : ℕ) (u : List α)
    (hu : A.pushMap u p - p ∉ A.variations p k) :
    k ≤ finrank ℚ (A.variations p k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hm := A.variations_mono p (Nat.le_succ k)
    have hne : A.variations p k ≠ A.variations p (k + 1) := by
      intro he
      apply hu
      rw [← he]
      have hstep (a : α) (z : Q → ℚ) (hz : z ∈ A.variations p k) :
          A.pushMap [a] z ∈ A.variations p (k + 1) := by
        induction hz using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨w, hw, rfl⟩
          rw [map_sub, ← A.pushMap_append, ← sub_sub_sub_cancel_right _ _ p]
          exact sub_mem (A.variation_mem p (w ++ [a]) (by simpa using hw))
            (A.variation_mem p [a] (by simp))
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
      clear ih hu
      induction u using List.reverseRecOn with
      | nil => simp
      | append_singleton w a hw =>
        rw [he, A.pushMap_append]
        have h := add_mem (hstep a _ hw) (A.variation_mem p [a] (by simp))
        rwa [map_sub, sub_add_sub_cancel] at h
    exact (ih (fun h => hu (hm h))).trans_lt
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hm hne))

/-- Words of length at most `|Q|` span all pushforward differences `A.pushMap u p - p`. -/
lemma mem_short_variations (A : Automaton Q α) (p : Q → ℚ) (u : List α) :
    A.pushMap u p - p ∈ A.variations p (Fintype.card Q) := by
  by_contra hu
  have he : A.variations p (Fintype.card Q) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine (Submodule.finrank_le _).antisymm ?_
    rw [finrank_pi]
    exact A.orbit_growth p _ u hu
  rw [he] at hu
  exact hu trivial

/-- **Subspace stabilization principle**: if `finrank ℚ W ≤ dimBound` and every word `w` of length
at most `dimBound + 1` acts injectively on `S` while keeping
`indicatorVec (A.image S w) - indicatorVec S ∈ W`, then
`A.pushMap w (indicatorVec S) - indicatorVec S ∈ W` holds for *every* word `w : List α`. -/
lemma subspace_stabilization_obstruction (A : Automaton Q α)
    (S : Finset Q) (W : Submodule ℚ (Q → ℚ)) (dimBound : ℕ)
    (hDimLe : Module.finrank ℚ W ≤ dimBound)
    (hShortCard : ∀ w : List α, w.length ≤ dimBound + 1 → (A.image S w).card = S.card)
    (hShortMem : ∀ w : List α, w.length ≤ dimBound + 1 →
      indicatorVec (A.image S w) - indicatorVec S ∈ W) :
    ∀ w : List α, A.pushMap w (indicatorVec S) - indicatorVec S ∈ W := by
  have hSub : A.variations (indicatorVec S) (dimBound + 1) ≤ W := by
    rw [variations, Submodule.span_le]
    rintro _ ⟨p, hpLen, rfl⟩
    rw [A.pushMap_indicatorVec_of_card_eq S p (hShortCard p hpLen)]
    exact hShortMem p hpLen
  intro w
  apply hSub
  by_contra hNotMem
  have hGrow := A.orbit_growth (indicatorVec S) (dimBound + 1) w hNotMem
  have hRankLe := (Submodule.finrank_mono hSub).trans hDimLe
  omega

/-- If `∑ x ∈ A.preimage F u, p x = z` holds for every short word `u` (`|u| ≤ |Q|`), then it holds
for every word `w : List α`. -/
lemma sum_preimage_eq_of_short (A : Automaton Q α) (p : Q → ℚ) (F : Finset Q) {z : ℚ}
    (ht : ∀ u : List α, u.length ≤ Fintype.card Q → ∑ x ∈ A.preimage F u, p x = z)
    (w : List α) :
    ∑ x ∈ A.preimage F w, p x = z := by
  have hBase : ∑ y ∈ F, p y = z := by simpa using ht [] (Nat.zero_le _)
  have hSpan (u : Q → ℚ) (hu : u ∈ A.variations p (Fintype.card Q)) :
      ∑ y ∈ F, u y = 0 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨v, hv, rfl⟩
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, A.sum_pushMap_eq_sum_preimage,
        ht v hv, hBase, sub_self]
    | zero => simp
    | add u₁ u₂ _ _ h₁ h₂ => simp [Finset.sum_add_distrib, h₁, h₂]
    | smul c u _ hu => simp [← Finset.mul_sum, hu]
  simpa only [Pi.sub_apply, Finset.sum_sub_distrib, A.sum_pushMap_eq_sum_preimage,
    hBase, sub_eq_zero] using hSpan _ (A.mem_short_variations p w)

end Automaton

end Krylov

end TruthMines.Core.Automata

end
