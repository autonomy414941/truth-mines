module

public import TruthMines.Results.LatticeSpectralCondition.Moments

/-!
# Exact comparison on closed spectral fibers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open Polynomial

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Comparison of full supports. Each polynomial can choose a different point
of the second slice, but the spectator momenta must be kept fixed. -/
def ComparedAt (K : Set X) (m : C(X, X)) (z s w : C(X, ℂ)) (x : X) : Prop :=
  ∀ P : ℂ[X], ∃ y ∈ K, m y = m x ∧
    ‖P.eval (z x)‖^2 ≤ ‖P.eval (s y)‖ * ‖P.eval (star (w y))‖

variable {K : Set X} {x : X} {m : C(X, X)} {z s w : C(X, ℂ)}

theorem SameMoments.compare [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {L : C(X, ℂ) →L[ℂ] ℂ}
    (h : SameMoments μ L m z s w) (hK : IsCompact K) (hL : Controlled L K)
    (hx : x ∈ μ.support) : ComparedAt K m z s w x := by
  have ne : (K ∩ {y | m y = m x}).Nonempty := by
    by_contra he
    have hh := h.pointwise hK hL hx 1 (show (0:ℝ) < 1/2 by norm_num)
      (fun y hy hyx => (he ⟨y, hy, hyx⟩).elim)
    norm_num at hh
  intro P
  let g (y : X) := ‖P.eval (s y)‖ * ‖P.eval (star (w y))‖
  have hg : Continuous g :=
    (P.continuous.comp s.continuous).norm.mul (P.continuous.comp w.continuous.star).norm
  obtain ⟨y, ⟨hy, hmy⟩, hmax⟩ := (hK.inter_right (isClosed_eq m.continuous
    continuous_const)).exists_isMaxOn ne hg.continuousOn
  refine ⟨y, hy, hmy, ?_⟩
  by_contra! hgt
  obtain ⟨r, hr, hr'⟩ := exists_between hgt
  have hr₀ : 0 < r := lt_of_le_of_lt (by positivity) hr
  exact hr'.not_ge (h.pointwise hK hL hx P hr₀ (fun v hv he =>
    (hmax (show v ∈ K ∩ {p | m p = m x} from ⟨hv, he⟩)).trans hr.le))

omit [CompactSpace X] in
theorem ComparedAt.test (h : ComparedAt K m z s w x) {q : ℝ}
    (hs : ∀ y ∈ K, m y = m x → ∃ r ∈ Set.Icc (0 : ℝ) q, s y = r)
    (hw : ∀ y ∈ K, ‖w y‖ ≤ 1) : PolynomialTest (z x) q := by
  intro P a b _ _ hI hD
  obtain ⟨y, hy, he, hh⟩ := h P
  obtain ⟨r, hr, hs'⟩ := hs y hy he
  rw [hs'] at hh
  exact hh.trans (mul_le_mul (hI r hr)
    (hD _ (by rw [norm_star]; exact hw y hy)) (norm_nonneg _) ((norm_nonneg _).trans (hI r hr)))

/-- Taking the closure of local vector supports does not lose the fiberwise estimate. -/
theorem comparedAt_closed (hK : IsCompact K) (m : C(X, X)) (z s w : C(X, ℂ)) :
    IsClosed {x | ComparedAt K m z s w x} := by
  unfold ComparedAt
  rw [ofPred_forall]
  apply isClosed_iInter
  intro P
  let T := {p : X × X | p.2 ∈ K ∧ m p.2 = m p.1 ∧
    ‖P.eval (z p.1)‖^2 ≤ ‖P.eval (s p.2)‖ * ‖P.eval (star (w p.2))‖}
  have hT : IsClosed T := (hK.isClosed.preimage continuous_snd).inter
    ((isClosed_eq (m.continuous.comp continuous_snd) (m.continuous.comp continuous_fst)).inter
      (isClosed_le ((P.continuous.comp (z.continuous.comp continuous_fst)).norm.pow 2)
        (((P.continuous.comp (s.continuous.comp continuous_snd)).norm).mul
          (P.continuous.comp (w.continuous.comp continuous_snd).star).norm)))
  have he : {x | ∃ y ∈ K, m y = m x ∧
      ‖P.eval (z x)‖^2 ≤ ‖P.eval (s y)‖ * ‖P.eval (star (w y))‖} = Prod.fst '' T := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(x,y), hy, rfl⟩
    · rintro ⟨⟨x,y⟩, hy, rfl⟩
      exact ⟨y, hy⟩
  rw [he]
  exact (hT.isCompact.image continuous_fst).isClosed

end TruthMines.LatticeSpectralCondition
