module

public import TruthMines.Results.AnalyticSpread.Newton
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith

/-!
# A single generic translate for all lattice points

The projections of a polytope to more coordinates than its dimension
have empty interior. Allowing an additional common shift of all coordinates
costs at most one dimension. Avoid all exceptional translates at once.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AnalyticSpread

open Module Submodule

variable {W : Type} [Fintype W]

private def extra (W : Type) (b : Bool) : Submodule ℝ (W → ℝ) :=
  if b then ℝ ∙ (1 : W → ℝ) else ⊥

omit [Fintype W] in
private theorem dim_extra (b : Bool) :
    finrank ℝ (extra W b) ≤ b.toNat := by
  cases b
  · exact (finrank_bot ℝ (W → ℝ)).le
  · classical
    simpa [extra] using! (finrank_span_le_card (R := ℝ) ({1} : Set (W → ℝ)))

omit [Fintype W] in
private theorem mem_extra {t : ℝ} {b : Bool} (h : b = false → t = 0) :
    (-t) • (1 : W → ℝ) ∈ extra W b := by
  cases b
  · simp [h rfl, extra]
  · exact Submodule.smul_mem _ _ (subset_span (Set.mem_singleton _))

private def trap (H : Finset (W → ℕ)) (T : Finset W) (b : Bool) :=
  let π := LinearMap.funLeft ℝ ℝ ((↑) : T → W)
  ((vectorSpan ℝ (hull H) ⊔ extra W b).map π).comap π

private theorem proper_trap (H : Finset (W → ℕ)) (T : Finset W) (b : Bool)
    (h : ¬T.card ≤ finrank ℝ (vectorSpan ℝ (hull H)) + b.toNat) :
    trap H T b ≠ ⊤ := by
  let π := LinearMap.funLeft ℝ ℝ ((↑) : T → W)
  let N := vectorSpan ℝ (hull H) ⊔ extra W b
  intro he
  have ht : N.map π = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ :=
      LinearMap.funLeft_surjective_of_injective ℝ ℝ ((↑) : T → W) Subtype.val_injective x
    exact (show y ∈ trap H T b by rw [he]; trivial)
  have hl := finrank_map_le π N
  rw [ht, finrank_top, finrank_pi, Fintype.card_coe] at hl
  have hs := finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (hull H)) (extra W b)
  have hk := dim_extra (W := W) b
  unfold N at hl
  omega

private def anchor (H : Finset (W → ℕ)) : W → ℝ :=
  Classical.epsilon (fun v => v ∈ hull H)

private def good (H : Finset (W → ℕ)) (T : Finset W) (b : Bool) (x : W → ℕ) :
    Set (W → ℝ) :=
  if T.card ≤ finrank ℝ (vectorSpan ℝ (hull H)) + b.toNat then Set.univ
  else (Homeomorph.addRight (point x - anchor H)) ⁻¹' (trap H T b : Set (W → ℝ))ᶜ

private theorem good_open_dense (H : Finset (W → ℕ)) (T : Finset W) (b : Bool) (x : W → ℕ) :
    IsOpen (good H T b x) ∧ Dense (good H T b x) := by
  unfold good
  split
  · exact ⟨isOpen_univ, dense_univ⟩
  next h =>
    have hd : Dense (trap H T b : Set (W → ℝ))ᶜ := by
      rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
      exact fun he => proper_trap H T b h ((trap H T b).eq_top_of_nonempty_interior' he)
    exact ⟨(trap H T b).closed_of_finiteDimensional.isOpen_compl.preimage
      (Homeomorph.addRight _).continuous, hd.preimage (Homeomorph.addRight _).isOpenMap⟩

/-- A translate in general position relative to all lattice polytopes.
The Boolean flag allows one common real shift when true. -/
def Generic (δ : W → ℝ) : Prop :=
  ∀ (H : Finset (W → ℕ)) (T : Finset W) (b : Bool) (x : W → ℕ) (u : W → ℝ) (t : ℝ),
    u ∈ hull H → (b = false → t = 0) → (∀ i ∈ T, u i = point x i + δ i + t) →
    T.card ≤ finrank ℝ (vectorSpan ℝ (hull H)) + b.toNat

theorem generic_dense : Dense {δ : W → ℝ | Generic δ} := by
  let J := Finset (W → ℕ) × Finset W × Bool × (W → ℕ)
  let A : J → Set (W → ℝ) := fun j => good j.1 j.2.1 j.2.2.1 j.2.2.2
  have hd : Dense (⋂ j, A j) :=
    dense_iInter_of_isOpen (fun _ => (good_open_dense _ _ _ _).1)
      (fun _ => (good_open_dense _ _ _ _).2)
  apply hd.mono
  intro δ h H T b x u t hu ht he
  by_contra hn
  have hk : δ ∈ good H T b x := Set.mem_iInter.mp h (H,T,b,x)
  rw [good, ite_eq_right hn] at hk
  apply hk
  have ha : anchor H ∈ hull H := Classical.epsilon_spec (show ∃ v, v ∈ hull H from ⟨_,hu⟩)
  have hv : u - anchor H ∈ vectorSpan ℝ (hull H) := vsub_mem_vectorSpan ℝ hu ha
  refine ⟨_, Submodule.mem_sup.mpr ⟨_, hv, _, mem_extra ht, rfl⟩, ?_⟩
  ext i
  change u i - anchor H i + -t * 1 = δ i + (point x i - anchor H i)
  linarith [he i i.property]

end TruthMines.Results.AnalyticSpread
