module

public import TruthMines.Results.Saari.NoPole
public import TruthMines.Results.Saari.Motion

/-!
# Rigidity of the lengths in two complex modes

Include the fixed forms, weights and first integrals among the constants
of the place. No inverse length can have a pole, so each length is
constant on the original real interval.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Results.Saari.Frame

variable {E : Type*} [Fintype E] {D : Frame E}

private def constants (D : Frame E) : Set ℂ :=
  (⋃ i, {(D.m i : ℂ), (D.l i).1, (D.l i).2, conj (D.l i).1, conj (D.l i).2}) ∪
  (⋃ i, ⋃ j, {det (D.l i) (D.l j), conj (det (D.l i) (D.l j)), ip (D.l i) (D.l j)})

private lemma finite_constants : D.constants.Finite := by
  unfold constants
  refine Set.Finite.union (Set.finite_iUnion fun i => ?_)
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => ?_) <;> simp

omit [Fintype E] in
private lemma good_of_flat {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation ℂ Γ} (h : ∀ z ∈ D.constants, Flat v z) : D.Good v := by
  have h₁ (i : E) (z : ℂ)
      (hz : z ∈ ({(D.m i : ℂ), (D.l i).1, (D.l i).2, conj (D.l i).1,
          conj (D.l i).2} : Set ℂ)) : Flat v z :=
    h z (Or.inl (Set.mem_iUnion_of_mem i hz))
  have h₂ (i j : E) (z : ℂ) (hz : z ∈ ({det (D.l i) (D.l j), conj (det (D.l i) (D.l j)),
      ip (D.l i) (D.l j)} : Set ℂ)) : Flat v z :=
    h z (Or.inr (Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem j hz)))
  refine ⟨⟨fun i => (h₁ i _ (by simp)).1,fun i => (h₁ i _ (by simp)).1,
      fun {i j} hij => (h₂ i j _ (by simp)).2 (D.sep hij)⟩,
    ⟨fun i => (h₁ i (conj (D.l i).1) (by simp)).1,
      fun i => (h₁ i (conj (D.l i).2) (by simp)).1,?_⟩,?_,?_⟩
  · intro i j hij
    rw [opp_apply]
    exact (h₂ i j _ (by simp)).2 (by simpa using D.sep hij)
  · intro i
    exact (h₁ i _ (by simp)).2 (Complex.ofReal_ne_zero.mpr (D.pos i).ne')
  · intro i j
    exact h₂ i j _ (by simp)

theorem Motion.length {s : Set ℝ} {x u a : ℝ → Plane}
    (h : D.Motion s x u a) (k : E) {t r : ℝ} (ht : t ∈ s) (hr : r ∈ s) :
    ‖ev (D.l k) (x t)‖ = ‖ev (D.l k) (x r)‖ := by
  let C : Set ℂ := {3/4, ip (x t) (x t), ip (x t) (u t), ip (u t) (x t),
    sq (det (x t) (u t)), D.potential (x t)}
  have hc : C.Finite := by simp [C]
  let f (z : ℝ) := ‖ev (D.l k) (x z)‖⁻¹
  have hf : ContinuousOn f s := fun z hz =>
    (((h.dx z hz).ev (D.l k)).continuousAt.norm.inv₀
      (norm_ne_zero_iff.mpr (h.free z hz k))).continuousWithinAt
  apply inv_injective
  refine constant_of_no_pole h.interval.isPreconnected hf
    (hc.union (finite_constants (D := D)) |>.countable) ?_ ht hr
  intro V hV z hz
  have hC : ∀ b ∈ C, Flat V.valuation b := fun b hb => hV b (Or.inl hb)
  have hg : D.Good V.valuation := good_of_flat fun b hb => hV b (Or.inr hb)
  dsimp [f]
  rw [Complex.ofReal_inv]
  refine no_pole hg (h.free z hz) (h.law z hz) (h.tangent hz) (h.first hz)
    (h.second hz) ?_ ?_ ?_ ?_ ?_ ?_ k
  · rw [h.fixed z hz t ht]
    exact (hC _ (by simp [C])).2 (h.inertia_ne ht k)
  · rw [h.momentum hz ht]
    exact (hC _ (by simp [C])).1
  · rw [← ip_conj, h.momentum hz ht, ip_conj]
    exact (hC _ (by simp [C])).1
  · rw [h.transverse hz ht]
    exact (hC _ (by simp [C])).1
  · rw [h.value hz ht]
    exact (hC _ (by simp [C])).1
  exact (hC _ (by simp [C])).1

end TruthMines.Results.Saari.Frame
