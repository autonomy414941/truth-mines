/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TruthMines.Core.Analysis.ODE.SmoothFlow
public import TruthMines.Core.Geometry.CommutingFlows.CommutingFlows
import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
import Mathlib.Tactic.NormNum

/-!
# Simultaneous Local Rectification (Canonical Coordinates) for Commuting Vector Fields

This module proves the principal conclusion of **Lee, Theorem 9.46** (*Introduction to Smooth
Manifolds*, 2nd ed., GTM 218, Chapter 9; without the prescribed-transversal clause): given `k`
smooth (`C^∞`) vector fields `V₀, …, V_{k-1}` near `x₀` that are pairwise commuting
(`[V_i, V_j] = 0`) and linearly independent at `x₀`, there exists a local `C^∞` diffeomorphism
(canonical coordinate chart) centered at `x₀` that simultaneously straightens every `V_i` to the
constant `i`-th coordinate vector field `(Pi.single i 1, 0)`.

This directly generalizes the `k = 1` local flowbox theorem
`TruthMines.Core.Analysis.ODE.exists_flowbox` to arbitrary `k : ℕ` pairwise commuting vector fields.

## Main results

* `exists_simultaneous_rectification`: Banach-space version with Hahn–Banach splitting
  `(Fin k → ℝ) × ker (ContinuousLinearMap.pi ℓ) ≃L[ℝ] E` and cube target
  `(Set.pi Set.univ fun _ => Ioo (-η) η) ×ˢ W`.
* `exists_simultaneous_rectification_of_finrank`: finite-dimensional specialization mapping into any
  model `(Fin k → ℝ) × F` with `finrank ℝ ((Fin k → ℝ) × F) = finrank ℝ E`.
* `exists_simultaneous_rectification_fin`: finite-dimensional coordinate specialization mapping into
  `(Fin k → ℝ) × (Fin (finrank ℝ E - k) → ℝ)`.
* `exists_simultaneous_rectification_manifold`: smooth boundaryless Banach manifold version.
-/

@[expose] public section

open Filter Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace TruthMines.Core.Geometry.CommutingFlows

set_option autoImplicit false

section Helpers

private lemma exists_pos_le_all {k : ℕ} (a : ℝ) (ha : 0 < a) (f : Fin k → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ c > 0, c ≤ a ∧ ∀ i, c ≤ f i := by
  induction k with
  | zero => exact ⟨a, ha, le_rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨c, hc, hca, hcf⟩ := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    refine ⟨min c (f (Fin.last n)), lt_min hc (hf (Fin.last n)),
      le_trans (min_le_left _ _) hca, fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · exact min_le_right _ _
    · intro j; exact le_trans (min_le_left _ _) (hcf j)

/-- Hahn–Banach construction of continuous linear functionals dual to a finite linearly independent
family in a real normed space. -/
theorem exists_dual_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {v : Fin k → E} (hv : LinearIndependent ℝ v) :
    ∃ ℓ : Fin k → StrongDual ℝ E, ∀ i j : Fin k, ℓ i (v j) = if i = j then 1 else 0 := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let b : Module.Basis (Fin k) ℝ S := Module.Basis.span hv
  have hex : ∀ i : Fin k, ∃ f : StrongDual ℝ E, ∀ x : S, f x = b.coord i x := fun i => by
    obtain ⟨f, hf, _⟩ := exists_extension_norm_eq S (b.coord i).toContinuousLinearMap
    exact ⟨f, hf⟩
  choose ℓ hℓ using hex
  refine ⟨ℓ, fun i j => ?_⟩
  have hvj : v j ∈ S := Submodule.subset_span ⟨j, rfl⟩
  have hsub : (⟨v j, hvj⟩ : S) = b j := (Module.Basis.span_apply hv j).symm
  change ℓ i (⟨v j, hvj⟩ : S) = if i = j then 1 else 0
  rw [hℓ i ⟨v j, hvj⟩, hsub]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

private lemma notMem_erase_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (a : α) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons b l' ih =>
    by_cases hba : b = a
    · subst hba
      rw [List.erase_cons_head]
      exact (List.nodup_cons.mp hl).1
    · rw [List.erase_cons_tail (by simp [hba])]
      simp [Ne.symm hba, ih (List.nodup_cons.mp hl).2]

/-- Right-folded composition of a family of flows `φ : Fin k → ℝ → E → E` along a list `l`. -/
private def foldFlows {E : Type*} {k : ℕ} (φ : Fin k → ℝ → E → E)
    (t : Fin k → ℝ) (l : List (Fin k)) (x : E) : E :=
  l.foldr (fun i acc => φ i (t i) acc) x

private lemma foldFlows_zero {E : Type*} {k : ℕ} {φ : Fin k → ℝ → E → E}
    {l : List (Fin k)} {x : E} (h0 : ∀ i ∈ l, φ i 0 x = x) :
    foldFlows φ 0 l x = x := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
    change φ a 0 (foldFlows φ 0 l' x) = x
    rw [ih (fun i hi => h0 i (List.mem_cons_of_mem a hi))]
    exact h0 a List.mem_cons_self

private lemma foldFlows_congr_time {E : Type*} {k : ℕ} {φ : Fin k → ℝ → E → E}
    {t₁ t₂ : Fin k → ℝ} {l : List (Fin k)} {x : E} (h : ∀ i ∈ l, t₁ i = t₂ i) :
    foldFlows φ t₁ l x = foldFlows φ t₂ l x := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
    change φ a (t₁ a) (foldFlows φ t₁ l' x) = φ a (t₂ a) (foldFlows φ t₂ l' x)
    rw [h a List.mem_cons_self, ih (fun i hi => h i (List.mem_cons_of_mem a hi))]

private lemma shrink_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {φ : Fin k → ℝ → E → E} {x₀ : E}
    (hφ0 : ∀ i, φ i 0 x₀ = x₀)
    (hφ_cont : ∀ i, ContinuousAt (Function.uncurry (φ i)) (0, x₀))
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ η' > 0, ∃ ρ' > 0, η' ≤ η ∧ ρ' ≤ ρ ∧
      ∀ i : Fin k, ∀ s ∈ Ioo (-η') η', ∀ x ∈ ball x₀ ρ', φ i s x ∈ ball x₀ ρ := by
  have hex : ∀ i : Fin k, ∃ δ > 0, ∃ r > 0,
      ∀ s ∈ Ioo (-δ) δ, ∀ x ∈ ball x₀ r, φ i s x ∈ ball x₀ ρ := fun i => by
    have hpre : Function.uncurry (φ i) ⁻¹' ball x₀ ρ ∈ 𝓝 (0, x₀) :=
      (hφ_cont i).preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [Function.uncurry_apply_pair, hφ0 i]; exact mem_ball_self hρ))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨S, hS, T, hT, hST⟩ := hpre
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hS
    obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp hT
    refine ⟨δ, hδpos, r, hrpos, fun s hs x hx => hST (show (s, x) ∈ S ×ˢ T from ⟨hδsub ?_, hrsub hx⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hs
  choose δ hδpos r hrpos hmap using hex
  obtain ⟨η', hη'pos, hη'le, hη'all⟩ := exists_pos_le_all η hη δ hδpos
  obtain ⟨ρ', hρ'pos, hρ'le, hρ'all⟩ := exists_pos_le_all ρ hρ r hrpos
  refine ⟨η', hη'pos, ρ', hρ'pos, hη'le, hρ'le, fun i s hs x hx => ?_⟩
  exact hmap i s (Ioo_subset_Ioo (by linarith [hη'all i]) (hη'all i) hs) x
    (ball_subset_ball (hρ'all i) hx)

private lemma exists_foldFlows_stay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {φ : Fin k → ℝ → E → E} {x₀ : E} {η₀ ρ₀ : ℝ}
    (hη₀ : 0 < η₀) (hφ0 : ∀ i, φ i 0 x₀ = x₀)
    (hφ_cont : ∀ i, ContinuousAt (Function.uncurry (φ i)) (0, x₀)) :
    ∀ m : ℕ, ∀ ρ_t > 0, ρ_t ≤ ρ₀ →
      ∃ η > 0, ∃ ρ > 0, η ≤ η₀ ∧ ρ ≤ ρ_t ∧
        ∀ l : List (Fin k), l.length ≤ m →
          ∀ t : Fin k → ℝ, (∀ i, t i ∈ Ioo (-η) η) →
          ∀ x ∈ ball x₀ ρ, foldFlows φ t l x ∈ ball x₀ ρ_t := by
  intro m
  induction m with
  | zero =>
    intro ρ_t hρ_t _
    refine ⟨η₀, hη₀, ρ_t, hρ_t, le_rfl, le_rfl, fun l hlen t _ x hx => ?_⟩
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hl
    exact hx
  | succ m ih =>
    intro ρ_t hρ_t hρ_tle
    obtain ⟨η₁, hη₁pos, ρ₁, hρ₁pos, hη₁le, hρ₁le, hstep⟩ :=
      shrink_step hφ0 hφ_cont hη₀ hρ_t
    obtain ⟨η₂, hη₂pos, ρ₂, hρ₂pos, hη₂le, hρ₂le, hih⟩ :=
      ih ρ₁ hρ₁pos (le_trans hρ₁le hρ_tle)
    refine ⟨min η₁ η₂, lt_min hη₁pos hη₂pos, ρ₂, hρ₂pos,
      le_trans (min_le_left _ _) hη₁le, le_trans hρ₂le hρ₁le, fun l hlen t ht x hx => ?_⟩
    cases l with
    | nil => exact ball_subset_ball (le_trans hρ₂le hρ₁le) hx
    | cons a l' =>
      have hlen' : l'.length ≤ m := Nat.le_of_succ_le_succ hlen
      have ht₂ : ∀ i, t i ∈ Ioo (-η₂) η₂ := fun i =>
        Ioo_subset_Ioo (by linarith [min_le_right η₁ η₂]) (min_le_right η₁ η₂) (ht i)
      have hy : foldFlows φ t l' x ∈ ball x₀ ρ₁ := hih l' hlen' t ht₂ x hx
      have hta : t a ∈ Ioo (-η₁) η₁ :=
        Ioo_subset_Ioo (by linarith [min_le_left η₁ η₂]) (min_le_left η₁ η₂) (ht a)
      exact hstep a (t a) hta (foldFlows φ t l' x) hy

private lemma foldFlows_pull_front {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {φ : Fin k → ℝ → E → E} {x₀ : E} {η₀ ρ₀ η ρ : ℝ}
    (hηle : η ≤ η₀)
    (hcomm : ∀ i j : Fin k, ∀ s₁ ∈ Ioo (-η₀) η₀, ∀ s₂ ∈ Ioo (-η₀) η₀,
      ∀ y ∈ ball x₀ ρ₀, φ i s₁ (φ j s₂ y) = φ j s₂ (φ i s₁ y))
    (hstay : ∀ l : List (Fin k), l.length ≤ k →
      ∀ t : Fin k → ℝ, (∀ j, t j ∈ Ioo (-η) η) →
      ∀ x ∈ ball x₀ ρ, foldFlows φ t l x ∈ ball x₀ ρ₀)
    {l : List (Fin k)} (hlen : l.length ≤ k) (hl : l.Nodup) {i : Fin k} (hi : i ∈ l)
    {t : Fin k → ℝ} (ht : ∀ j, t j ∈ Ioo (-η) η) {x : E} (hx : x ∈ ball x₀ ρ) :
    foldFlows φ t l x = φ i (t i) (foldFlows φ t (l.erase i) x) := by
  induction l with
  | nil => simp at hi
  | cons a l' ih =>
    by_cases hai : a = i
    · subst hai
      simp [foldFlows, List.erase_cons_head]
    · have hi' : i ∈ l' := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      have hl' : l'.Nodup := (List.nodup_cons.mp hl).2
      have hlen' : l'.length ≤ k := Nat.le_of_succ_le hlen
      have hih := ih hlen' hl' hi'
      have hlen_er : (l'.erase i).length ≤ k := le_trans List.length_erase_le hlen'
      have hy : foldFlows φ t (l'.erase i) x ∈ ball x₀ ρ₀ := hstay (l'.erase i) hlen_er t ht x hx
      have hta : t a ∈ Ioo (-η₀) η₀ := Ioo_subset_Ioo (by linarith) hηle (ht a)
      have hti : t i ∈ Ioo (-η₀) η₀ := Ioo_subset_Ioo (by linarith) hηle (ht i)
      have her : (a :: l').erase i = a :: l'.erase i :=
        List.erase_cons_tail (by simp [hai])
      rw [her]
      change φ a (t a) (foldFlows φ t l' x) = φ i (t i) (φ a (t a) (foldFlows φ t (l'.erase i) x))
      rw [hih, hcomm a i (t a) hta (t i) hti _ hy]

private lemma contDiffOn_foldFlows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {φ : Fin k → ℝ → E → E} {x₀ : E} {η₀ ρ₀ η ρ : ℝ}
    (hηle : η ≤ η₀)
    (hφ_cd : ∀ i : Fin k, ContDiffOn ℝ ∞ (Function.uncurry (φ i)) (Ioo (-η₀) η₀ ×ˢ ball x₀ ρ₀))
    (hstay : ∀ l : List (Fin k), l.length ≤ k →
      ∀ t : Fin k → ℝ, (∀ j, t j ∈ Ioo (-η) η) →
      ∀ x ∈ ball x₀ ρ, foldFlows φ t l x ∈ ball x₀ ρ₀)
    (l : List (Fin k)) (hlen : l.length ≤ k) :
    ContDiffOn ℝ ∞ (fun p : (Fin k → ℝ) × E => foldFlows φ p.1 l p.2)
      ((Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ ball x₀ ρ) := by
  induction l with
  | nil => exact contDiff_snd.contDiffOn
  | cons a l' ih =>
    have hlen' : l'.length ≤ k := Nat.le_of_succ_le hlen
    have hih := ih hlen'
    have hpair : ContDiffOn ℝ ∞
        (fun p : (Fin k → ℝ) × E => (p.1 a, foldFlows φ p.1 l' p.2))
        ((Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ ball x₀ ρ) :=
      ((contDiff_apply ℝ (fun _ : Fin k => ℝ) a).comp contDiff_fst).contDiffOn.prodMk hih
    exact (hφ_cd a).comp hpair (fun p hp => ⟨
      Ioo_subset_Ioo (by linarith) hηle (hp.1 a (Set.mem_univ a)),
      hstay l' hlen' p.1 (fun j => hp.1 j (Set.mem_univ j)) p.2 hp.2⟩)

end Helpers

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Simultaneous Local Rectification / Canonical Coordinates for `k` Commuting Vector Fields**
(Lee, *Introduction to Smooth Manifolds*, Theorem 9.46, Banach-space version):

Given `k` smooth (`C^∞`) vector fields `V : Fin k → E → E` on an open neighborhood `U` of `x₀`
that commute pairwise (`∀ i j, ∀ x ∈ U, VectorField.lieBracket ℝ (V i) (V j) x = 0`) and are
linearly independent at `x₀`, there exist:
* continuous linear functionals `ℓ : Fin k → StrongDual ℝ E` dual to `V · x₀`
  (`ℓ i (V j x₀) = if i = j then 1 else 0`), giving the closed complement
  `H := ker (ContinuousLinearMap.pi ℓ).toLinearMap`;
* a radius `η > 0`, an open neighborhood `W` of `0` in `H`, and a local `C^∞` diffeomorphism
  `φ : OpenPartialHomeomorph E ((Fin k → ℝ) × H)` centered at `x₀` with cube target
  `(Set.pi Set.univ fun _ => Ioo (-η) η) ×ˢ W`,

such that every `V i` is simultaneously rectified to the `i`-th standard coordinate vector
`(Pi.single i 1, 0)`:
* `fderiv ℝ φ x (V i x) = (Pi.single i 1, 0)` for all `i : Fin k` and `x ∈ φ.source`;
* `fderiv ℝ φ.symm q (Pi.single i 1, 0) = V i (φ.symm q)` for all `i : Fin k` and `q ∈ φ.target`;
* every integral curve `γ` of `V i` staying in `φ.source` satisfies
  `HasDerivAt (φ ∘ γ) (Pi.single i 1, 0) t`.

For `k = 1`, this specializes to `TruthMines.Core.Analysis.ODE.exists_flowbox`. -/
theorem exists_simultaneous_rectification {k : ℕ} {V : Fin k → E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hV : ∀ i : Fin k, ContDiffOn ℝ ∞ (V i) U)
    (hcomm : ∀ i j : Fin k, ∀ x ∈ U, VectorField.lieBracket ℝ (V i) (V j) x = 0)
    (hind : LinearIndependent ℝ (fun i => V i x₀)) :
    ∃ (ℓ : Fin k → StrongDual ℝ E)
      (_ : ∀ i j : Fin k, ℓ i (V j x₀) = if i = j then 1 else 0)
      (φ : OpenPartialHomeomorph E ((Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap))
      (η : ℝ) (W : Set (LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap)),
      0 < η ∧ IsOpen W ∧ (0 : LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) ∈ W ∧
      x₀ ∈ φ.source ∧ φ.source ⊆ U ∧ φ x₀ = (0, 0) ∧
      φ.target = (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W ∧
      ContDiffOn ℝ ∞ (φ : E → (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) φ.source ∧
      ContDiffOn ℝ ∞ (φ.symm : (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap → E) φ.target ∧
      (∀ i : Fin k, ∀ q ∈ φ.target,
        fderiv ℝ (φ.symm : (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap → E) q
          (Pi.single i 1, 0) = V i (φ.symm q)) ∧
      (∀ i : Fin k, ∀ x ∈ φ.source,
        fderiv ℝ (φ : E → (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) x (V i x) =
          (Pi.single i 1, 0)) ∧
      (∀ i : Fin k, ∀ {a b t : ℝ} {γ : ℝ → E}, t ∈ Ioo a b →
        (∀ s ∈ Ioo a b, γ s ∈ φ.source ∧ HasDerivAt γ (V i (γ s)) s) →
        HasDerivAt (φ ∘ γ) (Pi.single i 1, 0) t) := by
  -- Step 1: Hahn–Banach dual functionals and splitting `((Fin k → ℝ) × H) ≃L[ℝ] E`.
  obtain ⟨ℓ, hℓ⟩ := exists_dual_family hind
  let π : E →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi ℓ
  let H := LinearMap.ker π.toLinearMap
  have hH_closed : IsClosed (H : Set E) := isClosed_eq π.continuous continuous_const
  have : CompleteSpace H := hH_closed.completeSpace_coe
  have hπ_apply : ∀ (x : E) (i : Fin k), π x i = ℓ i x := fun _ _ => rfl
  let L : ((Fin k → ℝ) × H) ≃L[ℝ] E :=
    { toFun := fun q => (∑ i : Fin k, q.1 i • V i x₀) + q.2.1
      invFun := fun x => (π x, ⟨x - ∑ i : Fin k, ℓ i x • V i x₀, by
        change π (x - ∑ i : Fin k, ℓ i x • V i x₀) = 0
        ext j
        rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
        simp only [hπ_apply, map_smul, smul_eq_mul, hℓ, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, Pi.zero_apply]⟩)
      left_inv := fun ⟨t, ⟨y, hy⟩⟩ => by
        have hy0 : ∀ j : Fin k, ℓ j y = 0 := fun j => congrFun hy j
        have hπ_eval : ∀ j : Fin k, ℓ j ((∑ i : Fin k, t i • V i x₀) + y) = t j := fun j => by
          rw [map_add, map_sum, hy0 j, add_zero]
          simp only [map_smul, smul_eq_mul, hℓ, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ext j
        · exact hπ_eval j
        · simp only [hπ_eval, add_sub_cancel_left]
      right_inv := fun x => by simp [π]
      map_add' := fun p q => by
        change (∑ i : Fin k, (p.1 i + q.1 i) • V i x₀) + (p.2.1 + q.2.1) =
          ((∑ i : Fin k, p.1 i • V i x₀) + p.2.1) + ((∑ i : Fin k, q.1 i • V i x₀) + q.2.1)
        simp_rw [add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p => by
        change (∑ i : Fin k, (c * p.1 i) • V i x₀) + c • p.2.1 =
          c • ((∑ i : Fin k, p.1 i • V i x₀) + p.2.1)
        rw [smul_add, Finset.smul_sum]
        simp_rw [smul_smul]
      continuous_toFun :=
        (continuous_finsetSum Finset.univ fun i _ =>
          ((continuous_apply i).comp continuous_fst).smul continuous_const).add
          (continuous_subtype_val.comp continuous_snd)
      continuous_invFun :=
        π.continuous.prodMk ((continuous_id.sub
          (continuous_finsetSum Finset.univ fun i _ =>
            (ℓ i).continuous.smul continuous_const)).subtype_mk fun x => by
              change π (x - ∑ i : Fin k, ℓ i x • V i x₀) = 0
              ext j
              rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
              simp only [hπ_apply, map_smul, smul_eq_mul, hℓ, mul_ite, mul_one,
                mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, Pi.zero_apply]) }
  -- Step 2: Obtain smooth local flows `φ_flow i` for each `V i` and a uniform commuting box.
  obtain ⟨r_U, hr_Upos, hr_Usub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hflow_ex : ∀ i : Fin k, ∃ (η_i r_i : ℝ) (φ_i : ℝ → E → E),
      0 < η_i ∧ 0 < r_i ∧ ball x₀ r_i ⊆ U ∧
      (∀ x ∈ ball x₀ r_i, φ_i 0 x = x) ∧
      (∀ t ∈ Ioo (-η_i) η_i, ∀ x ∈ ball x₀ r_i, φ_i t x ∈ U) ∧
      (∀ t ∈ Ioo (-η_i) η_i, ∀ x ∈ ball x₀ r_i, HasDerivAt (fun τ => φ_i τ x) (V i (φ_i t x)) t) ∧
      ContDiffOn ℝ ∞ (Function.uncurry φ_i) (Ioo (-η_i) η_i ×ˢ ball x₀ r_i) := fun i => by
    obtain ⟨φ_i, η_i, r_i, hη, hr, hsub, hmem, h0, hode, _, _, hcd⟩ :=
      TruthMines.Core.Analysis.ODE.exists_autonomous_smooth_flow (n := ∞) (by simp) le_rfl hU (hV i) hx₀
    exact ⟨η_i, r_i, φ_i, hη, hr, hsub, fun x hx => h0 hx, fun t ht x hx => hmem ht hx,
      fun t ht x hx => hode ht hx, hcd⟩
  choose η_f r_f φ_flow hη_fpos hr_fpos hr_fsub hφ_0 hφ_U hφ_ode hφ_cd using hflow_ex
  -- Pairwise commuting boxes from `exists_commuting_box_of_lieBracket_eq_zero`.
  have hpair_comm : ∀ i j : Fin k, ∃ ε > 0, ∃ ρ > 0,
      ∀ t ∈ Ioo (-ε) ε, ∀ s ∈ Ioo (-ε) ε, ∀ x ∈ ball x₀ ρ,
        φ_flow i t (φ_flow j s x) = φ_flow j s (φ_flow i t x) := fun i j => by
    let r_ij := min (r_f i) (r_f j)
    have hr_ij : 0 < r_ij := lt_min (hr_fpos i) (hr_fpos j)
    obtain ⟨ε, hεpos, ρ, hρpos, _, _, hcm⟩ := exists_commuting_box_of_lieBracket_eq_zero
      hU ((hV i).of_le (by simp)) ((hV j).of_le (by simp))
      (hη_fpos i) hr_ij (hη_fpos j) hr_ij
      (fun ht hx => hφ_U i _ ht _ (ball_subset_ball (min_le_left _ _) hx))
      (fun hx => hφ_0 i _ (ball_subset_ball (min_le_left _ _) hx))
      (fun ht hx => hφ_ode i _ ht _ (ball_subset_ball (min_le_left _ _) hx))
      ((hφ_cd i).mono (Set.prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))) |>.of_le (by simp))
      (fun hs hx => hφ_U j _ hs _ (ball_subset_ball (min_le_right _ _) hx))
      (fun hx => hφ_0 j _ (ball_subset_ball (min_le_right _ _) hx))
      (fun hs hx => hφ_ode j _ hs _ (ball_subset_ball (min_le_right _ _) hx))
      ((hφ_cd j).mono (Set.prod_mono Subset.rfl (ball_subset_ball (min_le_right _ _))) |>.of_le (by simp))
      (fun x hx => hcomm i j x hx)
    exact ⟨ε, hεpos, ρ, hρpos, hcm⟩
  choose ε_p hε_ppos ρ_p hρ_ppos hcomm_p using hpair_comm
  -- Take uniform minimums over all `i, j : Fin k`.
  have hε_row : ∀ i : Fin k, ∃ c > 0, c ≤ η_f i ∧ ∀ j : Fin k, c ≤ ε_p i j := fun i =>
    exists_pos_le_all (η_f i) (hη_fpos i) (ε_p i) (hε_ppos i)
  choose ε_r hε_rpos hε_rle hε_rall using hε_row
  have hρ_row : ∀ i : Fin k, ∃ c > 0, c ≤ r_f i ∧ ∀ j : Fin k, c ≤ ρ_p i j := fun i =>
    exists_pos_le_all (r_f i) (hr_fpos i) (ρ_p i) (hρ_ppos i)
  choose ρ_r hρ_rpos hρ_rle hρ_rall using hρ_row
  obtain ⟨η₀, hη₀pos, _, hη₀all⟩ := exists_pos_le_all 1 zero_lt_one ε_r hε_rpos
  obtain ⟨ρ₀, hρ₀pos, hρ₀_U, hρ₀all⟩ := exists_pos_le_all r_U hr_Upos ρ_r hρ_rpos
  have hη₀_le_f : ∀ i : Fin k, η₀ ≤ η_f i := fun i => le_trans (hη₀all i) (hε_rle i)
  have hρ₀_le_f : ∀ i : Fin k, ρ₀ ≤ r_f i := fun i => le_trans (hρ₀all i) (hρ_rle i)
  have hcomm₀ : ∀ i j : Fin k, ∀ s₁ ∈ Ioo (-η₀) η₀, ∀ s₂ ∈ Ioo (-η₀) η₀,
      ∀ y ∈ ball x₀ ρ₀, φ_flow i s₁ (φ_flow j s₂ y) = φ_flow j s₂ (φ_flow i s₁ y) := by
    intro i j s₁ hs₁ s₂ hs₂ y hy
    have h1 : η₀ ≤ ε_p i j := le_trans (hη₀all i) (hε_rall i j)
    have h2 : ρ₀ ≤ ρ_p i j := le_trans (hρ₀all i) (hρ_rall i j)
    exact hcomm_p i j s₁ (Ioo_subset_Ioo (by linarith) h1 hs₁)
      s₂ (Ioo_subset_Ioo (by linarith) h1 hs₂) y (ball_subset_ball h2 hy)
  have hφ_cd₀ : ∀ i : Fin k,
      ContDiffOn ℝ ∞ (Function.uncurry (φ_flow i)) (Ioo (-η₀) η₀ ×ˢ ball x₀ ρ₀) := fun i =>
    (hφ_cd i).mono (Set.prod_mono
      (Ioo_subset_Ioo (by linarith [hη₀_le_f i]) (hη₀_le_f i))
      (ball_subset_ball (hρ₀_le_f i)))
  have hφ_cont₀ : ∀ i : Fin k, ContinuousAt (Function.uncurry (φ_flow i)) (0, x₀) := fun i =>
    ((hφ_cd₀ i).continuousOn).continuousAt
      ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨⟨by linarith, hη₀pos⟩, mem_ball_self hρ₀pos⟩)
  have hφ_0₀ : ∀ i : Fin k, ∀ x ∈ ball x₀ ρ₀, φ_flow i 0 x = x := fun i x hx =>
    hφ_0 i x (ball_subset_ball (hρ₀_le_f i) hx)
  -- Step 3: Nested shrinking so any `≤ k`-fold composition stays inside `ball x₀ ρ₀`.
  obtain ⟨η₁, hη₁pos, ρ₁, hρ₁pos, hη₁le, hρ₁le, hstay⟩ :=
    exists_foldFlows_stay hη₀pos (fun i => hφ_0₀ i x₀ (mem_ball_self hρ₀pos)) hφ_cont₀ k ρ₀ hρ₀pos le_rfl
  -- Step 4: Define the multi-flow map `Ψ : (Fin k → ℝ) × H → E` on the open box `N`.
  let B_t : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k => Ioo (-η₁) η₁
  let B_y : Set H := ball (0 : H) ρ₁
  let N : Set ((Fin k → ℝ) × H) := B_t ×ˢ B_y
  have hBt_open : IsOpen B_t := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hN_open : IsOpen N := hBt_open.prod isOpen_ball
  have h0Bt : (0 : Fin k → ℝ) ∈ B_t := fun _ _ => ⟨neg_lt_zero.mpr hη₁pos, hη₁pos⟩
  have h0N : ((0 : Fin k → ℝ), (0 : H)) ∈ N := ⟨h0Bt, mem_ball_self hρ₁pos⟩
  let Ψ : ((Fin k → ℝ) × H) → E := fun q => foldFlows φ_flow q.1 (List.finRange k) (x₀ + q.2.1)
  have hBy_ball : ∀ y ∈ B_y, x₀ + y.1 ∈ ball x₀ ρ₁ := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [B_y, Metric.mem_ball, dist_eq_norm] using hy
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ N := by
    have hfold_cd := contDiffOn_foldFlows hη₁le hφ_cd₀ hstay (List.finRange k) (by simp)
    have hmap : ContDiffOn ℝ ∞ (fun q : (Fin k → ℝ) × H => (q.1, x₀ + q.2.1)) N :=
      contDiff_fst.contDiffOn.prodMk
        (contDiff_const.add ((Submodule.subtypeL H).contDiff.comp contDiff_snd)).contDiffOn
    exact hfold_cd.comp hmap (fun q hq => ⟨hq.1, hBy_ball q.2 hq.2⟩)
  have hΨ_00 : Ψ (0, 0) = x₀ := by
    change foldFlows φ_flow 0 (List.finRange k) (x₀ + 0) = x₀
    rw [add_zero]
    exact foldFlows_zero (fun i _ => hφ_0₀ i x₀ (mem_ball_self hρ₀pos))
  -- Step 5: Compute `fderiv ℝ Ψ q (Pi.single i 1, 0) = V i (Ψ q)` for all `q ∈ N` and `i : Fin k`.
  have hΨ_fderiv_coord : ∀ q ∈ N, ∀ i : Fin k,
      fderiv ℝ Ψ q (Pi.single i 1, 0) = V i (Ψ q) := by
    intro ⟨t, y⟩ hq i
    have ht : ∀ j, t j ∈ Ioo (-η₁) η₁ := fun j => hq.1 j (Set.mem_univ j)
    have hx_ball : x₀ + y.1 ∈ ball x₀ ρ₁ := hBy_ball y hq.2
    let z : E := foldFlows φ_flow t ((List.finRange k).erase i) (x₀ + y.1)
    have hz_ball : z ∈ ball x₀ ρ₀ :=
      hstay ((List.finRange k).erase i) (by simp) t ht (x₀ + y.1) hx_ball
    have hΨ_eq_z : Ψ (t, y) = φ_flow i (t i) z :=
      foldFlows_pull_front hη₁le hcomm₀ hstay (by simp) (List.nodup_finRange k)
        (List.mem_finRange i) ht hx_ball
    -- Along `s ↦ (t + s • Pi.single i 1, y)`, `Ψ` reduces to `s ↦ φ_flow i (t i + s) z`.
    have hev : (fun s : ℝ => Ψ (t + s • Pi.single i 1, y)) =ᶠ[𝓝 0]
        (fun s : ℝ => φ_flow i (t i + s) z) := by
      have hnhds : {s : ℝ | t i + s ∈ Ioo (-η₁) η₁} ∈ 𝓝 (0 : ℝ) := by
        have hc : Continuous (fun s : ℝ => t i + s) := continuous_const.add continuous_id
        exact hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using ht i))
      filter_upwards [hnhds] with s hs
      let t_s : Fin k → ℝ := t + s • (Pi.single i (1 : ℝ) : Fin k → ℝ)
      have hts : ∀ j : Fin k, t_s j ∈ Ioo (-η₁) η₁ := fun j => by
        by_cases hji : j = i
        · subst hji; simpa [t_s] using hs
        · simpa [t_s, Pi.single_eq_of_ne hji] using ht j
      have hpull := foldFlows_pull_front hη₁le hcomm₀ hstay (by simp) (List.nodup_finRange k)
        (List.mem_finRange i) hts hx_ball
      have hti_val : t_s i = t i + s := by simp [t_s]
      have hcongr : foldFlows φ_flow t_s ((List.finRange k).erase i) (x₀ + y.1) = z := by
        refine foldFlows_congr_time (fun j hj => ?_)
        have hji : j ≠ i := fun heq => by
          subst heq
          exact notMem_erase_of_nodup (List.nodup_finRange k) j hj
        simp [t_s, Pi.single_eq_of_ne hji]
      change foldFlows φ_flow t_s (List.finRange k) (x₀ + y.1) = φ_flow i (t i + s) z
      rw [hpull, hti_val, hcongr]
    -- Derivative via the ODE of `φ_flow i`.
    have hti₀ : t i ∈ Ioo (-η_f i) (η_f i) :=
      Ioo_subset_Ioo (by linarith [hη₁le, hη₀_le_f i]) (le_trans hη₁le (hη₀_le_f i)) (ht i)
    have hode_z : HasDerivAt (fun τ => φ_flow i τ z) (V i (φ_flow i (t i) z)) (t i) :=
      hφ_ode i (t i) hti₀ z (ball_subset_ball (hρ₀_le_f i) hz_ball)
    have hshift : HasDerivAt (fun s : ℝ => t i + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (t i)
    have hd_ode : HasDerivAt (fun s : ℝ => Ψ (t + s • Pi.single i 1, y)) (V i (Ψ (t, y))) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => φ_flow i (t i + s) z) (V i (φ_flow i (t i) z)) 0 := by
        have hcomp := HasDerivAt.scomp (h := fun s : ℝ => t i + s) (0 : ℝ)
          (by simpa using hode_z) hshift
        simpa only [Function.comp_def, one_smul] using hcomp
      rw [← hΨ_eq_z] at h1
      exact h1.congr_of_eventuallyEq hev
    -- Derivative via chain rule on `Ψ`.
    have hΨ_diff : HasFDerivAt Ψ (fderiv ℝ Ψ (t, y)) (t, y) :=
      ((hΨ_cd.contDiffAt (hN_open.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => (t + s • Pi.single i (1 : ℝ), y))
        (Pi.single i (1 : ℝ), (0 : H)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => t + s • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add t
      exact h1.prodMk (hasDerivAt_const (0 : ℝ) y)
    have hd_chain : HasDerivAt (fun s : ℝ => Ψ (t + s • Pi.single i 1, y))
        (fderiv ℝ Ψ (t, y) (Pi.single i 1, 0)) 0 := by
      have h0 : (t + (0 : ℝ) • Pi.single i (1 : ℝ), y) = (t, y) := by simp
      have hΨ_diff' : HasFDerivAt Ψ (fderiv ℝ Ψ (t, y)) (t + (0 : ℝ) • Pi.single i 1, y) := by
        rwa [h0]
      exact hΨ_diff'.comp_hasDerivAt 0 hline
    exact hd_chain.unique hd_ode
  -- Step 6: Show `HasFDerivAt Ψ (L : _ →L[ℝ] E) (0, 0)`.
  have hΨ_fderiv_0 : HasFDerivAt Ψ (L : ((Fin k → ℝ) × H) →L[ℝ] E) (0, 0) := by
    have hΨ_diff0 : HasFDerivAt Ψ (fderiv ℝ Ψ (0, 0)) (0, 0) :=
      ((hΨ_cd.contDiffAt (hN_open.mem_nhds h0N)).differentiableAt (by simp)).hasFDerivAt
    have hfd_eq : fderiv ℝ Ψ (0, 0) = (L : ((Fin k → ℝ) × H) →L[ℝ] E) := by
      refine ContinuousLinearMap.ext fun ⟨t, y⟩ => ?_
      -- Action on `(0, y)` via the spatial slice `s ↦ Ψ (0, s • y) = x₀ + s • y.1`.
      have hslice : fderiv ℝ Ψ (0, 0) (0, y) = y.1 := by
        have hev : (fun s : ℝ => Ψ (0, s • y)) =ᶠ[𝓝 0] (fun s : ℝ => x₀ + s • y.1) := by
          have hc : Continuous (fun s : ℝ => s • y) := continuous_id.smul continuous_const
          have hnhds : {s : ℝ | s • y ∈ B_y} ∈ 𝓝 (0 : ℝ) :=
            hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simp [hρ₁pos]))
          filter_upwards [hnhds] with s hs
          change foldFlows φ_flow 0 (List.finRange k) (x₀ + s • y.1) = x₀ + s • y.1
          exact foldFlows_zero (fun i _ => hφ_0₀ i _ (ball_subset_ball hρ₁le (hBy_ball (s • y) hs)))
        have hd1 : HasDerivAt (fun s : ℝ => Ψ (0, s • y)) y.1 0 := by
          have h0 : HasDerivAt (fun s : ℝ => x₀ + s • y.1) y.1 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y.1).const_add x₀
          exact h0.congr_of_eventuallyEq hev
        have hline : HasDerivAt (fun s : ℝ => ((0 : Fin k → ℝ), s • y)) ((0 : Fin k → ℝ), y) 0 := by
          have h1 : HasDerivAt (fun s : ℝ => s • y) y 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
          exact (hasDerivAt_const (0 : ℝ) (0 : Fin k → ℝ)).prodMk h1
        have hd2 : HasDerivAt (fun s : ℝ => Ψ (0, s • y)) (fderiv ℝ Ψ (0, 0) (0, y)) 0 := by
          have h0 : ((0 : Fin k → ℝ), (0 : ℝ) • y) = ((0 : Fin k → ℝ), (0 : H)) := by simp
          have hΨ_diff0' : HasFDerivAt Ψ (fderiv ℝ Ψ (0, 0)) ((0 : Fin k → ℝ), (0 : ℝ) • y) := by
            rwa [h0]
          exact hΨ_diff0'.comp_hasDerivAt 0 hline
        exact hd2.unique hd1
      -- Combine basis directions `(Pi.single i 1, 0)` and `(0, y)`.
      have hdecomp : (t, y) = (∑ i : Fin k, t i • (Pi.single i (1 : ℝ), (0 : H))) + ((0 : Fin k → ℝ), y) := by
        apply Prod.ext
        · ext j
          simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum]
      simp_rw [map_smul, hΨ_fderiv_coord (0, 0) h0N, hΨ_00]
      rw [hslice]
      rfl
    rwa [hfd_eq] at hΨ_diff0
  -- Step 7: Apply smooth inverse function theorem and shrink to a cube neighborhood.
  obtain ⟨e, he_coe, h0_src, he_sub, he_cd, he_symm_cd⟩ :=
    TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar.smoothInverseOn hN_open hΨ_cd h0N L hΨ_fderiv_0
  have hΨ_cont0 : ContinuousAt Ψ (0, 0) :=
    (hΨ_cd.continuousOn).continuousAt (hN_open.mem_nhds h0N)
  have hpre_U : e.source ∩ Ψ ⁻¹' U ∈ 𝓝 ((0 : Fin k → ℝ), (0 : H)) :=
    Filter.inter_mem (e.open_source.mem_nhds h0_src)
      (hΨ_cont0.preimage_mem_nhds (hU.mem_nhds (by rwa [hΨ_00])))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_U
  obtain ⟨S, hS, T, hT, hST⟩ := hpre_U
  obtain ⟨η, hηpos, hηsub⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨W, hWsub, hWopen, h0W⟩ := _root_.mem_nhds_iff.mp hT
  let Q : Set ((Fin k → ℝ) × H) := (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W
  have hQ_open : IsOpen Q := (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).prod hWopen
  have hQ_sub : Q ⊆ e.source ∩ Ψ ⁻¹' U := by
    intro ⟨t, y⟩ ⟨ht, hy⟩
    refine hST ⟨hηsub ?_, hWsub hy⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hηpos]
    intro i
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt]
    exact ht i (Set.mem_univ i)
  let e₁ : OpenPartialHomeomorph ((Fin k → ℝ) × H) E := e.restrOpen Q hQ_open
  let φ : OpenPartialHomeomorph E ((Fin k → ℝ) × H) := e₁.symm
  have h0Q : ((0 : Fin k → ℝ), (0 : H)) ∈ Q := ⟨fun _ _ => ⟨neg_lt_zero.mpr hηpos, hηpos⟩, h0W⟩
  have h0_e₁ : ((0 : Fin k → ℝ), (0 : H)) ∈ e₁.source := ⟨(hQ_sub h0Q).1, h0Q⟩
  have he₁_tgt : e₁.source = Q := by
    ext q
    exact ⟨fun hq => hq.2, fun hq => ⟨(hQ_sub hq).1, hq⟩⟩
  have hφ_tgt : φ.target = Q := he₁_tgt
  have hφ_symm_coe : (φ.symm : (Fin k → ℝ) × H → E) = Ψ := he_coe
  have hx₀_src : x₀ ∈ φ.source := by
    have : e₁ (0, 0) ∈ e₁.target := e₁.map_source h0_e₁
    have hval : e₁ (0, 0) = x₀ := by change (e : _ → E) (0, 0) = x₀; rw [he_coe]; exact hΨ_00
    rwa [hval] at this
  have hφ_src_U : φ.source ⊆ U := by
    intro x hx
    have hq : φ x ∈ Q := hφ_tgt ▸ φ.map_source hx
    have hΨ_eq : Ψ (φ x) = x := by
      rw [← he_coe]
      exact e₁.right_inv hx
    rw [← hΨ_eq]
    exact (hQ_sub hq).2
  have hφ_x₀ : φ x₀ = (0, 0) := by
    have hval : e₁ (0, 0) = x₀ := by change (e : _ → E) (0, 0) = x₀; rw [he_coe]; exact hΨ_00
    rw [← hval]
    exact e₁.left_inv h0_e₁
  have hφ_cd : ContDiffOn ℝ ∞ (φ : E → (Fin k → ℝ) × H) φ.source :=
    he_symm_cd.mono (fun x hx => hx.1)
  have hφ_symm_cd : ContDiffOn ℝ ∞ (φ.symm : (Fin k → ℝ) × H → E) φ.target := by
    rw [hφ_symm_coe]
    exact hΨ_cd.mono (fun q hq => he_sub (hQ_sub (hφ_tgt ▸ hq)).1)
  have hrect_symm : ∀ i : Fin k, ∀ q ∈ φ.target,
      fderiv ℝ (φ.symm : (Fin k → ℝ) × H → E) q (Pi.single i 1, 0) = V i (φ.symm q) := by
    intro i q hq
    rw [hφ_symm_coe]
    exact hΨ_fderiv_coord q (he_sub (hQ_sub (hφ_tgt ▸ hq)).1) i
  have hrect : ∀ i : Fin k, ∀ x ∈ φ.source,
      fderiv ℝ (φ : E → (Fin k → ℝ) × H) x (V i x) = (Pi.single i 1, 0) := by
    intro i x hx
    have hq : φ x ∈ φ.target := φ.map_source hx
    have hd_φ : HasFDerivAt (φ : E → (Fin k → ℝ) × H) (fderiv ℝ (φ : E → (Fin k → ℝ) × H) x) x :=
      ((hφ_cd.contDiffAt (φ.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hd_symm : HasFDerivAt (φ.symm : (Fin k → ℝ) × H → E)
        (fderiv ℝ (φ.symm : (Fin k → ℝ) × H → E) (φ x)) (φ x) :=
      ((hφ_symm_cd.contDiffAt (φ.open_target.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (by rwa [φ.left_inv hx] : HasFDerivAt (φ : E → (Fin k → ℝ) × H)
        (fderiv ℝ (φ : E → (Fin k → ℝ) × H) x) (φ.symm (φ x))).comp (φ x) hd_symm
    have hid : HasFDerivAt ((φ : E → (Fin k → ℝ) × H) ∘ φ.symm)
        (ContinuousLinearMap.id ℝ ((Fin k → ℝ) × H)) (φ x) :=
      (hasFDerivAt_id (φ x)).congr_of_eventuallyEq (by
        filter_upwards [φ.open_target.mem_nhds hq] with p hp
        exact φ.right_inv hp)
    have hL : (fderiv ℝ (φ : E → (Fin k → ℝ) × H) x).comp
        (fderiv ℝ (φ.symm : (Fin k → ℝ) × H → E) (φ x)) =
        ContinuousLinearMap.id ℝ ((Fin k → ℝ) × H) := hcomp.unique hid
    have h1 := congrArg (fun M : ((Fin k → ℝ) × H) →L[ℝ] ((Fin k → ℝ) × H) => M (Pi.single i 1, 0)) hL
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [hrect_symm i (φ x) hq, φ.left_inv hx] at h1
    exact h1
  refine ⟨ℓ, hℓ, φ, η, W, hηpos, hWopen, h0W, hx₀_src, hφ_src_U, hφ_x₀, hφ_tgt,
    hφ_cd, hφ_symm_cd, hrect_symm, hrect, ?_⟩
  intro i a b t γ ht hγ
  have hγt := hγ t ht
  have hd_φ : HasFDerivAt (φ : E → (Fin k → ℝ) × H)
      (fderiv ℝ (φ : E → (Fin k → ℝ) × H) (γ t)) (γ t) :=
    ((hφ_cd.contDiffAt (φ.open_source.mem_nhds hγt.1)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hd_φ.comp_hasDerivAt t hγt.2
  rwa [hrect i (γ t) hγt.1] at hcomp

end Banach

section FiniteDimensional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Simultaneous Local Rectification (Finite-Dimensional Model Specialization)** (Lee, Theorem 9.46):
when `E` and `F` are finite-dimensional with `finrank ℝ ((Fin k → ℝ) × F) = finrank ℝ E`, `k`
smooth pairwise commuting vector fields that are linearly independent at `x₀` admit a local `C^∞`
diffeomorphism `φ : OpenPartialHomeomorph E ((Fin k → ℝ) × F)` straightening every `V i` to
`(Pi.single i 1, 0)`. -/
theorem exists_simultaneous_rectification_of_finrank
    {k : ℕ} (hdim : Module.finrank ℝ ((Fin k → ℝ) × F) = Module.finrank ℝ E)
    {V : Fin k → E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hV : ∀ i : Fin k, ContDiffOn ℝ ∞ (V i) U)
    (hcomm : ∀ i j : Fin k, ∀ x ∈ U, VectorField.lieBracket ℝ (V i) (V j) x = 0)
    (hind : LinearIndependent ℝ (fun i => V i x₀)) :
    ∃ (φ : OpenPartialHomeomorph E ((Fin k → ℝ) × F)) (η : ℝ) (W : Set F),
      0 < η ∧ IsOpen W ∧ (0 : F) ∈ W ∧
      x₀ ∈ φ.source ∧ φ.source ⊆ U ∧ φ x₀ = (0, 0) ∧
      φ.target = (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W ∧
      ContDiffOn ℝ ∞ (φ : E → (Fin k → ℝ) × F) φ.source ∧
      ContDiffOn ℝ ∞ (φ.symm : (Fin k → ℝ) × F → E) φ.target ∧
      (∀ i : Fin k, ∀ q ∈ φ.target,
        fderiv ℝ (φ.symm : (Fin k → ℝ) × F → E) q (Pi.single i 1, 0) = V i (φ.symm q)) ∧
      (∀ i : Fin k, ∀ x ∈ φ.source,
        fderiv ℝ (φ : E → (Fin k → ℝ) × F) x (V i x) = (Pi.single i 1, 0)) := by
  obtain ⟨ℓ, hℓ, φ₀, η, W₀, hηpos, hW₀, h0W₀, hx₀_src, hsrc_U, hφ₀_x₀, htgt,
    hφ₀_cd, hφ₀_symm_cd, hrect_symm, hrect, _⟩ :=
    exists_simultaneous_rectification hU hx₀ hV hcomm hind
  let π : E →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi ℓ
  let H := LinearMap.ker π.toLinearMap
  have hrank_H : Module.finrank ℝ H = Module.finrank ℝ F := by
    have hsurj : Function.Surjective π.toLinearMap := fun t => by
      refine ⟨∑ i : Fin k, t i • V i x₀, ?_⟩
      ext j
      change ℓ j (∑ i : Fin k, t i • V i x₀) = t j
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, hℓ, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hadd := LinearMap.finrank_range_add_finrank_ker π.toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin] at hadd
    have hadd' : k + Module.finrank ℝ H = Module.finrank ℝ E := hadd
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hdim
    omega
  let eH : H ≃L[ℝ] F := (LinearEquiv.ofFinrankEq H F hrank_H).toContinuousLinearEquiv
  let eProd : ((Fin k → ℝ) × H) ≃L[ℝ] ((Fin k → ℝ) × F) :=
    (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)).prodCongr eH
  let φ : OpenPartialHomeomorph E ((Fin k → ℝ) × F) :=
    { toFun := eProd ∘ φ₀
      invFun := φ₀.symm ∘ eProd.symm
      source := φ₀.source
      target := eProd.symm ⁻¹' φ₀.target
      map_source' := fun x hx => by
        change eProd.symm (eProd (φ₀ x)) ∈ φ₀.target
        rw [eProd.symm_apply_apply]
        exact φ₀.map_source hx
      map_target' := fun q hq => φ₀.map_target hq
      left_inv' := fun x hx => by
        change φ₀.symm (eProd.symm (eProd (φ₀ x))) = x
        rw [eProd.symm_apply_apply, φ₀.left_inv hx]
      right_inv' := fun q hq => by
        change eProd (φ₀ (φ₀.symm (eProd.symm q))) = q
        rw [φ₀.right_inv hq, eProd.apply_symm_apply]
      open_source := φ₀.open_source
      open_target := φ₀.open_target.preimage eProd.symm.continuous
      continuousOn_toFun := eProd.continuous.comp_continuousOn φ₀.continuousOn
      continuousOn_invFun := φ₀.continuousOn_invFun.comp eProd.symm.continuous.continuousOn (fun _ h => h) }
  have hφ_src : φ.source = φ₀.source := rfl
  have hφ_coe : (φ : E → (Fin k → ℝ) × F) = eProd ∘ φ₀ := rfl
  have hφ_symm_coe : (φ.symm : (Fin k → ℝ) × F → E) = φ₀.symm ∘ eProd.symm := rfl
  refine ⟨φ, η, eH '' W₀, hηpos, eH.toHomeomorph.isOpenMap _ hW₀, ⟨0, h0W₀, map_zero eH⟩,
    hφ_src ▸ hx₀_src, hφ_src ▸ hsrc_U,
    by change eProd (φ₀ x₀) = (0, 0); rw [hφ₀_x₀]; exact map_zero eProd, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨t, y⟩
    change eProd.symm (t, y) ∈ φ₀.target ↔
      (t, y) ∈ (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ (eH '' W₀)
    rw [htgt]
    simp only [mem_prod, mem_image]
    constructor
    · rintro ⟨ht, hy⟩
      exact ⟨ht, eH.symm y, hy, eH.apply_symm_apply y⟩
    · rintro ⟨ht, z, hz, rfl⟩
      refine ⟨ht, ?_⟩
      change eH.symm (eH z) ∈ W₀
      rw [eH.symm_apply_apply]
      exact hz
  · exact eProd.contDiff.comp_contDiffOn (hφ_src ▸ hφ₀_cd)
  · exact hφ₀_symm_cd.comp eProd.symm.contDiff.contDiffOn (fun _ h => h)
  · intro i q hq
    have hq₀ : eProd.symm q ∈ φ₀.target := hq
    have hd1 : HasFDerivAt (φ₀.symm : (Fin k → ℝ) × H → E)
        (fderiv ℝ (φ₀.symm : (Fin k → ℝ) × H → E) (eProd.symm q)) (eProd.symm q) :=
      ((hφ₀_symm_cd.contDiffAt (φ₀.open_target.mem_nhds hq₀)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hd1.comp q eProd.symm.hasFDerivAt
    have hfeq : fderiv ℝ (φ.symm : (Fin k → ℝ) × F → E) q =
        (fderiv ℝ (φ₀.symm : (Fin k → ℝ) × H → E) (eProd.symm q)).comp
          (eProd.symm : ((Fin k → ℝ) × F) →L[ℝ] ((Fin k → ℝ) × H)) := by
      rw [hφ_symm_coe]; exact hcomp.fderiv
    rw [hfeq, ContinuousLinearMap.comp_apply]
    have hvec : (eProd.symm : ((Fin k → ℝ) × F) →L[ℝ] ((Fin k → ℝ) × H)) (Pi.single i 1, 0) =
        (Pi.single i 1, 0) := by simp [eProd]
    rw [hvec, hrect_symm i (eProd.symm q) hq₀]
    rfl
  · intro i x hx
    have hx₀' : x ∈ φ₀.source := hφ_src ▸ hx
    have hd1 : HasFDerivAt (φ₀ : E → (Fin k → ℝ) × H) (fderiv ℝ (φ₀ : E → (Fin k → ℝ) × H) x) x :=
      ((hφ₀_cd.contDiffAt (φ₀.open_source.mem_nhds hx₀')).differentiableAt (by simp)).hasFDerivAt
    have hcomp := eProd.hasFDerivAt.comp x hd1
    have hfeq : fderiv ℝ (φ : E → (Fin k → ℝ) × F) x =
        (eProd : ((Fin k → ℝ) × H) →L[ℝ] ((Fin k → ℝ) × F)).comp
          (fderiv ℝ (φ₀ : E → (Fin k → ℝ) × H) x) := by
      rw [hφ_coe]; exact hcomp.fderiv
    rw [hfeq, ContinuousLinearMap.comp_apply, hrect i x hx₀']
    change (Pi.single i 1, eH 0) = (Pi.single i 1, 0)
    rw [map_zero]

/-- **Simultaneous Local Rectification in Euclidean Coordinates `(Fin k → ℝ) × (Fin (d - k) → ℝ)`**
(Lee, Theorem 9.46, finite-dimensional coordinate form):
for `d = Module.finrank ℝ E`, any `k` smooth pairwise commuting vector fields that are linearly
independent at `x₀` admit a local `C^∞` coordinate chart into `(Fin k → ℝ) × (Fin (d - k) → ℝ)`
straightening every `V i` to `(Pi.single i 1, 0)`. -/
theorem exists_simultaneous_rectification_fin
    {k : ℕ} {V : Fin k → E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hV : ∀ i : Fin k, ContDiffOn ℝ ∞ (V i) U)
    (hcomm : ∀ i j : Fin k, ∀ x ∈ U, VectorField.lieBracket ℝ (V i) (V j) x = 0)
    (hind : LinearIndependent ℝ (fun i => V i x₀)) :
    ∃ (φ : OpenPartialHomeomorph E ((Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ)))
      (η : ℝ) (W : Set (Fin (Module.finrank ℝ E - k) → ℝ)),
      0 < η ∧ IsOpen W ∧ (0 : Fin (Module.finrank ℝ E - k) → ℝ) ∈ W ∧
      x₀ ∈ φ.source ∧ φ.source ⊆ U ∧ φ x₀ = (0, 0) ∧
      φ.target = (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W ∧
      ContDiffOn ℝ ∞ (φ : E → (Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ)) φ.source ∧
      ContDiffOn ℝ ∞ (φ.symm : (Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ) → E) φ.target ∧
      (∀ i : Fin k, ∀ q ∈ φ.target,
        fderiv ℝ (φ.symm : (Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ) → E) q
          (Pi.single i 1, 0) = V i (φ.symm q)) ∧
      (∀ i : Fin k, ∀ x ∈ φ.source,
        fderiv ℝ (φ : E → (Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ)) x (V i x) =
          (Pi.single i 1, 0)) := by
  have hkle : k ≤ Module.finrank ℝ E := by
    have hcard := hind.fintype_card_le_finrank
    simpa [Fintype.card_fin] using hcard
  have hdim : Module.finrank ℝ ((Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ)) =
      Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
      Fintype.card_fin]
    omega
  exact exists_simultaneous_rectification_of_finrank hdim hU hx₀ hV hcomm hind

end FiniteDimensional

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Simultaneous Local Rectification on Smooth Manifolds** (Lee, *Introduction to Smooth Manifolds*,
Theorem 9.46, manifold version):

Given `k` smooth (`C^∞`) vector fields `V : Fin k → (x : M) → TangentSpace I x` on an open
neighborhood `U` of `x₀` in a boundaryless smooth Banach manifold `M` that commute pairwise
(`∀ i j, ∀ x ∈ U, VectorField.mlieBracket I (V i) (V j) x = 0`) and are linearly independent at
`x₀`, there exist continuous linear functionals `ℓ : Fin k → StrongDual ℝ E` (yielding the
closed kernel subspace `K = LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap ⊆ E`) and a local
`C^∞` coordinate diffeomorphism `ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)` centered at `x₀`
with
cube target `(Set.pi Set.univ fun _ => Ioo (-η) η) ×ˢ W` such that:
* `mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) ψ x (V i x) = (Pi.single i 1, 0)` for all `i` and `x ∈ ψ.source`;
* `mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I ψ.symm q (Pi.single i 1, 0) = V i (ψ.symm q)` for all `i` and
  `q ∈ ψ.target`. -/
theorem exists_simultaneous_rectification_manifold {k : ℕ}
    {V : Fin k → (x : M) → TangentSpace I x} {U : Set M} {x₀ : M}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hV : ∀ i : Fin k, ContMDiffOn I I.tangent ∞ (T% (V i)) U)
    (hcomm : ∀ i j : Fin k, ∀ x ∈ U, VectorField.mlieBracket I (V i) (V j) x = 0)
    (hind : LinearIndependent ℝ (fun i => V i x₀)) :
    ∃ (ℓ : Fin k → StrongDual ℝ E)
      (ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap))
      (η : ℝ) (W : Set (LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap)),
      0 < η ∧ IsOpen W ∧ (0 : LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) ∈ W ∧
      x₀ ∈ ψ.source ∧ ψ.source ⊆ U ∧ ψ x₀ = (0, 0) ∧
      ψ.target = (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) ×ˢ W ∧
      ContMDiffOn I 𝓘(ℝ, (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) ∞
        (ψ : M → (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) ψ.source ∧
      ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) I ∞
        (ψ.symm : (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap → M) ψ.target ∧
      (∀ i : Fin k, ∀ q ∈ ψ.target,
        mfderiv 𝓘(ℝ, (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) I
          (ψ.symm : (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap → M) q
          (Pi.single i 1, 0) = V i (ψ.symm q)) ∧
      (∀ i : Fin k, ∀ x ∈ ψ.source,
        mfderiv I 𝓘(ℝ, (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap)
          (ψ : M → (Fin k → ℝ) × LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap) x (V i x) =
          (Pi.single i 1, 0)) := by
  let c := extChartAt I x₀
  have hrange : range I = Set.univ := I.range_eq_univ
  have hc_src : x₀ ∈ c.source := mem_extChartAt_source x₀
  have hc_src_open : IsOpen c.source := isOpen_extChartAt_source x₀
  have hc_tgt_open : IsOpen c.target := by
    rw [extChartAt_target, hrange, inter_univ]
    exact (chartAt H x₀).open_target.preimage I.continuous_symm
  let U_c : Set M := U ∩ c.source
  have hUc_open : IsOpen U_c := hU.inter hc_src_open
  have hx₀_Uc : x₀ ∈ U_c := ⟨hx₀, hc_src⟩
  let B_c : Set E := c.target ∩ c.symm ⁻¹' U_c
  have hBc_open : IsOpen B_c :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hc_tgt_open hUc_open
  have hcx₀_Bc : c x₀ ∈ B_c :=
    ⟨mem_extChartAt_target x₀, by simpa [c.left_inv hc_src] using hx₀_Uc⟩
  let V_loc : Fin k → E → E := fun i => VectorField.mpullback 𝓘(ℝ, E) I c.symm (V i)
  have hV_loc_cd : ∀ i : Fin k, ContDiffOn ℝ ∞ (V_loc i) B_c := fun i => by
    have hcm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (T% (VectorField.mpullback 𝓘(ℝ, E) I c.symm (V i))) B_c := by
      intro u hu
      have hsymm_cd : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ c.symm (range I) u :=
        contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hu.1
      have hsymm_inv : (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) u).IsInvertible :=
        isInvertible_mfderivWithin_extChartAt_symm hu.1
      have hmaps : c.symm ⁻¹' U ∈ 𝓝[B_c] u :=
        Filter.mem_of_superset self_mem_nhdsWithin (fun v hv => hv.2.1)
      have h1 := ContMDiffWithinAt.mpullbackWithin_vectorField_of_eq'
        (hV i (c.symm u) hu.2.1) hsymm_cd hsymm_inv hu
        hBc_open.uniqueMDiffOn (by simp) hmaps
        (by rw [hrange]; exact subset_univ _) rfl
      simpa only [hrange, VectorField.mpullbackWithin_univ] using h1
    have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (V_loc i) B_c :=
      (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp_contMDiffOn hcm
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  have hcomm_loc : ∀ i j : Fin k, ∀ u ∈ B_c, VectorField.lieBracket ℝ (V_loc i) (V_loc j) u = 0 := by
    intro i j u hu
    have : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
    have hnat : VectorField.mpullback 𝓘(ℝ, E) I c.symm (VectorField.mlieBracket I (V i) (V j)) u =
        VectorField.mlieBracket 𝓘(ℝ, E)
          (VectorField.mpullback 𝓘(ℝ, E) I c.symm (V i))
          (VectorField.mpullback 𝓘(ℝ, E) I c.symm (V j)) u :=
      VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
        (((hV i).contMDiffAt (hU.mem_nhds hu.2.1)).mdifferentiableAt (by simp))
        (((hV j).contMDiffAt (hU.mem_nhds hu.2.1)).mdifferentiableAt (by simp))
        ((contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hu.1).contMDiffAt
          (by rw [hrange]; exact Filter.univ_mem))
        (by simp [minSmoothness_of_isRCLikeNormedField])
    have hml_eq : (VectorField.mlieBracket 𝓘(ℝ, E)
        (VectorField.mpullback 𝓘(ℝ, E) I c.symm (V i))
        (VectorField.mpullback 𝓘(ℝ, E) I c.symm (V j)) u : E) =
        VectorField.lieBracket ℝ (V_loc i) (V_loc j) u := by
      have h1 := congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin
        (𝕜 := ℝ) (E := E) (V := VectorField.mpullback 𝓘(ℝ, E) I c.symm (V i))
        (W := VectorField.mpullback 𝓘(ℝ, E) I c.symm (V j)) (s := univ)) u
      rw [VectorField.mlieBracketWithin_univ] at h1
      have h2 := congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ) (V := V_loc i) (W := V_loc j)) u
      exact h1.trans h2
    rw [← hml_eq, ← hnat, VectorField.mpullback_apply, hcomm i j (c.symm u) hu.2.1, map_zero]
    rfl
  have hind_loc : LinearIndependent ℝ (fun i => V_loc i (c x₀)) := by
    have hinv0 : (mfderiv 𝓘(ℝ, E) I c.symm (c x₀)).IsInvertible := by
      have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := x₀) (mem_extChartAt_target x₀)
      rwa [hrange, mfderivWithin_univ] at h
    let A : TangentSpace I (c.symm (c x₀)) →L[ℝ] E := (mfderiv 𝓘(ℝ, E) I c.symm (c x₀)).inverse
    have hA_inj : LinearMap.ker A.toLinearMap = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro v₁ v₂ h
      have h1 := congrArg (mfderiv 𝓘(ℝ, E) I c.symm (c x₀)) h
      change (mfderiv 𝓘(ℝ, E) I c.symm (c x₀)) ((mfderiv 𝓘(ℝ, E) I c.symm (c x₀)).inverse v₁) =
        (mfderiv 𝓘(ℝ, E) I c.symm (c x₀)) ((mfderiv 𝓘(ℝ, E) I c.symm (c x₀)).inverse v₂) at h1
      rwa [hinv0.self_apply_inverse, hinv0.self_apply_inverse] at h1
    have hind' : LinearIndependent ℝ (fun i => V i (c.symm (c x₀))) := by
      have hfun : (fun i => (V i (c.symm (c x₀)) : E)) = (fun i => (V i x₀ : E)) :=
        funext fun i => congrArg (fun z => (V i z : E)) (c.left_inv hc_src)
      rw [hfun]
      exact hind
    exact hind'.map' A.toLinearMap hA_inj
  -- Apply the Banach-space simultaneous rectification theorem in chart coordinates.
  obtain ⟨ℓ, _, φ_loc, η, W, hηpos, hWopen, h0W, hcx₀_src, hsrc_Bc, hφ₀_cx₀, hφ₀_tgt,
    hφ₀_cd, hφ₀_symm_cd, hrect_symm, hrect, _⟩ :=
    exists_simultaneous_rectification hBc_open hcx₀_Bc hV_loc_cd hcomm_loc hind_loc
  let K := LinearMap.ker (ContinuousLinearMap.pi ℓ).toLinearMap
  -- Pull back `φ_loc` through `c = extChartAt I x₀` to an `OpenPartialHomeomorph M ((Fin k → ℝ) × K)`.
  let ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K) :=
    { toFun := fun x => φ_loc (c x)
      invFun := fun q => c.symm (φ_loc.symm q)
      source := c.source ∩ c ⁻¹' φ_loc.source
      target := φ_loc.target
      map_source' := fun x hx => φ_loc.map_source hx.2
      map_target' := fun q hq => by
        have h1 : φ_loc.symm q ∈ B_c := hsrc_Bc (φ_loc.map_target hq)
        refine ⟨c.map_target h1.1, ?_⟩
        change c (c.symm (φ_loc.symm q)) ∈ φ_loc.source
        rw [c.right_inv h1.1]
        exact φ_loc.map_target hq
      left_inv' := fun x hx => by
        rw [φ_loc.left_inv hx.2, c.left_inv hx.1]
      right_inv' := fun q hq => by
        have h1 : φ_loc.symm q ∈ c.target := (hsrc_Bc (φ_loc.map_target hq)).1
        change φ_loc (c (c.symm (φ_loc.symm q))) = q
        rw [c.right_inv h1, φ_loc.right_inv hq]
      open_source := (continuousOn_extChartAt x₀).isOpen_inter_preimage hc_src_open φ_loc.open_source
      open_target := φ_loc.open_target
      continuousOn_toFun :=
        φ_loc.continuousOn.comp ((continuousOn_extChartAt x₀).mono (fun x hx => hx.1))
          (fun x hx => hx.2)
      continuousOn_invFun :=
        (continuousOn_extChartAt_symm x₀).comp φ_loc.continuousOn_invFun
          (fun q hq => (hsrc_Bc (φ_loc.map_target hq)).1) }
  have hx₀_ψsrc : x₀ ∈ ψ.source := ⟨hc_src, hcx₀_src⟩
  have hψ_src_U : ψ.source ⊆ U := fun x hx => by
    have h := (hsrc_Bc hx.2).2.1
    rwa [c.left_inv hx.1] at h
  have hψ_cd : ContMDiffOn I 𝓘(ℝ, (Fin k → ℝ) × K) ∞
      (ψ : M → (Fin k → ℝ) × K) ψ.source := by
    have hφ_cm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, (Fin k → ℝ) × K) ∞ (φ_loc : E → (Fin k → ℝ) × K) φ_loc.source :=
      contMDiffOn_iff_contDiffOn.mpr hφ₀_cd
    exact hφ_cm.comp
      ((contMDiffOn_extChartAt (I := I) (x := x₀)).mono fun x hx => by
        rw [← extChartAt_source I x₀]
        exact hx.1)
      (fun x hx => hx.2)
  have hψ_symm_cd : ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × K) I ∞
      (ψ.symm : (Fin k → ℝ) × K → M) ψ.target := by
    have hφs_cm : ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × K) 𝓘(ℝ, E) ∞
        (φ_loc.symm : (Fin k → ℝ) × K → E) φ_loc.target :=
      contMDiffOn_iff_contDiffOn.mpr hφ₀_symm_cd
    exact (contMDiffOn_extChartAt_symm (I := I) (x := x₀)).comp hφs_cm
      (fun q hq => (hsrc_Bc (φ_loc.map_target hq)).1)
  have hψ_rect_symm : ∀ i : Fin k, ∀ q ∈ ψ.target,
      mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q (Pi.single i 1, 0) =
        V i (ψ.symm q) := by
    intro i q hq
    have hu_src : φ_loc.symm q ∈ φ_loc.source := φ_loc.map_target hq
    have hu_Bc : φ_loc.symm q ∈ B_c := hsrc_Bc hu_src
    have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E) I c.symm (φ_loc.symm q) :=
      ((contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hu_Bc.1).contMDiffAt
        (by rw [hrange]; exact Filter.univ_mem)).mdifferentiableAt (by simp)
    have hφs_diff : HasMFDerivAt 𝓘(ℝ, (Fin k → ℝ) × K) 𝓘(ℝ, E)
        (φ_loc.symm : (Fin k → ℝ) × K → E) q
        (fderiv ℝ (φ_loc.symm : (Fin k → ℝ) × K → E) q) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr
        (((hφ₀_symm_cd.contDiffAt (φ_loc.open_target.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt)
    have hcomp := hsymm_diff.hasMFDerivAt.comp q hφs_diff
    have hmf_eq : mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) q =
        (mfderiv 𝓘(ℝ, E) I c.symm (φ_loc.symm q)).comp
          (fderiv ℝ (φ_loc.symm : (Fin k → ℝ) × K → E) q) := hcomp.mfderiv
    rw [hmf_eq]
    change (mfderiv 𝓘(ℝ, E) I c.symm (φ_loc.symm q))
      (fderiv ℝ (φ_loc.symm : (Fin k → ℝ) × K → E) q (Pi.single i 1, 0)) = V i (c.symm (φ_loc.symm q))
    rw [hrect_symm i q hq]
    have hinv_u : (mfderiv 𝓘(ℝ, E) I c.symm (φ_loc.symm q)).IsInvertible := by
      have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := x₀) hu_Bc.1
      rwa [hrange, mfderivWithin_univ] at h
    change (mfderiv 𝓘(ℝ, E) I c.symm (φ_loc.symm q))
      ((mfderiv 𝓘(ℝ, E) I c.symm (φ_loc.symm q)).inverse (V i (c.symm (φ_loc.symm q)))) =
      V i (c.symm (φ_loc.symm q))
    exact hinv_u.self_apply_inverse (V i (c.symm (φ_loc.symm q)))
  have hψ_rect : ∀ i : Fin k, ∀ x ∈ ψ.source,
      mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) x (V i x) =
        (Pi.single i 1, 0) := by
    intro i x hx
    have hq : ψ x ∈ ψ.target := ψ.map_source hx
    have hy : ψ.symm (ψ x) ∈ ψ.source := ψ.map_target hq
    have hd_ψ : HasMFDerivAt I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm (ψ x))
        (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm (ψ x))) :=
      ((hψ_cd.contMDiffAt (ψ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd_ψs : HasMFDerivAt 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (ψ x)
        (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (ψ x)) :=
      ((hψ_symm_cd.contMDiffAt (ψ.open_target.mem_nhds hq)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := hd_ψ.comp (ψ x) hd_ψs
    have hid : HasMFDerivAt 𝓘(ℝ, (Fin k → ℝ) × K) 𝓘(ℝ, (Fin k → ℝ) × K)
        ((ψ : M → (Fin k → ℝ) × K) ∘ ψ.symm) (ψ x)
        (ContinuousLinearMap.id ℝ ((Fin k → ℝ) × K)) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, (Fin k → ℝ) × K)) (x := ψ x)).congr_of_eventuallyEq (by
        filter_upwards [ψ.open_target.mem_nhds hq] with p hp
        exact ψ.right_inv hp)
    have hL : (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm (ψ x))).comp
        (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (ψ x)) =
        ContinuousLinearMap.id ℝ ((Fin k → ℝ) × K) :=
      hcomp.mfderiv.symm.trans hid.mfderiv
    have h1 := congrArg (fun A : ((Fin k → ℝ) × K) →L[ℝ] ((Fin k → ℝ) × K) => A (Pi.single i 1, 0)) hL
    change (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm (ψ x)))
      ((mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (ψ x)) (Pi.single i 1, 0)) =
      (Pi.single i 1, 0) at h1
    rw [hψ_rect_symm i (ψ x) hq] at h1
    have h2 : (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm (ψ x))
        (V i (ψ.symm (ψ x))) : (Fin k → ℝ) × K) = (Pi.single i 1, 0) := h1
    rwa [ψ.left_inv hx] at h2
  exact ⟨ℓ, ψ, η, W, hηpos, hWopen, h0W, hx₀_ψsrc, hψ_src_U, hφ₀_cx₀, hφ₀_tgt,
    hψ_cd, hψ_symm_cd, hψ_rect_symm, hψ_rect⟩

end Manifold

end TruthMines.Core.Geometry.CommutingFlows
