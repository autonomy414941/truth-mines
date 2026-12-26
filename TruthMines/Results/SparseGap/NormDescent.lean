module

public import TruthMines.Results.SparseMahler.Conjugates

/-!
# Descent by a relative norm

If a power identifies two conjugates, take the products in its fibers.
These products still form one Galois orbit after repetitions are removed.
Their total logarithmic mass with repetitions equals the original mass.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Finset Real Core.NumberTheory.MahlerMeasure.LogKernel SparseLehmer
open scoped Classical

variable {s : Finset O} {p : ℕ}

private lemma orbit_image (hs : Orbit s) (f : O → O) (hu : ∀ x ∈ s, IsUnit (f x))
    (hf : ∀ σ : G, ∀ x, act σ (f x) = f (act σ x)) : Orbit (s.image f) := by
  refine ⟨hs.inhabited.image f,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hu x hx
  · intro σ y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,hs.stable σ x hx,(hf σ _).symm⟩
  · intro y hy z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨σ,rfl⟩ := hs.transitive u hu v hv
    exact ⟨σ,hf σ _⟩

lemma power_orbit (hs : Orbit s) (p : ℕ) : Orbit (s.image (fun x ↦ x^p)) :=
  orbit_image hs _ (fun x hx ↦ (hs.unit x hx).pow _) fun σ _ ↦ map_pow (act σ) _ _

private def fiberNorm (s : Finset O) (p : ℕ) (y : O) := ∏ x ∈ s with x^p = y, x

private lemma norm_action (hs : Orbit s) (p : ℕ) (σ : G) (y : O) :
    act σ (fiberNorm s p y) = fiberNorm s p (act σ y) := by
  have he : s.filter (fun x ↦ x^p = act σ y) =
      (s.filter (fun x ↦ x^p = y)).image (act σ) := by
    conv_lhs => rw [← hs.moved σ, filter_image]
    simp only [← map_pow,(act σ).injective.eq_iff]
  unfold fiberNorm
  rw [map_prod, he,prod_image (act σ).injective.injOn]

private lemma norm_mass (s : Finset O) (φ : O →+* ℂ) (hp : 0 < p) (y : O) :
    cost (φ (fiberNorm s p y)) = ∑ x ∈ s with x^p = y, cost (φ x) := by
  let t := s.filter (fun x ↦ x^p = y)
  have he : (fiberNorm s p y)^p = y^(#t) := by
    rw [fiberNorm,← prod_pow,← prod_const]
    exact prod_congr rfl fun x hx ↦ (mem_filter.mp hx).2
  apply mul_left_cancel₀ (show (p : ℝ) ≠ 0 by positivity)
  rw [← cost_pow,← map_pow,he,map_pow,cost_pow,mul_sum]
  have hx (x : O) (h : x ∈ t) : (p : ℝ) * cost (φ x) = cost (φ y) := by
    rw [← cost_pow,← map_pow,(mem_filter.mp h).2]
  rw [sum_congr rfl hx,sum_const,nsmul_eq_mul]

private lemma mass_image (t : Finset O) (f : O → O) (φ : O →+* ℂ)
    (h : 0 < ∑ y ∈ t, cost (φ (f y))) :
    0 < logMass (t.image f) φ ∧ logMass (t.image f) φ ≤ ∑ y ∈ t, cost (φ (f y)) := by
  have hn (z : O) : 0 ≤ cost (φ z) := log_nonneg (size_one _)
  have hmap (y : O) (hy : y ∈ t) : f y ∈ t.image f := mem_image_of_mem _ hy
  constructor
  · apply sum_pos' (fun y _ ↦ hn y)
    by_contra! hle
    exact h.not_ge (sum_nonpos fun y hy ↦ hle _ (hmap y hy))
  · rw [← sum_fiberwise_of_maps_to hmap (fun y ↦ cost (φ (f y)))]
    refine sum_le_sum fun z hz ↦ ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact single_le_sum (f := fun x ↦ cost (φ (f x))) (fun x _ ↦ hn _)
      (mem_filter.mpr ⟨hy,rfl⟩)

theorem norm_descent (hs : Orbit s) (φ : O →+* ℂ) (hH : 0 < logMass s φ) (hp : 0 < p)
    (hbad : ¬Set.InjOn (fun x : O ↦ x^p) s) :
    ∃ t : Finset O, Orbit t ∧ #t < #s ∧ 0 < logMass t φ ∧ logMass t φ ≤ logMass s φ := by
  let t := s.image (fun x ↦ x^p)
  have ht : #t < #s := lt_of_le_of_ne card_image_le (mt card_image_iff.mp hbad)
  have hu (z : O) (_hz : z ∈ t) : IsUnit (fiberNorm s p z) :=
    IsUnit.prod_iff.mpr fun x hx ↦ hs.unit x (mem_filter.mp hx).1
  have hmap (x : O) (hx : x ∈ s) : x^p ∈ t := mem_image_of_mem _ hx
  have hsum : ∑ y ∈ t, cost (φ (fiberNorm s p y)) = logMass s φ := by
    simp_rw [norm_mass s φ hp]
    exact sum_fiberwise_of_maps_to hmap _
  refine ⟨_,orbit_image (power_orbit hs p) _ hu (norm_action hs p),
    lt_of_le_of_lt card_image_le ht,?_⟩
  rw [← hsum]
  exact mass_image t _ φ (hH.trans_eq hsum.symm)

end TruthMines.Results.SparseGap
