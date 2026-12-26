module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeEulerAlgebra

/-!
# Cancelling the pole powers in the two fourth-order equations
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


lemma Equation.single {b m δ s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ)
    (hm : m = -s*(2*k+2)) {f g : A}
    (eq : Equation b m δ (heavy s k * f) (heavy (-s) k * g)) :
    E4 s s (2*k) (2*k+2) (frame b m δ * f) =
      -link b m δ * (frame (-b) (-m) δ * g) := by
  have ht := (polar_weights hs k hm).apply_four eq
  rw [single_fourth] at ht
  exact cancel_section (fun z => by rw [map_pow]; exact pow_ne_zero _ (pole_nonzero hs z)) ht

lemma Equation.split {b δ s : ℝ} (hs : s = 1 ∨ s = -1)
    {f g : A} (eq : Equation b 0 δ (radial*f) (radial*g)) :
    E4 s (-s) 2 0 (frame b 0 δ * f) =
      -link b 0 δ * (frame (-b) 0 δ * g) := by
  have ht := clamped_weights.apply_four eq
  rw [split_fourth hs, one_mul, neg_zero] at ht
  exact ht

lemma system_of_equations {b m δ s t : ℝ} {n p : ℕ} {f g : Fn} (hf : Regular f) (hg : Regular g)
    (h₁ : E4 s (-1) n p (frame b m δ * restrict f hf) =
      -link b m δ * (frame (-b) (-m) δ * restrict g hg))
    (h₂ : E4 t 1 n p (frame (-b) (-m) δ * restrict g hg) =
      -link (-b) (-m) δ * (frame b m δ * restrict f hf)) :
    System b m δ s t n p (rotate b m δ f) (rotate (-b) (-m) δ g) := by
  rw [← rotate_restrict, ← rotate_restrict, E4_restrict] at h₁ h₂
  intro z hz
  constructor
  · simpa using congrArg (ev ⟨z,hz⟩) h₁
  · simpa only [map_mul, map_neg, ev_restrict, link_neg] using congrArg (ev ⟨z,hz⟩) h₂

lemma restrict_zero {f : Fn} (hf : Regular f) (h₀ : ∀ z ∈ inside, f z = 0) :
    restrict f hf = 0 := by
  apply ext
  intro z
  rw [ev_restrict, map_zero]
  exact h₀ _ z.property

theorem polar_zero {b δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2))
    (k : ℕ) {f g : Fn} (hf : Regular f) (hg : Regular g)
    (eq : PairEquation b (2*k+2) δ (heavy (-1) k * restrict f hf) (heavy 1 k * restrict g hg)) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 := by
  have h₁ := Equation.single (b := b) (m := 2*k+2) (δ := δ) (s := -1)
    (f := restrict f hf) (g := restrict g hg) (Or.inr rfl) k (by ring)
      (by simpa only [neg_neg] using eq.plus)
  have h₂ := Equation.single (s := 1) (Or.inl rfl) k (by ring : -(2*(k:ℝ)+2) = -1*(2*k+2)) eq.minus
  rw [neg_neg, neg_neg] at h₂
  have he := system_of_equations hf hg h₁ h₂
  have hz := positive_frequency hb (n := 2*k) hδ (even_two_mul k)
    (rotate_regular hf b (2*k+2) δ) (rotate_regular hg (-b) (-(2*k+2)) δ)
    (by simpa using he)
  exact fun z h => ⟨rotate_zero (hz z h).1, rotate_zero (hz z h).2⟩

theorem clamped_zero {b δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2))
    {f g : Fn} (hf : Regular f) (hg : Regular g)
    (eq : PairEquation b 0 δ (radial*restrict f hf) (radial*restrict g hg)) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 := by
  have h₁ := eq.plus.split (Or.inl rfl)
  have h₂ := Equation.split (b := -b) (δ := δ) (s := -1) (f := restrict g hg)
    (g := restrict f hf) (Or.inr rfl) (by simpa using eq.minus)
  have he := system_of_equations (b := b) (m := 0) (δ := δ) (s := 1) (t := -1)
    (n := 2) (p := 0) hf hg (by simpa using h₁) (by simpa using h₂)
  have hz := zero_frequency hb hδ (rotate_regular hf _ _ _) (rotate_regular hg _ _ _) he
  exact fun z h => ⟨rotate_zero (hz z h).1, rotate_zero (hz z h).2⟩

end TruthMines.SubextremalKerrHorizonGluing.Latitude
