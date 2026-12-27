module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SheetWinding

/-!
# Relative covariances from the probability of connecting two supports

One orientation uses an ordinary sample together with a sample tilted
by both insertions. The opposite orientation uses one tilt per sample.
Switching the labels of a component before inserting the two functions
gives a multiplicative bound. No strictly positive lower bound on any
of the integrands is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch

open _root_.MeasureTheory

variable {X I J : Type*} {E : J → Type*}

def Reads (U : Set I) (f : (I → X) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ U, x i = y i) → f x = f y

def sheets (x : I → X × X) (b : Bool) (i : I) := (turn b (x i)).1

def factor (f g : (I → X) → ℝ) (b : Bool) (x : I → X × X) :=
  f (sheets x false) * g (sheets x b)

namespace System

variable (A : System X I J E) {U V : Set I}

/-- A cut is a choice of site labels respecting all active factors and
assigning opposite labels to the two observed supports. -/
def Cut (U V : Set I) (S : Finset J) : Prop :=
  ∃ s : I → Bool, (∀ i ∈ U, s i = false) ∧ (∀ i ∈ V, s i = true) ∧
    ∀ j ∈ S, ∃ c, ∀ u, s (A.atSite j u) = c

variable [Fintype J] [DecidableEq J] {f g : (I → X) → ℝ}

theorem cut_relabel {S : Finset J} (h : A.Cut U V S) :
    ∃ s : I → Bool, (∀ i ∈ U, s i = false) ∧ (∀ i ∈ V, s i = true) ∧
      ∀ x, A.term false S (change s x) = A.term false S x := by
  obtain ⟨s,hu,hv,hc⟩ := h
  refine ⟨s, hu, hv, fun x => ?_⟩
  unfold term
  simp only [free_change]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨c,he⟩ := hc j hj
  have v : A.view false j (change s x) = change (fun _ => c) (A.view false j x) := by
    change change (s ∘ A.atSite j) (x ∘ A.atSite j) = change (fun _ => c) _
    exact congrArg (fun t => change t (x ∘ A.atSite j)) (funext he)
  rw [active, active, free_change, v, constant_turn]

theorem cut_switch (hf : Reads U f) (hg : Reads V g) {S : Finset J} (h : A.Cut U V S) :
    ∃ s, ∀ x,
      A.term false S (change s x) * factor f g true (change s x) =
        A.term false S x * factor f g false x := by
  obtain ⟨s,hu,hv,e⟩ := A.cut_relabel h
  refine ⟨s, fun x => ?_⟩
  have e₁ : f (sheets (change s x) false) = f (sheets x false) := by
    apply hf
    intro i hi
    simp [sheets, change, hu i hi, turn]
  have e₂ : g (sheets (change s x) true) = g (sheets x false) := by
    apply hg
    intro i hi
    simp [sheets, change, hv i hi, turn]
  rw [e, factor, factor, e₁, e₂]

variable [MeasurableSpace X] [Fintype I] (μ : I → Measure X)
  [∀ i, SigmaFinite (μ i)]

def partMass (f g : (I → X) → ℝ) (b : Bool) (S : Finset J) :=
  ∫ x, A.term false S x * factor f g b x ∂ground μ

open Classical in
def connected (U V : Set I) (f g : (I → X) → ℝ) (b : Bool) :=
  ∑ S : Finset J, if A.Cut U V S then 0 else A.partMass μ f g b S

omit [DecidableEq J] in
theorem masses (f g : (I → X) → ℝ) (b : Bool) :
    (∫ x, A.total false x * factor f g b x ∂ground μ) =
      if b then (∫ y, A.single y * f y ∂Measure.pi μ) * (∫ y, A.single y * g y ∂Measure.pi μ)
      else (∫ y, A.single y * (f y*g y) ∂Measure.pi μ) * (∫ y, A.single y ∂Measure.pi μ) := by
  have h := measurePreserving_arrowProdEquivProdArrow X X I μ μ
  rw [A.trivial_cover]
  cases b
  · let H := fun z : (I → X) × (I → X) =>
      A.single z.1 * (f z.1*g z.1) * A.single z.2
    refine Eq.trans ?_ ((h.integral_comp' H).trans ?_)
    swap
    · unfold H
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact integral_prod_mul (fun y => A.single y * (f y*g y)) A.single
    apply integral_congr_ae
    filter_upwards with x
    exact mul_right_comm (A.single _) (A.single _) (f _*g _)
  · let H := fun z : (I → X) × (I → X) =>
      A.single z.1 * f z.1 * (A.single z.2 * g z.2)
    refine Eq.trans ?_ ((h.integral_comp' H).trans ?_)
    swap
    · unfold H
      simp only [↓reduceIte]
      exact integral_prod_mul (fun y => A.single y * f y) (fun y => A.single y * g y)
    apply integral_congr_ae
    filter_upwards with x
    exact mul_mul_mul_comm (A.single _) (A.single _) (f _) (g _)

omit [∀ i, SigmaFinite (μ i)] in
theorem chunks (b : Bool)
    (hi : ∀ S, Integrable (fun x => A.term false S x * factor f g b x) (ground μ)) :
    (∫ x, A.total false x * factor f g b x ∂ground μ) =
      ∑ S, A.partMass μ f g b S := by
  simp_rw [A.expansion, Finset.sum_mul]
  exact integral_finsetSum _ (fun S _ => hi S)

theorem cut_identity (hf : Reads U f) (hg : Reads V g)
    (hi : ∀ b S, Integrable (fun x => A.term false S x * factor f g b x) (ground μ)) :
    (∫ y, A.single y * (f y*g y) ∂Measure.pi μ) * (∫ y, A.single y ∂Measure.pi μ) -
      A.connected μ U V f g false =
    (∫ y, A.single y * f y ∂Measure.pi μ) * (∫ y, A.single y * g y ∂Measure.pi μ) -
      A.connected μ U V f g true := by
  have h₀ := A.masses μ f g false
  have h₁ := A.masses μ f g true
  simp only [Bool.false_eq_true, ↓reduceIte] at h₀ h₁
  rw [← h₀, ← h₁, A.chunks μ false (hi _), A.chunks μ true (hi _), connected, connected,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  split
  next h =>
    obtain ⟨s,hs⟩ := A.cut_switch hf hg h
    simp only [sub_zero, partMass]
    rw [← (preserving μ s).integral_comp' (fun x => A.term false S x * factor f g true x)]
    apply integral_congr_ae
    filter_upwards with x
    rw [relabel_eq, hs]
  · simp

omit [∀ i, SigmaFinite (μ i)] in
theorem connected_nonneg (U V : Set I) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (b : Bool) :
    0 ≤ A.connected μ U V f g b := by
  apply Finset.sum_nonneg
  intro S _
  split
  · exact le_rfl
  exact integral_nonneg (fun x =>
    mul_nonneg (A.term_nonneg _ _ _) (mul_nonneg (hf _) (hg _)))

/-- Relative covariance with different one-sided connection budgets.
No division is needed if either mean vanishes. -/
theorem relative_covariance (hf : Reads U f) (hg : Reads V g)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x)
    (hi : ∀ b S, Integrable (fun x => A.term false S x * factor f g b x) (ground μ))
    {p q : ℝ}
    (hp : A.connected μ U V f g false ≤
      p * ((∫ y, A.single y * (f y*g y) ∂Measure.pi μ) * (∫ y, A.single y ∂Measure.pi μ)))
    (hq : A.connected μ U V f g true ≤
      q * ((∫ y, A.single y * f y ∂Measure.pi μ) * (∫ y, A.single y * g y ∂Measure.pi μ))) :
    let a := (∫ y, A.single y * (f y*g y) ∂Measure.pi μ) * (∫ y, A.single y ∂Measure.pi μ)
    let b := (∫ y, A.single y * f y ∂Measure.pi μ) * (∫ y, A.single y * g y ∂Measure.pi μ)
    (1-p)*a ≤ b ∧ (1-q)*b ≤ a := by
  have e := A.cut_identity μ hf hg hi
  dsimp only
  constructor
  · linarith only [e,hp,A.connected_nonneg μ U V hf' hg' true]
  · linarith only [e,hq,A.connected_nonneg μ U V hf' hg' false]

end System

end TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch
