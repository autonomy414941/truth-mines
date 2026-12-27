module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SheetMinorant

/-!
# Switching two independent, possibly disjoint, boundary insertions

Only the diagonal pair of laws has to have a small connection
probability. Each observed support can carry two unrelated, nonnegative
boundary weights. There is no need to divide one by the other.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch.System

open _root_.MeasureTheory

variable {X I J : Type*} {E : J → Type*} (A : System X I J E)
  [Fintype J] [DecidableEq J] {U V : Set I}
  {f g : Bool → (I → X) → ℝ}

/-- Keep the left weights on their sheets. Exchange the right weights
if c is true. -/
def gates (f g : Bool → (I → X) → ℝ) (c : Bool) (x : I → X × X) :=
  (f false (sheets x false) * g c (sheets x false)) *
    (f true (sheets x true) * g (!c) (sheets x true))

theorem swap_right (hf : ∀ i, Reads U (f i)) (hg : ∀ i, Reads V (g i))
    {S : Finset J} (h : A.Cut U V S) :
    ∃ s, ∀ x,
      A.term false S (change s x) * gates f g true (change s x) =
        A.term false S x * gates f g false x := by
  obtain ⟨s,hu,hv,e⟩ := A.cut_relabel h
  refine ⟨s, fun x => ?_⟩
  have e₁ (i j : Bool) : f i (sheets (change s x) j) = f i (sheets x j) := by
    apply hf
    intro k hk
    simp [sheets, change, hu k hk, turn]
  have e₂ (i j : Bool) : g i (sheets (change s x) j) = g i (sheets x (!j)) := by
    apply hg
    intro k hk
    cases j <;> simp [sheets, change, hv k hk, turn]
  simp only [e, gates, e₁, e₂, Bool.not_true, Bool.not_false]
  rw [mul_mul_mul_comm (f false _) (g true _) (f true _) (g false _),
    mul_mul_mul_comm (f false _) (g false _) (f true _) (g true _),
    mul_comm (g true _) (g false _)]

variable [MeasurableSpace X] [Fintype I] (μ : I → Measure X) [∀ i, SigmaFinite (μ i)]

def joint (f g : Bool → (I → X) → ℝ) (a b : Bool) :=
  ∫ y, A.single y * (f a y * g b y) ∂Measure.pi μ

def gated (f g : Bool → (I → X) → ℝ) (c : Bool) (S : Finset J) :=
  ∫ x, A.term false S x * gates f g c x ∂ground μ

open Classical in
def joined (U V : Set I) (f g : Bool → (I → X) → ℝ) (c : Bool) :=
  ∑ S : Finset J, if A.Cut U V S then 0 else A.gated μ f g c S

theorem sum_gated (c : Bool)
    (hi : ∀ S, Integrable (fun x => A.term false S x * gates f g c x) (ground μ)) :
    A.joint μ f g false c * A.joint μ f g true (!c) = ∑ S, A.gated μ f g c S := by
  have h := measurePreserving_arrowProdEquivProdArrow X X I μ μ
  let L := fun y => A.single y * (f false y * g c y)
  let R := fun y => A.single y * (f true y * g (!c) y)
  have hm := (h.integral_comp' (fun z => L z.1 * R z.2)).trans (integral_prod_mul L R)
  unfold joint
  rw [← hm]
  trans ∫ x, A.total false x * gates f g c x ∂ground μ
  · rw [A.trivial_cover]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_mul_mul_comm (A.single _) (_ * _) (A.single _) (_ * _)
  simp_rw [A.expansion, Finset.sum_mul]
  exact integral_finsetSum _ (fun S _ => hi S)

theorem join_identity (hf : ∀ i, Reads U (f i)) (hg : ∀ i, Reads V (g i))
    (hi : ∀ c S, Integrable (fun x => A.term false S x * gates f g c x) (ground μ)) :
    A.joint μ f g false false * A.joint μ f g true true - A.joined μ U V f g false =
      A.joint μ f g false true * A.joint μ f g true false - A.joined μ U V f g true := by
  have e := A.sum_gated μ false (hi false)
  have e' := A.sum_gated μ true (hi true)
  simp only [Bool.not_false, Bool.not_true] at e e'
  simp only [e, e', joined, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  split
  next h =>
    obtain ⟨s,hs⟩ := A.swap_right hf hg h
    simp only [sub_zero, gated]
    rw [← (preserving μ s).integral_comp' (fun x => A.term false S x * gates f g true x)]
    apply integral_congr_ae
    filter_upwards with x
    rw [relabel_eq, hs]
  · simp

/-- The two diagonal samples alone suffice for the lower bound on
the mass of the opposite pair. -/
theorem join_lower (hf : ∀ i, Reads U (f i)) (hg : ∀ i, Reads V (g i))
    (hf' : ∀ i x, 0 ≤ f i x) (hg' : ∀ i x, 0 ≤ g i x)
    (hi : ∀ c S, Integrable (fun x => A.term false S x * gates f g c x) (ground μ))
    {p : ℝ}
    (hp : A.joined μ U V f g false ≤
      p * (A.joint μ f g false false * A.joint μ f g true true)) :
    (1-p)*(A.joint μ f g false false * A.joint μ f g true true) ≤
      A.joint μ f g false true * A.joint μ f g true false := by
  have h : 0 ≤ A.joined μ U V f g true := by
    apply Finset.sum_nonneg
    intro S _
    split
    · exact le_rfl
    exact integral_nonneg (fun x => mul_nonneg (A.term_nonneg _ _ _)
      (mul_nonneg (mul_nonneg (hf' _ _) (hg' _ _)) (mul_nonneg (hf' _ _) (hg' _ _))))
  linarith only [h,hp,A.join_identity μ hf hg hi]

end TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch.System
