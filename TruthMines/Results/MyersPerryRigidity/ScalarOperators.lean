module
public import TruthMines.Results.MyersPerryRigidity.ComponentBounds

/-! Remove connection terms from the covariant IK equations. In particular
differentiating the connection correction to ∂W costs just W and ∂W. -/
@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

variable {K S : Set Vec5} {m : Sym2Field5} {Z L : VecField5} {A : Sym2Field5}
    {w : Vec5 → ℝ}

private theorem remove_connection (hk : IsCompact K) (hi : K ⊆ S)
    (c : Coefficients S m L) {u : Vec5 → ℝ} {F : Vec5 → I → ℝ}
    (hf : Controlled K w (fun x => ∑ i, L x i * F x i))
    (hd : ∀ i, Controlled K w (fun x => F x i - pderiv5 i u x)) :
    Controlled K w (along L u) := by
  refine (hf.sub (Controlled.sum fun i => Controlled.mul_left hk hi (c.dir i) (hd i))).congr ?_
  intro x _
  unfold along
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem along11 (hk : IsCompact K) (hi : K ⊆ S) (c : Coefficients S m L)
    {B : Vec5 → I → I → ℝ} (h : ∀ i j, Controlled K w (fun x => B x i j)) (p q : I)
    (hf : Controlled K w (fun x => ∑ i, L x i * covDeriv11_5 m B x i p q)) :
    Controlled K w (along L (fun x => B x p q)) := by
  refine remove_connection hk hi c hf fun i => ?_
  refine ((Controlled.sum fun z => Controlled.mul_left hk hi (c.Γ p i z) (h z q)).sub
          (Controlled.sum fun z => Controlled.mul_left hk hi (c.Γ z i q) (h p z))).congr ?_
  intro x _
  unfold covDeriv11_5
  ring

theorem along12 (hk : IsCompact K) (hi : K ⊆ S) (c : Coefficients S m L)
    {P : Vec5 → I → I → I → ℝ} (h : ∀ i j k, Controlled K w (fun x => P x i j k)) (p q r : I)
    (hf : Controlled K w (fun x => ∑ i, L x i * covDeriv12_5 m P x i p q r)) :
    Controlled K w (along L (fun x => P x p q r)) := by
  refine remove_connection hk hi c hf fun i => ?_
  refine (((Controlled.sum fun z => Controlled.mul_left hk hi (c.Γ p i z) (h z q r)).sub
           (Controlled.sum fun z => Controlled.mul_left hk hi (c.Γ z i q) (h p z r))).sub
           (Controlled.sum fun z => Controlled.mul_left hk hi (c.Γ z i r) (h p q z))).congr ?_
  intro x _
  unfold covDeriv12_5
  ring

theorem along13 (hk : IsCompact K) (hi : K ⊆ S) (c : Coefficients S m L)
    {T : Vec5 → I → I → I → I → ℝ}
    (h : ∀ i j k l, Controlled K w (fun x => T x i j k l)) (p q r t : I)
    (hf : Controlled K w (fun x => ∑ i, L x i * covDeriv13_5 m T x i p q r t)) :
    Controlled K w (along L (fun x => T x p q r t)) := by
  refine remove_connection hk hi c hf fun i => ?_
  refine ((((Controlled.sum fun z => Controlled.mul_left hk hi (c.Γ p i z) (h z q r t)).sub
            (Controlled.sum fun z => Controlled.mul_left hk hi (c.Γ z i q) (h p z r t))).sub
            (Controlled.sum fun z => Controlled.mul_left hk hi (c.Γ z i r) (h p q z t))).sub
            (Controlled.sum fun z => Controlled.mul_left hk hi (c.Γ z i t) (h p q r z))).congr ?_
  intro x _
  unfold covDeriv13_5
  ring

/-- An individual differentiated contraction ∂(Γ·W). -/
private theorem derivative_product_sum (hk : IsCompact K) (hi : K ⊆ S) (ho : IsOpen S)
    {f u : I → Vec5 → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) S) (hu : ∀ i, ContDiffOn ℝ ∞ (u i) S)
    (b : I) (h : ∀ i, Controlled K w (u i)) (hb : ∀ i, Controlled K w (pderiv5 b (u i))) :
    Controlled K w (pderiv5 b fun x => ∑ i, f i x * u i x) := by
  refine (Controlled.sum fun i =>
    (Controlled.mul_left hk hi (contDiffOn_pderiv5_of_isOpen ho (hf i) b) (h i)).add
      (Controlled.mul_left hk hi (hf i) (hb i))).congr ?_
  intro x hx
  have h₁ (i : I) := differentiableComponent5 ho (hi hx) (hf i)
  have h₂ (i : I) := differentiableComponent5 ho (hi hx) (hu i)
  rw [pderiv5_sum Finset.univ (f := fun i y => f i y * u i y)
    (fun i _ => (h₁ i).mul (h₂ i))]
  exact Finset.sum_congr rfl fun i _ => (pderiv5_mul (h₁ i) (h₂ i) b).symm

private theorem d_connection (hk : IsCompact K) (hi : K ⊆ S) (ho : IsOpen S)
    (c : Coefficients S m L) (j : Jets K w m Z L A)
    (hw : ∀ p q r t, ContDiffOn ℝ ∞ (fun x => ikModifiedCurvature5 m Z A x p q r t) S)
    (b a p q r t : I) :
    let W := ikModifiedCurvature5 m Z A
    Controlled K w (fun x => pderiv5 b (fun y => covDeriv13_5 m W y a p q r t) x -
      pderiv5 b (pderiv5 a (fun y => W y p q r t)) x) := by
  intro W
  have h₁ := derivative_product_sum hk hi ho (c.Γ p a)
    (fun z => hw z q r t) b (fun z => j.W z q r t) (fun z => j.partialW b z q r t)
  have h₂ := derivative_product_sum hk hi ho (fun z => c.Γ z a q)
    (fun z => hw p z r t) b (fun z => j.W p z r t) (fun z => j.partialW b p z r t)
  have h₃ := derivative_product_sum hk hi ho (fun z => c.Γ z a r)
    (fun z => hw p q z t) b (fun z => j.W p q z t) (fun z => j.partialW b p q z t)
  have h₄ := derivative_product_sum hk hi ho (fun z => c.Γ z a t)
    (fun z => hw p q r z) b (fun z => j.W p q r z) (fun z => j.partialW b p q r z)
  refine (((h₁.sub h₂).sub h₃).sub h₄).congr ?_
  intro x hx
  have df := differentiablePartial5 ho (hi hx) (hw p q r t) a
  have d₁ := differentiableComponent5 ho (hi hx)
    (ContDiffOn.sum (s := Finset.univ) fun z _ => (c.Γ p a z).mul (hw z q r t))
  have d₂ := differentiableComponent5 ho (hi hx)
    (ContDiffOn.sum (s := Finset.univ) fun z _ => (c.Γ z a q).mul (hw p z r t))
  have d₃ := differentiableComponent5 ho (hi hx)
    (ContDiffOn.sum (s := Finset.univ) fun z _ => (c.Γ z a r).mul (hw p q z t))
  have d₄ := differentiableComponent5 ho (hi hx)
    (ContDiffOn.sum (s := Finset.univ) fun z _ => (c.Γ z a t).mul (hw p q r z))
  unfold covDeriv13_5 W
  rw [pderiv5_sub (((df.fun_add d₁).fun_sub d₂).fun_sub d₃) d₄,
      pderiv5_sub ((df.fun_add d₁).fun_sub d₂) d₃, pderiv5_sub (df.fun_add d₁) d₂, pderiv5_add df d₁]
  ring

theorem scalar_of_covariant_wave (hk : IsCompact K) (hi : K ⊆ S) (ho : IsOpen S)
    (c : Coefficients S m L) (j : Jets K w m Z L A)
    (hw : ∀ p q r t, ContDiffOn ℝ ∞ (fun x => ikModifiedCurvature5 m Z A x p q r t) S)
    (p q r t : I)
    (h : Controlled K w (fun x => ∑ a : I, ∑ b : I, (m x)⁻¹ b a *
      covDeriv14_5 m (covDeriv13_5 m (ikModifiedCurvature5 m Z A)) x b a p q r t)) :
    Controlled K w (scalarBox m (waveField m Z A (p,q,r,t))) := by
  let W := ikModifiedCurvature5 m Z A
  have corr (a b : I) : Controlled K w (fun x =>
      covDeriv14_5 m (covDeriv13_5 m W) x b a p q r t -
        (pderiv5 b (pderiv5 a (fun y => W y p q r t)) x -
          ∑ k, christoffel5 m x k b a * pderiv5 k (fun y => W y p q r t) x)) := by
    have h₁ := d_connection hk hi ho c j hw b a p q r t
    have h₂ := h₁.add (Controlled.sum fun k =>
      Controlled.mul_left hk hi (c.Γ p b k) (j.dW a k q r t))
    have h₃ := h₂.sub (Controlled.sum fun k =>
      Controlled.mul_left hk hi (c.Γ k b a) (j.dW k p q r t))
    have h₄ := h₃.sub (Controlled.sum fun k =>
      Controlled.mul_left hk hi (c.Γ k b q) (j.dW a p k r t))
    have h₅ := h₄.sub (Controlled.sum fun k =>
      Controlled.mul_left hk hi (c.Γ k b r) (j.dW a p q k t))
    have h₆ := h₅.sub (Controlled.sum fun k =>
      Controlled.mul_left hk hi (c.Γ k b t) (j.dW a p q r k))
    refine (h₆.add (Controlled.sum fun k =>
      Controlled.mul_left hk hi (c.Γ k b a) (j.partialW k p q r t))).congr ?_
    intro x _
    unfold covDeriv14_5 W
    ring
  refine (h.sub (Controlled.sum fun a => Controlled.sum fun b =>
    Controlled.mul_left hk hi (c.inv b a) (corr a b))).congr ?_
  intro x _
  unfold scalarBox
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_sub, sub_sub_cancel]
  rfl

end TruthMines.Results.MyersPerryRigidity
