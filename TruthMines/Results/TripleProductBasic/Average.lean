/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ChartFormulas

/-!
# Permutations of frames and the symmetric average
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Permutation of the blocks and of all Euler factors
-/

section

open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {v}

public abbrev Perm := Equiv.Perm B

variable (s : Perm)

@[expose] public def Base.permute (x : Base) : Base :=
  ⟨x.T ∘ s, x.κ ∘ s, x.a ∘ s, x.b ∘ s⟩

@[expose] public def Weights.permute (A : Weights) : Weights :=
  ⟨A.standard ∘ s,A.rankin ∘ s,fun i => A.small (s i),fun i => A.bounded (s i)⟩

@[expose] public def Parameters.permute (P : Parameters) : Parameters :=
  ⟨P.X,P.Y ∘ s,P.D ∘ s⟩

public lemma Base.permute_mass (x : Base) : (x.permute s).mass = x.mass :=
  Equiv.sum_comp s (fun i => x.κ i + x.T i)

public lemma permute_joint (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v) :
    joint v (x.permute s) (w ∘ s) (y ∘ s) d = joint v x w y d :=
  congrArg (d + ·) (Equiv.sum_comp s fun i => fiber v x w i * y i)

public lemma permute_gauge (x : Base) (y : Triple v) :
    gauge v (x.permute s) (y ∘ s) = gauge v x y := by
  rw [gauge,Base.permute_mass,gauge]
  exact congrArg ((x.mass : ℤ) + ·) (Equiv.sum_comp s fun i =>
    (2 * (x.a i : ℤ) + 4 * x.b i - width v x y i))

public lemma Parameters.permute_Z (P : Parameters) (S : ℂ) (i : B) :
    (P.permute s).Z S i = P.Z S (s i) := by
  simp only [Z,permute,Function.comp_apply,Equiv.prod_comp s P.Y]

public lemma Parameters.permute_cone {P : Parameters} {S : ℂ} (h : P.cone S) :
    (P.permute s).cone S := by
  obtain ⟨hx,hy,r,R,hr,hR,hD,hX,hY,hZ⟩ := h
  exact ⟨hx,fun i => hy (s i),r,R,hr,hR,fun i => hD (s i),hX,fun i => hY (s i),
    fun i => by rw [permute_Z]; exact hZ (s i)⟩

private def reindex : Cell ≃ Cell where
  toFun c := c ∘ s.symm
  invFun c := c ∘ s
  left_inv c := by ext i; simp
  right_inv c := by ext i; simp

public lemma Parameters.permute_euler (P : Parameters) (S : ℂ) (A : Weights) :
    (P.permute s).euler S (A.permute s) = P.euler S A := by
  unfold euler
  congr 1
  · congr 1
    · let F (c : Cell) := (1 - P.X * ∏ i, P.D i (c i))⁻¹
      refine Eq.trans ?_ ((reindex s).prod_comp F)
      apply prod_congr rfl
      intro c _
      have he := Equiv.prod_comp s fun i => P.D i ((reindex s c) i)
      unfold F
      rw [← he]
      simp only [reindex,Equiv.coe_fn_mk,Function.comp_apply,Equiv.symm_apply_apply]
      rfl
    · exact Equiv.prod_comp s fun i => ∏ a, (1 - P.Y i * A.standard i * P.D i a)⁻¹
  · simp_rw [permute_Z]
    exact Equiv.prod_comp s fun i => ∏ a, (1 - P.Z S i * A.rankin i * P.exterior i a)⁻¹

end

/-!
## Internal quantitative estimate for the radial average

The factor 216 counts permutations in the initial construction,
12 pays for differencing the moments, and the last power allows
for the variation of the height within each finite class.
-/

@[expose] public def profileConstant : ℝ := 216 * 12 * 3 ^ 46

public lemma constant_one : 1 ≤ profileConstant := by norm_num [profileConstant]

@[expose] public def decay (f : Section v) : Prop :=
  ∀ x w y d, 0 < x.mass →
    ‖f x w y d‖ ≤ profileConstant * (1 + (x.mass : ℝ)) ^ 46 *
      rootQ v ^ (gauge v x y - ((x.mass / 960 + 1 : ℕ) : ℤ))

/-!
## Symmetrizing a family of spherical sections

We permute the row coordinates and the six auxiliary weights
together. The exact constants in the decay estimate are preserved.
-/

section

open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {v}

@[expose] public def pull (s : Perm) (f : Section v) : Section v :=
  fun x w y d => f (x.permute s) (w ∘ s) (y ∘ s) d

@[expose] public def average (F : Weights → Section v) (A : Weights) : Section v :=
  fun x w y d => (6 : ℂ)⁻¹ * ∑ s : Perm, pull s (F (A.permute s)) x w y d

variable (s : Perm) {f : Section v} {F : Weights → Section v} (A : Weights)

public lemma perm_card : Fintype.card Perm = 6 := by
  rw [Fintype.card_perm,Fintype.card_fin]
  decide

public lemma pull_supported (h : supported v f) : supported v (pull s f) := by
  intro x w y d hn
  obtain ⟨hx,hd,hy⟩ := h _ _ _ _ hn
  refine ⟨?_,hd,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := s.surjective i
    exact hx j
  · intro i
    obtain ⟨j,rfl⟩ := s.surjective i
    exact hy j

public lemma pull_smooth (h : smooth v f) : smooth v (pull s f) := by
  intro x
  let e : Domain v → Domain v := fun z => (z.1 ∘ s,z.2.1 ∘ s,z.2.2)
  have he : Continuous e :=
    (continuous_pi fun i => (continuous_apply (s i)).comp continuous_fst).prodMk
      ((continuous_pi fun i => (continuous_apply (s i)).comp continuous_snd.fst).prodMk
        continuous_snd.snd)
  exact (h (x.permute s)).comp_continuous he

public lemma pull_spherical (h : spherical v f) : spherical v (pull s f) := by
  intro x w w' y y' d d' ε u a t hε he hd
  have hsum := Equiv.sum_comp s fun i => fiber v x w' i * a i
  exact h (x.permute s) (w ∘ s) (w' ∘ s) (y ∘ s) (y' ∘ s) d d'
    ε (u ∘ s) (a ∘ s) (t ∘ s) hε (fun i => he (s i))
    (hd.trans (congrArg (ε*d + ·) hsum.symm))

public lemma average_symmetry (F : Weights → Section v) (x : Base)
    (w : Angles v) (y : Triple v) (d : LocalField v) :
    average F (A.permute s) (x.permute s) (w ∘ s) (y ∘ s) d = average F A x w y d := by
  apply congrArg ((6 : ℂ)⁻¹ * ·)
  exact Equiv.sum_comp (Equiv.mulLeft s) fun t => pull t (F (A.permute t)) x w y d

public lemma average_smooth (h : ∀ A, smooth v (F A)) : smooth v (average F A) := by
  intro x
  apply (IsLocallyConstant.const _).mul
  induction (univ : Finset Perm) using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact IsLocallyConstant.const _
  | @insert a t ha ih =>
    simp only [sum_insert ha]
    exact (pull_smooth a (h _) x).add ih

public lemma average_supported (h : ∀ A, supported v (F A)) : supported v (average F A) := by
  intro x w y d hn
  unfold average at hn
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  exact pull_supported t (h _) x w y d ht

public lemma average_spherical (h : ∀ A, spherical v (F A)) : spherical v (average F A) := by
  intro x w w' y y' d d' ε u a t hε he hd
  apply congrArg ((6 : ℂ)⁻¹ * ·)
  exact sum_congr rfl fun i _ => pull_spherical i (h _) x w w' y y' d d' ε u a t hε he hd

public lemma average_standard (h : ∀ A, standard v (F A)) : standard v (average F A) := by
  intro w y d hy hd
  have he (i : Perm) : pull i (F (A.permute i)) ⟨0,0,0,0⟩ w y d = 1 :=
    h _ (w ∘ i) (y ∘ i) d (fun j => hy (i j)) hd
  simp only [average,he,sum_const,card_univ,perm_card]
  norm_num

public lemma norm_average (F : Weights → Section v) (x : Base)
    (w : Angles v) (y : Triple v) (d : LocalField v) :
    ‖average F A x w y d‖ ≤ (6 : ℝ)⁻¹ * ∑ i : Perm, ‖pull i (F (A.permute i)) x w y d‖ := by
  rw [average,norm_mul,norm_inv,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

public lemma average_decay (h : ∀ A, decay v (F A)) : decay v (average F A) := by
  intro x w y d hx
  refine le_trans (norm_average A F x w y d) ?_
  have ht (i : Perm) := h (A.permute i) (x.permute i) (w ∘ i) (y ∘ i) d
    (by rw [Base.permute_mass]; exact hx)
  simp only [Base.permute_mass,permute_gauge] at ht
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ht i)
    (by positivity : 0 ≤ (6 : ℝ)⁻¹)) ?_
  rw [sum_const,card_univ,perm_card,nsmul_eq_mul,Nat.cast_ofNat,inv_mul_cancel_left₀ (by norm_num)]

end

/-!
## The two changes of angular and additive variables
-/

section

open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {v}

variable (s : Perm)

private def reorder (α : Type) [MeasurableSpace α] : (B → α) ≃ᵐ (B → α) :=
  MeasurableEquiv.piCongrLeft (fun _ => α) s.symm

private lemma reorder_eq {α : Type} [MeasurableSpace α] (a : B → α) :
    reorder s α a = a ∘ s := by
  funext i
  obtain ⟨j,rfl⟩ := s.symm.surjective i
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  exact Equiv.piCongrLeft_apply_apply (fun _ => α) s.symm a j

private lemma preserve {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (reorder s α) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
  measurePreserving_piCongrLeft (α := fun _ => α) (fun _ => μ) s.symm

private def change : Domain v ≃ᵐ Domain v :=
  (reorder s _).prodCongr ((reorder s _).prodCongr (MeasurableEquiv.refl _))

private lemma preserve_change : MeasurePreserving (change (v := v) s) (volume v) (volume v) := by
  unfold volume angularHaar tensorHaar angles change
  exact (preserve s _).prod ((preserve s _).prod (MeasurePreserving.id _))

variable (x : Base) (p : ℤ) (f : Section v) (χ : Scale v)

public lemma pull_orbital :
    orbital v χ (pull s f) x p = orbital v χ f (x.permute s) p := by
  have h₁ := preserve s (unitAdditiveHaar v)
  have h₂ : MeasurePreserving (reorder s _) (angularHaar v) (angularHaar v) := by
    unfold angularHaar angles
    exact preserve s _
  unfold orbital
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  conv_rhs => rw [← h₂.integral_comp']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  unfold tensorHaar
  dsimp only
  conv_rhs => rw [← h₁.integral_comp']
  simp only [pull,oscillator,reorder_eq,permute_joint]

public lemma pull_norm : fiberNorm v (pull s f) x = fiberNorm v f (x.permute s) := by
  unfold fiberNorm
  conv_rhs => rw [← (preserve_change (v := v) s).integral_comp']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun a => ?_
  change ‖f (x.permute s) (a.1 ∘ s) (a.2.1 ∘ s) a.2.2‖ =
    ‖f (x.permute s) (reorder s _ a.1) (reorder s _ a.2.1) a.2.2‖
  rw [reorder_eq,reorder_eq]

public lemma permute_weight (P : Parameters) (α : Satake) (W : Functions v) :
    weight v (P.permute s) (α ∘ s) (W ∘ s) (x.permute s) p = weight v P α W x p := by
  unfold weight
  simp_rw [Parameters.permute_Z]
  exact congrArg (P.X ^ p * ·) (Equiv.prod_comp s fun i =>
    P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i * radial v (α i) (W i) x p i)

public lemma Parameters.permute_integralCone {P : Parameters} {S : ℝ} (h : P.integralCone S) :
    (P.permute s).integralCone S := by
  obtain ⟨hy,r,R,u,θ,hr,hR,hD,hu,hθ,hθ',hu',hX,hY,hZ⟩ := h
  exact ⟨fun i => hy (s i),r,R,u,θ,hr,hR,fun i => hD (s i),hu,hθ,hθ',hu',hX,
    fun i => hY (s i),fun i => by rw [permute_Z]; exact hZ (s i)⟩

@[expose] public def permuteShells : Base × ℤ ≃ Base × ℤ where
  toFun t := (t.1.permute s,t.2)
  invFun t := (t.1.permute s.symm,t.2)
  left_inv t := by simp [Base.permute,Function.comp_def]
  right_inv t := by simp [Base.permute,Function.comp_def]

end

end TruthMines.Results.TripleProductBasic
