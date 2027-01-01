/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowNewtonPowers
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.WhitneyChowCoefficients
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Integral Newton operators of actual locally free sheaves on Chow homology -/
@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The commutative subring of actual integral Chow endomorphisms generated
by Chern classes, not the whole, generally noncommutative endomorphism ring. -/
def chernOperatorSubring : Subring (AddMonoid.End (fieldChowFamily s)) :=
  Subring.closure {c | ∃ (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (j : ℕ),
    c = chowChernFamily E s r h j}

theorem chernOperator_commutes : IsMulCommutative (chernOperatorSubring s) := by
  apply Subring.isMulCommutative_closure
  rintro _ ⟨E,r,he,i,rfl⟩ _ ⟨F,n,hf,j,rfl⟩ _
  exact AddMonoidHom.ext (chowChernFamily_comm s E F r n he hf i j)

scoped instance chernOperatorCommRing : CommRing (chernOperatorSubring s) :=
  { (inferInstance : Ring (chernOperatorSubring s)) with
    mul_comm := fun a b ↦ @mul_comm' _ _ (chernOperator_commutes s) a b }

def chernInSubring (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d) :
    PowerSeries (chernOperatorSubring s) :=
  (totalChern s E d h).toSubring (chernOperatorSubring s) (fun j ↦ by
    rw [totalChern_coeff]
    exact Subring.subset_closure ⟨E,d,h,j,rfl⟩)

theorem chernInSubring_constant (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d) :
    PowerSeries.constantCoeff (chernInSubring s E d h) = 1 := by
  apply Subtype.ext
  change (PowerSeries.constantCoeff (chernInSubring s E d h)).val = (1 : AddMonoid.End (fieldChowFamily s))
  simp only [chernInSubring,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_toSubring,totalChern_coeff,chowChernFamily_zero]
  rfl

theorem chernInSubring_shortExact (S : ShortComplex X.Modules) (hs : S.ShortExact) (k b : ℕ)
    (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b) :
    chernInSubring s S.X₂ (b+k) he = chernInSubring s S.X₁ k hk * chernInSubring s S.X₃ b hf := by
  let f : chernOperatorSubring s →+* AddMonoid.End (fieldChowFamily s) := (chernOperatorSubring s).subtype
  apply PowerSeries.map_injective f (fun _ _ e ↦ Subtype.ext e)
  dsimp only [f]
  simpa only [chernInSubring,map_mul,PowerSeries.map_toSubring] using totalChern_shortExact s S hs k b hk he hf

/-- The numerator p! ch_p as an actual integral Chow endomorphism; the
normalizing factorial is not inverted until passage to rational Chow groups. -/
def chowNewton (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) : ℕ → AddMonoid.End (fieldChowFamily s)
  | 0 => r • (1 : AddMonoid.End (fieldChowFamily s))
  | n+1 => (ChowNewton.positive (chernInSubring s E r h) n).val

theorem chowNewton_shortExact (S : ShortComplex X.Modules) (hs : S.ShortExact) (k b : ℕ)
    (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b) (i : ℕ) :
    chowNewton s S.X₂ (b+k) he i = chowNewton s S.X₁ k hk i + chowNewton s S.X₃ b hf i := by
  cases i with
  | zero => simp [chowNewton,add_nsmul,add_comm]
  | succ n =>
    simp only [chowNewton,chernInSubring_shortExact s S hs k b hk he hf,
      ChowNewton.positive_mul _ _ (chernInSubring_constant s S.X₁ k hk) (chernInSubring_constant s S.X₃ b hf)]
    rfl

theorem chowNewton_line (L : X.Modules) (h : HasLocalFrames L 1) (n : ℕ) :
    letI := noetherianOverField s
    let c : AddMonoid.End (fieldChowFamily s) := Graded.cap s ((hasLocalFrames_one L).mp h)
    chowNewton s L 1 h (n+1) = c^(n+1) := by
  have := noetherianOverField s
  let f : chernOperatorSubring s →+* AddMonoid.End (fieldChowFamily s) := (chernOperatorSubring s).subtype
  let x := PowerSeries.coeff 1 (chernInSubring s L 1 h)
  have hx : f x = Graded.cap s ((hasLocalFrames_one L).mp h) := by
    change (PowerSeries.coeff 1 (chernInSubring s L 1 h)).val = _
    simp only [chernInSubring,PowerSeries.coeff_toSubring,totalChern_coeff]
    exact chowChernFamily_line L h s
  have he : chernInSubring s L 1 h = 1 + PowerSeries.X * PowerSeries.C x := by
    apply PowerSeries.map_injective f (fun _ _ e ↦ Subtype.ext e)
    rw [map_add,map_mul,map_one,PowerSeries.map_X,PowerSeries.map_C,hx]
    exact (PowerSeries.map_toSubring _ _ _).trans (totalChern_line s h)
  change f (ChowNewton.positive (chernInSubring s L 1 h) n) = _
  rw [he,ChowNewton.positive_linear,map_pow,hx]

/-- Rationalization of the degree-p numerator, using the genuine scalar
extension of the integral Chow endomorphism. -/
def chowCharacterComponent (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (i : ℕ) :
    Module.End ℚ (TensorProduct ℤ ℚ (fieldChowFamily s)) :=
  ((i.factorial : ℚ)⁻¹) • ((chowNewton s E r h i).toIntLinearMap.baseChange ℚ)

theorem chowCharacterComponent_shortExact (S : ShortComplex X.Modules) (hs : S.ShortExact) (k b : ℕ)
    (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b) (i : ℕ) :
    chowCharacterComponent s S.X₂ (b+k) he i =
      chowCharacterComponent s S.X₁ k hk i + chowCharacterComponent s S.X₃ b hf i := by
  simp only [chowCharacterComponent,chowNewton_shortExact s S hs k b hk he hf]
  let u := chowNewton s S.X₁ k hk i
  let v := chowNewton s S.X₃ b hf i
  rw [show (u+v).toIntLinearMap = u.toIntLinearMap + v.toIntLinearMap from rfl,
    LinearMap.baseChange_add,smul_add]


section Transport
variable {Y : Scheme.{u}} (f : Y ⟶ X) (t : Y ⟶ Spec (.of K))
  [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t] (e : f ≫ s = t)
  (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r)

theorem chowNewton_flat [LocallyOfFiniteType f] [QuasiCompact f] [Flat f] {v : ℕ}
    (hv : FibersOfPureDimension f v) (i : ℕ) (z : fieldChowFamily s) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    Graded.pull f s t e hv (chowNewton s E r h i z) =
      chowNewton t ((Scheme.Modules.pullback f).obj E) r (h.pullback f) i (Graded.pull f s t e hv z) := by
  have := noetherianOverField s
  have := noetherianOverField t
  let P := Graded.pull f s t e hv
  let E' := (Scheme.Modules.pullback f).obj E
  cases i with
  | zero => change P (r • z) = r • P z; exact map_nsmul P r z
  | succ n =>
    let A : chernOperatorSubring s →+* AddMonoid.End (fieldChowFamily s) := (chernOperatorSubring s).subtype
    let B : chernOperatorSubring t →+* AddMonoid.End (fieldChowFamily t) := (chernOperatorSubring t).subtype
    apply ChowNewton.intertwine_positive A B P (chernInSubring s E r h) (chernInSubring t E' r (h.pullback f))
      (chernInSubring_constant s E r h) (chernInSubring_constant t E' r (h.pullback f)) _ n z
    intro j a
    change P ((PowerSeries.coeff j (chernInSubring s E r h)).val a) =
      (PowerSeries.coeff j (chernInSubring t E' r (h.pullback f))).val (P a)
    simp only [chernInSubring,PowerSeries.coeff_toSubring,totalChern_coeff]
    exact chowChernFamily_flat f E t s e r h hv j a

theorem chowNewton_proper [IsProper f] (i : ℕ) (z : fieldChowFamily t) :
    letI := noetherianOverField s
    letI := noetherianOverField t
    Graded.push f s t e (chowNewton t ((Scheme.Modules.pullback f).obj E) r (h.pullback f) i z) =
      chowNewton s E r h i (Graded.push f s t e z) := by
  have := noetherianOverField s
  have := noetherianOverField t
  let P := Graded.push f s t e
  let E' := (Scheme.Modules.pullback f).obj E
  cases i with
  | zero => change P (r • z) = r • P z; exact map_nsmul P r z
  | succ n =>
    let A : chernOperatorSubring s →+* AddMonoid.End (fieldChowFamily s) := (chernOperatorSubring s).subtype
    let B : chernOperatorSubring t →+* AddMonoid.End (fieldChowFamily t) := (chernOperatorSubring t).subtype
    apply ChowNewton.intertwine_positive B A P (chernInSubring t E' r (h.pullback f)) (chernInSubring s E r h)
      (chernInSubring_constant t E' r (h.pullback f)) (chernInSubring_constant s E r h) _ n z
    intro j a
    change P ((PowerSeries.coeff j (chernInSubring t E' r (h.pullback f))).val a) =
      (PowerSeries.coeff j (chernInSubring s E r h)).val (P a)
    simp only [chernInSubring,PowerSeries.coeff_toSubring,totalChern_coeff]
    exact chowChernFamily_proper f E t s e r h j a
end Transport

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
