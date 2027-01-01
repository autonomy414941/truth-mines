/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowWhitneySum
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernCommutation
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Homogeneous Whitney formula and arbitrary change of base

Every term lands in the same genuine integral Chow group. Transport of
the dimension index is the elementary equality (p-j)-k = p-(j+k).
Restriction of the short exact sequence itself needs no flatness. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (S : ShortComplex X.Modules) (hs : S.ShortExact) (k b : ℕ) (hk : HasLocalFrames S.X₁ k)
  (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem transport_value {A : ℤ → Type*} (v : (n : ℤ) → A n) {p q : ℤ} (e : p=q) :
    cast (congrArg A e) (v p) = v q := by subst q; rfl

include hs in
/-- All integral coefficients of Whitney, acting on a class of a single dimension. -/
theorem chowChern_shortExact (i : ℕ) (p : ℤ) (a : fieldChow s p) :
    chowChern S.X₂ s (b+k) he i p a =
      ∑ z ∈ (Finset.antidiagonal i).attach,
        cast (congrArg (fieldChow s)
          (show (p-(z.val.2:ℤ))-(z.val.1:ℤ)=p-(i:ℤ) by
            have := Finset.mem_antidiagonal.mp z.property; omega))
          (chowChern S.X₁ s k hk z.val.1 (p-(z.val.2:ℤ))
            (chowChern S.X₃ s b hf z.val.2 p a)) := by
  have := noetherianOverField s
  let v := Graded.single s p a
  have hv : v p = a := Pi.single_eq_same p a
  let C (j : ℕ × ℕ) : AddMonoid.End (fieldChowFamily s) :=
    (chowChernFamily S.X₁ s k hk j.1).comp (chowChernFamily S.X₃ s b hf j.2)
  let t := Finset.antidiagonal i
  have e := congrArg (PowerSeries.coeff i) (totalChern_shortExact s S hs k b hk he hf)
  rw [PowerSeries.coeff_mul,totalChern_coeff] at e
  simp only [totalChern_coeff] at e
  change chowChernFamily S.X₂ s (b+k) he i = ∑ j ∈ t, C j at e
  change chowChernFamily S.X₂ s (b+k) he i v (p-i) = _
  rw [e,AddMonoidHom.finsetSum_apply C t v,Finset.sum_apply]
  rw [← Finset.sum_attach t (fun j ↦ C j v (p-i))]
  apply Finset.sum_congr rfl
  intro z _
  let j := z.val
  let w := chowChernFamily S.X₃ s b hf j.2 v
  have h₁ : chowChern S.X₃ s b hf j.2 p a = w (p-j.2) := by
    rw [← hv]
    exact chowChern_evaluate S.X₃ s b hf j.2 p v
  rw [h₁,chowChern_evaluate S.X₁ s k hk j.1 (p-j.2) w,transport_value]
  · rfl
  · have hj : j.1+j.2=i := Finset.mem_antidiagonal.mp z.property
    omega

include hs in
/-- On every separated finite-type test scheme, use the genuine inverse image
of the extension, even for a nonflat map. This is not a flat pull on Chow. -/
theorem totalChern_shortExact_pullback (f : Y ⟶ X) (t : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t] :
    let P := Scheme.Modules.pullback f
    totalChern t (P.obj S.X₂) (b+k) (he.pullback f) =
      totalChern t (P.obj S.X₁) k (hk.pullback f) * totalChern t (P.obj S.X₃) b (hf.pullback f) :=
  totalChern_shortExact t (S.map (Scheme.Modules.pullback f))
    (((locallySplit_of_shortExact hs he hf).pullback f).shortExact) k b _ _ _

/-- Although all endomorphisms do not form a commutative coefficient ring,
the two total sheaf Chern series do commute. -/
theorem totalChern_comm (E F : X.Modules) (m n : ℕ) (hE : HasLocalFrames E m)
    (hF : HasLocalFrames F n) : Commute (totalChern s E m hE) (totalChern s F n hF) := by
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  let B (j : ℕ × ℕ) : AddMonoid.End (fieldChowFamily s) :=
    (chowChernFamily F s n hF j.1).comp (chowChernFamily E s m hE j.2)
  simp only [totalChern_coeff]
  refine Eq.trans ?_ (Finset.Nat.sum_antidiagonal_swap (n := i) (f := B))
  apply Finset.sum_congr rfl
  intro j _
  exact AddMonoidHom.ext (chowChernFamily_comm s E F m n hE hF j.1 j.2)

include hs in
/-- The quotient-first form of Whitney uses actual commutativity of these
particular Chern operators, not commutativity of arbitrary endomorphisms. -/
theorem totalChern_shortExact_quotient_first :
    totalChern s S.X₂ (b+k) he = totalChern s S.X₃ b hf * totalChern s S.X₁ k hk :=
  (totalChern_shortExact s S hs k b hk he hf).trans (totalChern_comm s _ _ k b hk hf).eq

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
