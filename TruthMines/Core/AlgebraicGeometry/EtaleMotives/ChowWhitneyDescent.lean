/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TotalChowChern
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FamilyFlagTower
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HigherChowChernClasses

/-! # Detecting an operator identity on a projective bundle
A relative projective pullback has a genuine Chow retraction. Coefficients
of the product are transported term by term; no ring map on arbitrary
endomorphisms of two different Chow groups is postulated. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem evalProduct {A B : Type*} [AddCommGroup A] [AddCommGroup B] (p : A →+ B)
    (f g : PowerSeries (AddMonoid.End A)) (f' g' : PowerSeries (AddMonoid.End B))
    (hf : ∀ i a, p (PowerSeries.coeff i f a) = PowerSeries.coeff i f' (p a))
    (hg : ∀ i a, p (PowerSeries.coeff i g a) = PowerSeries.coeff i g' (p a))
    (i : ℕ) (a : A) :
    p (PowerSeries.coeff i (f*g) a) = PowerSeries.coeff i (f'*g') (p a) := by
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  let h (j : ℕ × ℕ) : AddMonoid.End A := PowerSeries.coeff j.1 f * PowerSeries.coeff j.2 g
  let h' (j : ℕ × ℕ) : AddMonoid.End B := PowerSeries.coeff j.1 f' * PowerSeries.coeff j.2 g'
  let t := Finset.antidiagonal i
  change p ((∑ j ∈ t, h j) a) = (∑ j ∈ t, h' j) (p a)
  rw [AddMonoidHom.finsetSum_apply h t a, AddMonoidHom.finsetSum_apply h' t (p a),map_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ (hf j.1 _).trans (congrArg _ (hg j.2 a)))

/-- The full total Chern product formula is reflected by pullback along a
positive-rank projective sheaf tower, in particular a tautological step. -/
theorem totalChern_product_descent (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    {p : Y ⟶ X} {d : ℕ} (H : ProjectiveSheafTower p d)
    (A B C : X.Modules) {r b c : ℕ} (hA : HasLocalFrames A r) (hB : HasLocalFrames B b)
    (hC : HasLocalFrames C c)
    (e : letI := H.proper s
         let P := Scheme.Modules.pullback p
         totalChern (p ≫ s) (P.obj A) r (hA.pullback p) =
           totalChern (p ≫ s) (P.obj B) b (hB.pullback p) *
           totalChern (p ≫ s) (P.obj C) c (hC.pullback p)) :
    totalChern s A r hA = totalChern s B b hB * totalChern s C c hC := by
  obtain ⟨hp,hf,hd⟩ := H.geometry s
  let t := p ≫ s
  have := noetherianOverField s
  have := noetherianOverField t
  let F := Graded.pull p s t rfl hd
  obtain ⟨_,hI⟩ := H.chowRetracts s t rfl
  have sem {E : X.Modules} {n : ℕ} (h : HasLocalFrames E n) (i : ℕ) (a : fieldChowFamily s) :
      F (PowerSeries.coeff i (totalChern s E n h) a) =
      PowerSeries.coeff i (totalChern t ((Scheme.Modules.pullback p).obj E) n (h.pullback p)) (F a) := by
    simpa only [totalChern_coeff] using chowChernFamily_flat p E t s rfl n h hd i a
  apply PowerSeries.ext
  intro i
  apply AddMonoidHom.ext
  intro a
  apply hI.injective
  change F _ = F _
  rw [sem hA]
  rw [e]
  exact (evalProduct F _ _ _ _ (sem hB) (sem hC) i a).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
