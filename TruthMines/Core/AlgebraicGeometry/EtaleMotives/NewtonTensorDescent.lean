/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FilteredChowCharacter
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SimultaneousChowSplitting

/-! # Integral Newton operations of a tensor product

Descent along a single simultaneous geometric flag tower gives the binomial
formula for two arbitrary bundles, without a splitting hypothesis on the base. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open TensorChangeBase ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem chowNewton_iso {E F : X.Modules} {r : ℕ} (he : HasLocalFrames E r)
    (hf : HasLocalFrames F r) (q : E ≅ F) (i : ℕ) :
    chowNewton s E r he i = chowNewton s F r hf i := by
  cases i with
  | zero => rfl
  | succ n =>
    have h : chernInSubring s E r he = chernInSubring s F r hf := by
      let f : chernOperatorSubring s →+* AddMonoid.End (fieldChowFamily s) := (chernOperatorSubring s).subtype
      apply PowerSeries.map_injective f (fun _ _ e ↦ Subtype.ext e)
      dsimp only [f]
      simpa only [chernInSubring,PowerSeries.map_toSubring] using totalChern_iso s r he hf q
    simp only [chowNewton,h]

private theorem evalNewtonProduct {A B : Type*} [AddCommGroup A] [AddCommGroup B] (p : A →+ B)
    (f g : ℕ → AddMonoid.End A) (f' g' : ℕ → AddMonoid.End B)
    (hf : ∀ i a, p (f i a)=f' i (p a)) (hg : ∀ i a, p (g i a)=g' i (p a))
    (i : ℕ) (a : A) :
    p (newtonProduct f g i a) = newtonProduct f' g' i (p a) := by
  let u (b : ℕ×ℕ) : AddMonoid.End A := i.choose b.1 • (f b.1 * g b.2)
  let v (b : ℕ×ℕ) : AddMonoid.End B := i.choose b.1 • (f' b.1 * g' b.2)
  let D := Finset.antidiagonal i
  change p ((∑ b ∈ D,u b) a) = (∑ b ∈ D,v b) (p a)
  rw [AddMonoidHom.finsetSum_apply u D a, AddMonoidHom.finsetSum_apply v D (p a),map_sum]
  apply Finset.sum_congr rfl
  intro b _
  change p ((i.choose b.1) • f b.1 (g b.2 a)) = (i.choose b.1) • f' b.1 (g' b.2 (p a))
  rw [map_nsmul,hf,hg]

theorem chowNewton_tensor (E F : X.Modules) {r n : ℕ} (he : HasLocalFrames E r) (hf : HasLocalFrames F n)
    (i : ℕ) : chowNewton s (sheafTensor X.sheaf E F) (r*n) (he.tensor hf) i =
      newtonProduct (chowNewton s E r he) (chowNewton s F n hf) i := by
  let M : Bool → X.Modules := fun b ↦ if b then F else E
  let N : Bool → ℕ := fun b ↦ if b then n else r
  have h : ∀ b, HasLocalFrames (M b) (N b) := by intro b; cases b <;> assumption
  obtain ⟨T,p,d,H,flags,_⟩ := simultaneous_chow_splitting s M N h
  obtain ⟨hp,hflat,hd⟩ := H.geometry s
  let t := p ≫ s
  have := noetherianOverField s
  have := noetherianOverField t
  let Q := Graded.pull p s t rfl hd
  let B := Scheme.Modules.pullback p
  have hE : HasLineFiltration r (B.obj E) := flags false
  have hF : HasLineFiltration n (B.obj F) := flags true
  have hl := law_flags t hE hF i
  have hT := chowNewton_iso t ((he.tensor hf).pullback p) ((he.pullback p).tensor (hf.pullback p))
    (comparisonIso p E F he hf) i
  have sem {A : X.Modules} {m : ℕ} (a : HasLocalFrames A m) (j : ℕ) (z : fieldChowFamily s) :
      Q (chowNewton s A m a j z) = chowNewton t (B.obj A) m (a.pullback p) j (Q z) :=
    chowNewton_flat s p t rfl A m a hd j z
  obtain ⟨_,leftInv⟩ := H.chowRetracts s t rfl
  apply AddMonoidHom.ext
  intro z
  apply leftInv.injective
  change Q _ = Q _
  rw [sem (he.tensor hf),hT,hl]
  exact (evalNewtonProduct Q _ _ _ _ (sem he) (sem hf) i z).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
