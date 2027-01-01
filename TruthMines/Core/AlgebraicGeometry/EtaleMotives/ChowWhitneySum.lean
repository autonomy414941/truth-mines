/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleSubquotient
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowWhitneyDescent

/-! # Whitney sum for integral Chow Chern classes of vector bundles

The extension need not split globally. After injective pullback to the
projective bundle of the kernel, push the sequence out along the genuine
universal quotient line. The same smaller kernel then occurs twice; associativity
of the total class product closes the rank induction. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem rank_congr {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (E : X.Modules) {r r' : ℕ}
    (e : r = r') (h : HasLocalFrames E r) (h' : HasLocalFrames E r') :
    totalChern s E r h = totalChern s E r' h' := by subst r'; rfl

private def WhitneyRank (K : Type u) [Field K] (k : ℕ) : Prop :=
  ∀ {X : Scheme.{u}} (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (S : ShortComplex X.Modules) (_ : S.ShortExact) (b : ℕ) (hk : HasLocalFrames S.X₁ k)
    (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b),
    totalChern s S.X₂ (b+k) he = totalChern s S.X₁ k hk * totalChern s S.X₃ b hf

private theorem lineWhitneyRank : WhitneyRank K 1 := by
  intro X s _ _ _ S hs b hk he hf
  cases b with
  | zero =>
    have : IsIso S.f := hs.isIso_f_iff.mpr (isZero_of_rankZero hf)
    rw [totalChern_rankZero s hf,mul_one (totalChern s S.X₁ 1 hk)]
    exact (totalChern_iso s 1 hk he (asIso S.f)).symm
  | succ n => exact totalChern_lineKernel s S hs n hk he hf

private theorem whitneyRank (k : ℕ) : WhitneyRank K k := by
  induction k with
  | zero =>
    intro X s _ _ _ S hs b hk he hf
    have : IsIso S.g := hs.isIso_g_iff.mpr (isZero_of_rankZero hk)
    rw [totalChern_rankZero s hk,one_mul (totalChern s S.X₃ b hf)]
    exact totalChern_iso s b he hf (asIso S.g)
  | succ k ih =>
    cases k with
    | zero => exact lineWhitneyRank
    | succ n =>
      intro X s _ _ _ S hs b hk he hf
      have : X.IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
      let p := projection S.X₁ (n+2) hk
      have tower : ProjectiveSheafTower p (n+1) := .bundle S.X₁ (n+1) hk
      apply totalChern_product_descent s tower S.X₂ S.X₁ S.X₃ he hk hf
      let : IsProper p := tower.proper s
      let t := p ≫ s
      let P := Scheme.Modules.pullback p
      let B := S.map P
      have exactB : LocallySplit B := (locallySplit_of_shortExact hs he hf).pullback p
      let q := tautologicalQuotient S.X₁ (n+2) hk
      let Q := kernelSequence q
      let V := B.push q
      let W := kernelSubquotient B q
      have hL : HasLocalFrames Q.X₃ 1 := (hasLocalFrames_one _).mpr (twist_isLine S.X₁ (n+2) hk 1)
      have hK : HasLocalFrames Q.X₁ (n+1) := tautologicalKernelFrames S.X₁ (n+1) hk
      have hF : HasLocalFrames B.X₃ b := hf.pullback p
      have hE : HasLocalFrames B.X₂ (b+(n+2)) := he.pullback p
      have hA : HasLocalFrames B.X₁ (n+2) := hk.pullback p
      have hV : HasLocalFrames V.X₂ (b+1) := by
        simpa only [Nat.add_comm 1 b] using (exactB.push q).frames_middle hL hF
      have e₁ : b+1+(n+1) = b+(n+2) := by omega
      have e₂ : 1+(n+1) = n+2 := by omega
      have eqW : totalChern t B.X₂ (b+(n+2)) hE =
          totalChern t Q.X₁ (n+1) hK * totalChern t V.X₂ (b+1) hV := by
        refine (rank_congr t B.X₂ e₁ (e₁.symm ▸ hE) hE).symm.trans ?_
        exact ih t W (kernelSubquotient_shortExact exactB.shortExact q) (b+1)
          hK (e₁.symm ▸ hE) hV
      have eqK : totalChern t B.X₁ (n+2) hA =
          totalChern t Q.X₁ (n+1) hK * totalChern t Q.X₃ 1 hL := by
        refine (rank_congr t B.X₁ e₂ (e₂.symm ▸ hA) hA).symm.trans ?_
        exact ih t Q (universalQuotientLocallySplit S.X₁ (n+1) hk).shortExact 1
          hK (e₂.symm ▸ hA) hL
      have eqV := lineWhitneyRank (K := K) t V (exactB.push q).shortExact b hL hV hF
      change totalChern t B.X₂ _ hE = totalChern t B.X₁ _ hA * totalChern t B.X₃ _ hF
      rw [eqW,eqK,eqV]
      exact (mul_assoc (totalChern t Q.X₁ (n+1) hK) (totalChern t Q.X₃ 1 hL)
        (totalChern t B.X₃ b hF)).symm

/-- The integral Chow Whitney sum formula, including nonsplit exact sequences,
rank zero, nonreduced schemes and arbitrary ground fields. -/
theorem totalChern_shortExact {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (S : ShortComplex X.Modules) (hs : S.ShortExact) (k b : ℕ)
    (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b) :
    totalChern s S.X₂ (b+k) he = totalChern s S.X₁ k hk * totalChern s S.X₃ b hf :=
  whitneyRank k s S hs b hk he hf

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
