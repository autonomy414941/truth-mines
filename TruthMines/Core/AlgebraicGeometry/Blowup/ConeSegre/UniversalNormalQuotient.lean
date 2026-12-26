/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedRefinedCone
public import TruthMines.Core.Geometry.EtaleMotives.WhitneyChowCoefficients
public import TruthMines.Core.Geometry.EtaleMotives.ZeroSectionProjectiveClass
public import TruthMines.Core.Geometry.EtaleMotives.HigherChowChernClasses

/-! # The top class of the tautological quotient in normal-bundle convention

Our projective bundle parametrizes quotient lines of F ⊕ O where F is
conormal. The dual of Fulton's universal quotient is therefore the actual
kernel of the quotient onto O(1). The formula below uses its signed top
Chern class, with every coefficient acting on ordinary integral Chow groups.
-/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open TruthMines.Core.Geometry.EtaleMotives ProjectiveSpace Projectivization Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u v
private theorem truncated_step {A : Type v} [AddCommGroup A] (T : A →+ A) (b : ℕ → A) (n : ℕ) :
    ChernPolynomial.evaluate T (AddMonoidHom.id _) (n+1) b =
      T (ChernPolynomial.evaluate T (AddMonoidHom.id _) n b) + ((-1:ℤ)^(n+1)) • b (n+1) := by
  unfold ChernPolynomial.evaluate
  rw [Fin.sum_univ_castSucc,map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_castSucc,map_zsmul,AddMonoidHom.id_apply,Columns.rep_apply]
    rw [show n+1-i.val=n-i.val+1 from by omega,Function.iterate_succ_apply']
  · simp [Columns.rep_apply]
/-- Recover the signed terminal Chern coefficient from a linear-factor recurrence. -/
theorem signed_last_coefficient {A : Type v} [AddCommGroup A] (T : A →+ A) (a b : ℕ → A)
    (hz : a 0=b 0) (hs : ∀ i, a (i+1)=b (i+1)+T (b i)) (n : ℕ) :
    ChernPolynomial.evaluate T (AddMonoidHom.id _) n a = ((-1:ℤ)^n) • b n := by
  induction n with
  | zero => simp [ChernPolynomial.evaluate,hz,Columns.rep]
  | succ n ih =>
    rw [truncated_step,ih,map_zsmul,hs,smul_add,pow_succ,mul_neg_one,neg_smul,neg_smul]
    abel

section Completion
variable {X : Scheme.{u}} {K : Type u} [Field K] (E : X.Modules) (r : ℕ) (he : HasLocalFrames E r)
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
local notation "A" => VectorTotalSpace.augmented E
local notation "hA" => VectorTotalSpace.augmented_hasLocalFrames E r he
local notation "π" => VectorTotalSpace.completionProjection E r he
local notation "σ" => π ≫ s
local notation "M" => twist A (r+1) hA 1
local notation "H" => isPolarizedBundle A r hA s
local notation "hM" => IsPolarizedBundle.rankOne r K π s M H
local notation "T" => Graded.cap σ hM
local notation "G" => Scheme.Modules.pullback π
local notation "hG" => HasLocalFrames.pullback π he
local notation "S" => kernelSequence (tautologicalQuotient A (r+1) hA)
local notation "hK" => tautologicalKernelFrames A r hA
local notation "P" => Graded.push π s σ rfl
/-- Push the signed top Chern class of the dual tautological normal
quotient, acting on an arbitrary projective class, down to the base. -/
theorem push_signed_universal_kernel :
    letI : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
    letI := noetherianOverField s
    letI : IsProper π := ((H).proper_flat _ _ _ _ _).1
    letI := noetherianOverField σ
    ∀ y : fieldChowFamily σ,
      P (((-1:ℤ)^r) • chowChernFamily (S).X₁ σ r hK r y) =
        ∑ i : Fin (r+1), ((-1:ℤ)^i.val) • chowChernFamily E s r he i.val
          (P (Columns.rep T (r-i.val) y)) := by
  classical
  let : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  let := noetherianOverField s
  let : IsProper π := ((H).proper_flat _ _ _ _ _).1
  let := noetherianOverField σ
  intro y
  let cK := fun i ↦ chowChernFamily (S).X₁ σ r hK i y
  let cE := fun i ↦ chowChernFamily ((G).obj E) σ r hG i y
  let hL : HasLocalFrames M 1 := (hasLocalFrames_one M).mpr hM
  let hA' := HasLocalFrames.pullback π hA
  have middle : totalChern σ ((G).obj A) (r+1) hA' = totalChern σ ((G).obj E) r hG := by
    exact (totalChern_iso σ (r+1) hA' _ (augmentedPullIso π E)).trans
      (VectorTotalSpace.augmented_totalChern ((G).obj E) r hG σ)
  have wh := totalChern_shortExact_quotient_first σ S (universalQuotientLocallySplit A r hA).shortExact
    r 1 hK (by simpa only [Nat.add_comm 1 r] using hA') hL
  rw [totalChern_line] at wh
  have wt : totalChern σ ((G).obj E) r hG = lineSeries (R := AddMonoid.End (fieldChowFamily σ)) T * totalChern σ (S).X₁ r hK := by
    rw [←middle]
    have align {n m : ℕ} (hn : HasLocalFrames ((G).obj A) n) (hm : HasLocalFrames ((G).obj A) m) (e : n=m) :
        totalChern σ ((G).obj A) n hn = totalChern σ ((G).obj A) m hm := by subst m; rfl
    exact (align hA' _ (Nat.add_comm r 1)).trans wh
  have wz : cE 0 = cK 0 := by simp [cE,cK]
  have ws (i : ℕ) : cE (i+1) = cK (i+1) + T (cK i) := by
    have HH := congrArg (PowerSeries.coeff (i+1)) wt
    rw [lineSeries_mul_succ,totalChern_coeff,totalChern_coeff,totalChern_coeff] at HH
    exact DFunLike.congr_fun HH y
  rw [←show ChernPolynomial.evaluate T (AddMonoidHom.id _) r cE = _ from signed_last_coefficient T cE cK wz ws r]
  simp only [ChernPolynomial.evaluate,map_sum,map_zsmul,AddMonoidHom.id_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have ht : Function.Commute (T : fieldChowFamily σ → fieldChowFamily σ)
      (chowChernFamily ((G).obj E) σ r hG i.val) :=
    fun a ↦ lineCap_chowChernFamily σ ((G).obj E) r hG hM i.val a
  rw [Columns.rep_apply,ht.iterate_left (r-i.val) y]
  simpa only [Columns.rep_apply] using
    (chowChernFamily_proper π E σ s rfl r he i.val (Columns.rep T (r-i.val) y))
end Completion
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
