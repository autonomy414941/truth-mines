/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernMonicRelation
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.QuotientHyperplaneRecurrence
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeQuotientTwist

/-! # Whitney multiplication for an actual kernel line

No global choice of a complement is required. Push the relative projective
relation through the closed projective quotient and recover every coefficient
from the monic characterization. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
  (S : ShortComplex X.Modules) (hs : S.ShortExact) (s : X ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hs in
/-- For a line kernel and a positive-rank quotient, the honest operators
satisfy c_(i+1)(E) = c_(i+1)(F) + c₁(L)c_i(F), in every degree. -/
theorem chowChernFamily_lineKernel_pos (n : ℕ) (he : HasLocalFrames S.X₂ (n+1+1))
    (hf : HasLocalFrames S.X₃ (n+1)) (hL : IsRankOneSchemeModule S.X₁) (i : ℕ) (a : fieldChowFamily s) :
    letI := noetherianOverField s
    chowChernFamily S.X₂ s (n+1+1) he (i+1) a =
      chowChernFamily S.X₃ s (n+1) hf (i+1) a + Graded.cap s hL (chowChernFamily S.X₃ s (n+1) hf i a) := by
  have := noetherianOverField s
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
  have := hs.epi_g
  let π := projection S.X₂ (n+1+1) he
  let ρ := projection S.X₃ (n+1) hf
  let H := isPolarizedBundle S.X₂ (n+1) he s
  let G := isPolarizedBundle S.X₃ n hf s
  have : IsProper π := (H.proper_flat (n+1) K π s _).1
  have : Flat π := (H.proper_flat (n+1) K π s _).2
  have : IsProper ρ := (G.proper_flat n K ρ s _).1
  have : Flat ρ := (G.proper_flat n K ρ s _).2
  have := noetherianOverField (π ≫ s)
  have := noetherianOverField (ρ ≫ s)
  let l := Quotient.map he hf S.g
  let w := Quotient.map_over_assoc he hf S.g s
  let J := Graded.push l (π ≫ s) (ρ ≫ s) w
  let CE := Graded.cap (π ≫ s) (H.rankOne (n+1) K π s _)
  let CF := Graded.cap (ρ ≫ s) (G.rankOne n K ρ s _)
  let FE := Graded.pull π s (π ≫ s) rfl (polarized_pureDimension (n+1) K π s _ H)
  let FF := Graded.pull ρ s (ρ ≫ s) rfl (polarized_pureDimension n K ρ s _ G)
  let L := Graded.cap s hL
  let b (j : ℕ) := chowChernFamily S.X₃ s (n+1) hf j a
  have eq : Function.Semiconj J CF CE := by
    intro z
    let e := Quotient.twistIso he hf S.g
    have := Graded.cap_iso (ρ ≫ s) e
      (isRankOneSchemeModule_pullback l (H.rankOne (n+1) K π s _)) (G.rankOne n K ρ s _)
    change J ((Graded.cap (ρ ≫ s) _) z) = CE (J z)
    rw [← this]
    exact Graded.push_cap l (π ≫ s) (ρ ≫ s) w _ z
  have ef (z : fieldChowFamily s) : J (FF z) = CE (FE z) - FE (L z) :=
    (Quotient.quotient_hyperplane_recurrence S hs s n he hf hL z).symm
  by_cases hi : i+1 ≤ n+1+1
  · have hz : b (n+1+1) = 0 := by simp only [b,chowChernFamily_above_rank S.X₃ s (n+1) hf (show n+1 < n+1+1 by omega),AddMonoidHom.zero_apply]
    have hp := ChernPolynomial.transport CE FE CF FF J L eq ef (n+1) b hz (chowChern_monic S.X₃ s n hf a)
    have h0 : ChernPolynomial.lineStep L b 0 = a := by simp [ChernPolynomial.lineStep,b]
    exact (chowChern_monic_unique S.X₂ s (n+1) he a _ h0 hp (i+1) hi).symm
  · have hE : n+1+1 < i+1 := by omega
    have hF : n+1 < i := by omega
    rw [chowChernFamily_above_rank S.X₂ s _ he hE,
      chowChernFamily_above_rank S.X₃ s _ hf (show n+1 < i+1 by omega),
      chowChernFamily_above_rank S.X₃ s _ hf hF]
    simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
