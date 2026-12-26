/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ExceptionalColumns
public import TruthMines.Core.Geometry.EtaleMotives.ChernTerminalCoefficient
public import TruthMines.Core.Geometry.EtaleMotives.WhitneyChowCoefficients

/-! # The top excess class on a polarized exceptional bundle

When a pulled-back bundle surjects onto the tautological quotient line,
the kernel is the *conormal* excess bundle. Its signed top Chern class has
fiber integral one, integrally, as an operation on all Chow classes.
This is the normalization in Jiang, §2.3, Theorem 2.8(1), in the
quotient convention. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open TruthMines.Core.Geometry.EtaleMotives ProjectiveSpace Projectivization Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
variable {k : Type u} [Field k] {Y X : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
  (g : Y ⟶ X) [IsProper g] [Flat g] (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (n : ℕ)
  (S : ShortComplex Y.Modules) (hs : S.ShortExact) (hk : HasLocalFrames S.X₁ n)
  (hl : HasLocalFrames S.X₃ 1) (he : HasLocalFrames S.X₂ (1+n))
  (E : X.Modules) (hE : HasLocalFrames E (1+n))
  (eE : S.X₂ ≅ (Scheme.Modules.pullback g).obj E)
  (H : IsPolarizedBundle n k g s S.X₃)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hs hl he E hE eE

private theorem pulled_whitney_step (hr : FibersOfPureDimension g n) (a : Graded.Family s) (i : ℕ) :
    let F := Graded.pull g s (g ≫ s) rfl hr
    let K := chowChernFamily S.X₁ (g ≫ s) n hk
    F (chowChernFamily E s (1+n) hE (i+1) a) =
      K (i+1) (F a) + Graded.cap (g ≫ s) ((hasLocalFrames_one S.X₃).mp hl) (K i (F a)) := by
  have w := totalChern_shortExact_quotient_first (g ≫ s) S hs n 1 hk he hl
  rw [totalChern_line (g ≫ s) hl] at w
  have hw := congrArg (PowerSeries.coeff (i+1)) w
  rw [lineSeries_mul_succ,totalChern_coeff,totalChern_coeff,totalChern_coeff] at hw
  have hf := chowChernFamily_flat g E (g ≫ s) s rfl (1+n) hE hr (i+1) a
  rw [←chowChernFamily_iso (g ≫ s) (1+n) he (hE.pullback g) eE (i+1)] at hf
  exact hf.trans (DFunLike.congr_fun hw _)

/-- The restriction of the top excess operation lies in the terminal
projective column: c₁ of the quotient times cₙ of the kernel is the
pullback of cₙ₊₁ of the ambient bundle. -/
theorem cap_excess_top (hr : FibersOfPureDimension g n) (a : Graded.Family s) :
    let F := Graded.pull g s (g ≫ s) rfl hr
    Graded.cap (g ≫ s) ((hasLocalFrames_one S.X₃).mp hl) (chowChernFamily S.X₁ (g ≫ s) n hk n (F a)) =
      F (chowChernFamily E s (1+n) hE (n+1) a) := by
  have q := pulled_whitney_step g s n S hs hk hl he E hE eE hr a n
  simpa only [chowChernFamily_above_rank S.X₁ (g ≫ s) n hk (Nat.lt_succ_self n),
    AddMonoidHom.zero_apply,zero_add] using q.symm

/-- The leading excess-Chern coefficient integrates with the conormal sign
on every class, not just on the fundamental class of an irreducible base. -/
theorem push_excess_top (a : Graded.Family s) :
    let hr := polarized_pureDimension n k g s S.X₃ H
    Graded.push g s (g ≫ s) rfl
      (((-1:ℤ)^n) • chowChernFamily S.X₁ (g ≫ s) n hk n (Graded.pull g s (g ≫ s) rfl hr a)) = a := by
  let hr := polarized_pureDimension n k g s S.X₃ H
  let hL := (hasLocalFrames_one S.X₃).mp hl
  let C := Graded.cap (g ≫ s) hL
  let F := Graded.pull g s (g ≫ s) rfl hr
  let P := Graded.push g s (g ≫ s) rfl
  let A := chowChernFamily E s (1+n) hE
  let K := chowChernFamily S.X₁ (g ≫ s) n hk
  have m (j : ℕ) (hj : j ≤ n) (x) : P (C^[j] (F x)) = if j=n then x else 0 :=
    projective_moment_normalization n k g s hL hr H j hj x
  let v := fun i ↦ F (A i a)
  let u := fun i ↦ K i (F a)
  have hz : v 0 = u 0 := by simp [v,u,A,K]
  have wh (i : ℕ) : v (i+1) = u (i+1) + C (u i) :=
    pulled_whitney_step g s n S hs hk hl he E hE eE hr a i
  change P (((-1:ℤ)^n) • u n) = a
  rw [←ChernPolynomial.signed_last_coefficient C v u hz wh n]
  simp only [ChernPolynomial.evaluate,map_sum,map_zsmul,AddMonoidHom.id_apply,Columns.rep_apply]
  rw [Finset.sum_eq_single (0 : Fin (n+1))]
  · simp only [Fin.val_zero,Nat.sub_zero,pow_zero,one_smul,v]
    rw [m n le_rfl]
    simp [A]
  · intro i _ hi
    have hp : 0 < i.val := Nat.pos_iff_ne_zero.mpr (fun e ↦ hi (Fin.ext e))
    change ((-1:ℤ)^i.val) • P (C^[n-i.val] (F (A i.val a))) = 0
    rw [m _ (Nat.sub_le ..)]
    simp [show n-i.val ≠ n by omega]
  · simp
end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end
