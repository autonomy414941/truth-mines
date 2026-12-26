/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ExceptionalColumns
public import TruthMines.Core.Geometry.EtaleMotives.WhitneyChowCoefficients

/-! # The top excess class on a polarized exceptional bundle

When a pulled-back bundle surjects onto the tautological quotient line,
the kernel is the *conormal* excess bundle. Its signed top Chern class has
fiber integral one, integrally, as an operation on all Chow classes.
This is the normalization in Jiang, §2.3, Theorem 2.8(1), in the
quotient convention. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open TruthMines.Core.Geometry.EtaleMotives ProjectiveSpace Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
private theorem columnMoment {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (n : ℕ) (F : A →+ B) (P : B →+ A) (C : B →+ B)
    (G : ℕ → A →+ A) (K : ℕ → B →+ B)
    (h0 : K 0 = AddMonoidHom.id B)
    (mom : ∀ j ≤ n, ∀ a, P (C^[j] (F a)) = if j=n then a else 0)
    (next : ∀ i a, K (i+1) (F a) = F (G (i+1) a) - C (K i (F a)))
    (i j : ℕ) (hij : i+j ≤ n) (a : A) :
    P (C^[j] (K i (F a))) = if i+j=n then ((-1:ℤ)^i) • a else 0 := by
  induction i generalizing j with
  | zero => simpa [h0] using mom j (by omega) a
  | succ i ih =>
    have m := mom j (by omega) (G (i+1) a)
    rw [if_neg (by omega : j ≠ n)] at m
    rw [next, iterate_map_sub C, map_sub, m, zero_sub, ←Function.iterate_succ_apply,
      ih (j+1) (by omega)]
    by_cases ht : i+1+j=n
    · rw [if_pos ht,if_pos (by omega : i+(j+1)=n)]
      simp [pow_succ]
    · rw [if_neg ht,if_neg (by omega : i+(j+1)≠n),neg_zero]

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

/-- The leading excess-Chern coefficient integrates with the conormal sign
on every class, not just on the fundamental class of an irreducible base. -/
theorem push_excess_top (a : Graded.Family s) :
    let hr := polarized_pureDimension n k g s S.X₃ H
    Graded.push g s (g ≫ s) rfl
      (chowChernFamily S.X₁ (g ≫ s) n hk n (Graded.pull g s (g ≫ s) rfl hr a)) =
      ((-1:ℤ)^n) • a := by
  let hr := polarized_pureDimension n k g s S.X₃ H
  let hL := (hasLocalFrames_one S.X₃).mp hl
  let C := Graded.cap (g ≫ s) hL
  let F := Graded.pull g s (g ≫ s) rfl hr
  let P := Graded.push g s (g ≫ s) rfl
  let A := chowChernFamily E s (1+n) hE
  let K := chowChernFamily S.X₁ (g ≫ s) n hk
  have m (j : ℕ) (hj : j ≤ n) (x) : P (C^[j] (F x)) = if j=n then x else 0 :=
    projective_moment_normalization n k g s hL hr H j hj x
  have w := totalChern_shortExact_quotient_first (g ≫ s) S hs n 1 hk he hl
  rw [totalChern_line (g ≫ s) hl] at w
  have recur (i : ℕ) (x : Graded.Family s) : K (i+1) (F x) = F (A (i+1) x) - C (K i (F x)) := by
    have hw := congrArg (PowerSeries.coeff (i+1)) w
    simp [lineSeries,add_mul,mul_assoc] at hw
    apply eq_sub_iff_add_eq.mpr
    change (K (i+1) + C * K i) (F x) = F (A (i+1) x)
    rw [←hw]
    rw [chowChernFamily_iso (g ≫ s) (1+n) he (hE.pullback g) eE (i+1)]
    exact (chowChernFamily_flat g E (g ≫ s) s rfl (1+n) hE hr _ x).symm
  simpa only [Function.iterate_zero_apply, Nat.add_zero, if_true] using
    columnMoment n F P C A K (chowChernFamily_zero ..) m recur n 0 (by omega) a
end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end
