module
public import TruthMines.Results.VacuumCharacteristicRigidity.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Transport of the angular coordinates on one short strip -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField I₄ M} {A : Marking M}
  {S : Set M} {d ε : ℝ} {p : M}


namespace Grid
variable {P : Grid M} {z Z t s n : ℝ}

/-- A box together with the already established first four optical estimates. -/
structure Strip (P : Grid M) (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld)
    (A : Marking M) (S : Set M) (d ε z Z : ℝ) (p : M) : Prop where
  band : Band A S d ε
  box : P.Box g D T A S ε z Z p
  pos : 0 < z
  top : z ≤ Z
  upper : Z ≤ 2*z
  narrow : z ≤ ε

namespace Strip
variable (H : Strip P g D T A S d ε z Z p)
include H

theorem nonneg : 0 ≤ Z^4-z^4 := sub_nonneg.mpr (pow_le_pow_left₀ H.pos.le H.top _)

theorem duration : Z^4-z^4 ≤ 16*z^4 := by
  linarith only [pow_le_pow_left₀ (H.pos.le.trans H.top) H.upper 4,show 0 ≤ z^4 by positivity]

theorem one : 1 ≤ ε/z := (one_le_div H.pos).mpr H.narrow

theorem depth (ht : t ∈ Icc 0 (Z^4-z^4)) (hs : s ∈ Icc 0 (2*z^2)) (hn : n ∈ Icc 0 (z^2)) :
    z ≤ A.z (P.point t s n) := by
  obtain ⟨hm,he,_⟩ := H.box.grid t ht s hs n hn
  refine le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (H.band.scales _ hm).1.le ?_
  linarith only [he,ht.2]

theorem optical (ht : t ∈ Icc 0 (Z^4-z^4)) (hs : s ∈ Icc 0 (2*z^2)) (hn : n ∈ Icc 0 (z^2)) :
    let v := P.val t s n
    |v.a/2 + v.x| ≤ 256*(ε/z) ∧ |v.a/2 - v.x| ≤ 256*(ε/z) ∧ |v.y| ≤ 256*(ε/z) ∧
    v.torsionSq ≤ ε/z := by
  obtain ⟨h,_,_,_,_,B,R⟩ := H.box.grid t ht s hs n hn
  have he : B.val = P.val t s n := by rw [Frame.val,R.coeff];rfl
  have hx : B.val.square = A.X (P.point t s n) := R.cal.optic.self_of_nhds.symm
  have hv := R.cal.screen.1
  rw [he] at hx hv
  let v := P.val t s n
  have hz := H.depth ht hs hn
  have hs' : z^2 * v.square ≤ 32768 * ε^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ H.pos.le hz 2) (by unfold Spin.square;positivity)).trans
      (by rw [show v.square = _ from hx];exact H.band.sharp_exterior h)
  have ep := H.band.pos
  have zp := H.pos
  have bound (x : ℝ) (h : x^2 ≤ v.square) : |x| ≤ 256*(ε/z) := by
    rw [← mul_div_assoc,le_div_iff₀ zp]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs,mul_comm]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z),hs',sq_nonneg ε]
  refine ⟨bound _ ?_,bound _ ?_,bound _ ?_,(le_div_iff₀ zp).mpr ?_⟩
  · change (v.a/2+v.x)^2 ≤ v.square
    unfold Spin.square
    linarith only [sq_nonneg (v.a/2-v.x),sq_nonneg v.y]
  · change (v.a/2-v.x)^2 ≤ v.square
    unfold Spin.square
    linarith only [sq_nonneg (v.a/2+v.x),sq_nonneg v.y]
  · change v.y^2 ≤ v.square
    unfold Spin.square
    linarith only [sq_nonneg v.a,sq_nonneg v.x,sq_nonneg v.y]
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hz (by unfold Spin.torsionSq;positivity)).trans hv

/-- Variation of all three coframe entries over the strip. -/
theorem change (hs : s ∈ Icc 0 (2*z^2)) (hn : n ∈ Icc 0 (z^2)) :
    let t := Z^4-z^4
    |P.b t s n - P.b 0 s n| ≤ 32768*ε*z^3 ∧
    |P.k t s n - P.k 0 s n| ≤ 32768*ε*z^3 ∧
    |P.m t s n - P.m 0 s n| ≤ 32768*ε*z^3 := by
  have ep := H.band.pos
  have zp := H.pos
  have mv (f : ℝ → ℝ) (h : ∀ u ∈ Icc 0 (Z^4-z^4),
      ∃ x, HasDerivAt f x u ∧ |x| ≤ 2048*(ε/z)) :
      |f (Z^4-z^4) - f 0| ≤ 32768*ε*z^3 := by
    have r := two_sided H.nonneg h
    rw [sub_zero] at r
    refine r.trans ((mul_le_mul_of_nonneg_left H.duration (by positivity)).trans ?_)
    exact le_of_eq (by field_simp;ring)
  have prod {u v : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 256*(ε/z)) :
      |u*v| ≤ 512*(ε/z) := by
    rw [abs_mul]
    linarith only [mul_le_mul hu hv (abs_nonneg _) zero_le_two]
  have ab {u : ℝ} (h : u ∈ Icc (1/2:ℝ) 2) : |u| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [h.1],h.2⟩
  refine ⟨mv (fun t => P.b t s n) ?_,mv (fun t => P.k t s n) ?_,mv (fun t => P.m t s n) ?_⟩
  · intro t ht
    obtain ⟨_,_,b,_,_,B,R⟩ := H.box.grid _ ht _ hs _ hn
    exact ⟨_,R.rate_b,(prod (ab b) (H.optical ht hs hn).1).trans (by linarith only [H.one])⟩
  · intro t ht
    obtain ⟨_,_,_,m,k,B,R⟩ := H.box.grid _ ht _ hs _ hn
    obtain ⟨u,_,v,_⟩ := H.optical ht hs hn
    refine ⟨_,R.rate_k,(abs_add_le _ _).trans ?_⟩
    rw [mul_assoc,abs_mul (2:ℝ),abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
    linarith only [prod k u,prod (ab m) v,H.one]
  · intro t ht
    obtain ⟨_,_,_,m,_,B,R⟩ := H.box.grid _ ht _ hs _ hn
    exact ⟨_,R.rate_m,(prod (ab m) (H.optical ht hs hn).2.1).trans (by linarith only [H.one])⟩

end Strip

end Grid

end TruthMines.Results.VacuumCharacteristicRigidity
