module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonAdjacentTable

/-!
# A choice of geometries for a Wilson exit

The short box has time n s and spatial lengths m s. The long box
doubles just the time. Different terminal laws may use different
geometries. All spectral or permutation arguments concern only the
original isotropic Wilson model.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge

open WilsonSlabExit WilsonShapeTwo

/-- A log excess threshold and a time times rate threshold for one
choice of short rectangle. -/
structure Geometry where
  n : ℕ
  m : ℕ
  hn : 0 < n
  hm : n ≤ m
  limit : ℝ
  rate : ℝ
  hr : 0 < rate

namespace Geometry

variable (P : Geometry)

theorem space_pos : 0 < P.m := P.hn.trans_le P.hm

/-- The only partition functions at which we will require positivity
of the physical transfer. -/
def pair (N : ℕ) (β : ℝ) (s : ℕ) [NeZero s] : Pair :=
  letI : NeZero P.n := ⟨P.hn.ne'⟩
  letI : NeZero P.m := ⟨P.space_pos.ne'⟩
  { small := box N β (P.n*s) (P.m*s) (P.m*s) (P.m*s)
    big := box N β (2*(P.n*s)) (P.m*s) (P.m*s) (P.m*s)
    s := box_pos _ _ _ _ _ _
    b := box_pos _ _ _ _ _ _ }

/-- This is a property of a shape and two numerical thresholds.
It makes no reference to any auxiliary law. -/
def Valid : Prop :=
  ∀ {N : ℕ} {β : ℝ} {s : ℕ} [NeZero s], ∀ hβ : 0 ≤ β,
    (P.pair N β s).excess ≤ P.limit →
    ∀ r : ℝ, 0 ≤ r → r*↑(P.n*s) ≤ P.rate →
    ∀ L : ℕ, [NeZero L] → 2*(P.n*s) ≤ L →
      Anchor N hβ L (Real.exp (-r))

/-- Both choices use aspect ratio two. The second requires even time. -/
def basic : Geometry := ⟨1,2,by decide,by decide,0.03,0.0158,by norm_num⟩

def even : Geometry := ⟨2,4,by decide,by decide,0.0445,0.00212,by norm_num⟩

def fast : Geometry := ⟨2,4,by decide,by decide,0.03,0.276,by norm_num⟩

theorem valid_basic : basic.Valid := by
  intro N β s _ hβ h r hr hrs L _ hL
  change Real.log (ratio N β (1*s) (2*s) (2*s) (2*s)) ≤ 0.03 at h
  simp only [one_mul] at h
  change r * ↑(1*s) ≤ 0.0158 at hrs
  change 2*(1*s) ≤ L at hL
  rw [one_mul] at hrs hL
  exact all_rate hβ h hr hrs hL

theorem valid_even : even.Valid := by
  intro N β s _ hβ h r hr hrs L _ hL
  change Real.log (ratio N β (2*s) (4*s) (4*s) (4*s)) ≤ 0.0445 at h
  simp only [show 4*s = 2*(2*s) by omega] at h
  exact even_large_rate hβ h hr hrs hL

theorem valid_fast : fast.Valid := by
  intro N β s _ hβ h r hr hrs L _ hL
  change Real.log (ratio N β (2*s) (4*s) (4*s) (4*s)) ≤ 0.03 at h
  simp only [show 4*s = 2*(2*s) by omega] at h
  exact even_fast_rate hβ h hr hrs hL

/-- The near cube with elementary dimensions n and n+1. -/
def adjacent (n : ℕ) [NeZero n] (x : ℝ) : Geometry :=
  ⟨n,n+1,NeZero.pos n,by omega,Real.log ((1+x)^2),0.0158,by norm_num⟩

theorem valid_adjacent {n : ℕ} [NeZero n] {x : ℝ}
    (hx : 0 ≤ x) (ha : NearRoute n x) : (adjacent n x).Valid := by
  intro N β s _ hβ h r hr hrs L _ hL
  change Real.log (ratio N β (n*s) ((n+1)*s) ((n+1)*s) ((n+1)*s)) ≤
    Real.log ((1+x)^2) at h
  have hf := (Real.log_le_log_iff (ratio_pos _ _ _ _ _ _) (by positivity)).mp h
  exact all_rate hβ (ha.close hβ hf) hr hrs hL

theorem valid_two : (adjacent 2 0.0049).Valid :=
  valid_adjacent (by norm_num) near2

theorem valid_three : (adjacent 3 0.00255).Valid :=
  valid_adjacent (by norm_num) near3

/-- A test on the given shape is sufficient for a compactness argument
even if its scale is different at every coupling. -/
theorem propagates {N : ℕ} {β : ℝ} {s : ℕ} [NeZero s] (hβ : 0 ≤ β)
    (hv : P.Valid) (h : (P.pair N β s).excess ≤ P.limit) : Propagates N hβ := by
  let r := P.rate / ↑(P.n*s)
  have hns : (0:ℝ) < ↑(P.n*s) := by exact_mod_cast Nat.mul_pos P.hn (NeZero.pos s)
  have hr := div_pos P.hr hns
  exact ⟨Real.exp (-r), (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr),
    2*(P.n*s), hv hβ h r hr.le (div_mul_cancel₀ _ hns.ne').le⟩

end Geometry

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge
