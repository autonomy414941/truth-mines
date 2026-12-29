module

public import TruthMines.Results.WeylBlackLens.AxisTest
public import TruthMines.Results.WeylBlackLens.ScaleBalance
public import TruthMines.Results.WeylBlackLens.ScaleMoments
public import TruthMines.Results.WeylBlackLens.Signs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace signs in arbitrary mass units
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace MassScale

variable (s : MassScale)

def multiplicityScale (h a : ℝ) :=
  if a = 0 ∧ h = 0 then s.μ^2 else s.μ

theorem multiplicity_pos (h a : ℝ) : 0 < s.multiplicityScale h a := by
  unfold multiplicityScale
  split
  · exact sq_pos_of_pos s.positive
  · exact s.positive

theorem weight_change (h a x : ℝ) :
    weight (s.down h) (s.down a) x = weight h a (s.up x) / s.multiplicityScale h a := by
  unfold weight multiplicityScale
  simp only [s.down_zero_iff]
  by_cases ha : a = 0
  · by_cases hh : h = 0
    · simp only [ha,hh,ite_true,and_self,up]
      field_simp [s.positive.ne']
    · simp only [ha,hh,↓reduceIte,true_and,up]
      field_simp [s.positive.ne']
  · simp only [ha,false_and,sub_div,↓reduceIte]
    rw [show s.up x / s.μ = x from s.down_up x]
    rfl

theorem pole_sign {w : Weyl} {c : Line} {e : Rods} {d : End} (h : Exterior w c e)
    (hm : Tendsto (fun x => x*(spectral c e d x 0 0-1)) atTop (𝓝 (-s.μ)))
    {a : ℝ} (hi : a ∈ d.cuts e) :
    poleSign (s.down e.h) (s.down a) (s.profile (spectral c e d)) := by
  obtain ⟨z,hz,ht⟩ := h.signs s.positive hm hi (fun j => s.factor j * s.factor j)
    (fun j => mul_pos (s.factor_pos j) (s.factor_pos j))
  refine ⟨z / s.multiplicityScale e.h a,div_pos hz (s.multiplicity_pos _ _),?_⟩
  apply ((ht.comp (s.near a)).div_const (s.multiplicityScale e.h a)).congr
  intro x
  change weight e.h a (s.up x) * _ / _ = weight (s.down e.h) (s.down a) x * _
  rw [s.weight_change,div_mul_eq_mul_div]
  rfl

end MassScale

/-! ## Rescaling the full divisor, including the double pole at a puncture -/

namespace MassScale

variable (s : MassScale)

open Polynomial

theorem divisor (S : Finset ℝ) (x : ℝ) :
    ∏ i ∈ s.sites S, (x-i) = (∏ i ∈ S, (s.up x-i))/s.μ^S.card := by
  rw [sites,Finset.prod_map]
  have he (i : ℝ) : x - s.coordinate i = (s.up x-i)/s.μ := by
    rw [sub_div,show s.up x / s.μ = x from s.down_up x]
    rfl
  simp_rw [he,Finset.prod_div_distrib,Finset.prod_const]

theorem recover {S : Finset ℝ} {x : ℝ} (hx : x ∉ s.sites S) : s.up x ∉ S :=
  fun hi => hx (by simpa using! s.mem_sites.mpr hi)

theorem clears {S : Finset ℝ} {h : ℝ} {f : ℝ → ℝ} (hc : Clears S h f) (a : ℝ) :
    Clears (s.sites S) (s.down h) (fun x => a * f (s.up x)) := by
  obtain ⟨P,hP⟩ := hc
  refine ⟨C (a/s.μ^S.card / (if h = 0 then s.μ else 1)) * P.comp (C s.μ * X),?_⟩
  intro x hx
  rw [s.divisor,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,
    ← show s.up x = s.μ*x from rfl,← hP _ (s.recover hx)]
  simp only [s.down_zero_iff]
  split_ifs
  · unfold up
    field_simp [s.positive.ne']
  · ring

theorem profile_clears {S : Finset ℝ} {h : ℝ} {F : ℝ → Mat}
    (hc : ∀ i j, Clears S h (fun x => F x i j)) (i j : Fin 3) :
    Clears (s.sites S) (s.down h) (fun x => s.profile F x i j) :=
  s.clears (hc i j) (s.factor i * s.factor j)

end MassScale

/-! ## The mass-normalized spectral data at both axial ends -/

namespace MassScale

variable (s : MassScale)

open Exterior

variable {w : Weyl} {c : Line} {e : Rods}

theorem mass_limit (h : Exterior w c e) (hm : s.μ = massCoeff c e) (d : End) :
    Tendsto (fun x => x*(spectral c e d x 0 0-1)) atTop (𝓝 (-s.μ)) := by
  rw [hm]
  exact h.mass d

theorem data (h : Exterior w c e) (hm : s.μ = massCoeff c e) (d : End) :
    EndData (s.side (d.chain e)) (s.down e.h) (s.side (d.other.chain e))
      (s.profile (spectral c e d)) (s.profile (spectral c e d.other))
      (spin c e d/s.r^3) (signedSpin c e d/s.r^3) (c.angles d).first := by
  have ha := h.axes d
  have ht := s.mass_limit h hm d
  constructor
  · exact s.mem_sites.mpr ha.last
  · exact s.mem_sites.mpr ha.endpt
  · intro i
    induction i using s.all_down with
    | h i =>
      intro hi
      have hi' := ha.bounds _ (s.mem_sites.mp hi)
      exact ⟨s.down_le.mpr hi'.1,s.down_le.mpr hi'.2⟩
  · intro i
    induction i using s.all_down with
    | h i =>
      intro hi
      simp only [side,up_down]
      exact (ha.corner _ (s.erased.mp hi)).positive
  · rw [s.poles]
    exact fun _ hx => s.symmetric (h.symmetric d (s.recover hx))
  · rw [s.poles]
    exact s.profile_clears (h.rational d)
  · rw [s.poles]
    intro i
    induction i using s.all_down with
    | h i => exact fun hi => s.pole_sign h ht (s.mem_sites.mp hi)
  · exact s.infinity (h.infinity d)
  · exact s.mass ht
  · exact s.spin_free (h.spin_free d)
  · exact s.spin_axis (h.spin_axis d)
  · exact s.axis (h.axis d)
  · intro i
    induction i using s.all_down with
    | h i =>
      intro hi
      simp only [side,up_down]
      exact s.clock (h.lapse (d := d) (s.erased.mp hi))
  · intro hu
    simp only [side,up_down]
    apply s.time
    simpa using! h.bounded_test (d := d) (s.down_lt.mp hu) (P := ⟨-1,0,(d.chain e).p⟩)
      (Q := ⟨-1,0,(d.chain e).p⟩) (by simp) (by simp)
  · intro hu
    apply s.mixed
    simpa using! h.bounded_test (d := d) (s.down_lt.mp hu) (P := ⟨-1,0,(d.chain e).p⟩)
      (Q := ⟨0,-1,(d.chain e).f⟩) (by simp) (by simp)
  · intro hu
    apply s.angle
    simpa using! h.bounded_test (d := d) (s.down_lt.mp hu) (P := ⟨0,-1,(d.chain e).f⟩)
      (Q := ⟨0,-1,(d.chain e).f⟩) (by simp) (by simp)
  · intro hu
    simp only [side,up_down]
    exact s.period (h.period (d := d) (s.down_lt.mp hu))

end MassScale

end

end TruthMines.Results.WeylBlackLens
