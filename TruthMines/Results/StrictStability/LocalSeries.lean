module

public import TruthMines.Results.StrictStability.JetLog
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Tactic.LinearCombination

/-! The diagonal and the finite projective recursion. The coordinate
includes the sign of the first letter. The boundary condition is zero. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Filter Asymptotics Topology

theorem sqrt_squared (z : ℂ) : z.sqrt ^ 2 = z := by
  exact Complex.cpow_ofNat_inv_pow z 2

def admissible (K : ℤ) := K = 1 ∨ K = 2 ∨ K = 3

def baseX (K : ℤ) (u : ℂ) := 1 + 2 * (2-K : ℂ) * (1-K) * u^2

def squareP (K : ℤ) (u : ℂ) : ℂ :=
  (baseX K u + Complex.sqrt (baseX K u ^ 2 - 4 * (2-K : ℂ)^2 * u^2)) / 2

theorem squareP_eq (K : ℤ) (u : ℂ) :
    squareP K u ^ 2 + (2-K : ℂ)^2 * u^2 = baseX K u * squareP K u := by
  unfold squareP
  linear_combination sqrt_squared (baseX K u ^ 2 - 4 * (2-K : ℂ)^2 * u^2) / 4

theorem baseX_lim (K : ℤ) : Tendsto (baseX K) (𝓝 0) (𝓝 1) := by
  have hc : ContinuousAt (baseX K) 0 := by unfold baseX; fun_prop
  simpa [show baseX K 0 = 1 by simp [baseX]] using hc.tendsto

theorem squareP_lim (K : ℤ) : Tendsto (squareP K) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (squareP K) 0 := by
    unfold squareP
    refine ContinuousAt.div_const (ContinuousAt.add ?_ ?_) _
    · unfold baseX; fun_prop
    · refine ContinuousAt.comp (g := Complex.sqrt) (f := fun u : ℂ => baseX K u ^ 2 - 4 * (2-K : ℂ)^2 * u^2) (x := 0) ?_ ?_
      · exact Complex.continuousAt_sqrt (Or.inl (by simp [baseX]))
      · unfold baseX; fun_prop
  simpa [show squareP K 0 = 1 by norm_num [squareP,baseX]] using h.tendsto

private def xJet (K : ℤ) := Jet.add (Jet.const 1) (Jet.const (2*(2-K)*(1-K))).shift.shift
private def eJet (K : ℤ) := (Jet.const ((2-K)^2)).shift.shift

private theorem diag_relation (K : ℤ) :
    Jet.add (Jet.mul (Jet.diag K) (Jet.diag K)) (eJet K) =
      Jet.mul (xJet K) (Jet.diag K) := by
  simp only [xJet,eJet,Jet.shift,Jet.const,Jet.diag,Jet.add,Jet.mul]
  congr 1 <;> ring

theorem squareP_fits (K : ℤ) : Fits (squareP K) (Jet.diag K) := by
  have he : Fits (fun u : ℂ => (2-K : ℂ)^2 * u^2) (eJet K) := by
    have hh := (Fits.const ((2-K)^2)).shift.shift
    convert hh using 1 <;> try rfl
    funext u
    push_cast
    ring
  have hx : Fits (baseX K) (xJet K) := by
    have hh := (Fits.const 1).add (Fits.const (2*(2-K)*(1-K))).shift.shift
    convert hh using 1 <;> try rfl
    funext u
    unfold baseX
    push_cast
    ring
  let d := Jet.diag K
  have hd : Fits d.ev d := by
    refine IsBigO.of_bound 0 (Eventually.of_forall fun u => ?_)
    simp
  have h₀ : Tendsto d.ev (𝓝 0) (𝓝 1) := by simpa [d,Jet.diag] using hd.lim
  have hh := (hd.mul hd).add he
  rw [show (d.mul d).add (eJet K) = (xJet K).mul d from diag_relation K] at hh
  have ht : Tendsto (fun u => squareP K u + d.ev u - baseX K u) (𝓝 0) (𝓝 1) := by
    simpa using ((squareP_lim K).add h₀).sub (baseX_lim K)
  apply Fits.cancel ht
  refine (IsBigO.sub (hx.mul hd) hh).congr' (Eventually.of_forall fun u => ?_) EventuallyEq.rfl
  change baseX K u * d.ev u - _ - (d.ev u * d.ev u + _ - _) =
    (squareP K u + d.ev u - baseX K u) * (squareP K u - d.ev u)
  linear_combination -squareP_eq K u

def denom (K : ℤ) (u : ℂ) (a : Bool) (x : ℂ) :=
  squareP K u - K * (spin a : ℂ) * (u * x)

def turn (K : ℤ) (u : ℂ) (a : Bool) (x : ℂ) :=
  (spin a : ℂ) + 2 * (u * x) / denom K u a x

def slopeR (K : ℤ) (u : ℂ) : Word → ℂ
  | [] => 0
  | a::w => turn K u a (slopeR K u w)

def localLog (K : ℤ) (u : ℂ) (a : Bool) (w : Word) :=
  2 * Complex.log (denom K u a (slopeR K u w)) - Complex.log (squareP K u)

theorem denom_fits (K : ℤ) (a : Bool) {f : ℂ → ℂ} {p : Jet} (h : Fits f p) :
    Fits (fun u => denom K u a (f u)) (Jet.den K a p) := by
  simpa only [denom,Jet.den,Int.cast_mul,Int.cast_neg,neg_mul,sub_eq_add_neg] using
    (squareP_fits K).add (Fits.scale (-K * spin a) h.shift)

theorem den_zero (K : ℤ) (a : Bool) (p : Jet) : (Jet.den K a p).a0 = 1 := by
  simp [Jet.den,Jet.scale,Jet.shift,Jet.add,Jet.diag]

theorem slope_fits (K : ℤ) (w : Word) :
    Fits (fun u => slopeR K u w) (Jet.ratio K w) := by
  induction w with
  | nil => simpa [slopeR,Jet.ratio] using Fits.const 0
  | cons a w ih =>
    have h := (Fits.scale 2 ih.shift).quot (denom_fits K a ih) (den_zero _ _ _)
    simpa only [slopeR,turn,Jet.ratio,Int.cast_ofNat] using (Fits.const (spin a)).add h

theorem localLog_fits (K : ℤ) (a : Bool) (w : Word) :
    Fits (fun u => 840 * localLog K u a w) (Jet.localJet K a w) := by
  have h := (denom_fits K a (slope_fits K w)).lg (den_zero _ _ _)
  have he := ((squareP_fits K).lg rfl).add (Fits.scale (-2) h)
  convert he using 1 <;> try rfl
  funext u
  unfold localLog
  push_cast
  ring

end TruthMines.Results.StrictStability
