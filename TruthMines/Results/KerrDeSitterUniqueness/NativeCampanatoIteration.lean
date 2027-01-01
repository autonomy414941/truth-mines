/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # The small-scale monotone decay iteration

Ambrosio's 2009–10 PDE lectures, Lemma 9.2, equations (9.6)–(9.12).
The auxiliary exponent is strictly between β and α, as in the
proof of the source (the interval in its statement is reversed).
The conclusion has the smaller power on the actual radius. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
namespace TruthMines.Results.KerrDeSitterUniqueness.Campanato

private theorem pow_rpow_comm {t:ℝ}(ht:0≤t)(n:ℕ)(β:ℝ):
    (t^n)^β=(t^β)^n:=by
  rw [←Real.rpow_natCast,←Real.rpow_mul ht,mul_comm,Real.rpow_mul ht,Real.rpow_natCast]

/-- Quantitative small-perturbation iteration on the actual positive
radii. The constants depend only on A, α and β, not on f or the outer
radius. Nonnegativity of f on its domain is explicit. -/
theorem campanato_decay_iteration {A α β:ℝ}(hA:0≤A)(hβ:0<β)(hβα:β<α):
    ∃ε₀>0,∃C≥0,∀{R₀ B ε:ℝ},0<R₀→0≤B→0≤ε→ε≤ε₀→
      ∀f:ℝ→ℝ,MonotoneOn f (Ioc 0 R₀)→(∀r∈Ioc 0 R₀,0≤f r)→
      (∀ρ R:ℝ,0<ρ→ρ≤R→R≤R₀→
        f ρ≤A*((ρ/R)^α+ε)*f R+B*R^β)→
      ∀ρ R:ℝ,0<ρ→ρ≤R→R≤R₀→
        f ρ≤C*((ρ/R)^β*f R+B*ρ^β):=by
  let γ:ℝ:=(α+β)/2
  have hβγ:β<γ:=by dsimp [γ];linarith
  have hγα:γ<α:=by dsimp [γ];linarith
  let b:ℝ:=1/(2*(A+1))
  have hb:0<b:=by dsimp [b];positivity
  have hb1:b<1:=by dsimp [b];exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  let τ:=b^(1/(α-γ))
  have hτ:0<τ:=Real.rpow_pos_of_pos hb _
  have hτ1:τ<1:=Real.rpow_lt_one hb.le hb1 (by positivity)
  have hτpow:τ^(α-γ)=b:=by
    dsimp [τ]
    rw [←Real.rpow_mul hb.le,show 1/(α-γ)*(α-γ)=1 by field_simp [sub_ne_zero.mpr hγα.ne'],Real.rpow_one]
  let q:=τ^β
  let p:=τ^γ
  have hq:0<q:=Real.rpow_pos_of_pos hτ _
  have hp:0<p:=Real.rpow_pos_of_pos hτ _
  have hpq:p<q:=Real.rpow_lt_rpow_of_exponent_gt hτ hτ1 hβγ
  let C:=max (1/q) (1/(q*(q-p)))
  refine ⟨τ^α,Real.rpow_pos_of_pos hτ _,C,le_trans (by positivity:0≤1/q) (le_max_left _ _),?_⟩
  intro R₀ B ε hR₀ hB hε hε₀ f hf hf0 hdecay ρ R hρ hρR hRR
  have hR:0<R:=hρ.trans_le hρR
  have hAτ:A*(τ^α+ε)≤p:=by
    have ht:τ^α=τ^γ*b:=by rw [←hτpow,←Real.rpow_add hτ,show γ+(α-γ)=α by ring]
    calc
      _≤2*A*τ^α:=by nlinarith [mul_le_mul_of_nonneg_left hε₀ hA]
      _≤2*(A+1)*τ^α:=by nlinarith [Real.rpow_nonneg hτ.le α]
      _=p:=by rw [ht];dsimp [b,p];field_simp
  have hstep(s:ℝ)(hs:0<s)(hsR:s≤R₀):f (τ*s)≤p*f s+B*s^β:=by
    have hτs:τ*s≤s:=mul_le_of_le_one_left hs.le hτ1.le
    have J:=hdecay (τ*s) s (mul_pos hτ hs) hτs hsR
    rw [mul_div_cancel_right₀ _ hs.ne'] at J
    exact J.trans (add_le_add (mul_le_mul_of_nonneg_right hAτ (hf0 s ⟨hs,hsR⟩)) le_rfl)
  let W:=B*R^β/(q-p)
  have hW:0≤W:=by dsimp [W];positivity
  have hWE:(q-p)*W=B*R^β:=by dsimp [W];field_simp [sub_ne_zero.mpr hpq.ne']
  have hRad(n:ℕ):τ^n*R∈Ioc (0:ℝ) R₀:=
    ⟨mul_pos (pow_pos hτ _) hR,(mul_le_of_le_one_left hR.le (pow_le_one₀ hτ.le hτ1.le)).trans hRR⟩
  have hInd(n:ℕ):f (τ^n*R)≤q^n*(f R+W):=by
    induction n with
    | zero => simpa using le_add_of_nonneg_right hW (a:=f R)
    | succ n ih =>
      have hs:=hRad n
      have J:=hstep _ hs.1 hs.2
      rw [show τ*(τ^n*R)=τ^(n+1)*R by rw [pow_succ];ring,
        Real.mul_rpow (pow_nonneg hτ.le _) hR.le,pow_rpow_comm hτ.le] at J
      calc
        _≤p*(q^n*(f R+W))+B*(q^n*R^β):=
          J.trans (add_le_add (mul_le_mul_of_nonneg_left ih hp.le) le_rfl)
        _=q^n*(p*(f R+W)+B*R^β):=by ring
        _≤q^n*(q*(f R+W)):=by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
          nlinarith [hWE,mul_nonneg (sub_nonneg.mpr hpq.le) (hf0 R ⟨hR,hRR⟩)]
        _=_:=by rw [pow_succ];ring
  obtain ⟨n,hn₀,hn₁⟩:=exists_nat_pow_near_of_lt_one (div_pos hρ hR)
    ((div_le_one hR).2 hρR) hτ hτ1
  have hsmall:ρ≤τ^n*R:=(div_le_iff₀ hR).mp hn₁
  have hpow:q^(n+1)≤(ρ/R)^β:=by
    rw [←pow_rpow_comm hτ.le]
    exact Real.rpow_le_rpow (pow_nonneg hτ.le _) hn₀.le hβ.le
  have hqn:q^n≤(ρ/R)^β/q:=by
    rw [pow_succ] at hpow
    exact (le_div_iff₀ hq).2 hpow
  have hRRβ:(ρ/R)^β*R^β=ρ^β:=by
    rw [←Real.mul_rpow (div_nonneg hρ.le hR.le) hR.le,div_mul_cancel₀ _ hR.ne']
  have hfRn:=hf0 R ⟨hR,hRR⟩
  have HC₁:1/q≤C:=le_max_left _ _
  have HC₂:1/(q*(q-p))≤C:=le_max_right _ _
  calc
    f ρ≤f (τ^n*R):=hf ⟨hρ,hρR.trans hRR⟩ (hRad n) hsmall
    _≤q^n*(f R+W):=hInd n
    _≤((ρ/R)^β/q)*(f R+W):=mul_le_mul_of_nonneg_right hqn (add_nonneg hfRn hW)
    _=1/q*((ρ/R)^β*f R)+1/(q*(q-p))*(B*ρ^β):=by
      dsimp [W]
      rw [←hRRβ]
      field_simp [hq.ne',sub_ne_zero.mpr hpq.ne']
    _≤C*((ρ/R)^β*f R+B*ρ^β):=by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right HC₁ (mul_nonneg (Real.rpow_nonneg (div_nonneg hρ.le hR.le) _) hfRn))
        (mul_le_mul_of_nonneg_right HC₂ (mul_nonneg hB (Real.rpow_nonneg hρ.le _)))

end TruthMines.Results.KerrDeSitterUniqueness.Campanato
