module

public import TruthMines.Results.SprungChromaticConjectures.Statement.EllipticCurveAndHasse
public import TruthMines.Results.SprungChromaticConjectures.Statement.SprungLogarithmAndInterpolation
public import TruthMines.Results.SprungChromaticConjectures.Statement.ReciprocalQueueAndInterpolant
public import TruthMines.Results.SprungChromaticConjectures.Statement.CuspFormNonvanishing
public import TruthMines.Results.SprungChromaticConjectures.Statement.CuspFormSignedExistence
public import TruthMines.Results.SprungChromaticConjectures.Statement.EllipticModularLFunctionBridge

@[expose] public section

set_option autoImplicit false

noncomputable section

open PowerSeries Matrix WeierstrassCurve TruthMines.SprungChromaticConjectures

namespace TruthMines.Results.SprungChromaticConjectures.Claim

/-- **Headline Theorem (Period-Free Chromatic Signed `p`-Adic `L`-Pair Construction, Two-Way `↔`
Rigid-Analytic `Log_{α,β}` Equivalence, Simultaneous Nonvanishing, and `ℂ_[p]`-Linear Independence
for Modular Rational Elliptic Curves — Analytic Resolution of Sprung 2012, Conjecture 6.15 at
Nonzero Trace)**:
for every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) with good
supersingular reduction at prime `p` and `apTrace W p ≠ 0`, every level `N` (`[NeZero N]`,
`¬ p ∣ N`), every Fricke sign `w ∈ {1, -1}`, every weight-2 cusp form
`f : CuspForm (CongruenceSubgroup.Gamma0 N) 2` satisfying `f(-1 / (N z)) = -w N z^2 f(z)` and
`∀ j ≠ 0, coeff j (qExpansion 1 f) = (W.LFunction j : ℂ)` (intended for the weight-2 newform of
conductor `N_W` associated to `W` by Wiles/BCDT), and every tame character
`η : TameDelta p →* ℤ_[p]ˣ`:
1. Supporting setup facts: `Nonempty (ℂ →+* ℂ_[p])`, `(p, apTrace W p) ∈ {(2, ±2), (3, ±3)}`,
   and every element of `TameDelta p` is `1` or `-1`;
2. For every field embedding `ι : ℂ →+* ℂ_[p]`, there exists a unique bounded signed pair
   `V : ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧` interpolating `WeierstrassSigned.symbols W N w η` (matching
   Sprung's period-normalized pair `(L_p^\sharp, L_p^\flat)` up to the single classical nonzero
   Manin–Shimura period scalar `ι(η(-1) Ω_W^{η(-1)})⁻¹`), and for all distinct Frobenius roots
   `α, β ∈ ℂ_[p]` (`α + β = apTrace W p`, `α * β = p`, `α ≠ β`), `CuspSigned.Interpolation` is
   equivalent (`↔`) to Sprung's rigid-analytic `sprungLogMatrix` evaluation formula at all
   primitive `p^{m+1}`-th roots of unity;
3. Main analytic conclusions: both `V.1 ≠ 0` and `V.2 ≠ 0` (Sprung 2012, Conjecture 6.15), and
   `V.1`, `V.2` are `ℂ_[p]`-linearly independent (`C c₁ * V.1 + C c₂ * V.2 ≠ 0` for all
   `(c₁, c₂) ≠ (0, 0)`). -/
def headline_elliptic_sprung_6_15 : Prop :=
  ∀ {W : WeierstrassCurve ℚ} [W.IsElliptic] {p N : ℕ} [Fact p.Prime] [NeZero N]
    (hss : HasGoodSupersingularReductionAt W p) (_hne : apTrace W p ≠ 0) (_hN : ¬ p ∣ N)
    {w : ℂ} (_hw : FrickeInterpolation.Sign w)
    {f : FrickeForms.S2 N} (_hf : FrickeForms.Fricke f w)
    (_hm : ∀ j : ℕ, j ≠ 0 → PowerSeries.coeff j (UpperHalfPlane.qExpansion 1 f) = (W.LFunction j : ℂ))
    (η : TameDelta p →* ℤ_[p]ˣ),
    Nonempty (ℂ →+* ℂ_[p]) ∧
    ((p = 2 ∧ (apTrace W p = 2 ∨ apTrace W p = -2)) ∨
      (p = 3 ∧ (apTrace W p = 3 ∨ apTrace W p = -3))) ∧
    (∀ u : TameDelta p, u = 1 ∨ u = -1) ∧
    ∀ ι : ℂ →+* ℂ_[p],
      ∃ V : CuspSigned.SeriesPair p,
        CuspSigned.Interpolation (WeierstrassSigned.symbols W N w η) ι (apTrace W p) V ∧
        (∀ U, CuspSigned.Interpolation (WeierstrassSigned.symbols W N w η) ι (apTrace W p) U →
          U = V) ∧
        (∀ (α β : ℂ_[p]), α + β = (apTrace W p : ℂ_[p]) → α * β = (p : ℂ_[p]) → α ≠ β →
          (CuspSigned.Interpolation (WeierstrassSigned.symbols W N w η) ι (apTrace W p) V ↔
            ∃ hB : CuspSigned.Bounded V,
              ∀ (m : ℕ) (v : ZMod (p ^ (m + 1))) (hv : IsUnit v),
                let hs := SignedReciprocity.root_small
                  (((FrickeInterpolation.root_char v hv).map_of_injective ι.injective).pow_eq_one)
                ![evalDiscHom hs (boundedFirstToDisc hB),
                    evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
                    (sprungLogMatrix ℂ_[p] p (apTrace W p) (Fact.out : p.Prime)
                      (padicComplex_norm_p p) hss.2 α β).map (evalDiscHom hs) =
                  ![(α⁻¹) ^ (m + 1 + sprungCExp p) *
                      ι (FrickeInterpolation.dft (WeierstrassSigned.symbols W N w η (m + 1)) v),
                    (β⁻¹) ^ (m + 1 + sprungCExp p) *
                      ι (FrickeInterpolation.dft (WeierstrassSigned.symbols W N w η (m + 1)) v)])) ∧
        V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
        ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) → C c₁ * V.1 + C c₂ * V.2 ≠ 0

end TruthMines.Results.SprungChromaticConjectures.Claim
end
