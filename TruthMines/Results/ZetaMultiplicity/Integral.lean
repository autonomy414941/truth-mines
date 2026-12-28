module

public import TruthMines.Results.ZetaMultiplicity.PoleFactor

/-!
# An entire integral for counting Dedekind zeta zeros

Taking two differences in the Tate integral makes its integrand integrable
on every vertical line. In a bounded range of real parts two fixed
integrable functions suffice to dominate it.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis Idele NumberField
open Filter Set MeasureTheory Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type*) [Field K] [NumberField K]

def zetaShift : Idele K := (Tate.exists_exp (1 : Hecke K) 1).choose

def centeredTest : Idele K → ℂ :=
  Tate.centered (thetaStar (1 : Hecke K).standard) (zetaShift K)

/-- The entire function given by the centered zeta integral. -/
def centeredZeta : ℂ → ℂ := Tate.zeta (centeredTest K) 1

theorem centered_analytic (s : ℂ) : AnalyticAt ℂ (centeredZeta K) s :=
  (1 : Hecke K).test_standard.zetaPair.center_analytic 1 (zetaShift K) s

theorem centered_eventually (s : ℂ) :
    centeredZeta K =ᶠ[𝓝[≠] s] poleFactor * completedZeta K := by
  refine mero_eq (x := 2) (fun z _ => (centered_analytic K z).meromorphicAt)
    ((show MeromorphicOn poleFactor univ from
      fun z _ => (poleFactor_analytic z).meromorphicAt).mul (Z_nf _ _).meromorphicOn) ?_ s
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num)))] with t ht
  have he : Tate.denom (1 : Hecke K) (zetaShift K) = poleFactor :=
    denom_eq (Tate.exists_exp (1 : Hecke K) 1).choose_spec.1
  let p := (1 : Hecke K).test_standard.zetaPair
  rw [Pi.mul_apply, ← he]
  exact (p.left.zeta_centered 1 (zetaShift K) ht).trans (congrArg (_ * ·) (p.completed_eq 1 ht).symm)

theorem completed_analytic {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    AnalyticAt ℂ (completedZeta K) s :=
  (1 : Hecke K).test_standard.Z_analytic 1 s fun _ => ⟨h₀, h₁⟩

theorem centered_eq {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    centeredZeta K s = poleFactor s * completedZeta K s :=
  mero_eval (centered_analytic K s).meromorphicNFAt
    ((poleFactor_analytic s).mul (completed_analytic K h₀ h₁)).meromorphicNFAt
    (centered_eventually K s)

private lemma twist_integrable (s : ℂ) :
    Integrable (Tate.twist (centeredTest K) 1 s) (classSlice K) := by
  let p := (1 : Hecke K).test_standard.zetaPair
  obtain ⟨_, _, hp⟩ := p.pair
  exact (hp.centered _).center_integrable 1 (p.left.centered _) (p.right.centered _) _

theorem inner_bound :
    ∃ c : ℝ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖centeredZeta K s‖ ≤ c := by
  have h := (twist_integrable K 2).norm.add (twist_integrable K (-1)).norm
  refine ⟨_, fun s hl hu => norm_integral_le_of_norm_le h (.of_forall fun t => ?_)⟩
  simp only [Tate.twist, Pi.add_apply, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re,
    Complex.one_re, ← mul_add]
  have ht := moduleCharacter_pos t
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 1 (moduleCharacter t) with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hu) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge ht h hl)

end TruthMines.ZetaMultiplicity
