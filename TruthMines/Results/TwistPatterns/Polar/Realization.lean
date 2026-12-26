module

public import TruthMines.Results.TwistPatterns.Polar.Correction
public import TruthMines.Results.TwistPatterns.Arch.Construction

/-! # Uniform realization of a signed displacement -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Polar

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch

/-- The same positive displacement constant works in both blocks,
for every subset of the real characters and every large weight. -/
structure Budget (c CH : ℝ) : Prop where
  nonneg : 0 ≤ CH
  pos : 0 < c
  upper : c ≤ 1 / 24
  trace : c * W ≤ 1 / 1000 / 8
  kernel : CH * c * W ≤ (1 / 8) * ((1 / 4 - 1 / 6) / 4) / 12

lemma budget_exists {CH : ℝ} (hCH : 0 ≤ CH) : ∃ c, Budget c CH := by
  have h := W_nonneg
  let c := 1 / (100000 * (CH + 1) * (W + 1))
  have hc : 0 < c := by unfold c; positivity
  have e : (CH + 1) * c * (W + 1) = 1 / 100000 := by
    unfold c
    field_simp
  have hn : 0 ≤ CH * c * W := by positivity
  have hn' : 0 ≤ CH * c := by positivity
  have hn'' : 0 ≤ c * W := by positivity
  exact ⟨c, hCH, hc, by linarith, by linarith, by linarith⟩

variable [DecidableEq Twist] {CH c B : ℝ} {n L : ℕ}
variable (K : Kernel charsP (3 / 4 - 1 / 6) CH) (hc : Budget c CH)
variable (A : Step c) (S : Local (parameters B)) (hn : 8 ≤ n) (hL : Sufficient B CH L)

def system : Data Twist where
  P := parameters B
  X := charsP
  Γ := data B hn hL.toLarge
  CH := CH
  CH_nonneg := hc.nonneg
  K := K
  S := S
  u := U A
  u_le p := (U_le A hc.pos.le hc.upper p).trans
    (mul_le_mul_of_nonneg_right hc.trace (τ_nonneg p))
  Lin := reg K A
  lin_conj i _ hz := reg_conj K A hc.upper i hz
  lin_diff i := reg_diff K A hc.nonneg hc.pos.le hc.upper i
  lin_le i _ hz := (reg_le K A hc.nonneg hc.upper i hz).trans
    (mul_le_mul_of_nonneg_right hc.kernel (zero_le_one.trans (size_one _ _)))

lemma system_small : (system K hc A S hn hL).Small := by
  apply small_of
  · intro i t
    exact hL.size.trans (ℓ_lower hL.weight i t)
  · exact hL.small

def ratio (a : ℝ) (s : ℂ) := (s - 1 / 2 - a) / (s - 1 / 2)

/-- The auxiliary entire function has only simple critical zeros. Its
Euler product identity includes the signed displacement as an explicit
factor on the auxiliary completion, with no analytic continuation of
the unregularized logarithm assumed. -/
structure Realized (hn : 8 ≤ n) (hL : Large L) (A : Step c) (S : Local (parameters B)) where
  t : Nat.Primes → ℝ
  F : Sol (data B hn hL)
  small : ∀ p, |t p| ≤ 1 / 1000
  decay : ∀ p, |t p| ≤ τ p
  product : ∀ i : Twist, ∀ s : ℂ, 2 / 3 < s.re → ∃ w : ℂ,
    HasProd (fun p : Nat.Primes => Lfac S p (t p) (i.χ p * (p : ℂ) ^ (-s))) w ∧
    G n L i s * w = F.Lam i s * ratio (A.a i) s

include K hc in
theorem realize : Nonempty (Realized hn hL.toLarge A S) := by
  let D := system K hc A S hn hL
  have hs : D.Small := system_small K hc A S hn hL
  obtain ⟨Dp, Dm, hb, h₁, h₂⟩ := D.fixed hs
  let F : D.Fix := ⟨Dp, Dm, hb, h₁, h₂⟩
  have had := D.trace_admissible hs hb
  refine ⟨⟨D.trace Dp Dm, F.toSol hs, fun p => (had p).2, fun p => (had p).1, ?_⟩⟩
  intro i s h
  have hr : 1 / 2 + D.P.θ < s.re := by
    change 1 / 2 + 1 / 6 < s.re
    linarith
  refine ⟨_, D.euler_hasProd had i hr, ?_⟩
  let z := s - 1 / 2
  have hz : 1 / 6 < z.re := by simp [z]; linarith
  have hlog : D.LogF (D.trace Dp Dm) i s =
      F.D i z + D.Γ.Cc F.D D.P.θ i z + (raw A i z - reg K A i z) := by
    have he := F.logF_eq hs i (z := z) hz
    rw [show 1 / 2 + z = s by unfold z; ring] at he
    exact he
  rw [hlog, Complex.exp_add, exp_raw_sub A K hc.nonneg hc.pos.le hc.upper i hz, ← mul_assoc]
  exact congrArg (fun w => w * ratio (A.a i) s) ((F.toSol hs).Lam_euler i hr).symm

end TruthMines.Results.TwistPatterns.Polar
