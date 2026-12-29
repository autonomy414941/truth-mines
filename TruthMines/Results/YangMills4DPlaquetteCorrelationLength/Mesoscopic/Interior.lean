module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.TileEntropyAndGaussianCoupling

/-!
# Sliding a plaquette window inside the coupled tile

One translation acts on the whole window. The Fourier entries and the joint
Wilson law are unchanged. Averaging a nonnegative cost over translations
uses each tile plaquette at most once for each fixed window plaquette.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N n : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {β C : ℝ} {b m : Fin 4 → ℕ}

/-- Placing the window at the torus origin. -/
def onTorus (L : Fin 4 → ℕ) (p : BoxPlaquette b) : Plaquette4D L :=
  ⟨(fun i => ((p.1.1 i : ℕ) : ZMod (L i)), p.1.2), p.2.1⟩

/-- Every window of side at most half the minimum tile size admits this
set of joint translations. -/
abbrev Shifts (n : ℕ) := Fin 4 → Fin (n / 2)

theorem shifts_card (hn : 4 ≤ n) :
    (n : ℝ) ^ 4 ≤ 81 * (Fintype.card (Shifts n) : ℝ) := by
  have hl : n ≤ 3 * (n / 2) := by omega
  have hr : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hl
  have h := pow_le_pow_left₀ (by positivity) hr 4
  simp only [Shifts, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [mul_pow] at h
  norm_num at h
  exact h

theorem fits (hb : ∀ i, 2 * b i ≤ n) (hm : ∀ i, n ≤ m i)
    (x : Shifts n) (y : BoxSite b) (i : Fin 4) :
    (x i : ℕ) + (y i : ℕ) < m i := by
  have := hb i
  have := hm i
  have := (x i).isLt
  have := (y i).isLt
  omega

theorem fits_step (hb : ∀ i, 2 * b i ≤ n) (hm : ∀ i, n ≤ m i)
    (x : Shifts n) (y : BoxSite b) {i : Fin 4} (h : (y i : ℕ) + 1 < b i) :
    (x i : ℕ) + (y i : ℕ) + 1 < m i := by
  have := hb i
  have := hm i
  have := (x i).isLt
  omega

/-- Translate every plaquette by x without changing its orientation. -/
def inside (hb : ∀ i, 2 * b i ≤ n) (hm : ∀ i, n ≤ m i)
    (x : Shifts n) (p : BoxPlaquette b) : BoxPlaquette m :=
  ⟨(fun i => ⟨(x i : ℕ) + (p.1.1 i : ℕ), fits hb hm x p.1.1 i⟩, p.1.2),
    p.2.1, fits_step hb hm x p.1.1 p.2.2.1, fits_step hb hm x p.1.1 p.2.2.2⟩

theorem sum_inside_le (hb : ∀ i, 2 * b i ≤ n) (hm : ∀ i, n ≤ m i)
    {f : BoxPlaquette m → ℝ} (hf : ∀ p, 0 ≤ f p) (p : BoxPlaquette b) :
    (∑ x, f (inside hb hm x p)) ≤ ∑ q, f q := by
  classical
  let e : Shifts n ↪ BoxPlaquette m := {
    toFun := fun x => inside hb hm x p
    inj' := by
      intro x y h
      ext i
      have he := congrArg (fun s : BoxPlaquette m => (s.1.1 i : ℕ)) h
      exact Nat.add_right_cancel he }
  change (∑ x, f (e x)) ≤ _
  rw [← Finset.sum_map (Finset.univ : Finset (Shifts n)) e f]
  exact Finset.sum_le_univ_sum_of_nonneg hf

theorem inside_maxwell (hb : ∀ i, 2 * b i ≤ n) (hm : ∀ i, n ≤ m i)
    (x : Shifts n) (p q : BoxPlaquette b) :
    infMaxwellEntry (inside hb hm x p) (inside hb hm x q) = infMaxwellEntry p q := by
  have hc (k : Fin 4 → ℝ) (s : BoxPlaquette b) :
      boxPlaqPhase k (inside hb hm x s) =
        (∑ i, k i * ((x i : ℕ) : ℝ)) + boxPlaqPhase k s := by
    simp only [boxPlaqPhase, inside, Nat.cast_add, mul_add, Finset.sum_add_distrib, add_assoc]
  apply integral_congr_ae
  filter_upwards with k
  unfold infMaxwellKernel
  rw [hc, hc, add_sub_add_left_eq_sub]
  rfl

private theorem inside_torus (T : WilsonTileCoupling N L n β C)
    (hb : ∀ i, 2 * b i ≤ n) (x : Shifts n) :
    ∃ a : Site4D L, ∀ p : BoxPlaquette b,
      (inTilePlaquetteEquiv T.hn T.hL
        ⟨T.idx, inside hb (tileSide_ge T.hn T.hL T.idx) x p⟩).1 =
        translatePlaquetteEquiv a (onTorus L p) := by
  refine ⟨fun i => ((((T.idx i : ℕ) * n + (x i : ℕ)) : ℕ) : ZMod (L i)), fun p => ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext i
  change ((((T.idx i : ℕ) * n + ((x i : ℕ) + (p.1.1 i : ℕ))) : ℕ) : ZMod (L i)) =
    ((p.1.1 i : ℕ) : ZMod (L i)) + ((((T.idx i : ℕ) * n + (x i : ℕ)) : ℕ) : ZMod (L i))
  rw [← add_assoc, Nat.cast_add, add_comm]

/-- The entire translated window under the coupled measure has the Wilson
joint distribution at the torus origin. -/
theorem inside_wilson (T : WilsonTileCoupling N L n β C)
    (hb : ∀ i, 2 * b i ≤ n) (x : Shifts n)
    {F : (BoxPlaquette b → ℝ) → ℝ} (hF : Continuous F) :
    (∫ ω, F (fun p => boxTilePlaqObs β _
        (inside hb (tileSide_ge T.hn T.hL T.idx) x p) (T.sample ω)) ∂T.P) =
      wilsonExpectation N L β (fun U => F (fun p => torusPlaqDefect β (onTorus L p) U)) := by
  let e := inside hb (tileSide_ge T.hn T.hL T.idx) x
  obtain ⟨a, ha⟩ := inside_torus T hb x
  have hj := T.joint (fun f => F (fun p => f (e p)))
    (hF.comp (continuous_pi fun p => continuous_apply (e p)))
  let G := fun U : GaugeConfig N L => F (fun p => torusPlaqDefect β (onTorus L p) U)
  have hc : Continuous G := hF.comp (continuous_pi fun p => continuous_torusPlaqDefect β _)
  refine hj.trans (Eq.trans ?_ (wilsonExpectation_translateConfig β a hc))
  apply congrArg (wilsonExpectation N L β)
  funext U
  apply congrArg F
  funext p
  dsimp only [e]
  rw [ha]
  unfold torusPlaqDefect
  rw [plaquetteHolonomy_translateConfig]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
