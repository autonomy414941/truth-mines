module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.SlidingCost

/-!
# One coupling for a whole observation window

An arbitrary finite list can include different orientations and repeated
plaquettes. All observables come from the same Wilson field. The exact
Maxwell Gram matrix is imposed jointly over the list.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core

variable {N : ℕ} {L b : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {β : ℝ} {ι : Type}

/-- The scaled energies with the box anchored at the origin of a torus. -/
def windowEnergy (β : ℝ) (p : ι → BoxPlaquette b) (U : GaugeConfig N L) (i : ι) : ℝ :=
  torusPlaqDefect β (onTorus L (p i)) U

omit [∀ ν, NeZero (L ν)] in
theorem continuous_windowEnergy (β : ℝ) (p : ι → BoxPlaquette b) :
    Continuous (windowEnergy (L := L) (N := N) β p) :=
  continuous_pi fun _ => continuous_torusPlaqDefect _ _

/-- Energy of a scaled matrix in a local frame. -/
def energy (U : Matrix (Fin N) (Fin N) ℂ) : ℝ := 1 / (2 * (N : ℝ)) * hsNormSq U

/-- A joint realization of the two curvature fields. The actual field is
represented by matrices in the frame chosen in the tile. The marginal law
asserted here concerns only gauge-invariant plaquette energies. -/
structure Window (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β : ℝ)
    (p : ι → BoxPlaquette b) where
  Ω : Type
  κ : Type
  [fin : Fintype κ]
  [meas : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  Z : Ω → κ × Fin (N ^ 2 - 1) → ℝ
  mp : MeasurePreserving Z P (stdNormalPi _)
  u : ι → Ω → Matrix (Fin N) (Fin N) ℂ
  u_meas : ∀ i j k, Measurable (fun ω => u i ω j k)
  u_bound : ∀ i ω, hsNormSq (u i ω) ≤ 4 * N * β
  v : ι → κ → ℝ
  gram : ∀ i j, ∑ k, v i k * v j k = infMaxwellEntry (p i) (p j)
  law : ∀ F : (ι → ℝ) → ℝ, Continuous F →
    (∫ ω, F (fun i => energy (u i ω)) ∂P) = wilsonExpectation N L β (fun U => F (windowEnergy β p U))

attribute [instance] Window.fin Window.meas Window.prob

variable {p : ι → BoxPlaquette b}

def Window.cost (W : Window N L β p) (i : ι) :=
  matrixError W.P W.Z (suLinearPlaquetteMap N) (W.u i) (W.v i)

theorem Window.cost_nonneg (W : Window N L β p) (i : ι) : 0 ≤ W.cost i :=
  matrixError_nonneg

theorem Window.row_norm (W : Window N L β p) (i : ι) : ∑ k, (W.v i k) ^ 2 ≤ 1 := by
  simp_rw [sq, W.gram, maxwell_entry_diag]
  norm_num

/-- Side parameter of the entropy tiles. -/
def tileScale (β : ℝ) : ℕ := ⌊β ^ ((1 : ℝ) / 24)⌋₊

/-- Uniform over the torus, the window, the list of plaquettes and its
length. No parity hypothesis is needed for this coupling. -/
theorem joint_curvature (hN : 2 ≤ N) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ β : ℝ in atTop,
      Real.exp 1 < β ∧ 4 ≤ tileScale β ∧ 2 * R * rate β ≤ 1 ∧
      ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)], (∀ i, 8 * tileScale β + 8 ≤ L i) →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
      ∀ {ι : Type} [Fintype ι] (p : ι → BoxPlaquette b),
        ∃ W : Window N L β p, (∑ i, W.cost i) ≤
          (Fintype.card ι : ℝ) * (1 / β ^ ((1 : ℝ) / 48) * (R * rate β)) := by
  obtain ⟨β₀, C, hβ₀, hC, hT⟩ := exists_wilsonTileCoupling hN
  let A : ℝ := 2 * C + 34 * ((N ^ 2 - 1 : ℕ) : ℝ)
  have hA : 0 < A := by unfold A; positivity
  let R := 162 * A + 1
  have hR : 1 ≤ R := by unfold R; linarith only [hA]
  have hs : Tendsto (fun β => 2 * R * rate β) atTop (𝓝 0) := by
    simpa using rate_tendsto.const_mul (2 * R)
  refine ⟨R, hR, ?_⟩
  filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop ((4 : ℝ) ^ (24 : ℕ)),
      hs.eventually (Iic_mem_nhds zero_lt_one)] with β hβ h4 hsmall
  have he := hβ₀.trans_le hβ
  have hβp := (Real.exp_pos 1).trans he
  have hn4 : 4 ≤ tileScale β := by
    apply Nat.le_floor
    have h := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ 1 / 24 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h ⊢
    exact h
  refine ⟨he, hn4, hsmall, ?_⟩
  intro L inst hL b hb ι instι p
  obtain ⟨hn, hl, _, _, ⟨T⟩⟩ := hT hβ L hL
  have hN1 : 1 ≤ N := by omega
  obtain ⟨V, hV, hsum⟩ := coupled_maxwell T hN1 he
  have hm := tileSide_ge T.hn T.hL T.idx
  obtain ⟨x, hx⟩ := exists_low_cost p hb hm hn hl he hA.le (curvatureCost_nonneg T V) hsum
  let e := fun i => inside hb hm x (p i)
  obtain ⟨hu, hbound, hobs⟩ := boxPlaqScaledMat_control hN1 hβp T.sample_meas
  let W : Window N L β p := {
    Ω := T.Ω
    κ := Fin (Fintype.card (BoxNonTreeLink (tileSide L _ T.idx)))
    P := T.P
    Z := T.normal
    mp := T.normal_mp
    u := fun i ω => boxPlaqScaledMat β _ (T.sample ω) (e i)
    u_meas := fun i => hu (e i)
    u_bound := fun i => hbound (e i)
    v := fun i => V (e i)
    gram := fun i j => (hV (e i) (e j)).trans (inside_maxwell hb hm x _ _)
    law := by
      intro F hF
      have hf : Continuous (fun y : BoxPlaquette b → ℝ => F (fun i => y (p i))) :=
        hF.comp (continuous_pi fun i => continuous_apply (p i))
      simp only [energy]
      simp_rw [← hobs]
      exact inside_wilson T hb x hf }
  refine ⟨W, hx.trans ?_⟩
  have hr := rate_positive he
  unfold R
  gcongr
  linarith

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
