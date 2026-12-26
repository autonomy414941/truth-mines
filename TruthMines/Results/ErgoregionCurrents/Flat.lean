module

public import TruthMines.Results.ErgoregionCurrents.Symbol

/-! Translation invariance on every curvature line follows from
nonnegativity and cancellation of the quadratic coefficient. -/
@[expose] public noncomputable section
open Filter Finset
open scoped Topology
namespace TruthMines.Results.ErgoregionCurrents

variable {J : Current} {F : Two} {C D : Four} {Y Z : Five} {s : ℝ}

private def quad (J : Current) (s : ℝ) (F : Two) (D : Four) : ℝ :=
  ∑ a, (fderiv ℝ J.A (value s, F) (0, s • D a 4)) D a

private theorem line (J : Current) (s : ℝ) (F : Two)
    (C D : Four) (Y Z : Five) (r : ℝ) :
    J.div s F (C + r • D) (Y + r • Z) = J.div s F C Y +
      r * (J.div s F (C + D) (Y + Z) - J.div s F C Y) +
      (r^2 - r) * quad J s F D := by
  have er (a : I) : rate s F (C + r • D) a =
      rate s F C a + r • ((0, s • D a 4) : Data) := by
    simp only [rate, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm s r,
      Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  have e (a : I) : rate s F (C + D) a =
      rate s F C a + ((0, s • D a 4) : Data) := by
    simp only [rate, Pi.add_apply, smul_add, Prod.mk_add_mk, add_zero]
  unfold Current.div quad
  dsimp only
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [er, e]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem blind (hp : J.nonnegative s F) (hc : Jet s F C Y)
    (hd : Jet s F D Z) (hq : quad J s F D = 0) (r : ℝ) :
    J.div s F (C + r • D) (Y + r • Z) = J.div s F C Y := by
  have hz : J.div s F (C + D) (Y + Z) - J.div s F C Y = 0 := by
    apply slope_zero (a := J.div s F C Y)
    intro t
    have hv := hp _ _ (hc.add (hd.smul t))
    rwa [line, hq, mul_zero, add_zero] at hv
  rw [line, hq, hz, mul_zero, mul_zero, add_zero, add_zero]

private theorem translate (hs : s ≠ 0) (hf : skew F) (hJ : J.regular s F)
    (h : ∀ᶠ G in 𝓝 F, skew G → J.nonnegative s G) (hd : Weyl D) :
    ∃ Z, Jet s F D Z ∧ ∀ C Y, Jet s F C Y → ∀ r : ℝ,
      J.div s F (C + r • D) (Y + r • Z) = J.div s F C Y := by
  have ht := span_tangent hd
  clear hd
  induction ht using Submodule.span_induction with
  | mem D hd =>
    have hw : Weyl D := by
      obtain ⟨_,_,_,hw,_⟩ := hd
      exact hw
    obtain ⟨Z,hz⟩ := prolong hs hf hw
    exact ⟨Z,hz, fun _ _ hc => blind (h.self_of_nhds hf) hc hz (symbol_cancel hf hJ h hd)⟩
  | zero => exact ⟨_, Jet.zero, by intros; simp⟩
  | add D E _ _ ih ik =>
    obtain ⟨Z,hz,e⟩ := ih
    obtain ⟨W,hw,f⟩ := ik
    refine ⟨_, hz.add hw, ?_⟩
    intro C Y hc r
    rw [smul_add, smul_add, ← add_assoc, ← add_assoc,
      f _ _ (hc.add (hz.smul r)), e _ _ hc]
  | smul t D _ ih =>
    obtain ⟨Z,hz,e⟩ := ih
    refine ⟨_, hz.smul t, ?_⟩
    intro C Y hc r
    rw [smul_smul, smul_smul, e _ _ hc]

/-- No analyticity and no sharpness hypothesis are used here. -/
theorem curvature_free (hs : s ≠ 0) (hf : skew F) (hJ : J.regular s F)
    (h : ∀ᶠ G in 𝓝 F, skew G → J.nonnegative s G) (hc : Jet s F C Y) :
    J.div s F C Y = J.div s F 0 0 := by
  obtain ⟨Z,hz,e⟩ := translate hs hf hJ h hc.curvature
  have hu := hc.sub hz
  rw [sub_self] at hu
  have hq : quad J s F 0 = 0 := by simp [quad]
  have hz' := blind (h.self_of_nhds hf) hz hu hq 1
  rw [one_smul, add_zero, one_smul, add_sub_cancel] at hz'
  rw [hz']
  simpa using e 0 0 Jet.zero 1

end TruthMines.Results.ErgoregionCurrents
