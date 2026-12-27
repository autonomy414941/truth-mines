module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LinearizedStages

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Tangential `(X, Y)`-jet vanishing up to order `m` along the vertical generator
`{(0, v, p₀.1, p₀.2) | v ∈ (0, 2)}`. -/
def XYJetZeroAt : ℕ → Pt2 → (Vec4 → ℝ) → Prop
  | 0, p₀, f => ∀ v ∈ Ioo (0 : ℝ) 2, f (mkVec4 0 v p₀.1 p₀.2) = 0
  | m + 1, p₀, f =>
      XYJetZeroAt m p₀ f ∧
      XYJetZeroAt m p₀ (pderiv4 2 f) ∧
      XYJetZeroAt m p₀ (pderiv4 3 f)

lemma XYJetZeroAt.of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {p₀ : Pt2} {f : Vec4 → ℝ}
    (hf : XYJetZeroAt m₂ p₀ f) : XYJetZeroAt m₁ p₀ f := by
  induction m₂ generalizing m₁ with
  | zero =>
    have hm : m₁ = 0 := Nat.eq_zero_of_le_zero h
    subst hm; exact hf
  | succ m₂ ih =>
    rcases Nat.of_le_succ h with hle | rfl
    · exact ih hle hf.1
    · exact hf

lemma XYJetZeroAt.congr_on {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f₁ f₂ : Vec4 → ℝ} (heq : EqOn f₁ f₂ (cylH4 0 2))
    (h₁ : XYJetZeroAt m p₀ f₁) : XYJetZeroAt m p₀ f₂ := by
  induction m generalizing f₁ f₂ with
  | zero =>
    intro v hv
    rw [← heq (mkVec4_zero_mem_cylH4 hp₀ hv)]
    exact h₁ v hv
  | succ m ih =>
    have hopen := isOpen_cylH4 0 2
    have hp_eq : ∀ k : Fin 4, EqOn (pderiv4 k f₁) (pderiv4 k f₂) (cylH4 0 2) :=
      fun k w hw => pderiv4_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz => heq hz) k
    exact ⟨ih heq h₁.1, ih (hp_eq 2) h₁.2.1, ih (hp_eq 3) h₁.2.2⟩

lemma XYJetZeroAt.zero (m : ℕ) (p₀ : Pt2) : XYJetZeroAt m p₀ (fun _ => 0) := by
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    have hp : ∀ k : Fin 4, pderiv4 k (fun _ : Vec4 => (0 : ℝ)) = fun _ => 0 :=
      fun k => by ext z; exact pderiv4_const k 0 z
    exact ⟨ih, by rw [hp 2]; exact ih, by rw [hp 3]; exact ih⟩

lemma XYJetZeroAt.add {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f g : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hg_cd : ContDiffOn ℝ smoothOrder g (cylH4 0 2))
    (hf : XYJetZeroAt m p₀ f) (hg : XYJetZeroAt m p₀ g) :
    XYJetZeroAt m p₀ (fun z => f z + g z) := by
  have hopen := isOpen_cylH4 0 2
  induction m generalizing f g with
  | zero => intro v hv; simp [hf v hv, hg v hv]
  | succ m ih =>
    have heq : ∀ k : Fin 4,
        EqOn (fun z => pderiv4 k f z + pderiv4 k g z)
          (pderiv4 k (fun z => f z + g z)) (cylH4 0 2) := fun k w hw =>
      (pderiv4_add
        ((hf_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder]))
        ((hg_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) k).symm
    exact ⟨ih hf_cd hg_cd hf.1 hg.1,
      (ih (contDiffOn_smooth_pderiv4 hopen 2 hf_cd)
        (contDiffOn_smooth_pderiv4 hopen 2 hg_cd) hf.2.1 hg.2.1).congr_on hp₀ (heq 2),
      (ih (contDiffOn_smooth_pderiv4 hopen 3 hf_cd)
        (contDiffOn_smooth_pderiv4 hopen 3 hg_cd) hf.2.2 hg.2.2).congr_on hp₀ (heq 3)⟩

lemma XYJetZeroAt.mul {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {a g : Vec4 → ℝ}
    (ha_cd : ContDiffOn ℝ smoothOrder a (cylH4 0 2))
    (hg_cd : ContDiffOn ℝ smoothOrder g (cylH4 0 2))
    (hg : XYJetZeroAt m p₀ g) :
    XYJetZeroAt m p₀ (fun z => a z * g z) := by
  have hopen := isOpen_cylH4 0 2
  induction m generalizing a g with
  | zero => intro v hv; simp [hg v hv]
  | succ m ih =>
    have hstep : ∀ k : Fin 4, XYJetZeroAt m p₀ (fun z => g z) →
        XYJetZeroAt m p₀ (pderiv4 k g) →
        XYJetZeroAt m p₀ (pderiv4 k (fun z => a z * g z)) := by
      intro k hg0 hgk
      have hda := contDiffOn_smooth_pderiv4 hopen k ha_cd
      have hdg := contDiffOn_smooth_pderiv4 hopen k hg_cd
      have hsum := (ih hda hg_cd hg0).add hp₀ (hda.mul hg_cd) (ha_cd.mul hdg) (ih ha_cd hdg hgk)
      refine hsum.congr_on hp₀ fun w hw => ?_
      exact (pderiv4_mul
        ((ha_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder]))
        ((hg_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) k).symm
    exact ⟨ih ha_cd hg_cd hg.1, hstep 2 hg.1 hg.2.1, hstep 3 hg.1 hg.2.2⟩

lemma XYJetZeroAt.const_mul {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    (c : ℝ) {g : Vec4 → ℝ} (hg_cd : ContDiffOn ℝ smoothOrder g (cylH4 0 2))
    (hg : XYJetZeroAt m p₀ g) :
    XYJetZeroAt m p₀ (fun z => c * g z) :=
  XYJetZeroAt.mul hp₀ contDiffOn_const hg_cd hg

lemma XYJetZeroAt.sub {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f g : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hg_cd : ContDiffOn ℝ smoothOrder g (cylH4 0 2))
    (hf : XYJetZeroAt m p₀ f) (hg : XYJetZeroAt m p₀ g) :
    XYJetZeroAt m p₀ (fun z => f z - g z) := by
  have hrew : (fun z => f z - g z) = fun z => f z + (-1 : ℝ) * g z := by ext z; ring
  rw [hrew]
  exact hf.add hp₀ hf_cd (contDiffOn_const.mul hg_cd) (hg.const_mul hp₀ (-1) hg_cd)

lemma XYJetZeroAt.pderiv4_one {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hf : XYJetZeroAt m p₀ f) :
    XYJetZeroAt m p₀ (pderiv4 1 f) := by
  have hopen := isOpen_cylH4 0 2
  induction m generalizing f with
  | zero =>
    intro v hv
    let z₀ := mkVec4 0 v p₀.1 p₀.2
    have hz₀ : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
    have hdf : DifferentiableAt ℝ f z₀ :=
      (hf_cd.contDiffAt (hopen.mem_nhds hz₀)).differentiableAt (by simp [smoothOrder])
    have hev : (fun s : ℝ => f (z₀ + s • basisVec4 1)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      have hmem : Ioo (-v) (2 - v) ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨by linarith [hv.1], by linarith [hv.2]⟩
      filter_upwards [hmem] with s hs
      have hsh : z₀ + s • basisVec4 1 = mkVec4 0 (v + s) p₀.1 p₀.2 := by
        ext i; fin_cases i <;> simp [z₀, basisVec4_apply]
      rw [hsh]
      exact hf (v + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact pderiv4_eq_of_hasDerivAt hdf ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  | succ m ih =>
    have hcomm : ∀ k : Fin 4,
        EqOn (pderiv4 1 (pderiv4 k f)) (pderiv4 k (pderiv4 1 f)) (cylH4 0 2) := fun k w hw =>
      pderiv4_comm 1 k ((hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hopen.mem_nhds hw))
    exact ⟨ih hf_cd hf.1,
      (ih (contDiffOn_smooth_pderiv4 hopen 2 hf_cd) hf.2.1).congr_on hp₀ (hcomm 2),
      (ih (contDiffOn_smooth_pderiv4 hopen 3 hf_cd) hf.2.2).congr_on hp₀ (hcomm 3)⟩

lemma XYJetZeroAt.comp_projH4 {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hf : XYJetZeroAt m p₀ f) :
    XYJetZeroAt m p₀ (fun z => f (projH4 z)) := by
  have hopen := isOpen_cylH4 0 2
  induction m generalizing f with
  | zero =>
    intro v hv
    dsimp only
    have hp : projH4 (mkVec4 0 v p₀.1 p₀.2) = mkVec4 0 v p₀.1 p₀.2 :=
      projH4_eq_self (by simp)
    rw [hp]; exact hf v hv
  | succ m ih =>
    have hp_eq : ∀ (k : Fin 4), k ≠ 0 →
        EqOn (fun z => pderiv4 k f (projH4 z))
          (pderiv4 k (fun z => f (projH4 z))) (cylH4 0 2) := fun k hk w hw =>
      (pderiv4_comp_projH4_ne_zero
        ((hf_cd.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt
          (by simp [smoothOrder])) hk).symm
    exact ⟨ih hf_cd hf.1,
      (ih (contDiffOn_smooth_pderiv4 hopen 2 hf_cd) hf.2.1).congr_on hp₀ (hp_eq 2 (by decide)),
      (ih (contDiffOn_smooth_pderiv4 hopen 3 hf_cd) hf.2.2).congr_on hp₀ (hp_eq 3 (by decide))⟩

lemma pderiv4_two_three_liftPt2_of_diff {g : Pt2 → ℝ} (hdg : Differentiable ℝ g) (z : Vec4) :
    pderiv4 2 (fun w : Vec4 => g (w 2, w 3)) z = pderivX g (z 2, z 3) ∧
    pderiv4 3 (fun w : Vec4 => g (w 2, w 3)) z = pderivY g (z 2, z 3) := by
  have hdl : Differentiable ℝ (fun w : Vec4 => g (w 2, w 3)) :=
    hdg.comp (((coordCLM4 2).differentiable).prodMk ((coordCLM4 3).differentiable))
  constructor
  · have hsh : HasDerivAt (fun s : ℝ => z 2 + s) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 2)
    have h0 : z 2 + (0 : ℝ) = z 2 := add_zero _
    have h1 := HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hasDerivAt_pderivX (hdg (z 2, z 3))) hsh
    have hfn : ((fun t : ℝ => g (t, z 3)) ∘ fun s : ℝ => z 2 + s) =
        fun s : ℝ => g ((z + s • basisVec4 2) 2, (z + s • basisVec4 2) 3) := by
      ext s; simp [basisVec4_apply]
    rw [hfn, mul_one, h0] at h1
    exact pderiv4_eq_of_hasDerivAt (hdl z) h1
  · have hsh : HasDerivAt (fun s : ℝ => z 3 + s) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 3)
    have h0 : z 3 + (0 : ℝ) = z 3 := add_zero _
    have h1 := HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hasDerivAt_pderivY (hdg (z 2, z 3))) hsh
    have hfn : ((fun t : ℝ => g (z 2, t)) ∘ fun s : ℝ => z 3 + s) =
        fun s : ℝ => g ((z + s • basisVec4 3) 2, (z + s • basisVec4 3) 3) := by
      ext s; simp [basisVec4_apply]
    rw [hfn, mul_one, h0] at h1
    exact pderiv4_eq_of_hasDerivAt (hdl z) h1

lemma pderiv4_two_three_liftPt2 {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) (z : Vec4) :
    pderiv4 2 (fun w : Vec4 => g (w 2, w 3)) z = pderivX g (z 2, z 3) ∧
    pderiv4 3 (fun w : Vec4 => g (w 2, w 3)) z = pderivY g (z 2, z 3) :=
  pderiv4_two_three_liftPt2_of_diff (hg.differentiable (by simp [smoothOrder])) z

lemma xyJetZeroAt_of_dirs2_zero {p₀ : Pt2} {H : Pt2 → ℝ}
    (hH : ContDiff ℝ smoothOrder H)
    (hz : ∀ i : Fin 6, iterPDeriv (dirs2 i) H p₀ = 0) :
    XYJetZeroAt 2 p₀ (fun z : Vec4 => H (z 2, z 3)) := by
  have h0 : H p₀ = 0 := hz 0
  have hX : pderivX H p₀ = 0 := hz 1
  have hY : pderivY H p₀ = 0 := hz 2
  have hXX : pderivX (pderivX H) p₀ = 0 := hz 3
  have hXY : pderivX (pderivY H) p₀ = 0 := hz 4
  have hYX : pderivY (pderivX H) p₀ = 0 := (pderivX_pderivY_comm hH p₀).symm.trans hXY
  have hYY : pderivY (pderivY H) p₀ = 0 := hz 5
  have hd2 : pderiv4 2 (fun z : Vec4 => H (z 2, z 3)) = fun z => pderivX H (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 hH z).1
  have hd3 : pderiv4 3 (fun z : Vec4 => H (z 2, z 3)) = fun z => pderivY H (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 hH z).2
  have hd22 : pderiv4 2 (fun z : Vec4 => pderivX H (z 2, z 3)) =
      fun z => pderivX (pderivX H) (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 (contDiff_smooth_pderivX hH) z).1
  have hd32 : pderiv4 3 (fun z : Vec4 => pderivX H (z 2, z 3)) =
      fun z => pderivY (pderivX H) (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 (contDiff_smooth_pderivX hH) z).2
  have hd23 : pderiv4 2 (fun z : Vec4 => pderivY H (z 2, z 3)) =
      fun z => pderivX (pderivY H) (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 (contDiff_smooth_pderivY hH) z).1
  have hd33 : pderiv4 3 (fun z : Vec4 => pderivY H (z 2, z 3)) =
      fun z => pderivY (pderivY H) (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 (contDiff_smooth_pderivY hH) z).2
  refine ⟨⟨fun v _ => by simpa using h0, ?_, ?_⟩, ?_, ?_⟩
  · rw [hd2]; intro v _; simpa using hX
  · rw [hd3]; intro v _; simpa using hY
  · rw [hd2]; refine ⟨fun v _ => by simpa using hX, ?_, ?_⟩
    · rw [hd22]; intro v _; simpa using hXX
    · rw [hd32]; intro v _; simpa using hYX
  · rw [hd3]; refine ⟨fun v _ => by simpa using hY, ?_, ?_⟩
    · rw [hd23]; intro v _; simpa using hXY
    · rw [hd33]; intro v _; simpa using hYY

lemma xyJetZeroAt_of_dirs3_zero {p₀ : Pt2} {H : Pt2 → ℝ}
    (hH : ContDiff ℝ smoothOrder H)
    (hz : ∀ i : Fin 10, iterPDeriv (dirs3 i) H p₀ = 0) :
    XYJetZeroAt 3 p₀ (fun z : Vec4 => H (z 2, z 3)) := by
  have hz2 : ∀ i : Fin 6, iterPDeriv (dirs2 i) H p₀ = 0 := by
    intro i; fin_cases i
    · exact hz 0
    · exact hz 1
    · exact hz 2
    · exact hz 3
    · exact hz 4
    · exact hz 5
  have hX_sm := contDiff_smooth_pderivX hH
  have hY_sm := contDiff_smooth_pderivY hH
  have hc_H : pderivX (pderivY H) = pderivY (pderivX H) := by
    ext q; exact pderivX_pderivY_comm hH q
  have hz2_X : ∀ i : Fin 6, iterPDeriv (dirs2 i) (pderivX H) p₀ = 0 := by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact hz 1
    · exact hz 3
    · exact (pderivX_pderivY_comm hH p₀).symm.trans (hz 4)
    · exact hz 6
    · change pderivX (pderivY (pderivX H)) p₀ = 0
      rw [← hc_H]; exact hz 7
    · change pderivY (pderivY (pderivX H)) p₀ = 0
      rw [← hc_H, ← pderivX_pderivY_comm hY_sm p₀]; exact hz 8
  have hz2_Y : ∀ i : Fin 6, iterPDeriv (dirs2 i) (pderivY H) p₀ = 0 := by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact hz 2
    · exact hz 4
    · exact hz 5
    · exact hz 7
    · exact hz 8
    · exact hz 9
  have hd2 : pderiv4 2 (fun z : Vec4 => H (z 2, z 3)) = fun z => pderivX H (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 hH z).1
  have hd3 : pderiv4 3 (fun z : Vec4 => H (z 2, z 3)) = fun z => pderivY H (z 2, z 3) := by
    ext z; exact (pderiv4_two_three_liftPt2 hH z).2
  refine ⟨xyJetZeroAt_of_dirs2_zero hH hz2, ?_, ?_⟩
  · rw [hd2]; exact xyJetZeroAt_of_dirs2_zero hX_sm hz2_X
  · rw [hd3]; exact xyJetZeroAt_of_dirs2_zero hY_sm hz2_Y

/-- Full 4D jet vanishing up to order `m` at a single spacetime point `z₀ ∈ Vec4`. -/
def Jet4ZeroAt : ℕ → Vec4 → (Vec4 → ℝ) → Prop
  | 0, z₀, f => f z₀ = 0
  | m + 1, z₀, f => Jet4ZeroAt m z₀ f ∧ ∀ μ : Fin 4, Jet4ZeroAt m z₀ (pderiv4 μ f)

lemma Jet4ZeroAt.of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {z₀ : Vec4} {f : Vec4 → ℝ}
    (hf : Jet4ZeroAt m₂ z₀ f) : Jet4ZeroAt m₁ z₀ f := by
  induction m₂ generalizing m₁ with
  | zero =>
    have hm : m₁ = 0 := Nat.eq_zero_of_le_zero h
    subst hm; exact hf
  | succ m₂ ih =>
    rcases Nat.of_le_succ h with hle | rfl
    · exact ih hle hf.1
    · exact hf

lemma Jet4ZeroAt.congr_on {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {f₁ f₂ : Vec4 → ℝ} (heq : EqOn f₁ f₂ U)
    (h₁ : Jet4ZeroAt m z₀ f₁) : Jet4ZeroAt m z₀ f₂ := by
  induction m generalizing f₁ f₂ with
  | zero => dsimp only [Jet4ZeroAt] at h₁ ⊢; rw [← heq hz₀]; exact h₁
  | succ m ih =>
    refine ⟨ih heq h₁.1, fun μ => ih (fun w hw => ?_) (h₁.2 μ)⟩
    exact pderiv4_eq_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hw) fun z hz => heq hz) μ

lemma Jet4ZeroAt.zero (m : ℕ) (z₀ : Vec4) : Jet4ZeroAt m z₀ (fun _ => 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine ⟨ih, fun μ => ?_⟩
    have hp : pderiv4 μ (fun _ : Vec4 => (0 : ℝ)) = fun _ => 0 := by
      ext z; exact pderiv4_const μ 0 z
    rw [hp]; exact ih

lemma Jet4ZeroAt.add {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {f g : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ smoothOrder f U) (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (hf : Jet4ZeroAt m z₀ f) (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt m z₀ (fun z => f z + g z) := by
  induction m generalizing f g with
  | zero => dsimp only [Jet4ZeroAt] at hf hg ⊢; rw [hf, hg, add_zero]
  | succ m ih =>
    refine ⟨ih hf_cd hg_cd hf.1 hg.1, fun μ => ?_⟩
    refine (ih (contDiffOn_smooth_pderiv4 hU μ hf_cd) (contDiffOn_smooth_pderiv4 hU μ hg_cd)
      (hf.2 μ) (hg.2 μ)).congr_on hU hz₀ fun w hw => ?_
    exact (pderiv4_add
      ((hf_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder]))
      ((hg_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) μ).symm

lemma Jet4ZeroAt.mul {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {a g : Vec4 → ℝ}
    (ha_cd : ContDiffOn ℝ smoothOrder a U) (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt m z₀ (fun z => a z * g z) := by
  induction m generalizing a g with
  | zero => dsimp only [Jet4ZeroAt] at hg ⊢; rw [hg, mul_zero]
  | succ m ih =>
    refine ⟨ih ha_cd hg_cd hg.1, fun μ => ?_⟩
    have hda := contDiffOn_smooth_pderiv4 hU μ ha_cd
    have hdg := contDiffOn_smooth_pderiv4 hU μ hg_cd
    refine ((ih hda hg_cd hg.1).add hU hz₀ (hda.mul hg_cd) (ha_cd.mul hdg)
      (ih ha_cd hdg (hg.2 μ))).congr_on hU hz₀ fun w hw => ?_
    exact (pderiv4_mul
      ((ha_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder]))
      ((hg_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) μ).symm

lemma Jet4ZeroAt.const_mul {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} (c : ℝ) {g : Vec4 → ℝ} (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt m z₀ (fun z => c * g z) :=
  Jet4ZeroAt.mul hU hz₀ contDiffOn_const hg_cd hg

lemma Jet4ZeroAt.neg {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {g : Vec4 → ℝ} (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt m z₀ (fun z => -g z) := by
  have hrew : (fun z => -g z) = fun z => (-1 : ℝ) * g z := by ext z; ring
  rw [hrew]; exact hg.const_mul hU hz₀ (-1) hg_cd

lemma Jet4ZeroAt.sub {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {f g : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ smoothOrder f U) (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (hf : Jet4ZeroAt m z₀ f) (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt m z₀ (fun z => f z - g z) := by
  have hrew : (fun z => f z - g z) = fun z => f z + -g z := by ext z; ring
  rw [hrew]; exact hf.add hU hz₀ hf_cd hg_cd.neg (hg.neg hU hz₀ hg_cd)

lemma Jet4ZeroAt.finset_sum {ι : Type*} {U : Set Vec4} (hU : IsOpen U)
    {z₀ : Vec4} (hz₀ : z₀ ∈ U) {m : ℕ} (S : Finset ι) {F : ι → Vec4 → ℝ}
    (hcd : ∀ i ∈ S, ContDiffOn ℝ smoothOrder (F i) U)
    (hz : ∀ i ∈ S, Jet4ZeroAt m z₀ (F i)) :
    Jet4ZeroAt m z₀ (fun z => ∑ i ∈ S, F i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Jet4ZeroAt.zero m z₀
  | @insert a S ha ih =>
    have hrew : (fun z => ∑ i ∈ insert a S, F i z) =
        fun z => F a z + ∑ i ∈ S, F i z := by
      ext z; exact Finset.sum_insert ha
    rw [hrew]
    exact (hz a (Finset.mem_insert_self a S)).add hU hz₀
      (hcd a (Finset.mem_insert_self a S))
      (ContDiffOn.sum fun i hi => hcd i (Finset.mem_insert_of_mem hi))
      (ih (fun i hi => hcd i (Finset.mem_insert_of_mem hi))
          (fun i hi => hz i (Finset.mem_insert_of_mem hi)))

lemma Jet4ZeroAt.linRicci4 {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {g₀ g₁ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₀ z a d) U)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0)
    (hg₁ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁ z a d) U)
    {m : ℕ} (hjet : ∀ a d : Fin 4, Jet4ZeroAt (m + 2) z₀ (fun z => g₁ z a d))
    (μ ν : Fin 4) :
    Jet4ZeroAt m z₀ (fun z => linRicci4 g₀ g₁ z μ ν) := by
  have hdet_cd : ∀ M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => M w i j) U) →
      ContDiffOn ℝ smoothOrder (fun w => (M w).det) U := by
    intro M hM
    have hfn : (fun w => (M w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3) := by
      ext w; rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rw [hfn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  have hinv₀ : ∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => (g₀ w)⁻¹ i j) U := by
    intro i j
    have heq : (fun w => (g₀ w)⁻¹ i j) =
        fun w => ((g₀ w).det)⁻¹ * ((g₀ w).updateRow j (Pi.single i 1)).det := by
      ext w; simp [Matrix.inv_def, Matrix.adjugate_apply]
    rw [heq]
    refine ((hdet_cd g₀ hg₀).inv hdet₀).mul (hdet_cd _ fun r s => ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hr]; exact hg₀ r s
  have hB₀_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffelB4 g₀ w ρ r s) U :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hU r (hg₀ s ρ)).add
        (contDiffOn_smooth_pderiv4 hU s (hg₀ r ρ))).sub
        (contDiffOn_smooth_pderiv4 hU ρ (hg₀ r s))
  have hGam₀_cd : ∀ σ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffel4 g₀ w σ r s) U :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv₀ σ ρ).mul (hB₀_cd ρ r s))
  have hB₁_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffelB4 g₁ w ρ r s) U :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hU r (hg₁ s ρ)).add
        (contDiffOn_smooth_pderiv4 hU s (hg₁ r ρ))).sub
        (contDiffOn_smooth_pderiv4 hU ρ (hg₁ r s))
  have hB₁_jet : ∀ ρ r s : Fin 4, Jet4ZeroAt (m + 1) z₀ (fun w => christoffelB4 g₁ w ρ r s) :=
    fun ρ r s =>
      (((hjet s ρ).2 r).add hU hz₀
        (contDiffOn_smooth_pderiv4 hU r (hg₁ s ρ))
        (contDiffOn_smooth_pderiv4 hU s (hg₁ r ρ))
        ((hjet r ρ).2 s)).sub hU hz₀
        ((contDiffOn_smooth_pderiv4 hU r (hg₁ s ρ)).add (contDiffOn_smooth_pderiv4 hU s (hg₁ r ρ)))
        (contDiffOn_smooth_pderiv4 hU ρ (hg₁ r s))
        ((hjet r s).2 ρ)
  have hlinInv_cd : ∀ σ ρ : Fin 4, ContDiffOn ℝ smoothOrder (fun w => linInv4 g₀ g₁ w σ ρ) U := by
    intro σ ρ
    have hexp : (fun w => linInv4 g₀ g₁ w σ ρ) =
        fun w => -∑ k : Fin 4, ∑ i : Fin 4, ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ k ρ) * g₁ w i k := by
      ext w; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext k; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    exact (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
      ((hinv₀ σ i).mul (hinv₀ k ρ)).mul (hg₁ i k)).neg
  have hlinInv_jet : ∀ σ ρ : Fin 4, Jet4ZeroAt (m + 1) z₀ (fun w => linInv4 g₀ g₁ w σ ρ) := by
    intro σ ρ
    have hexp : (fun w => linInv4 g₀ g₁ w σ ρ) =
        fun w => -∑ k : Fin 4, ∑ i : Fin 4, ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ k ρ) * g₁ w i k := by
      ext w; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext k; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    exact (Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
      (fun k _ => ContDiffOn.sum fun i _ => ((hinv₀ σ i).mul (hinv₀ k ρ)).mul (hg₁ i k))
      fun k _ => Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
        (fun i _ => ((hinv₀ σ i).mul (hinv₀ k ρ)).mul (hg₁ i k))
        fun i _ => Jet4ZeroAt.mul hU hz₀ ((hinv₀ σ i).mul (hinv₀ k ρ)) (hg₁ i k)
          ((hjet i k).of_le (by omega))).neg hU hz₀
      (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
        ((hinv₀ σ i).mul (hinv₀ k ρ)).mul (hg₁ i k))
  have hlinGam_cd : ∀ σ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => linChristoffel4 g₀ g₁ w σ r s) U :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        ((hinv₀ σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
  have hlinGam_jet : ∀ σ r s : Fin 4,
      Jet4ZeroAt (m + 1) z₀ (fun w => linChristoffel4 g₀ g₁ w σ r s) := by
    intro σ r s
    unfold linChristoffel4
    exact (Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
      (fun ρ _ => ((hinv₀ σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
      fun ρ _ =>
        (Jet4ZeroAt.mul hU hz₀ (hinv₀ σ ρ) (hB₁_cd ρ r s) (hB₁_jet ρ r s)).add hU hz₀
          ((hinv₀ σ ρ).mul (hB₁_cd ρ r s)) ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s))
          (by
            have hc : (fun w => linInv4 g₀ g₁ w σ ρ * christoffelB4 g₀ w ρ r s) =
                fun w => christoffelB4 g₀ w ρ r s * linInv4 g₀ g₁ w σ ρ := by ext w; ring
            rw [hc]
            exact Jet4ZeroAt.mul hU hz₀ (hB₀_cd ρ r s) (hlinInv_cd σ ρ)
              (hlinInv_jet σ ρ))).const_mul hU hz₀ (1 / 2 : ℝ)
      (ContDiffOn.sum fun ρ _ =>
        ((hinv₀ σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
  unfold TruthMines.SubextremalKerrHorizonGluing.linRicci4 linRiemann4
  refine Jet4ZeroAt.finset_sum hU hz₀ Finset.univ (fun σ _ =>
    ((contDiffOn_smooth_pderiv4 hU σ (hlinGam_cd σ ν μ)).sub
      (contDiffOn_smooth_pderiv4 hU ν (hlinGam_cd σ σ μ))).add
      (ContDiffOn.sum fun lam _ =>
        ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
          ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ))).sub
          ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ)))) fun σ _ => ?_
  have hd_part := ((hlinGam_jet σ ν μ).2 σ).sub hU hz₀
    (contDiffOn_smooth_pderiv4 hU σ (hlinGam_cd σ ν μ))
    (contDiffOn_smooth_pderiv4 hU ν (hlinGam_cd σ σ μ))
    ((hlinGam_jet σ σ μ).2 ν)
  refine hd_part.add hU hz₀
    ((contDiffOn_smooth_pderiv4 hU σ (hlinGam_cd σ ν μ)).sub
      (contDiffOn_smooth_pderiv4 hU ν (hlinGam_cd σ σ μ)))
    (ContDiffOn.sum fun lam _ =>
      ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
        ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
        ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ))).sub
        ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ)))
    (Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
      (fun lam _ =>
        ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
          ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
          ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ))).sub
          ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ))) fun lam _ => ?_)
  have mul_r : ∀ {A B : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder A U → ContDiffOn ℝ smoothOrder B U →
      Jet4ZeroAt m z₀ A → Jet4ZeroAt m z₀ (fun w => A w * B w) := fun {A B} hA hB hAz => by
    have hc : (fun w => A w * B w) = fun w => B w * A w := by ext w; ring
    rw [hc]; exact Jet4ZeroAt.mul hU hz₀ hB hA hAz
  have j1 := mul_r (hlinGam_cd σ σ lam) (hGam₀_cd lam ν μ) ((hlinGam_jet σ σ lam).of_le (Nat.le_succ m))
  have j2 := Jet4ZeroAt.mul hU hz₀ (hGam₀_cd σ σ lam) (hlinGam_cd lam ν μ)
    ((hlinGam_jet lam ν μ).of_le (Nat.le_succ m))
  have j3 := mul_r (hlinGam_cd σ ν lam) (hGam₀_cd lam σ μ) ((hlinGam_jet σ ν lam).of_le (Nat.le_succ m))
  have j4 := Jet4ZeroAt.mul hU hz₀ (hGam₀_cd σ ν lam) (hlinGam_cd lam σ μ)
    ((hlinGam_jet lam σ μ).of_le (Nat.le_succ m))
  exact ((j1.add hU hz₀ ((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ))
    ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ)) j2).sub hU hz₀
    (((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ)))
    ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ)) j3).sub hU hz₀
    ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
      ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
      ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ)))
    ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ)) j4

lemma Jet4ZeroAt.of_xyJetZeroAt_projH4 {m : ℕ} {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 2)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hf : XYJetZeroAt m p₀ f) :
    Jet4ZeroAt m (mkVec4 0 v p₀.1 p₀.2) (fun z => f (projH4 z)) := by
  have hopen := isOpen_cylH4 0 2
  let z₀ := mkVec4 0 v p₀.1 p₀.2
  have hz₀ : z₀ ∈ cylH4 0 2 := mkVec4_zero_mem_cylH4 hp₀ hv
  induction m generalizing f with
  | zero =>
    change f (projH4 z₀) = 0
    rw [projH4_eq_self (by simp [z₀])]; exact hf v hv
  | succ m ih =>
    refine ⟨ih hf_cd hf.1, fun μ => ?_⟩
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · have hp0 : pderiv4 0 (fun z => f (projH4 z)) = fun _ => 0 := by
        ext z; exact pderiv4_comp_projH4_zero f z
      rw [hp0]; exact Jet4ZeroAt.zero m z₀
    · refine (ih (contDiffOn_smooth_pderiv4 hopen 1 hf_cd)
        ((hf.of_le (Nat.le_succ m)).pderiv4_one hp₀ hf_cd)).congr_on hopen hz₀ fun w hw => ?_
      exact (pderiv4_comp_projH4_ne_zero
        ((hf_cd.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt
          (by simp [smoothOrder])) (by decide)).symm
    · refine (ih (contDiffOn_smooth_pderiv4 hopen 2 hf_cd) hf.2.1).congr_on hopen hz₀ fun w hw => ?_
      exact (pderiv4_comp_projH4_ne_zero
        ((hf_cd.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt
          (by simp [smoothOrder])) (by decide)).symm
    · refine (ih (contDiffOn_smooth_pderiv4 hopen 3 hf_cd) hf.2.2).congr_on hopen hz₀ fun w hw => ?_
      exact (pderiv4_comp_projH4_ne_zero
        ((hf_cd.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt
          (by simp [smoothOrder])) (by decide)).symm

lemma xyJetZeroAt_one_of_forall_jet4ZeroAt_one {p₀ : Pt2} {F : Vec4 → ℝ}
    (h : ∀ v ∈ Ioo (0 : ℝ) 2, Jet4ZeroAt 1 (mkVec4 0 v p₀.1 p₀.2) F) :
    XYJetZeroAt 1 p₀ F :=
  ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2 2, fun v hv => (h v hv).2 3⟩

lemma Jet4ZeroAt.coord0_mul {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    (hz0_u : z₀ 0 = 0) {m : ℕ} {F : Vec4 → ℝ}
    (hF_cd : ContDiffOn ℝ smoothOrder F U) (hF : Jet4ZeroAt m z₀ F) :
    Jet4ZeroAt (m + 1) z₀ (fun z => z 0 * F z) := by
  have hd_u : ∀ w : Vec4, DifferentiableAt ℝ (fun z : Vec4 => z 0) w :=
    (coordCLM4 0).differentiable
  induction m generalizing F with
  | zero =>
    have hFz₀ : F z₀ = 0 := hF
    refine ⟨by change z₀ 0 * F z₀ = 0; rw [hz0_u, zero_mul], fun μ => ?_⟩
    change pderiv4 μ (fun z => z 0 * F z) z₀ = 0
    rw [pderiv4_mul (hd_u z₀)
      ((hF_cd.contDiffAt (hU.mem_nhds hz₀)).differentiableAt (by simp [smoothOrder])) μ,
      hFz₀, hz0_u, mul_zero, zero_mul, add_zero]
  | succ m ih =>
    refine ⟨ih hF_cd hF.1, fun μ => ?_⟩
    have hdF := contDiffOn_smooth_pderiv4 hU μ hF_cd
    have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) U := (coordCLM4 0).contDiff.contDiffOn
    have hterm1 : Jet4ZeroAt (m + 1) z₀ (fun z => (if μ = 0 then (1 : ℝ) else 0) * F z) :=
      hF.const_mul hU hz₀ _ hF_cd
    have hterm2 : Jet4ZeroAt (m + 1) z₀ (fun z => z 0 * pderiv4 μ F z) :=
      ih hdF (hF.2 μ)
    refine (hterm1.add hU hz₀ (contDiffOn_const.mul hF_cd) (hu.mul hdF) hterm2).congr_on
      hU hz₀ fun w hw => ?_
    rw [pderiv4_mul (hd_u w)
      ((hF_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) μ]
    have hpc : pderiv4 μ (fun z : Vec4 => z 0) w = if μ = 0 then 1 else 0 := by
      have h := pderiv4_coord μ 0 w
      fin_cases μ <;> simpa using h
    rw [hpc]

lemma Jet4ZeroAt.comp_projH4_one {U : Set Vec4} (hU : IsOpen U)
    {z₀ : Vec4} (hz₀ : z₀ ∈ U) (hz0_u : z₀ 0 = 0)
    {F : Vec4 → ℝ} (hF_cd : ContDiffOn ℝ smoothOrder F U)
    (hF : Jet4ZeroAt 1 z₀ F) :
    Jet4ZeroAt 1 z₀ (fun z => F (projH4 z)) := by
  have hpz₀ : projH4 z₀ = z₀ := projH4_eq_self hz0_u
  refine ⟨by change F (projH4 z₀) = 0; rw [hpz₀]; exact hF.1, fun μ => ?_⟩
  change pderiv4 μ (fun z => F (projH4 z)) z₀ = 0
  by_cases hμ : μ = 0
  · subst hμ; exact pderiv4_comp_projH4_zero F z₀
  · rw [pderiv4_comp_projH4_ne_zero
      ((hF_cd.contDiffAt (hU.mem_nhds (by rw [hpz₀]; exact hz₀))).differentiableAt
        (by simp [smoothOrder])) hμ, hpz₀]
    exact hF.2 μ

lemma Jet4ZeroAt.of_xyJetZeroAt_one_and_slice_zero
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ smoothOrder f (cylH4 0 2))
    (hxy : XYJetZeroAt 1 p₀ f)
    (hslice : ∀ q ∈ stereoDisk2 4, f (slicePt4 q) = 0) :
    Jet4ZeroAt 2 (slicePt4 p₀) (fun z => f (projH4 z)) := by
  have hopen := isOpen_cylH4 0 2
  have hopen_d4 : IsOpen (stereoDisk2 4) := isOpen_lt differentiable_normSq2.continuous continuous_const
  let z₀ := slicePt4 p₀
  have hz₀_eq : z₀ = mkVec4 0 1 p₀.1 p₀.2 := rfl
  have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hz₀ : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  let g : Vec4 → ℝ := fun z => f (projH4 z)
  have hg_cd : ContDiffOn ℝ smoothOrder g (cylH4 0 2) :=
    hf_cd.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hg_j1 : Jet4ZeroAt 1 z₀ g := by
    rw [hz₀_eq]; exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hf_cd hxy
  have hd1_j1 : Jet4ZeroAt 1 z₀ (pderiv4 1 g) := by
    have hd1_eq : EqOn (fun z => pderiv4 1 f (projH4 z)) (pderiv4 1 g) (cylH4 0 2) :=
      fun w hw => (pderiv4_comp_projH4_ne_zero
        ((hf_cd.contDiffAt (hopen.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt
          (by simp [smoothOrder])) (by decide)).symm
    have h1 : Jet4ZeroAt 1 z₀ (fun z => pderiv4 1 f (projH4 z)) := by
      rw [hz₀_eq]
      exact Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1
        (contDiffOn_smooth_pderiv4 hopen 1 hf_cd) (hxy.pderiv4_one hp₀ hf_cd)
    exact h1.congr_on hopen hz₀ hd1_eq
  have hline_zero : ∀ {h : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder h (cylH4 0 2) →
      (∀ q ∈ stereoDisk2 4, h (slicePt4 q) = 0) →
      ∀ q ∈ stereoDisk2 4, pderiv4 2 h (slicePt4 q) = 0 ∧ pderiv4 3 h (slicePt4 q) = 0 := by
    intro h hh_cd hh_z q hq
    have hdh : DifferentiableAt ℝ h (slicePt4 q) :=
      (hh_cd.contDiffAt (hopen.mem_nhds (slicePt4_mem_cylH4_of_disk4 hq).1)).differentiableAt
        (by simp [smoothOrder])
    constructor
    · have hev : (fun s : ℝ => h (slicePt4 q + s • basisVec4 2)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        have hcont : ContinuousAt (fun s : ℝ => (q.1 + s, q.2)) 0 :=
          ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt
        filter_upwards [hcont.preimage_mem_nhds (hopen_d4.mem_nhds (by simpa using hq))] with s hs
        have hsh : slicePt4 q + s • basisVec4 2 = slicePt4 (q.1 + s, q.2) := by
          ext i; fin_cases i <;> simp [slicePt4, basisVec4_apply]
        rw [hsh]; exact hh_z _ hs
      exact pderiv4_eq_of_hasDerivAt hdh ((hasDerivAt_const 0 0).congr_of_eventuallyEq hev)
    · have hev : (fun s : ℝ => h (slicePt4 q + s • basisVec4 3)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        have hcont : ContinuousAt (fun s : ℝ => (q.1, q.2 + s)) 0 :=
          (continuous_const.prodMk (continuous_const.add continuous_id)).continuousAt
        filter_upwards [hcont.preimage_mem_nhds (hopen_d4.mem_nhds (by simpa using hq))] with s hs
        have hsh : slicePt4 q + s • basisVec4 3 = slicePt4 (q.1, q.2 + s) := by
          ext i; fin_cases i <;> simp [slicePt4, basisVec4_apply]
        rw [hsh]; exact hh_z _ hs
      exact pderiv4_eq_of_hasDerivAt hdh ((hasDerivAt_const 0 0).congr_of_eventuallyEq hev)
  have hg_slice : ∀ q ∈ stereoDisk2 4, g (slicePt4 q) = 0 := fun q hq => by
    dsimp [g]; rw [projH4_slicePt4]; exact hslice q hq
  have hp1_slice := hline_zero hg_cd hg_slice
  have hp22 := hline_zero (contDiffOn_smooth_pderiv4 hopen 2 hg_cd)
    (fun q hq => (hp1_slice q hq).1) p₀ hp₀
  have hp33 := hline_zero (contDiffOn_smooth_pderiv4 hopen 3 hg_cd)
    (fun q hq => (hp1_slice q hq).2) p₀ hp₀
  have hcomm_z₀ : ∀ μ ν : Fin 4, pderiv4 μ (pderiv4 ν g) z₀ = pderiv4 ν (pderiv4 μ g) z₀ :=
    fun μ ν => pderiv4_comm μ ν
      ((hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hopen.mem_nhds hz₀))
  have hp0_zero : pderiv4 0 g = fun _ => 0 := by ext w; exact pderiv4_comp_projH4_zero f w
  refine ⟨hg_j1, fun ν => ⟨hg_j1.2 ν, fun μ => ?_⟩⟩
  change pderiv4 μ (pderiv4 ν g) z₀ = 0
  fin_cases ν <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [hp0_zero, pderiv4_const]
  · exact hd1_j1.2 μ
  · fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hcomm_z₀ 0 2, hp0_zero, pderiv4_const]
    · rw [hcomm_z₀ 1 2]; exact hd1_j1.2 2
    · exact hp22.1
    · exact hp22.2
  · fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hcomm_z₀ 0 3, hp0_zero, pderiv4_const]
    · rw [hcomm_z₀ 1 3]; exact hd1_j1.2 3
    · exact hp33.1
    · exact hp33.2

/-- Master `Jet4ZeroAt` lifting lemma for `linJetMetric4 J₀ δJ`: if `(Ω₀, g)` vanish to order `m + 1`,
`(b1, k, w1)` vanish to order `m`, `(b2)` vanish to order `m - 1`, and `(h, w2, b3, tau3) = 0`, then
every component of `linJetMetric4 J₀ δJ` vanishes to order `m + 1` at `z₀ ∈ cylH4 0 2` (`z₀ 0 = 0`). -/
lemma jet4ZeroAt_linJetMetric4_of_fields
    {J₀ δJ : DoubleNullJetData4} (hJ₀ : JetSmoothOn4 J₀) (hδJ : JetSmoothOn4 δJ)
    (hh_zero : δJ.h22 = (fun _ => 0) ∧ δJ.h23 = (fun _ => 0) ∧ δJ.h33 = (fun _ => 0) ∧
      δJ.w2 = (fun _ => 0) ∧ δJ.b32 = (fun _ => 0) ∧ δJ.b33 = (fun _ => 0) ∧ δJ.tau3 = (fun _ => 0))
    {z₀ : Vec4} (hz₀ : z₀ ∈ cylH4 0 2) (hz0_u : z₀ 0 = 0)
    {m : ℕ} (hm : 1 ≤ m)
    (h_st0 : Jet4ZeroAt (m + 1) z₀ (fun z => δJ.Ω₀ (projH4 z)) ∧
             Jet4ZeroAt (m + 1) z₀ (fun z => δJ.g22 (projH4 z)) ∧
             Jet4ZeroAt (m + 1) z₀ (fun z => δJ.g23 (projH4 z)) ∧
             Jet4ZeroAt (m + 1) z₀ (fun z => δJ.g33 (projH4 z)))
    (h_st13 : Jet4ZeroAt m z₀ (fun z => δJ.b12 (projH4 z)) ∧
              Jet4ZeroAt m z₀ (fun z => δJ.b13 (projH4 z)) ∧
              Jet4ZeroAt m z₀ (fun z => δJ.k22 (projH4 z)) ∧
              Jet4ZeroAt m z₀ (fun z => δJ.k23 (projH4 z)) ∧
              Jet4ZeroAt m z₀ (fun z => δJ.k33 (projH4 z)) ∧
              Jet4ZeroAt m z₀ (fun z => δJ.w1 (projH4 z)))
    (h_b2 : Jet4ZeroAt (m - 1) z₀ (fun z => δJ.b22 (projH4 z)) ∧
            Jet4ZeroAt (m - 1) z₀ (fun z => δJ.b23 (projH4 z)))
    (a d : Fin 4) :
    Jet4ZeroAt (m + 1) z₀ (fun z => linJetMetric4 J₀ δJ z a d) := by
  have hopen := isOpen_cylH4 0 2
  obtain ⟨hJ_Ω, hJ_22, hJ_23, hJ_33, hJ_b12, hJ_b13, hJ_k22, hJ_k23, hJ_k33, hJ_w1,
    hJ_b22, hJ_b23, hJ_h22, hJ_h23, hJ_h33, hJ_w2, hJ_b32, hJ_b33, hJ_tau3⟩ :=
    contDiffOn_cylH4_of_jetSmoothOn4 hJ₀
  obtain ⟨hδ_Ω, hδ_22, hδ_23, hδ_33, hδ_b12, hδ_b13, hδ_k22, hδ_k23, hδ_k33, hδ_w1,
    hδ_b22, hδ_b23, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
    (coordCLM4 0).contDiff.contDiffOn
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have u2_lift : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder F (cylH4 0 2) →
      Jet4ZeroAt (m - 1) z₀ F →
      Jet4ZeroAt (m + 1) z₀ (fun z => (1 / 2 : ℝ) * (z 0) ^ 2 * F z) := by
    intro F hF hFz
    have h1 : Jet4ZeroAt m z₀ (fun z => z 0 * F z) :=
      hm_sub ▸ hFz.coord0_mul hopen hz₀ hz0_u hF
    have h2 : Jet4ZeroAt (m + 1) z₀ (fun z => z 0 * (z 0 * F z)) :=
      h1.coord0_mul hopen hz₀ hz0_u (hu.mul hF)
    have hrew : (fun z => (1 / 2 : ℝ) * (z 0) ^ 2 * F z) =
        fun z => (1 / 2 : ℝ) * (z 0 * (z 0 * F z)) := by ext z; ring
    rw [hrew]; exact h2.const_mul hopen hz₀ (1 / 2 : ℝ) (hu.mul (hu.mul hF))
  obtain ⟨eh22, eh23, eh33, ew2, eb32, eb33, etau3⟩ := hh_zero
  have hew : ContDiffOn ℝ smoothOrder
      (fun z => Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z)))
      (cylH4 0 2) :=
    Real.contDiff_exp.comp_contDiffOn
      ((hu.mul (hp hJ_w1)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_w2)))
  have hΩ_cd := (hp hJ_Ω).mul hew
  have hb2_cd : ContDiffOn ℝ smoothOrder (jetBeta2 J₀) (cylH4 0 2) :=
    ((hu.mul (hp hJ_b12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_b22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ_b32))
  have hb3_cd : ContDiffOn ℝ smoothOrder (jetBeta3 J₀) (cylH4 0 2) :=
    ((hu.mul (hp hJ_b13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_b23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ_b33))
  have hg22_cd : ContDiffOn ℝ smoothOrder (jetGamma22 J₀) (cylH4 0 2) :=
    (((hp hJ_22).add (hu.mul (hp hJ_k22))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_h22))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ_tau3)).mul (hp hJ_22))
  have hg23_cd : ContDiffOn ℝ smoothOrder (jetGamma23 J₀) (cylH4 0 2) :=
    (((hp hJ_23).add (hu.mul (hp hJ_k23))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_h23))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ_tau3)).mul (hp hJ_23))
  have hg33_cd : ContDiffOn ℝ smoothOrder (jetGamma33 J₀) (cylH4 0 2) :=
    (((hp hJ_33).add (hu.mul (hp hJ_k33))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (hp hJ_h33))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp hJ_tau3)).mul (hp hJ_33))
  have mul_r : ∀ {A B : Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder A (cylH4 0 2) → ContDiffOn ℝ smoothOrder B (cylH4 0 2) →
      Jet4ZeroAt (m + 1) z₀ A → Jet4ZeroAt (m + 1) z₀ (fun z => A z * B z) := fun {A B} hA hB hAz => by
    have hc : (fun z => A z * B z) = fun z => B z * A z := by ext z; ring
    rw [hc]; exact Jet4ZeroAt.mul hopen hz₀ hB hA hAz
  have hdΩ_jet : Jet4ZeroAt (m + 1) z₀
      (fun z => δJ.Ω₀ (projH4 z) *
          Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z)) +
        (J₀.Ω₀ (projH4 z) *
          Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z))) *
          (z 0 * δJ.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.w2 (projH4 z))) := by
    simp only [ew2, mul_zero, add_zero]
    exact (mul_r (hp hδ_Ω) hew h_st0.1).add hopen hz₀ ((hp hδ_Ω).mul hew)
      (hΩ_cd.mul (hu.mul (hp hδ_w1)))
      (Jet4ZeroAt.mul hopen hz₀ hΩ_cd (hu.mul (hp hδ_w1))
        (h_st13.2.2.2.2.2.coord0_mul hopen hz₀ hz0_u (hp hδ_w1)))
  have hdom_jet : Jet4ZeroAt (m + 1) z₀ (fun z => linJetMetric4 J₀ δJ z 0 1) := by
    have hfn : (fun z => linJetMetric4 J₀ δJ z 0 1) =
        fun z => (-4 * (J₀.Ω₀ (projH4 z) *
          Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z)))) *
          (δJ.Ω₀ (projH4 z) *
            Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z)) +
          (J₀.Ω₀ (projH4 z) *
            Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z))) *
            (z 0 * δJ.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.w2 (projH4 z))) := by
      ext z; simp [linJetMetric4]
    rw [hfn]
    have hdΩ_cd : ContDiffOn ℝ smoothOrder
        (fun z => δJ.Ω₀ (projH4 z) *
            Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z)) +
          (J₀.Ω₀ (projH4 z) *
            Real.exp (z 0 * J₀.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * J₀.w2 (projH4 z))) *
            (z 0 * δJ.w1 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.w2 (projH4 z))) (cylH4 0 2) := by
      simp only [ew2, mul_zero, add_zero]
      exact ((hp hδ_Ω).mul hew).add (hΩ_cd.mul (hu.mul (hp hδ_w1)))
    exact Jet4ZeroAt.mul hopen hz₀ (contDiffOn_const.mul hΩ_cd) hdΩ_cd hdΩ_jet
  have hdb2_cd : ContDiffOn ℝ smoothOrder (jetBeta2 δJ) (cylH4 0 2) := by
    have hr : jetBeta2 δJ = fun z => z 0 * δJ.b12 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.b22 (projH4 z) := by
      ext z; simp [jetBeta2, eb32]
    rw [hr]; exact (hu.mul (hp hδ_b12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδ_b22))
  have hdb3_cd : ContDiffOn ℝ smoothOrder (jetBeta3 δJ) (cylH4 0 2) := by
    have hr : jetBeta3 δJ = fun z => z 0 * δJ.b13 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.b23 (projH4 z) := by
      ext z; simp [jetBeta3, eb33]
    rw [hr]; exact (hu.mul (hp hδ_b13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδ_b23))
  have hdb2_jet : Jet4ZeroAt (m + 1) z₀ (jetBeta2 δJ) := by
    have hr : jetBeta2 δJ = fun z => z 0 * δJ.b12 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.b22 (projH4 z) := by
      ext z; simp [jetBeta2, eb32]
    rw [hr]
    exact (h_st13.1.coord0_mul hopen hz₀ hz0_u (hp hδ_b12)).add hopen hz₀
      (hu.mul (hp hδ_b12)) ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδ_b22))
      (u2_lift (hp hδ_b22) h_b2.1)
  have hdb3_jet : Jet4ZeroAt (m + 1) z₀ (jetBeta3 δJ) := by
    have hr : jetBeta3 δJ = fun z => z 0 * δJ.b13 (projH4 z) + (1 / 2 : ℝ) * (z 0) ^ 2 * δJ.b23 (projH4 z) := by
      ext z; simp [jetBeta3, eb33]
    rw [hr]
    exact (h_st13.2.1.coord0_mul hopen hz₀ hz0_u (hp hδ_b13)).add hopen hz₀
      (hu.mul (hp hδ_b13)) ((contDiffOn_const.mul (hu.pow 2)).mul (hp hδ_b23))
      (u2_lift (hp hδ_b23) h_b2.2)
  have hdg_mk : ∀ {δg δk Jtau : Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder δg (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder δk (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder Jtau (cylH4 0 2) →
      Jet4ZeroAt (m + 1) z₀ (fun z => δg (projH4 z)) →
      Jet4ZeroAt m z₀ (fun z => δk (projH4 z)) →
      ContDiffOn ℝ smoothOrder
        (fun z => δg (projH4 z) + z 0 * δk (projH4 z) +
          (1 / 12 : ℝ) * (z 0) ^ 3 * (Jtau (projH4 z) * δg (projH4 z))) (cylH4 0 2) ∧
      Jet4ZeroAt (m + 1) z₀
        (fun z => δg (projH4 z) + z 0 * δk (projH4 z) +
          (1 / 12 : ℝ) * (z 0) ^ 3 * (Jtau (projH4 z) * δg (projH4 z))) := by
    intro δg δk Jtau hδg hδk hJt hjg hjk
    have hc1 := (hp hδg).add (hu.mul (hp hδk))
    have hc2 := (((contDiffOn_const (c := (1 / 12 : ℝ))).mul (hu.pow 3)).mul (hp hJt))
    have hj1 := hjg.add hopen hz₀ (hp hδg) (hu.mul (hp hδk))
      (hjk.coord0_mul hopen hz₀ hz0_u (hp hδk))
    have hr : (fun z => (1 / 12 : ℝ) * (z 0) ^ 3 * (Jtau (projH4 z) * δg (projH4 z))) =
        fun z => ((1 / 12 : ℝ) * (z 0) ^ 3 * Jtau (projH4 z)) * δg (projH4 z) := by ext z; ring
    refine ⟨hc1.add (hr ▸ hc2.mul (hp hδg)), ?_⟩
    rw [show (fun z => δg (projH4 z) + z 0 * δk (projH4 z) +
          (1 / 12 : ℝ) * (z 0) ^ 3 * (Jtau (projH4 z) * δg (projH4 z))) =
        fun z => (δg (projH4 z) + z 0 * δk (projH4 z)) +
          ((1 / 12 : ℝ) * (z 0) ^ 3 * Jtau (projH4 z)) * δg (projH4 z) by ext z; ring]
    exact hj1.add hopen hz₀ hc1 (hc2.mul (hp hδg)) (Jet4ZeroAt.mul hopen hz₀ hc2 (hp hδg) hjg)
  obtain ⟨hdg22_cd, hdg22_jet⟩ := hdg_mk hδ_22 hδ_k22 hJ_tau3 h_st0.2.1 h_st13.2.2.1
  obtain ⟨hdg23_cd, hdg23_jet⟩ := hdg_mk hδ_23 hδ_k23 hJ_tau3 h_st0.2.2.1 h_st13.2.2.2.1
  obtain ⟨hdg33_cd, hdg33_jet⟩ := hdg_mk hδ_33 hδ_k33 hJ_tau3 h_st0.2.2.2 h_st13.2.2.2.2.1
  have h22_eq : (fun z => linJetMetric4 J₀ δJ z 2 2) =
      fun z => δJ.g22 (projH4 z) + z 0 * δJ.k22 (projH4 z) +
        (1 / 12 : ℝ) * (z 0) ^ 3 * (J₀.tau3 (projH4 z) * δJ.g22 (projH4 z)) := by
    ext z; simp [linJetMetric4, eh22, etau3]
  have h23_eq : (fun z => linJetMetric4 J₀ δJ z 2 3) =
      fun z => δJ.g23 (projH4 z) + z 0 * δJ.k23 (projH4 z) +
        (1 / 12 : ℝ) * (z 0) ^ 3 * (J₀.tau3 (projH4 z) * δJ.g23 (projH4 z)) := by
    ext z; simp [linJetMetric4, eh23, etau3]
  have h33_eq : (fun z => linJetMetric4 J₀ δJ z 3 3) =
      fun z => δJ.g33 (projH4 z) + z 0 * δJ.k33 (projH4 z) +
        (1 / 12 : ℝ) * (z 0) ^ 3 * (J₀.tau3 (projH4 z) * δJ.g33 (projH4 z)) := by
    ext z; simp [linJetMetric4, eh33, etau3]
  have hds2_jet : Jet4ZeroAt (m + 1) z₀ (fun z => linJetMetric4 J₀ δJ z 1 2) := by
    have heq : (fun z => linJetMetric4 J₀ δJ z 1 2) =
        fun z => -((linJetMetric4 J₀ δJ z 2 2 * jetBeta2 J₀ z + jetGamma22 J₀ z * jetBeta2 δJ z) +
          (linJetMetric4 J₀ δJ z 2 3 * jetBeta3 J₀ z + jetGamma23 J₀ z * jetBeta3 δJ z)) := by
      ext z; simp [linJetMetric4]; ring
    rw [heq]; simp only [congrFun h22_eq, congrFun h23_eq]
    have c1 := (hdg22_cd.mul hb2_cd).add (hg22_cd.mul hdb2_cd)
    have c2 := (hdg23_cd.mul hb3_cd).add (hg23_cd.mul hdb3_cd)
    have j1 := (mul_r hdg22_cd hb2_cd hdg22_jet).add hopen hz₀ (hdg22_cd.mul hb2_cd)
      (hg22_cd.mul hdb2_cd) (Jet4ZeroAt.mul hopen hz₀ hg22_cd hdb2_cd hdb2_jet)
    have j2 := (mul_r hdg23_cd hb3_cd hdg23_jet).add hopen hz₀ (hdg23_cd.mul hb3_cd)
      (hg23_cd.mul hdb3_cd) (Jet4ZeroAt.mul hopen hz₀ hg23_cd hdb3_cd hdb3_jet)
    exact (j1.add hopen hz₀ c1 c2 j2).neg hopen hz₀ (c1.add c2)
  have hds3_jet : Jet4ZeroAt (m + 1) z₀ (fun z => linJetMetric4 J₀ δJ z 1 3) := by
    have heq : (fun z => linJetMetric4 J₀ δJ z 1 3) =
        fun z => -((linJetMetric4 J₀ δJ z 2 3 * jetBeta2 J₀ z + jetGamma23 J₀ z * jetBeta2 δJ z) +
          (linJetMetric4 J₀ δJ z 3 3 * jetBeta3 J₀ z + jetGamma33 J₀ z * jetBeta3 δJ z)) := by
      ext z; simp [linJetMetric4]; ring
    rw [heq]; simp only [congrFun h23_eq, congrFun h33_eq]
    have c1 := (hdg23_cd.mul hb2_cd).add (hg23_cd.mul hdb2_cd)
    have c2 := (hdg33_cd.mul hb3_cd).add (hg33_cd.mul hdb3_cd)
    have j1 := (mul_r hdg23_cd hb2_cd hdg23_jet).add hopen hz₀ (hdg23_cd.mul hb2_cd)
      (hg23_cd.mul hdb2_cd) (Jet4ZeroAt.mul hopen hz₀ hg23_cd hdb2_cd hdb2_jet)
    have j2 := (mul_r hdg33_cd hb3_cd hdg33_jet).add hopen hz₀ (hdg33_cd.mul hb3_cd)
      (hg33_cd.mul hdb3_cd) (Jet4ZeroAt.mul hopen hz₀ hg33_cd hdb3_cd hdb3_jet)
    exact (j1.add hopen hz₀ c1 c2 j2).neg hopen hz₀ (c1.add c2)
  have hdg11_jet : Jet4ZeroAt (m + 1) z₀ (fun z => linJetMetric4 J₀ δJ z 1 1) := by
    have heq : (fun z => linJetMetric4 J₀ δJ z 1 1) =
        fun z => ((jetBeta2 J₀ z) ^ 2 * linJetMetric4 J₀ δJ z 2 2 +
            (2 * jetGamma22 J₀ z * jetBeta2 J₀ z + 2 * jetGamma23 J₀ z * jetBeta3 J₀ z) * jetBeta2 δJ z) +
          ((2 * jetBeta2 J₀ z * jetBeta3 J₀ z) * linJetMetric4 J₀ δJ z 2 3 +
            ((jetBeta3 J₀ z) ^ 2 * linJetMetric4 J₀ δJ z 3 3 +
              (2 * jetGamma23 J₀ z * jetBeta2 J₀ z + 2 * jetGamma33 J₀ z * jetBeta3 J₀ z) * jetBeta3 δJ z)) := by
      ext z; simp [linJetMetric4]; ring
    rw [heq]; simp only [congrFun h22_eq, congrFun h23_eq, congrFun h33_eq]
    have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have ca := ((hc2.mul hg22_cd).mul hb2_cd).add ((hc2.mul hg23_cd).mul hb3_cd)
    have cb := ((hc2.mul hg23_cd).mul hb2_cd).add ((hc2.mul hg33_cd).mul hb3_cd)
    have c23 := (hc2.mul hb2_cd).mul hb3_cd
    have jA := (Jet4ZeroAt.mul hopen hz₀ (hb2_cd.pow 2) hdg22_cd hdg22_jet).add hopen hz₀
      ((hb2_cd.pow 2).mul hdg22_cd) (ca.mul hdb2_cd)
      (Jet4ZeroAt.mul hopen hz₀ ca hdb2_cd hdb2_jet)
    have jC := (Jet4ZeroAt.mul hopen hz₀ (hb3_cd.pow 2) hdg33_cd hdg33_jet).add hopen hz₀
      ((hb3_cd.pow 2).mul hdg33_cd) (cb.mul hdb3_cd)
      (Jet4ZeroAt.mul hopen hz₀ cb hdb3_cd hdb3_jet)
    have jB := (Jet4ZeroAt.mul hopen hz₀ c23 hdg23_cd hdg23_jet).add hopen hz₀
      (c23.mul hdg23_cd) (((hb3_cd.pow 2).mul hdg33_cd).add (cb.mul hdb3_cd)) jC
    exact jA.add hopen hz₀ (((hb2_cd.pow 2).mul hdg22_cd).add (ca.mul hdb2_cd))
      ((c23.mul hdg23_cd).add (((hb3_cd.pow 2).mul hdg33_cd).add (cb.mul hdb3_cd))) jB
  have hsym : ∀ r s : Fin 4,
      (fun z => linJetMetric4 J₀ δJ z r s) = (fun z => linJetMetric4 J₀ δJ z s r) := by
    intro r s; ext z; exact (isSymm_linJetMetric4 J₀ δJ z).apply s r
  fin_cases a <;> fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact Jet4ZeroAt.zero _ _
  · exact hdom_jet
  · exact Jet4ZeroAt.zero _ _
  · exact Jet4ZeroAt.zero _ _
  · rw [hsym 1 0]; exact hdom_jet
  · exact hdg11_jet
  · exact hds2_jet
  · exact hds3_jet
  · exact Jet4ZeroAt.zero _ _
  · rw [hsym 2 1]; exact hds2_jet
  · rw [h22_eq]; exact hdg22_jet
  · rw [h23_eq]; exact hdg23_jet
  · exact Jet4ZeroAt.zero _ _
  · rw [hsym 3 1]; exact hds3_jet
  · rw [hsym 3 2, h23_eq]; exact hdg23_jet
  · rw [h33_eq]; exact hdg33_jet

end TruthMines.SubextremalKerrHorizonGluing
