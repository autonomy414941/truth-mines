module

public import TruthMines.Results.WeylBlackLens.Reduction
public import TruthMines.Results.WeylBlackLens.Statement.Exterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The nonnegative source in the divergence of the squared lapse
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

variable {b : ℝ}

private theorem jet_C1 {f g r : Plane → Mat}
    (hf : ∀ q, 0 < q.1 → HasFDerivAt f (jet (g q) (r q)) q)
    (hg : ∀ q, 0 < q.1 → ContinuousAt g q)
    (hr : ∀ q, 0 < q.1 → ContinuousAt r q)
    (hp : 0 < p.1) : ContDiffAt ℝ 1 f p := by
  refine contDiffAt_one_iff.mpr ⟨fun q => jet (g q) (r q),{q | 0 < q.1},nearby hp,?_,hf⟩
  intro q hq
  let Y := ContinuousLinearMap.smulRightL ℝ Plane Mat (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let X := ContinuousLinearMap.smulRightL ℝ Plane Mat (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact ((Y.continuous.continuousAt.comp (hg q hq)).add
    (X.continuous.continuousAt.comp (hr q hq))).continuousWithinAt

theorem Chart.gram_C2 (h : w.Chart S) (hp : 0 < p.1) : ContDiffAt ℝ 2 w.g p := by
  have h₀ : ContDiffAt ℝ 1 w.g p :=
    jet_C1 (fun _ hq => h.gram_rate hq) (fun _ hq => (h.diff_dg hq 0).continuousAt)
      (fun _ hq => (h.diff_dg hq 1).continuousAt) hp
  have h₁ (a : Fin 2) : ContDiffAt ℝ 1 (w.flux a) p := by
    fin_cases a
    · exact jet_C1 (fun q hq => h.Ujet q (interior S hq))
        (fun q hq => (h.regular q (interior S hq)).1)
        (fun q hq => (h.regular q (interior S hq)).2.1) hp
    · exact jet_C1 (fun q hq => h.Vjet q (interior S hq))
        (fun q hq => (h.regular q (interior S hq)).2.2.1)
        (fun q hq => (h.regular q (interior S hq)).2.2.2) hp
  have h₂ (a : Fin 2) : ContDiffAt ℝ 1 (w.dg a) p :=
    ((contDiffAt_fst.inv hp.ne').smul (h₁ a)).mul h₀
  let Y := ContinuousLinearMap.smulRightL ℝ Plane Mat (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let X := ContinuousLinearMap.smulRightL ℝ Plane Mat (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨fun q => jet (w.dg 0 q) (w.dg 1 q),⟨{q | 0 < q.1},nearby hp,fun _ hq => h.gram_rate hq⟩,?_⟩
  exact (Y.contDiff.contDiffAt.comp p (h₂ 0)).add (X.contDiff.contDiffAt.comp p (h₂ 1))

theorem Chart.inverse_C2 (h : w.Chart S) (hp : 0 < p.1) : ContDiffAt ℝ 2 w.inverseGram p := by
  let u := ((w.g p).isUnit_iff_isUnit_det.mpr (h.unit hp)).unit
  have hu : ContDiffAt ℝ 2 Ring.inverse (w.g p) := contDiffAt_ringInverse ℝ u
  unfold inverseGram
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact hu.comp p (h.gram_C2 hp)

theorem Chart.lapse_C2 (h : w.Chart S) (hc : w.TimeSlices b) (hp : 0 < p.1) :
    ContDiffAt ℝ 2 w.lapseSq p := by
  have hd : ContDiffAt ℝ 2 (fun q => w.inverseGram q 0 0) p :=
    (entry 0 0).contDiff.contDiffAt.comp p (h.inverse_C2 hp)
  exact (hd.inv (hc.temporal p hp).ne).neg

theorem Chart.diff_inv (h : w.Chart S) (hp : 0 < p.1) :
    DifferentiableAt ℝ w.inverseGram p := (h.inverse_C2 hp).differentiableAt (by simp)

theorem Chart.rate_inv (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    fderiv ℝ w.inverseGram p (dir a) = -p.1⁻¹ • (w.inverseGram p * w.flux a p) := by
  have he : (fun q => w.inverseGram q * w.g q) =ᶠ[𝓝 p] fun _ => (1 : Mat) := by
    filter_upwards [nearby hp] with q hq
    exact nonsing_inv_mul _ (h.unit hq)
  have ht := congrArg (fun d : Plane →L[ℝ] Mat => d (dir a) * (w.g p)⁻¹)
    (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_fun_mul' (h.diff_inv hp) (h.diff_g hp),_root_.add_apply,
    _root_.smul_apply,_root_.smul_apply,h.rate_g hp] at ht
  change (w.inverseGram p * w.dg a p + fderiv ℝ w.inverseGram p (dir a) * w.g p) *
    (w.g p)⁻¹ = _ at ht
  rw [add_mul,mul_assoc,mul_assoc,h.raised hp,mul_nonsing_inv _ (h.unit hp),mul_one,
    fderiv_fun_const,Pi.zero_apply,_root_.zero_apply,zero_mul] at ht
  rw [logRate,mul_smul_comm] at ht
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ht)

theorem Chart.inverse_flux_symm (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    (w.inverseGram p * w.flux a p)ᵀ = w.inverseGram p * w.flux a p := by
  have he : w.flux a p = p.1 • (w.dg a p * (w.g p)⁻¹) := by
    rw [h.raised hp,logRate,smul_inv_smul₀ hp.ne']
  rw [he,inverseGram,mul_smul_comm,transpose_smul,transpose_mul,transpose_mul,h.symmetric_dg hp,
    transpose_nonsing_inv,h.symmetry p hp.le,mul_assoc]
end Weyl

/-! ## The nonnegative quadratic terms from spatial projection -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

variable {b : ℝ}

theorem TimeSlices.sign (hc : w.TimeSlices b) (hp : 0 < p.1) : 0 < w.lapseSq p :=
  neg_pos.mpr (inv_lt_zero.mpr (hc.temporal p hp))

/-- Restore a zero time component by projection along the inverse
metric dual of dt. Test the projected column on a time slice. -/
theorem Chart.projection (h : w.Chart S) (hc : w.TimeSlices b) (hp : 0 < p.1)
    {M : Mat} (hs : Mᵀ = M) :
    0 ≤ (M * w.g p * M) 0 0 + w.lapseSq p * (M 0 0)^2 := by
  let t := w.lapseSq p * M 0 0
  let L := M + t • w.inverseGram p
  have hq := (hc.temporal p hp).ne
  have hz : L.col 0 0 = 0 := by
    change M 0 0 + t * w.inverseGram p 0 0 = 0
    dsimp [t,lapseSq]
    field_simp
    ring
  have hn : 0 ≤ (Lᵀ * (w.g p * L)) 0 0 := hc.spatial p hp _ hz
  have hinv : (w.inverseGram p)ᵀ = w.inverseGram p := by
    rw [inverseGram,transpose_nonsing_inv,h.symmetry p hp.le]
  have hl : Lᵀ = L := by simp only [L,transpose_add,transpose_smul,hs,hinv]
  rw [hl,← mul_assoc] at hn
  dsimp only [L] at hn
  rw [add_mul,smul_mul_assoc,show w.inverseGram p * w.g p = 1 from
      nonsing_inv_mul _ (h.unit hp),add_mul,Matrix.mul_add,Matrix.mul_add,mul_smul_comm,
    mul_assoc M (w.g p) (w.inverseGram p),show w.g p * w.inverseGram p = 1 from
      mul_nonsing_inv _ (h.unit hp),mul_one,smul_mul_assoc,one_mul,
    smul_mul_assoc,one_mul,smul_smul] at hn
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hn
  convert hn using 1
  dsimp [t,lapseSq]
  field_simp
  ring

theorem Chart.clock_lapse (h : w.Chart S) (hc : w.TimeSlices b) (hp : 0 < p.1) :
    0 ≤ w.g p 0 0 + w.lapseSq p := by
  simpa using! h.projection hc hp (Matrix.transpose_one (n := Fin 3) (α := ℝ))

/-- Time-time component of the left current. -/
def contraction (w : Weyl) (a : Fin 2) (p : Plane) :=
  (w.inverseGram p * w.flux a p) 0 0

def energy (w : Weyl) (a : Fin 2) (p : Plane) :=
  (w.inverseGram p * w.flux a p * w.flux a p) 0 0 +
    2 * w.lapseSq p * (w.contraction a p)^2

theorem Chart.energy_nonneg (h : w.Chart S) (hc : w.TimeSlices b) (hp : 0 < p.1)
    (a : Fin 2) : 0 ≤ w.energy a p := by
  have he := h.projection hc hp (h.inverse_flux_symm hp a)
  rw [mul_assoc,← mul_assoc (w.g p),show w.g p * w.inverseGram p = 1 from
      mul_nonsing_inv _ (h.unit hp),one_mul] at he
  unfold energy contraction
  linarith [mul_nonneg (hc.sign hp).le (sq_nonneg ((w.inverseGram p * w.flux a p) 0 0))]
end Weyl

/-! ## Scalar Mazur inequality directly in Gram variables -/

namespace Weyl

variable {w : Weyl} {S : Finset ℝ} {p : Plane}

variable {b : ℝ}

theorem Chart.diff_contraction (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    DifferentiableAt ℝ (w.contraction a) p :=
  diff_entry ((h.diff_inv hp).mul (h.diff_flux hp a)) 0 0

theorem Chart.rate_contraction (h : w.Chart S) (hp : 0 < p.1) (a : Fin 2) :
    fderiv ℝ (w.contraction a) p (dir a) =
      (w.inverseGram p * fderiv ℝ (w.flux a) p (dir a)) 0 0 -
        p.1⁻¹ * (w.inverseGram p * w.flux a p * w.flux a p) 0 0 := by
  unfold contraction
  rw [entry_rate ((h.diff_inv hp).fun_mul (h.diff_flux hp a)),fderiv_fun_mul' (h.diff_inv hp)
    (h.diff_flux hp a),_root_.add_apply,_root_.smul_apply,_root_.smul_apply,h.rate_inv hp]
  change (w.inverseGram p * _ + (-p.1⁻¹ • (w.inverseGram p * w.flux a p)) * w.flux a p) _ _ = _
  simp only [smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg]

/-- Weighted derivatives of the squared lapse. -/
def lapseFlux (w : Weyl) (a : Fin 2) (p : Plane) :=
  -(w.lapseSq p * w.lapseSq p * w.contraction a p)

theorem Chart.rate_lapse (h : w.Chart S) (hc : w.TimeSlices b) (hp : 0 < p.1)
    (a : Fin 2) : fderiv ℝ w.lapseSq p (dir a) = p.1⁻¹ * w.lapseFlux a p := by
  unfold lapseFlux lapseSq contraction
  rw [fderiv_fun_neg,_root_.neg_apply,inv_rate (diff_entry (h.diff_inv hp) 0 0)
    (hc.temporal p hp).ne,entry_rate (h.diff_inv hp),h.rate_inv hp,
    Matrix.smul_apply,smul_eq_mul,← inv_pow]
  ring

theorem Chart.diff_lapseFlux (h : w.Chart S) (hc : w.TimeSlices b) (hp : 0 < p.1)
    (a : Fin 2) : DifferentiableAt ℝ (w.lapseFlux a) p := by
  have hd := (h.lapse_C2 hc hp).differentiableAt (by simp)
  exact ((hd.mul hd).mul (h.diff_contraction hp a)).neg

theorem Chart.rate_lapseFlux (h : w.Chart S) (hc : w.TimeSlices b) (hp : 0 < p.1)
    (a : Fin 2) :
    fderiv ℝ (w.lapseFlux a) p (dir a) = (w.lapseSq p)^2 *
      (p.1⁻¹ * w.energy a p - (w.inverseGram p * fderiv ℝ (w.flux a) p (dir a)) 0 0) := by
  have hd := (h.lapse_C2 hc hp).differentiableAt (by simp)
  unfold lapseFlux
  rw [fderiv_fun_neg,_root_.neg_apply,
    fderiv_fun_mul (hd.fun_mul hd) (h.diff_contraction hp a),fderiv_fun_mul hd hd]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    h.rate_lapse hc hp,h.rate_contraction hp,lapseFlux,energy]
  ring

/-- The correction before imposing vacuum is the contraction with
the same source that appears in the cyclic Ricci block. -/
theorem Chart.lapse_divergence (h : w.Chart S) (hc : w.TimeSlices b) (hp : 0 < p.1) :
    fderiv ℝ (w.lapseFlux 0) p (dir 0) + fderiv ℝ (w.lapseFlux 1) p (dir 1) =
      (w.lapseSq p)^2 * (p.1⁻¹ * (w.energy 0 p + w.energy 1 p) -
        (w.inverseGram p * (w.Uy p + w.Vx p)) 0 0) := by
  rw [h.rate_lapseFlux hc hp,h.rate_lapseFlux hc hp]
  simp only [flux,cons_val_zero,cons_val_one,(h.Ujet p (interior S hp)).fderiv,
    (h.Vjet p (interior S hp)).fderiv,jet_dir,Matrix.mul_add,Matrix.add_apply]
  ring

theorem Vacuum.lapse_subharmonic (h : w.Vacuum S) (hc : w.TimeSlices b) (hp : 0 < p.1) :
    0 ≤ fderiv ℝ (w.lapseFlux 0) p (dir 0) + fderiv ℝ (w.lapseFlux 1) p (dir 1) := by
  rw [h.lapse_divergence hc hp,h.divergence p hp,mul_zero,Matrix.zero_apply,sub_zero]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (inv_pos.mpr hp).le
    (add_nonneg (h.energy_nonneg hc hp 0) (h.energy_nonneg hc hp 1)))
end Weyl

end

end TruthMines.Results.WeylBlackLens
