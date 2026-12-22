module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.MazurDivergence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The scalar vacuum Ernst equations are matrix-current conservation

The norm equation and the actual weighted twist equation are the two
components of the Euler–Lagrange equation of the hyperbolic-plane
sigma model. We identify them with conservation of the potential
matrix current used in the Mazur identity.
-/

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

open Matrix Set Filter
open scoped BigOperators ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The scalar norm component of the weighted harmonic-map Ernst equation. -/
@[expose] public def normResidual (e : ι → E) (w : ι → E → ℝ) (f u : E → ℝ) (x : E) : ℝ :=
  f x * weightedLaplacian e w f x - ∑ i, w i x * (directional (e i) f x) ^ 2 +
    ∑ i, w i x * (directional (e i) u x) ^ 2

/-- The weighted hyperbolic twist flux. -/
@[expose] public def twistFlux (e : ι → E) (f u : E → ℝ) (i : ι) (x : E) : ℝ :=
  directional (e i) u x / (f x) ^ 2

/-- The scalar twist component, in its conservative form. -/
@[expose] public def twistResidual (e : ι → E) (w : ι → E → ℝ) (f u : E → ℝ) (x : E) : ℝ :=
  weightedDivergence e w (twistFlux e f u) x

private def logFlux (e : ι → E) (f : E → ℝ) (i : ι) (x : E) : ℝ :=
  directional (e i) f x / f x

private theorem dr_add (v : E) {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    directional v (fun y => a y + b y) x = directional v a x + directional v b x := by
  rw [directional, fderiv_fun_add ha hb]
  rfl

private theorem dr_sub (v : E) {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    directional v (fun y => a y - b y) x = directional v a x - directional v b x := by
  rw [directional, fderiv_fun_sub ha hb]
  rfl

private theorem dr_mul (v : E) {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    directional v (fun y => a y * b y) x = directional v a x * b x + a x * directional v b x := by
  unfold directional
  rw [fderiv_fun_mul ha hb]
  change a x * (fderiv ℝ b x) v + b x * (fderiv ℝ a x) v = _
  ring

private theorem dr_sq (v : E) {a : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x) :
    directional v (fun y => (a y) ^ 2) x = 2 * a x * directional v a x := by
  simp_rw [pow_two]
  rw [dr_mul v ha ha]
  ring

private theorem dr_inv (v : E) {a : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (h : a x ≠ 0) :
    directional v (fun y => (a y)⁻¹) x = -(directional v a x) / (a x) ^ 2 := by
  change (fderiv ℝ (Inv.inv ∘ a) x) v = _
  rw [((hasFDerivAt_inv' (𝕜 := ℝ) h).comp x ha.hasFDerivAt).fderiv]
  change -((a x)⁻¹ * directional v a x * (a x)⁻¹) = _
  field_simp

private theorem diff_div {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (h : b x ≠ 0) :
    DifferentiableAt ℝ (fun y => a y / b y) x := by
  have hi : DifferentiableAt ℝ (fun y => (b y)⁻¹) x := (differentiableAt_inv (𝕜 := ℝ) h).comp x hb
  simp only [div_eq_mul_inv]
  exact ha.mul hi

private theorem dr_div (v : E) {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (h : b x ≠ 0) :
    directional v (fun y => a y / b y) x =
      (directional v a x * b x - a x * directional v b x) / (b x) ^ 2 := by
  simp_rw [div_eq_mul_inv]
  have hb' : DifferentiableAt ℝ (fun y => (b y)⁻¹) x := (differentiableAt_inv (𝕜 := ℝ) h).comp x hb
  rw [dr_mul v ha hb', dr_inv v hb h]
  field_simp
  ring

private theorem d_entry (v : E) {A : E → Mat} {x : E} (hA : DifferentiableAt ℝ A x) (i j : Fin 2) :
    directional v (fun y => A y i j) x = directional v A x i j :=
  directional_compL v (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap hA

private theorem potential_differentiableAt {f u : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (h : f x ≠ 0) :
    DifferentiableAt ℝ (fun y => potential (f y) (u y)) x := by
  let a (y : E) := 1 / f y
  let b (y : E) := u y / f y
  let c (y : E) := f y + (u y) ^ 2 / f y
  let B (i j : Fin 2) : Mat := Matrix.single i j 1
  have he : (fun y => potential (f y) (u y)) = fun y =>
      (a y • B 0 0 + b y • B 0 1) + (b y • B 1 0 + c y • B 1 1) := by
    funext y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, B, potential]
  have ha : DifferentiableAt ℝ a x := diff_div (a := fun _ => 1) (differentiableAt_const _) hf h
  have hb : DifferentiableAt ℝ b x := diff_div hu hf h
  have hc : DifferentiableAt ℝ c x := hf.add (diff_div (hu.pow 2) hf h)
  rw [he]
  exact ((ha.smul_const _).add (hb.smul_const _)).add ((hb.smul_const _).add (hc.smul_const _))

omit [Fintype ι] in
private theorem current_formula (e : ι → E) {f u : E → ℝ} {x : E} (i : ι)
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (h : f x ≠ 0) :
    current e f u i x =
      let L := logFlux e f i x
      let K := twistFlux e f u i x
      !![-L - u x * K, ((f x)^2 - (u x)^2) * K - 2 * u x * L;
         K, L + u x * K] := by
  let P (y : E) := potential (f y) (u y)
  have hP : DifferentiableAt ℝ P x := potential_differentiableAt hf hu h
  have h1 : DifferentiableAt ℝ (fun _ : E => (1 : ℝ)) x := differentiableAt_const _
  have d11 : directional (e i) P x 0 0 = -(directional (e i) f x) / (f x) ^ 2 := by
    rw [← d_entry (e i) hP]
    change directional (e i) (fun y => 1 / f y) x = _
    rw [dr_div (e i) h1 hf h]
    simp [directional]
  have d12 : directional (e i) P x 0 1 =
      (directional (e i) u x * f x - u x * directional (e i) f x) / (f x) ^ 2 := by
    rw [← d_entry (e i) hP]
    exact dr_div (e i) hu hf h
  have d21 : directional (e i) P x 1 0 = directional (e i) P x 0 1 := by
    rw [← d_entry (e i) hP, ← d_entry (e i) hP]
    rfl
  have d22 : directional (e i) P x 1 1 =
      directional (e i) f x +
        (2 * u x * directional (e i) u x * f x - (u x)^2 * directional (e i) f x) / (f x)^2 := by
    rw [← d_entry (e i) hP]
    change directional (e i) (fun y => f y + (u y)^2 / f y) x = _
    have hu₂ : DifferentiableAt ℝ (fun y => (u y)^2) x := hu.pow 2
    have hud : DifferentiableAt ℝ (fun y => (u y)^2 / f y) x := diff_div hu₂ hf h
    rw [dr_add (e i) hf hud, dr_div (e i) hu₂ hf h, dr_sq (e i) hu]
  unfold current
  change inversePotential (f x) (u x) * directional (e i) P x = _
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [inversePotential, Matrix.mul_apply, Fin.sum_univ_two, d11, d12, d21, d22, logFlux, twistFlux] <;>
    field_simp <;> ring

private theorem div_entry (e : ι → E) (w : ι → E → ℝ) {J : ι → E → Mat} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hJ : ∀ i, DifferentiableAt ℝ (J i) x)
    (a b : Fin 2) :
    weightedDivergence e w J x a b =
      weightedDivergence e w (fun i y => J i y a b) x := by
  let L : Mat →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  unfold weightedDivergence
  change L (∑ i, directional (e i) (fun y => w i y • J i y) x) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (d_entry (e i) ((hw i).smul (hJ i)) a b).symm

private theorem div_add (e : ι → E) (w : ι → E → ℝ) {A B : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hA : ∀ i, DifferentiableAt ℝ (A i) x)
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) :
    weightedDivergence e w (fun i y => A i y + B i y) x =
      weightedDivergence e w A x + weightedDivergence e w B x := by
  unfold weightedDivergence
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_add]
  exact dr_add (e i) ((hw i).mul (hA i)) ((hw i).mul (hB i))

private theorem div_sub (e : ι → E) (w : ι → E → ℝ) {A B : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hA : ∀ i, DifferentiableAt ℝ (A i) x)
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) :
    weightedDivergence e w (fun i y => A i y - B i y) x =
      weightedDivergence e w A x - weightedDivergence e w B x := by
  unfold weightedDivergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_sub]
  exact dr_sub (e i) ((hw i).mul (hA i)) ((hw i).mul (hB i))

private theorem div_mul (e : ι → E) (w : ι → E → ℝ) {a : E → ℝ} {J : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (ha : DifferentiableAt ℝ a x)
    (hJ : ∀ i, DifferentiableAt ℝ (J i) x) :
    weightedDivergence e w (fun i y => a y * J i y) x =
      a x * weightedDivergence e w J x + ∑ i, w i x * directional (e i) a x * J i x := by
  unfold weightedDivergence
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_eq_mul, mul_left_comm (w i _) (a _)]
  have h : DifferentiableAt ℝ (fun y => w i y * J i y) x := (hw i).mul (hJ i)
  rw [dr_mul (e i) ha h]
  ring

private theorem div_log_add_twist (e : ι → E) (w : ι → E → ℝ) {f u : E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hf : ContDiffAt ℝ 2 f x) (h : f x ≠ 0) :
    weightedDivergence e w (logFlux e f) x +
      ∑ i, w i x * directional (e i) u x * twistFlux e f u i x =
        normResidual e w f u x / (f x) ^ 2 := by
  have hf' := hf.differentiableAt (by decide)
  let a (y : E) := (f y)⁻¹
  have ha : DifferentiableAt ℝ a x := (differentiableAt_inv (𝕜 := ℝ) h).comp x hf'
  have hDf (i : ι) : DifferentiableAt ℝ (directional (e i) f) x :=
    (directional_contDiffAt (n := 1) (e i) hf).differentiableAt (by decide)
  have he : logFlux e f = fun i y => a y * directional (e i) f y := by
    funext i y
    simp only [logFlux, a, div_eq_mul_inv, mul_comm]
  rw [he, div_mul e w hw ha hDf]
  have hsum : ∑ i, w i x * directional (e i) a x * directional (e i) f x =
    (-1 / (f x)^2) * ∑ i, w i x * (directional (e i) f x)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show a = (fun y => (f y)⁻¹) from rfl, dr_inv (e i) hf' h]
    ring
  have hsum₂ : ∑ i, w i x * directional (e i) u x * twistFlux e f u i x =
    (1 / (f x)^2) * ∑ i, w i x * (directional (e i) u x)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold twistFlux
    ring
  rw [hsum, hsum₂]
  change (f x)⁻¹ * weightedLaplacian e w f x + _ + _ = _
  unfold normResidual
  field_simp
  ring

private theorem div_neg (e : ι → E) (w : ι → E → ℝ) {J : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hJ : ∀ i, DifferentiableAt ℝ (J i) x) :
    weightedDivergence e w (fun i y => -J i y) x = -weightedDivergence e w J x := by
  have hz : weightedDivergence e w (fun _ _ => (0 : ℝ)) x = 0 := by
    simp [weightedDivergence, directional]
  have hZ : ∀ i : ι, DifferentiableAt ℝ (fun _ : E => (0 : ℝ)) x :=
    fun _ => differentiableAt_const _
  simpa only [zero_sub, hz] using div_sub e w (A := fun _ _ => (0 : ℝ)) (B := J) hw hZ hJ

/-- On the genuine positive-norm orbit space, conservation of the left
matrix current is equivalent to both scalar vacuum Ernst residuals
vanishing. The weight and the derivative are the same as in the Mazur
comparison identity. -/
public theorem current_conservation_iff (e : ι → E) (w : ι → E → ℝ) {U : Set E} (hU : IsOpen U)
    (f u : E → ℝ) (hf : ContDiffOn ℝ 2 f U) (hu : ContDiffOn ℝ 2 u U)
    (hp : ∀ y ∈ U, 0 < f y) (hw : ∀ i, DifferentiableOn ℝ (w i) U) {x : E} (hx : x ∈ U) :
    weightedDivergence e w (current e f u) x = 0 ↔
      normResidual e w f u x = 0 ∧ twistResidual e w f u x = 0 := by
  let L := logFlux e f
  let K := twistFlux e f u
  let a (y : E) := (f y)^2 - (u y)^2
  let b (y : E) := 2 * u y
  let n := twistResidual e w f u x
  let m := normResidual e w f u x / (f x)^2
  let W := weightedDivergence (F := ℝ) e w
  let C (i : ι) (y : E) : Mat :=
    !![-(L i y + u y * K i y), a y * K i y - b y * L i y; K i y, L i y + u y * K i y]
  have hfₓ := hf.contDiffAt (hU.mem_nhds hx)
  have huₓ := hu.contDiffAt (hU.mem_nhds hx)
  have hf0 := ne_of_gt (hp x hx)
  have hfd := hfₓ.differentiableAt (by decide)
  have hud := huₓ.differentiableAt (by decide)
  have hW (i : ι) := (hw i).differentiableAt (hU.mem_nhds hx)
  have hL (i : ι) : DifferentiableAt ℝ (L i) x :=
    diff_div ((directional_contDiffAt (n := 1) (e i) hfₓ).differentiableAt (by decide)) hfd hf0
  have hK (i : ι) : DifferentiableAt ℝ (K i) x :=
    diff_div ((directional_contDiffAt (n := 1) (e i) huₓ).differentiableAt (by decide))
      (hfd.pow 2) (pow_ne_zero _ hf0)
  have ha : DifferentiableAt ℝ a x := (hfd.pow 2).sub (hud.pow 2)
  have hb : DifferentiableAt ℝ b x := (differentiableAt_const (2 : ℝ)).mul hud
  have hJ (i : ι) : DifferentiableAt ℝ (current e f u i) x :=
    ((inversePotential_contDiffAt hfₓ huₓ hf0).differentiableAt (by decide)).mul
      ((directional_contDiffAt (n := 1) (e i) (potential_contDiffAt hfₓ huₓ hf0)).differentiableAt (by decide))
  have hC (i : ι) : current e f u i =ᶠ[𝓝 x] C i := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hh := current_formula e (f := f) (u := u) (x := y) i
      ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide))
      ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide)) (ne_of_gt (hp y hy))
    rw [hh]
    change !![-L i y - u y * K i y, a y * K i y - b y * L i y; K i y, L i y + u y * K i y] = _
    rw [show -L i y - u y * K i y = -(L i y + u y * K i y) by ring]
  have hm :
      W L x + ∑ i, w i x * directional (e i) u x * K i x = m :=
    div_log_add_twist e w (f := f) (u := u) hW hfₓ hf0
  have huK (i : ι) : DifferentiableAt ℝ (fun y => u y * K i y) x := hud.mul (hK i)
  have hM : W (fun i y => L i y + u y * K i y) x = m + u x * n := by
    dsimp only [W] at *
    rw [div_add e w hW hL huK, div_mul e w hW hud hK]
    change weightedDivergence e w L x + (u x * n + ∑ i, w i x * directional (e i) u x * K i x) = _
    rw [← hm]
    ring
  have hda (i : ι) : directional (e i) a x =
      2 * f x * directional (e i) f x - 2 * u x * directional (e i) u x := by
    unfold a
    have hf₂ : DifferentiableAt ℝ (fun y => (f y)^2) x := hfd.pow 2
    have hu₂ : DifferentiableAt ℝ (fun y => (u y)^2) x := hud.pow 2
    rw [dr_sub (e i) hf₂ hu₂, dr_sq (e i) hfd, dr_sq (e i) hud]
  have hdb (i : ι) : directional (e i) b x = 2 * directional (e i) u x := by
    unfold b
    rw [dr_mul (e i) (differentiableAt_const _) hud]
    simp [directional]
  have hCross :
      (∑ i, w i x * directional (e i) a x * K i x) -
        (∑ i, w i x * directional (e i) b x * L i x) =
      -(2 * u x) * ∑ i, w i x * directional (e i) u x * K i x := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hda i, hdb i]
    unfold L K logFlux twistFlux
    field_simp
    ring
  have hMN : W (fun i y => a y * K i y - b y * L i y) x = a x * n - 2 * u x * m := by
    dsimp only [W] at *
    have haK (i : ι) : DifferentiableAt ℝ (fun y => a y * K i y) x := ha.mul (hK i)
    have hbL (i : ι) : DifferentiableAt ℝ (fun y => b y * L i y) x := hb.mul (hL i)
    rw [div_sub e w hW haK hbL, div_mul e w hW ha hK, div_mul e w hW hb hL]
    let s := ∑ i, w i x * directional (e i) a x * K i x
    let t := ∑ i, w i x * directional (e i) b x * L i x
    change (a x * n + s) - (2 * u x * weightedDivergence e w L x + t) = _
    calc
      _ = a x * n - 2 * u x * weightedDivergence e w L x + (s - t) := by ring
      _ = a x * n - 2 * u x * (weightedDivergence e w L x +
          ∑ i, w i x * directional (e i) u x * K i x) := by
            rw [show s - t = _ from hCross]
            ring
      _ = _ := by rw [hm]
  have hEntry (j k : Fin 2) :
      weightedDivergence e w (current e f u) x j k = W (fun i y => C i y j k) x := by
    rw [div_entry e w hW hJ]
    unfold W weightedDivergence
    apply Finset.sum_congr rfl
    intro i _
    unfold directional
    have hh : (fun y => w i y • current e f u i y j k) =ᶠ[𝓝 x]
        (fun y => w i y • C i y j k) :=
      (hC i).mono (fun y hy => congrArg (fun A : Mat => w i y • A j k) hy)
    rw [hh.fderiv_eq]
  have hMat : weightedDivergence e w (current e f u) x =
      !![-(m + u x * n), a x * n - 2 * u x * m; n, m + u x * n] := by
    ext j k
    rw [hEntry j k]
    fin_cases j <;> fin_cases k
    · change W (fun i y => -(L i y + u y * K i y)) x = -(m + u x * n)
      have hL₁ (i : ι) : DifferentiableAt ℝ (fun y => L i y + u y * K i y) x := (hL i).add (huK i)
      change weightedDivergence e w (fun i y => -(L i y + u y * K i y)) x = _
      rw [div_neg e w hW hL₁]
      exact congrArg Neg.neg hM
    · exact hMN
    · rfl
    · exact hM
  rw [hMat]
  constructor
  · intro h
    have hn : n = 0 := congrFun (congrFun h 1) 0
    have hd : m + u x * n = 0 := congrFun (congrFun h 1) 1
    rw [hn, mul_zero, add_zero] at hd
    exact ⟨(div_eq_zero_iff.mp hd).resolve_right (pow_ne_zero _ hf0), hn⟩
  · rintro ⟨hh, hn⟩
    have hm0 : m = 0 := by unfold m; rw [hh, zero_div]
    change n = 0 at hn
    rw [hm0, hn]
    ext j k
    fin_cases j <;> fin_cases k <;> simp

end
end TruthMines.Core.Geometry.Lorentzian.Ernst
