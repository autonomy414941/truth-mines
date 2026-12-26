module

public import TruthMines.Results.SubWeyl.Coefficient

/-!
# Derivatives of the stationary integral

Removing the critical value makes one frequency derivative introduce
a factor x - x(z). Against the phase, integration by parts replaces
this factor times the frequency by an amplitude derivative. Thus each
differentiation is an exact sum of three integrals of the same form.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set MeasureTheory Real
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Chart E} {S : Saddle P} {W : Coeff E}

def prodCoeff (W V : Coeff E) : Coeff E := fun p x => W p x * V p x

def integrand (S : Saddle P) (e : E) (p : ℝ) (b : ℝ → ℂ) (W : Coeff E)
    (z x : ℝ) := wave (p * S.reduced e z x) * (b x * W (e,z) x)

def critical (S : Saddle P) (e : E) (p : ℝ) (b : ℝ → ℂ) (W : Coeff E)
    (z : ℝ) := oscInt p (S.reduced e z) (fun x => b x * W (e,z) x)

variable {b : ℝ → ℂ} {e : E} {z p : ℝ}

theorem integrand_joint (S : Saddle P) (e : E) (p : ℝ) (hb : Smooth b) (hW : Joint W) :
    Joint (integrand S e p b W) := by
  have h := S.reduced_smooth e
  have h' := hW.section_z e
  unfold Joint at h h'
  exact (wave_smooth.comp (contDiff_const.mul h)).mul ((hb.1.comp contDiff_snd).mul h')

theorem critical_rep (S : Saddle P) (e : E) (p : ℝ) (b : ℝ → ℂ) (W : Coeff E)
    {K : Set ℝ} (hk : tsupport b ⊆ K) :
    critical S e p b W = fun z => ∫ x in K, integrand S e p b W z x := by
  ext1 z
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [integrand,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport b from fun he => hx (hk he))]

theorem critical_smooth (S : Saddle P) (e : E) (p : ℝ) (hb : Smooth b) (hW : Joint W) :
    ContDiff ℝ ∞ (critical S e p b W) := by
  rw [critical_rep S e p b W (Subset.refl _)]
  exact (integrand_joint S e p hb hW).integral_smooth hb.2.isCompact

namespace Zone

variable (Z : Zone S)

def Good (e : E) (z : ℝ) : Prop :=
  deriv (P.f e) (S.x e z) = z ∧ ∀ x ∈ Z.K,
    (↑(deriv (S.reduced e z) x) : ℂ) * Z.R (e,z) x = ↑(x-S.x e z)

theorem point_deriv (h : Z.Good e z) (p : ℝ) (b : ℝ → ℂ) (hW : Joint W) (x : ℝ)
    (hx : x ∈ Z.K) :
    deriv (fun u => integrand S e p b W u x) z =
      wave (p * S.reduced e z x) * (b x * dz W (e,z) x +
      (-spin p) * ((↑(deriv (S.reduced e z) x) : ℂ) * (b x * prodCoeff W Z.R (e,z) x))) := by
  have h₁ := wave_deriv p (((S.reduced_smooth e).eval x).differentiable (by simp) z)
  have h₂ := ((((hW.section_z e).eval x).differentiable (by simp) z).hasDerivAt).const_mul (b x)
  refine (h₁.mul h₂).deriv.trans ?_
  rw [S.reduced_dz _ _ _ h.1, Complex.ofReal_neg, ← h.2 x hx]
  simp only [prodCoeff,dz]
  ring

theorem derivative (h : Z.Good e z) (p : ℝ) (hb : Smooth b)
    (hk : tsupport b ⊆ Z.K) (hW : Joint W) :
    deriv (critical S e p b W) z =
      critical S e p b (dz W) z +
      (critical S e p (deriv b) (prodCoeff W Z.R) z +
        critical S e p b (dx (prodCoeff W Z.R)) z) := by
  let U := prodCoeff W Z.R
  let q := (e,z)
  let φ := S.reduced e z
  let a := fun x => b x * U q x
  let B := fun x => b x * dz W q x
  let D := fun x => (↑(deriv φ x) : ℂ) * a x
  have hφ : ContDiff ℝ ∞ φ := (S.reduced_smooth e).slice z
  have hU : Joint U := hW.product Z.smooth
  have ha : Smooth a := hb.mul (hU.slice q)
  have hB : Smooth B := hb.mul (hW.zsmooth.slice q)
  have hD : Smooth D := ha.deriv_phase hφ
  have he : deriv (critical S e p b W) z =
      oscInt p φ (fun x => B x + (-spin p)*D x) := by
    rw [critical_rep S e p b W hk,param_deriv (integrand_joint S e p hb hW) Z.ck]
    unfold oscInt
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Z.K)
      (f := fun x => wave (p*φ x) * (B x + -spin p*D x))]
    · refine setIntegral_congr_fun Z.ck.measurableSet fun x hx => Z.point_deriv h p b hW x hx
    · intro x hx
      have hx' : x ∉ tsupport b := fun he => hx (hk he)
      simp [B,D,a,image_eq_zero_of_notMem_tsupport hx']
  rw [he,osc_add p hφ hB (hD.left contDiff_const),osc_scale,neg_mul]
  have hiv : oscInt p φ (deriv a) = -(spin p * oscInt p φ D) := osc_ibp p hφ ha
  have hd : deriv a = fun x => deriv b x * U q x + b x * deriv (U q) x :=
    funext fun x => deriv_fun_mul (hb.1.differentiable (by simp) _) (hU.diff q x)
  rw [← hiv,hd,osc_add p hφ (hb.dx.mul (hU.slice q)) (hb.mul (hU.dx.slice q))]
  rfl

theorem derivative_jet (he : e ∈ Z.A) (hz : z ∈ Z.I)
    (p : ℝ) (hb : Smooth b) (hk : tsupport b ⊆ Z.K) (hW : Joint W) (j : ℕ) :
    iteratedDeriv (j+1) (critical S e p b W) z =
      iteratedDeriv j (critical S e p b (dz W)) z +
      (iteratedDeriv j (critical S e p (deriv b) (prodCoeff W Z.R)) z +
        iteratedDeriv j (critical S e p b (dx (prodCoeff W Z.R))) z) := by
  let U := prodCoeff W Z.R
  have hU : Joint U := hW.product Z.smooth
  have hD : Joint (dx U) := hU.dx
  have h₁ := critical_smooth S e p hb hW.zsmooth
  have h₂ := critical_smooth S e p hb.dx hU
  have h₃ := critical_smooth S e p hb hD
  have hh : deriv (critical S e p b W) =ᶠ[𝓝 z] fun u => critical S e p b (dz W) u +
      (critical S e p (deriv b) U u + critical S e p b (dx U) u) :=
    (Z.valid e he z hz).mono fun _ h => Z.derivative h p hb hk hW
  rw [iteratedDeriv_succ',hh.iteratedDeriv_eq j,
    iteratedDeriv_fun_add (h₁.contDiffAt.of_le (by simp))
      ((h₂.add h₃).contDiffAt.of_le (by simp)),
    iteratedDeriv_fun_add (h₂.contDiffAt.of_le (by simp)) (h₃.contDiffAt.of_le (by simp))]

end Zone

end TruthMines.Results.SubWeyl
