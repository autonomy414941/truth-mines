module

public import TruthMines.Results.SpherePackingArc.Boundary
public import TruthMines.Results.SpherePackingArc.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open SpherePackingPW

namespace SpherePackingArc

open Real
variable {n d : ℕ} {L : Submodule ℤ (Euc n)} {S : Finset (Euc n)} {r : ℝ}

def sep (L : Submodule ℤ (Euc n)) (S : Finset (Euc n)) (r : ℝ) : Prop :=
  ∀ v ∈ L, ∀ x ∈ S, ∀ y ∈ S, (v ≠ 0 ∨ x ≠ y) → r ≤ ‖v+x-y‖

def period (e : Indices d ≃+ L) (c : ℝ) : Indices d →+ Euc n where
  toFun g := c • (e g : Euc n)
  map_zero' := by simp
  map_add' := by intro g h; simp [smul_add]

def motif (S : Finset (Euc n)) (c : ℝ) (i : S) := c • (i : Euc n)

private def offSet (L : Submodule ℤ (Euc n)) (S : Finset (Euc n)) : Set (L × S × S) :=
  {p | (p.1 : Euc n) ≠ 0 ∨ p.2.1 ≠ p.2.2}

private def kernel (L : Submodule ℤ (Euc n)) (S : Finset (Euc n))
    (c : ℝ) (z : ℂ) (p : L × S × S) : ℂ :=
  complexGauss z (c • ((p.1 : Euc n) + p.2.1 - p.2.2))

private lemma diagonal (L : Submodule ℤ (Euc n)) (S : Finset (Euc n))
    (c : ℝ) (z : ℂ) :
    HasSum ((kernel L S c z) ∘ (Subtype.val : ↥(offSet L S)ᶜ → L × S × S))
      (S.card : ℂ) := by
  let e : S ≃ ↥(offSet L S)ᶜ := {
    toFun i := ⟨(0,i,i), by simp [offSet]⟩
    invFun p := p.val.2.1
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨v,i,j⟩,h⟩
      have h0 : v = 0 := Subtype.ext (by
        by_contra hv
        exact h (Or.inl hv))
      have hij : i = j := by by_contra hne; exact h (Or.inr hne)
      subst v
      subst j
      rfl }
  apply e.hasSum_iff.mp
  have H : HasSum (fun _ : S => (1:ℂ)) (S.card : ℂ) := by
    simpa using hasSum_fintype (fun _ : S => (1:ℂ))
  apply H.congr_fun
  intro i
  simp [e, kernel, complexGauss]

private lemma normalized_transform {m q : ℝ} (P : CrossingPair m q) (z : ℂ) :
    laplaceComplex m P.normalize.μ z =
      laplaceComplex m P.μ (↑(P.supM ^ (1/m)) * z) := by
  let u := P.supM ^ (1/m)
  change (∫ x : ℝ, Complex.exp (-(m:ℂ) * z * (x:ℂ)) ∂(P.μ.map fun x : ℝ => u*x)) = _
  rw [integral_map (show Measurable (fun x : ℝ => u*x) from measurable_const.mul measurable_id).aemeasurable
    (show Continuous (fun x : ℝ => Complex.exp (-(m:ℂ) * z * (x:ℂ))) by fun_prop).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro x
  dsimp [u]
  rw [Complex.ofReal_mul]
  congr 1
  ring

private lemma kernel_scaled (v : Euc n) {m u : ℝ} (hm : 0 < m) (hu : 0 < u) (z : ℂ) :
    complexGauss z (Real.sqrt u • v) =
      Complex.exp (-(m:ℂ) * ((u:ℂ) * z) * ↑(π*‖v‖^2/m)) := by
  unfold complexGauss
  rw [← Complex.ofReal_pow, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hu.le]
  push_cast
  have hh : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  congr 1
  field_simp

/-- For the normalized pair, the Laplace transform is exactly the dilated
per-center sum with the self-pairs deleted. -/
theorem period_formula (hn : 1 ≤ n) (hL : IsFullRankLattice L) (hS : S.Nonempty)
    (hr : 0 < r) (hs : sep L S r) (e : Indices d ≃+ L) {z : ℂ} (hz : 0 < z.re) :
    let m := (n:ℝ)/2
    let P := periodicCrossingPair hn hL hS hr hs
    let c := Real.sqrt (P.supM ^ (1/m))
    (∑' g, cellSum (period e c) (motif S c) (complexGauss z) g) - (S.card:ℂ) =
      (S.card:ℂ) * laplaceComplex m P.normalize.μ z := by
  intro m P c
  let u := P.supM ^ (1/m)
  have hu : 0 < u := Real.rpow_pos_of_pos P.supM_pos (1/m)
  have hw : 0 < ((u:ℂ)*z).re := by simpa using mul_pos hu hz
  let Q (p : ↥(offSet L S)) := ENNReal.ofReal (1 / (S.card:ℝ)) •
    Measure.dirac (π * ‖(p.val.1 : Euc n) + p.val.2.1 - p.val.2.2‖^2 / m)
  have hi : Integrable (fun x : ℝ => Complex.exp (-(m:ℂ) * ((u:ℂ)*z) * (x:ℂ)))
      (Measure.sum Q) := P.integrable_complex_μ hw
  have hN : (S.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  have hoff : HasSum (kernel L S c z ∘ (Subtype.val : ↥(offSet L S) → L × S × S))
      ((S.card:ℂ) * laplaceComplex m P.normalize.μ z) := by
    rw [normalized_transform]
    refine ((hasSum_integral_measure hi).mul_left (S.card:ℂ)).congr_fun ?_
    intro p
    rw [Function.comp_apply, kernel, kernel_scaled _ P.hm hu]
    unfold Q
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(S.card:ℝ)), Complex.real_smul,
      one_div (S.card:ℝ), Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel_left₀ hN]
  have hsum := HasSum.add_compl (f := kernel L S c z) (s := offSet L S)
    hoff (diagonal L S c z)
  let F (v : L) := ∑ i : S, ∑ j : S, kernel L S c z (v,i,j)
  have hf := hsum.prod_fiberwise (g := F) (fun v => by
    simpa only [Fintype.sum_prod_type, F] using
      hasSum_fintype (fun p : S × S => kernel L S c z (v,p)))
  have he : cellSum (period e c) (motif S c) (complexGauss z) = F ∘ e := by
    funext g
    unfold cellSum
    simp only [Function.comp_apply, F, kernel, period, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, motif, smul_sub, smul_add, add_sub_assoc]
  rw [he]
  exact sub_eq_iff_eq_add.mpr (e.toEquiv.hasSum_iff.mpr hf).tsum_eq

end SpherePackingArc
