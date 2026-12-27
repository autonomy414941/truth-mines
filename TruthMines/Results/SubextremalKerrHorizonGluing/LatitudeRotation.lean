module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeWeights
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudePhase

/-!
# Rigidity of the coupled helicity equations in the rotating case
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


/-- After the pole factors have been taken out, the only off-diagonal
coupling is multiplication by a single frequency and an exponential. -/
def System (b m δ s t : ℝ) (n p : ℕ) (f g : Fn) : Prop :=
  ∀ z ∈ inside,
    four s (-1) n p f z = -coupling b m δ z * g z ∧
    four t 1 n p g z = -coupling b m δ (-z) * f z

private lemma flux_im (A B C D : ℝ) (x y l r : ℂ) :
    ((A • (-l * y)) * star (B • y) - (C • x) * star (D • (-r * x))).im =
      -(A * B * l.im * ‖y‖ ^ 2 + C * D * r.im * ‖x‖ ^ 2) := by
  have h : (A • (-l * y)) * star (B • y) - (C • x) * star (D • (-r * x)) =
      -↑A * ↑B * l * (y * star y) + ↑C * ↑D * star r * (x * star x) := by
    simp only [Complex.real_smul, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
    ring
  rw [h, Complex.star_def, Complex.mul_conj', Complex.mul_conj']
  simp [Complex.mul_im, Complex.mul_re, pow_two]
  ring

theorem rotating_zero {b m δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2)) (hb0 : b ≠ 0) (hm : 2 ≤ m)
    {n : ℕ} (hn : Even n) {f g : Fn} (hf : Regular f) (hg : Regular g)
    (h : System b m δ (-1) 1 n (n+2) f g) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 := by
  let F := weighted (-1) (n+4) f
  let G := weighted 1 (n+4) g
  obtain ⟨hF, dF⟩ := weighted_flat_fourth hf (-1) n (by norm_num [segment])
  obtain ⟨hG, dG⟩ := weighted_flat_fourth hg 1 n (by norm_num [segment])
  have hF' : flat F 1 := by simpa [F] using hF
  let A := fun z => (-1+z)^n * (1+z)^(n+4) * (b * (coupling b m δ z).im)
  let B := fun z => (-1+z)^(n+4) * (1+z)^n * (b * (coupling b m δ (-z)).im)
  have hp (z : ℝ) (hz : z ∈ inside) : 0 < A z ∧ 0 < B z := by
    have hl : -1+z ≠ 0 := by linarith [hz.2]
    have hl' := hn.pow_pos hl
    have hl'' := (hn.add (by decide : Even 4)).pow_pos hl
    have hr : 0 < 1+z := by linarith [hz.1]
    have hc := coupling_sign hb hδ hb0 hm (abs_lt.mpr hz).le
    have hc' := coupling_sign hb hδ hb0 hm (z := -z) (by rw [abs_neg]; exact (abs_lt.mpr hz).le)
    unfold A B
    constructor <;> positivity
  have he (z : ℝ) (hz : z ∈ inside) :
      b * (balance F G z).im = -(A z * ‖g z‖ ^ 2 + B z * ‖f z‖ ^ 2) := by
    have hz' := Ioo_subset_Icc_self hz
    unfold balance F G
    rw [dF hz', dG hz']
    simp only [weighted, (h z hz).1, (h z hz).2, flux_im]
    unfold A B
    ring
  have hid := balance_rigidity (weighted_regular hf (-1) (n+4))
    (weighted_regular hg 1 (n+4)) hF' hG b (fun z hz => by
      rw [he z hz]
      obtain ⟨h₁, h₂⟩ := hp z hz
      exact neg_nonpos.mpr (by positivity))
  intro z hz
  have h0 := hid z hz
  rw [he z hz] at h0
  obtain ⟨h₁, h₂⟩ := hp z hz
  constructor
  · by_contra hx
    have hx' := norm_pos_iff.mpr hx
    have ha : 0 < A z * ‖g z‖ ^ 2 + B z * ‖f z‖ ^ 2 := by positivity
    linarith
  · by_contra hy
    have hy' := norm_pos_iff.mpr hy
    have ha : 0 < A z * ‖g z‖ ^ 2 + B z * ‖f z‖ ^ 2 := by positivity
    linarith

end TruthMines.SubextremalKerrHorizonGluing.Latitude
