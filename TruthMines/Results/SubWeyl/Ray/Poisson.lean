module

public import TruthMines.Results.SubWeyl.Ray.Translate
public import TruthMines.Results.SubWeyl.Origin

/-!
# Poisson summation with a complete periodic coefficient

The zero term transforms into the ordinary mean of the coefficient.
The prefactor has the square root of the norm in its denominator.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight Finset

attribute [local instance] finiteRing

def weighted (c : Coeff) (B : Frame) (f g : ℝ → ℂ) (z : Points) :=
  c.val z * weight fieldAngle B f g z

def excess (c : Coeff) (B : Frame) (f g : ℝ → ℂ) :=
  (∑' z, weighted c B f g z) - c.avg * removed fieldAngle B f g

def pref (c : Coeff) (B : Frame) (p t : ℝ) :=
  factor fieldAngle (reduce c.modl B) p t * √(Q c.modl)

variable (c : Coeff) {B : Frame} {p t : ℝ} {f g : ℝ → ℂ}

theorem summable_weighted (h : Summable (weight fieldAngle B f g)) :
    Summable (weighted c B f g) := summable_scale h _ c.point_bound

theorem split_sum (hb : 0 < B.vol) (hf : Smooth f) (hg : Smooth g) :
    (∑' z, weighted c B f g z) =
      ∑ r, c.a r * ∑' z, weight fieldAngle B f g (join c.modl r z) := by
  have hs := summable_weighted c (summable_weight fieldAngle hb hf hg)
  have ht : Summable (fun u => weighted c B f g (split c.modl u)) :=
    (split c.modl).summable_iff.mpr hs
  rw [← (split c.modl).tsum_eq,ht.tsum_prod,
    tsum_fintype]
  refine sum_congr rfl fun r _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun z => ?_
  change weighted c B f g (join c.modl r z) = _
  rw [weighted,Coeff.val,join_residue]

theorem sum_dual (B : Frame) (p t : ℝ) {W : Points → ℂ} (h : Summable W) :
    (∑ r, c.a r * ((factor fieldAngle (reduce c.modl B) p t:ℂ) *
      ∑' z, pairing c.modl r (residue c.modl z) * W z)) =
    (pref c B p t:ℂ) * ∑' z, c.star.val z * W z := by
  let d := (factor fieldAngle (reduce c.modl B) p t:ℂ)
  let F := fun r z => c.a r * (d * (pairing c.modl r (residue c.modl z) * W z))
  have hs : ∀ r ∈ (univ : Finset (Res c.modl)), Summable (F r) := by
    intro r _
    have ht := summable_scale h (g := fun z => pairing c.modl r (residue c.modl z)) 1
      (fun _ => (pairing_norm _ _ _).le)
    exact (ht.mul_left d).mul_left _
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun z => ?_
  have hn : (↑(√(Q c.modl)):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (Q_pos c.modl)).ne'
  have he (r : Res c.modl) : F r z =
      d * ((c.a r * pairing c.modl r (residue c.modl z)) * W z) := by unfold F; ring
  change (∑ r, F r z) = _ * (fourier c.modl c.a (residue c.modl z) * _)
  simp only [he,← mul_sum,← sum_mul,fourier,raw,pref,Complex.ofReal_mul,d]
  field_simp

theorem ray_poisson (hb : 0 < B.vol) (hp : p ≠ 0) (ht : t ≠ 0) (hf : Smooth f) (hg : Smooth g)
    (hdual : Summable (weight fieldAngle (other c.modl B p t) (packet f p) (packet g t))) :
    (∑' z, weighted c B f g z) = (pref c B p t:ℂ) *
      ∑' z, weighted c.star (other c.modl B p t) (packet f p) (packet g t) z := by
  rw [split_sum c hb hf hg]
  simp_rw [row_sum c.modl hb hp ht hf hg hdual]
  exact sum_dual c B p t hdual

theorem pref_sq (B : Frame) (p t : ℝ) :
    pref c B p t * √(Q c.modl) = factor fieldAngle B p t := by
  rw [pref,mul_assoc,Real.mul_self_sqrt (Q_pos c.modl).le,factor,reduce_vol,factor,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_cancel₀ _ (Q_pos c.modl).ne']

theorem excess_poisson (hb : 0 < B.vol) (hp : p ≠ 0) (ht : t ≠ 0)
    (hf : Smooth f) (hg : Smooth g)
    (hdual : Summable (weight fieldAngle (other c.modl B p t) (packet f p) (packet g t))) :
    excess c B f g = (pref c B p t:ℂ) *
      ∑' z, c.star.val z * omitted fieldAngle (other c.modl B p t) (packet f p) (packet g t) z := by
  rw [excess,ray_poisson c hb hp ht hf hg hdual,
    (summable_weighted c.star hdual).tsum_eq_add_tsum_ite 0,origin_packet fieldAngle B hp ht,
    ← pref_sq c,Complex.ofReal_mul]
  have he (z : Points) : (if z = 0 then (0:ℂ) else
      weighted c.star (other c.modl B p t) (packet f p) (packet g t) z) =
      c.star.val z * omitted fieldAngle (other c.modl B p t) (packet f p) (packet g t) z := by
    simp [omitted,weighted,mul_ite]
  simp_rw [he]
  rw [weighted,c.star_zero,weight,map_zero,map_zero]
  ring

end TruthMines.Results.SubWeyl.Ray
