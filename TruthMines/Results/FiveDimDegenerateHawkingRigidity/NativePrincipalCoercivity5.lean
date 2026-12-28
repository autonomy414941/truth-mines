/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MetricCorrectedMultiplier5

@[expose] public noncomputable section

open scoped InnerProductSpace Real

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

lemma nativePrincipalRellich_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d m k : E) (b x : ℝ) :
    ⟪m+k,m⟫_ℝ+b*(‖d‖^2-2*⟪d,m+k⟫_ℝ+x^2)=
      b*‖d-(m+k)‖^2+(1-b)*‖m+k‖^2-⟪m+k,k⟫_ℝ+b*x^2 := by
  rw [←real_inner_self_eq_norm_sq d,←real_inner_self_eq_norm_sq (d-(m+k)),
    ←real_inner_self_eq_norm_sq (m+k)]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  rw [real_inner_comm m d,real_inner_comm k d,real_inner_comm k m]
  ring

lemma nativeNormSq_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    ‖u+v‖^2≤2*(‖u‖^2+‖v‖^2) := by
  have h := norm_add_le u v
  have hsq := sq_nonneg (‖u‖-‖v‖)
  have hn := norm_nonneg (u+v)
  have hn' : 0≤‖u‖+‖v‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul h h hn hn'
  nlinarith

/-- Coercivity in all genuine directional components, uniform in
the finite positive tensor fibre and in the arithmetic frequencies.
The geometric input is precisely the strict transverse drift bound. -/
theorem nativePrincipalRellich_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b δ : ℝ} (hb : b<1/2) (hδ : 0≤δ) (hsub : δ^2<2*b) :
    ∃ e>0,∀ (d m k : E) (x : ℝ),0≤x→‖k‖≤δ*x →
      e*(‖d‖^2+‖m‖^2+x^2)≤⟪m+k,m⟫_ℝ+b*(‖d‖^2-2*⟪d,m+k⟫_ℝ+x^2) := by
  have hb0 : 0<b := by nlinarith [sq_nonneg δ]
  obtain ⟨c,hc,hco⟩ := exists_subcritical_principal_coercivity hb hsub
  let L : ℝ := 5+2*δ^2
  let e:=min b c / L
  have hL : 0<L := by unfold L; positivity
  have he : 0<e := div_pos (lt_min hb0 hc) hL
  refine ⟨e,he,fun d m k x hx hk=>?_⟩
  let n:=m+k
  let z:=d-n
  have hn : 0≤‖n‖ := norm_nonneg _
  have hnk : ⟪n,k⟫_ℝ≤δ*‖n‖*x := by
    calc
      _≤‖n‖*‖k‖ := real_inner_le_norm n k
      _≤‖n‖*(δ*x) := mul_le_mul_of_nonneg_left hk hn
      _=_ := by ring
  have hmain : c*(‖n‖^2+x^2)≤(1-b)*‖n‖^2-⟪n,k⟫_ℝ+b*x^2 := by
    linarith [hco ‖n‖ x]
  have hk2 : ‖k‖^2≤δ^2*x^2 := by
    have h := mul_le_mul hk hk (norm_nonneg k) (mul_nonneg hδ hx)
    nlinarith
  have hd : ‖d‖^2≤2*(‖z‖^2+‖n‖^2) := by
    have h:=nativeNormSq_add_le z n
    simpa only [z,sub_add_cancel] using h
  have hm : ‖m‖^2≤2*(‖n‖^2+‖k‖^2) := by
    have h:=nativeNormSq_add_le n (-k)
    simpa [n] using h
  have hL' : ‖d‖^2+‖m‖^2+x^2≤L*(‖z‖^2+‖n‖^2+x^2) := by
    unfold L
    nlinarith only [hd,hm,hk2,sq_nonneg ‖z‖,sq_nonneg ‖n‖,sq_nonneg x,
      mul_nonneg (sq_nonneg δ) (sq_nonneg ‖z‖),mul_nonneg (sq_nonneg δ) (sq_nonneg ‖n‖),
      mul_nonneg (sq_nonneg δ) (sq_nonneg x)]
  have heL : e*L=min b c := by unfold e; field_simp [hL.ne']
  have hbc : e*L*(‖z‖^2+‖n‖^2+x^2)≤b*‖z‖^2+c*(‖n‖^2+x^2) := by
    rw [heL]
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left b c) (sq_nonneg ‖z‖)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right b c) (add_nonneg (sq_nonneg ‖n‖) (sq_nonneg x))
    nlinarith only [h₁,h₂]
  rw [nativePrincipalRellich_square]
  change _≤b*‖z‖^2+(1-b)*‖n‖^2-⟪n,k⟫_ℝ+b*x^2
  calc
    _≤e*(L*(‖z‖^2+‖n‖^2+x^2)) := mul_le_mul_of_nonneg_left hL' he.le
    _=e*L*(‖z‖^2+‖n‖^2+x^2) := by ring
    _≤_ := hbc.trans (by linarith)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

