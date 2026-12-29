module

public import TruthMines.Results.FiveBody.CoreMechanics
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volume, Slicing, and Measure Factorization

Slabs, slicing, energy slices, projections, binary/triple/outer/phase/direct/double-binary volume bounds, and Haar factorization.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-!
## Rectangular bounds for three-dimensional phase-volume estimates

The shifted tube bound applies without restriction on the center of the angular
momentum window. This allows other, possibly large, spins to be frozen.
-/

section

open NormedSpace

lemma frame_volume (B : OrthonormalBasis (Fin 3) ℝ Space) (c d : Fin 3 → ℝ)
    (hd : ∀ i, 0 ≤ d i) (s : Set Space)
    (hs : ∀ p ∈ s, ∀ i, |⟪B i,p⟫ - c i| ≤ d i) :
    volume s ≤ ENNReal.ofReal (8 * d 0 * d 1 * d 2) := by
  let f : Space → Fin 3 → ℝ := WithLp.ofLp ∘ B.repr
  have hf : MeasurePreserving f := (PiLp.volume_preserving_ofLp _).comp B.measurePreserving_repr
  have hh : s ⊆ f ⁻¹' Icc (c-d) (c+d) := by
    intro p hp
    constructor <;> intro i
    · change c i - d i ≤ (B.repr p).ofLp i
      rw [B.repr_apply_apply]
      linarith [(abs_le.mp (hs p hp i)).1]
    · change (B.repr p).ofLp i ≤ c i + d i
      rw [B.repr_apply_apply]
      linarith [(abs_le.mp (hs p hp i)).2]
  refine (measure_mono hh).trans ((hf.measure_preimage_le _).trans ?_)
  rw [Real.volume_Icc_pi, Fin.prod_univ_three]
  simp only [Pi.add_apply, Pi.sub_apply, show ∀ a b : ℝ, a+b-(a-b) = 2*b by intros; ring]
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

lemma volume_two_slabs {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a,b⟫ = 0) {W U V : ℝ} (hW : 0 ≤ W) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (c d : ℝ) (s : Set Space)
    (hs : ∀ p ∈ s, |⟪a,p⟫-c| ≤ W ∧ |⟪b,p⟫-d| ≤ U ∧ ‖p‖ ≤ V) :
    volume s ≤ ENNReal.ofReal (8 * W * U * V) := by
  obtain ⟨B,h₀,h₁,_⟩ := ortho_frame ha hb hab
  refine frame_volume B ![c,d,0] ![W,U,V] ?_ s ?_
  · intro i
    fin_cases i <;> simp [hW,hU,hV]
  · intro p hp i
    obtain ⟨h0,h1,h2⟩ := hs p hp
    fin_cases i
    · simpa [h₀] using h0
    · simpa [h₁] using h1
    · simpa using (inner_bound (B.orthonormal.1 2) p).trans h2

lemma perpendicular_unit {a : Space} (ha : a ≠ 0) :
    ∃ b : Space, ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 := by
  let _ : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 ha
  exact ⟨B 0, B.orthonormal.1 0, Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (B 0).property⟩

lemma volume_bounded {V : ℝ} (hV : 0 ≤ V) (s : Set Space) (hs : ∀ p ∈ s, ‖p‖ ≤ V) :
    volume s ≤ ENNReal.ofReal (8 * V ^ 3) := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [show 8 * V ^ 3 = 8 * V * V * V by ring]
  refine frame_volume B 0 (fun _ => V) (fun _ => hV) s ?_
  intro p hp i
  simpa using (inner_bound (B.orthonormal.1 i) p).trans (hs p hp)

lemma spin_dot {a b : Space} (ha : ‖a‖ = 1) (hab : ⟪a,b⟫ = 0) (p : Space) :
    ⟪spin a b, spin a p⟫ = ⟪b,p⟫ := by
  have haa := (real_inner_self_eq_norm_sq a).trans (show ‖a‖^2 = 1 by rw [ha, one_pow])
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hab haa
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, spin, cross_dot_cross]
  rw [haa, dotProduct_comm a.ofLp b.ofLp, hab, one_mul, zero_mul, sub_zero]

/-- Projecting a spin ball on either transverse axis gives a slab. -/
lemma spin_projection {x b : Space} (hx : x ≠ 0) (hb : ‖b‖ = 1)
    (hab : ⟪normalize x,b⟫ = 0) (z p : Space) {H : ℝ} (hh : ‖spin x p - z‖ ≤ H) :
    |⟪b,p⟫ - ⟪spin (normalize x) b,z⟫ / ‖x‖| ≤ H / ‖x‖ := by
  have ha := norm_normalize_eq_one_iff.mpr hx
  have hc : ‖spin (normalize x) b‖ = 1 := by rw [norm_spin_of_orthogonal hab, ha, hb, one_mul]
  have hi := (inner_bound hc _).trans hh
  have he : spin x p = ‖x‖ • spin (normalize x) p := by
    rw [← spin_smul_left, norm_smul_normalize]
  rw [he, inner_sub_right, real_inner_smul_right, spin_dot ha hab] at hi
  rw [sub_div' (norm_ne_zero_iff.mpr hx), abs_div, abs_norm]
  exact div_le_div_of_nonneg_right (by rwa [mul_comm _ ‖x‖]) (norm_nonneg _)

/-- The volume bound for one displaced angular momentum window, uniform in the shift. -/
lemma volume_spin_tube {x : Space} (hx : x ≠ 0) (z : Space) {V H : ℝ}
    (hV : 0 ≤ V) (hH : 0 ≤ H) (s : Set Space)
    (hs : ∀ p ∈ s, ‖p‖ ≤ V ∧ ‖spin x p - z‖ ≤ H) :
    volume s ≤ ENNReal.ofReal (8 * (H/‖x‖) * (H/‖x‖) * V) := by
  have ha := norm_normalize_eq_one_iff.mpr hx
  obtain ⟨b,hb,hab⟩ := perpendicular_unit (normalize_eq_zero_iff x |>.not.mpr hx)
  let c := spin (normalize x) b
  have hc : ‖c‖ = 1 := by unfold c; rw [norm_spin_of_orthogonal hab, ha, hb, one_mul]
  refine volume_two_slabs hb hc (other_spin _ _) (by positivity) (by positivity) hV
    (⟪spin (normalize x) b,z⟫ / ‖x‖) (⟪spin (normalize x) c,z⟫ / ‖x‖) s ?_
  intro p hp
  exact ⟨spin_projection hx hb hab z p (hs p hp).2,
         spin_projection hx hc (self_spin _ _) z p (hs p hp).2, (hs p hp).1⟩

/-- A window in one projected component of spin and a separate bound on the
full spin give orthogonal restrictions on the momentum. -/
lemma volume_spin_strip {x e : Space} (hx : x ≠ 0) (he : spin e x ≠ 0)
    (d : ℝ) {V H B : ℝ} (hV : 0 ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (s : Set Space)
    (hs : ∀ p ∈ s, ‖p‖ ≤ V ∧ |⟪e,spin x p⟫ - d| ≤ H ∧ ‖spin x p‖ ≤ B) :
    volume s ≤ ENNReal.ofReal (8 * (H/‖spin e x‖) * (B/‖x‖) * V) := by
  let a := normalize x
  let b := normalize (spin e x)
  have ha : ‖a‖ = 1 := norm_normalize_eq_one_iff.mpr hx
  have hb : ‖b‖ = 1 := norm_normalize_eq_one_iff.mpr he
  have hab : ⟪a,b⟫ = 0 := by
    simp [a, b, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right]
  let c := spin a b
  have hc : ‖c‖ = 1 := by unfold c; rw [norm_spin_of_orthogonal hab, ha, hb, one_mul]
  refine volume_two_slabs hb hc (other_spin _ _) (by positivity) (by positivity) hV
    (d/‖spin e x‖) 0 s ?_
  intro p hp
  obtain ⟨h0,h1,h2⟩ := hs p hp
  refine ⟨?_, ?_, h0⟩
  · rw [← spin_inner_rotate] at h1
    unfold b
    rw [NormedSpace.normalize, real_inner_smul_left, inv_mul_eq_div, ← sub_div, abs_div, abs_norm]
    exact div_le_div_of_nonneg_right h1 (norm_nonneg _)
  · simpa using spin_projection hx hc (self_spin _ _) 0 p (H := B) (by simpa using h2)

end

/-!
## Summing volume estimates over fibers and dyadic shells
-/

section

variable {A B : Type*} [MeasureSpace A] [MeasureSpace B] [SFinite (volume : Measure B)]

lemma slice_bound {s : Set (A × B)} {t : Set A} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {F G : ℝ} (hF : 0 ≤ F) (_hG : 0 ≤ G) (htF : volume t ≤ ENNReal.ofReal F)
    (hproj : ∀ a b, (a,b) ∈ s → a ∈ t)
    (hfib : ∀ a ∈ t, volume (Prod.mk a ⁻¹' s) ≤ ENNReal.ofReal G) :
    volume s ≤ ENNReal.ofReal (F * G) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hs, ENNReal.ofReal_mul hF]
  refine le_trans (b := ∫⁻ a, t.indicator (fun _ => ENNReal.ofReal G) a)
    (lintegral_mono ?_) ?_
  · intro a
    by_cases ha : a ∈ t
    · simpa [ha] using hfib a ha
    · have he : Prod.mk a ⁻¹' s = ∅ := by
        ext b
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h => ha (hproj _ _ h)
      simp [he]
  · rw [lintegral_indicator ht, setLIntegral_const, mul_comm]
    exact mul_le_mul_left htF _

lemma measure_dyadic {μ : Measure A} {s : Set A} (d : A → ℝ) {R C : ℝ} (hr : 0 < R) (hc : 0 ≤ C)
    (hs : ∀ a ∈ s, 0 ≤ d a ∧ d a ≤ R)
    (hz : μ {a ∈ s | d a = 0} = 0)
    (hshell : ∀ r : ℝ, 0 < r → r ≤ R →
      μ {a ∈ s | r/2 < d a ∧ d a ≤ r} ≤ ENNReal.ofReal (C * r)) :
    μ s ≤ ENNReal.ofReal (C * R * 2) := by
  let r (n : ℕ) := R / 2^n
  let shell (n : ℕ) := {a ∈ s | r n / 2 < d a ∧ d a ≤ r n}
  have sub : s ⊆ {a ∈ s | d a = 0} ∪ ⋃ n, shell n := by
    intro a ha
    obtain ⟨h0,h1⟩ := hs a ha
    rcases h0.eq_or_lt with h|h
    · exact Or.inl ⟨ha,h.symm⟩
    obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near ((one_le_div h).mpr h1)
      (by norm_num : (1:ℝ) < 2)
    right
    refine mem_iUnion.mpr ⟨n,ha,?_,?_⟩
    · unfold r
      rw [div_div, ← pow_succ, div_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀' h).mp hhi
    · exact (le_div_iff₀' (by positivity)).mpr ((le_div_iff₀ h).mp hlo)
  refine (measure_mono sub).trans ?_
  refine (measure_union_le _ _).trans ?_
  rw [hz, zero_add]
  refine (measure_iUnion_le _).trans ?_
  have he (n : ℕ) : μ (shell n) ≤ ENNReal.ofReal (C * R) * (2⁻¹)^n := by
    have hrn : r n ≤ R := div_le_self hr.le (one_le_pow₀ (by norm_num))
    refine (hshell (r n) (by unfold r; positivity) hrn).trans ?_
    unfold r
    rw [← mul_div_assoc, ENNReal.ofReal_div_of_pos (by positivity),
        div_eq_mul_inv, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.inv_pow]
    simp
  refine (ENNReal.tsum_le_tsum he).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
      ENNReal.ofReal_mul (show 0 ≤ C * R by positivity)]
  simp

lemma zero_product {s : Set (A × B)} {t : Set A} (ht : volume t = 0)
    (hsub : ∀ a b, (a,b) ∈ s → a ∈ t) : volume s = 0 := by
  rw [Measure.volume_eq_prod]
  apply measure_mono_null (t := t ×ˢ (univ : Set B))
  · exact fun z hz => ⟨hsub _ _ hz, trivial⟩
  · rw [Measure.prod_prod, ht, zero_mul]

end

/-!
## Energy windows in momentum space

After fixing a single component of momentum the area of every remaining
annulus is bounded by π times the width of the window in squared speed.
The estimate is independent of the lower endpoint, including negative values.
-/

section

open Metric Real

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma squared_annulus (t : ℝ) {H : ℝ} (hH : 0 ≤ H) (s : Set Plane)
    (hs : ∀ p ∈ s, t ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ t+H) :
    volume s ≤ ENNReal.ofReal (H * π) := by
  have sub : s ⊆ closedBall (0 : Plane) (√(t+H)) \ ball (0 : Plane) (√t) := by
    intro p hp
    obtain ⟨hl,hu⟩ := hs p hp
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
    exact ⟨le_sqrt_of_sq_le hu, (sqrt_le_left (norm_nonneg _)).mpr hl⟩
  apply (measure_mono sub).trans
  have hsub : ball (0 : Plane) (√t) ⊆ closedBall (0 : Plane) (√(t+H)) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (sqrt_le_sqrt (by linarith)))
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet
      (measure_ball_lt_top.ne), EuclideanSpace.volume_closedBall_fin_two,
      EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt', Real.sq_sqrt',
      ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul' (by positivity),
      ← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (by grind) Real.pi_pos.le

def splitMomentum (p : Space) : ℝ × Plane := (p 0, WithLp.toLp 2 fun i : Fin 2 => p i.succ)

lemma splitMomentum_preserving : MeasurePreserving splitMomentum := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp _)
  have he : MeasurePreserving (Prod.map (@id ℝ) (@WithLp.toLp 2 (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  have h := he.comp hp
  convert h using 1
  funext p
  apply Prod.ext
  · rfl
  · ext i
    change p i.succ = p (Fin.succAbove 0 i)
    rw [Fin.zero_succAbove]

lemma splitMomentum_sq (p : Space) :
    (splitMomentum p).1 ^ 2 + ‖(splitMomentum p).2‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [splitMomentum, Real.norm_eq_abs, Fin.sum_univ_three, add_assoc]

lemma energy_slab {e : Space} (he : ‖e‖ = 1) (t : ℝ) {H L : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (s : Set Space)
    (hs : ∀ p ∈ s, |⟪e,p⟫| ≤ L ∧ t ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ t+H) :
    volume s ≤ ENNReal.ofReal (2*L*(H*π)) := by
  obtain ⟨b,hb,heb⟩ := perpendicular_unit (a := e) (norm_ne_zero_iff.mp (by rw [he]; norm_num))
  obtain ⟨B,h₀,_,_⟩ := ortho_frame he hb heb
  let f := splitMomentum ∘ B.repr
  let T := {z : ℝ × Plane | z.1 ∈ Icc (-L) L ∧ t ≤ z.1^2 + ‖z.2‖^2 ∧
                                            z.1^2 + ‖z.2‖^2 ≤ t+H}
  have sub : s ⊆ f ⁻¹' T := by
    intro p hp
    obtain ⟨hh,ht,hu⟩ := hs p hp
    have h1 : (f p).1 = ⟪e,p⟫ := by
      change B.repr p 0 = _
      rw [B.repr_apply_apply, h₀]
    have h2 : (f p).1^2 + ‖(f p).2‖^2 = ‖p‖^2 :=
      (splitMomentum_sq _).trans (by rw [LinearIsometryEquiv.norm_map])
    exact ⟨h1.symm ▸ (abs_le.mp hh : ⟪e,p⟫ ∈ Icc (-L) L), ht.trans_eq h2.symm,
      h2.trans_le hu⟩
  have hpres : MeasurePreserving f := splitMomentum_preserving.comp B.measurePreserving_repr
  have hc : Continuous (fun z : ℝ × Plane => z.1^2 + ‖z.2‖^2) := by fun_prop
  have hm : MeasurableSet T :=
    (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le measurable_const hc.measurable).inter
    (measurableSet_le hc.measurable measurable_const))
  refine (measure_mono sub).trans ((hpres.measure_preimage_le _).trans ?_)
  refine slice_bound hm measurableSet_Icc (by positivity) (by positivity) ?_
    (fun _ _ h => h.1) ?_
  · rw [Real.volume_Icc, show L - -L = 2*L by ring]
  · intro r _
    apply squared_annulus (t-r^2) hH
    intro p hp
    obtain ⟨_,h1,h2⟩ := hp
    change t ≤ r^2 + ‖p‖^2 at h1
    change r^2 + ‖p‖^2 ≤ t+H at h2
    constructor <;> linarith

end

/-!
## A projected-angular-momentum integral

Fix a unit axis and an arbitrary offset in the test on the component of spin
along this axis. We integrate down to arbitrarily small radii and arbitrarily
small distances from the axis.
-/

section

open NormedSpace

lemma continuous_spin_const (e : Space) : Continuous (spin e) :=
  continuous_spin.comp (continuous_const.prodMk continuous_id)

private lemma axis_shell {e : Space} (he : ‖e‖ = 1) (d : ℝ) {V H B Q : ℝ}
    (hV : 0 ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B) (hQ : 0 < Q)
    (s : Set (Space × Space)) (hs : MeasurableSet s)
    (ht : ∀ x p, (x,p) ∈ s → Q/2 < ‖x‖ ∧ ‖x‖ ≤ Q ∧ ‖p‖ ≤ V ∧
       |⟪e,spin x p⟫ - d| ≤ H ∧ ‖spin x p‖ ≤ B) :
    volume s ≤ ENNReal.ofReal (256 * V * H * B * Q * 2) := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  apply measure_dyadic (fun a => ‖spin e a.1‖) hQ (by positivity)
  · rintro ⟨x,p⟩ h
    exact ⟨norm_nonneg _, (norm_spin_le e x).trans
      (by rw [he, one_mul]; exact (ht x p h).2.1)⟩
  · have hnull : volume {x : Space | ‖x‖ ≤ Q ∧ ‖spin e x‖ = 0} = 0 := by
      apply nonpos_iff_eq_zero.mp
      simpa using volume_spin_tube he0 0 hQ.le (le_refl 0)
        {x : Space | ‖x‖ ≤ Q ∧ ‖spin e x‖ = 0}
        (fun p hp => ⟨hp.1, by simpa using hp.2.le⟩)
    exact zero_product hnull (fun x p h => ⟨(ht x p h.1).2.1,h.2⟩)
  · intro r hr _
    let t := {x : Space | Q/2 < ‖x‖ ∧ ‖x‖ ≤ Q ∧
      r/2 < ‖spin e x‖ ∧ ‖spin e x‖ ≤ r}
    have hcont := (continuous_spin_const e).norm
    have hm : MeasurableSet t := by
      unfold t
      exact (measurableSet_lt measurable_const continuous_norm.measurable).inter
        ((measurableSet_le continuous_norm.measurable measurable_const).inter
        ((measurableSet_lt measurable_const hcont.measurable).inter
        (measurableSet_le hcont.measurable measurable_const)))
    have hvol : volume t ≤ ENNReal.ofReal (8*r*r*Q) := by
      simpa [he] using volume_spin_tube he0 0 hQ.le hr.le t
        (fun p hp => ⟨hp.2.1, by simpa using hp.2.2.2⟩)
    rw [show 256*V*H*B*r = 8*r*r*Q * (8*(H/(r/2))*(B/(Q/2))*V) by
      field_simp; ring]
    have hm' := hcont.comp (continuous_fst (Y := Space))
    refine slice_bound (hs.inter ((measurableSet_lt measurable_const hm'.measurable).inter
      (measurableSet_le hm'.measurable measurable_const))) hm (by positivity) (by positivity)
      hvol (fun x p h => ⟨(ht x p h.1).1,(ht x p h.1).2.1,h.2⟩) ?_
    intro x hx
    have hne := norm_pos_iff.mp (lt_trans (by positivity) hx.1)
    have hne' := norm_pos_iff.mp (lt_trans (by positivity) hx.2.2.1)
    refine (volume_spin_strip hne hne' d hV hH hB _
      (fun p h => (ht x p h.1).2.2)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    · exact hx.2.2.1.le
    · exact hx.1.le

/-- Linear dependence on the width of the window, the allowed angular momentum,
the radial cutoff, and the momentum cutoff, even when the axis is almost radial. -/
theorem projected_spin_volume {e : Space} (he : ‖e‖ = 1) (d : ℝ) {V H B Q : ℝ}
    (hV : 0 ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B) (hQ : 0 < Q)
    (s : Set (Space × Space)) (hs : MeasurableSet s)
    (ht : ∀ x p, (x,p) ∈ s → ‖x‖ ≤ Q ∧ ‖p‖ ≤ V ∧
       |⟪e,spin x p⟫ - d| ≤ H ∧ ‖spin x p‖ ≤ B) :
    volume s ≤ ENNReal.ofReal (1024 * V * H * B * Q) := by
  rw [show 1024*V*H*B*Q = 512*V*H*B*Q*2 by ring]
  apply measure_dyadic (fun a => ‖a.1‖) hQ (by positivity)
  · rintro ⟨x,p⟩ h
    exact ⟨norm_nonneg _, (ht x p h).1⟩
  · exact zero_product (measure_singleton (0 : Space))
      (fun x p h => mem_singleton_iff.mpr (norm_eq_zero.mp h.2))
  · intro r hr _
    rw [show 512*V*H*B*r = 256*V*H*B*r*2 by ring]
    have hm := (continuous_fst (X := Space) (Y := Space)).norm
    exact axis_shell he d hV hH hB hr _
      (hs.inter ((measurableSet_lt measurable_const hm.measurable).inter
        (measurableSet_le hm.measurable measurable_const)))
      (fun x p h => ⟨h.2.1,h.2.2,(ht x p h.1).2⟩)

end

/-!
## Tight binary volume near a collision

The squared momentum is restricted to a window whose center may depend on the
position and may diverge at zero separation. A second bound applies to the spin
component parallel to the direction of a third particle.
-/

section

open NormedSpace Real

abbrev PairPhase := Space × Space

private lemma weighted_window (f : Space → Space) (hc : Continuous f)
    (hu : ∀ x, ‖f x‖ ≤ ‖x‖) {H R B : ℝ} (hH : 0 ≤ H) (hR : 0 < R) (hB : 0 ≤ B)
    (htube : ∀ r : ℝ, 0 ≤ r →
      volume {x | ‖x‖ ≤ R ∧ ‖f x‖ ≤ r} ≤ ENNReal.ofReal (8*R*r^2))
    (s : Set PairPhase) (hs : MeasurableSet s) (t : Space → ℝ)
    (h : ∀ x p, (x,p) ∈ s → ‖x‖ ≤ R ∧ |⟪f x,p⟫| ≤ B ∧
        t x ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ t x + H) :
    volume s ≤ ENNReal.ofReal (64 * B * H * π * R^2) := by
  rw [show 64*B*H*π*R^2 = (32*B*H*π*R)*R*2 by ring]
  apply measure_dyadic (fun a => ‖f a.1‖) hR (by positivity)
  · rintro ⟨x,p⟩ hxp
    exact ⟨norm_nonneg _, (hu x).trans (h x p hxp).1⟩
  · have hn := htube 0 le_rfl
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, ENNReal.ofReal_zero,
      nonpos_iff_eq_zero] at hn
    exact zero_product hn (fun x p hh => ⟨(h x p hh.1).1,hh.2.le⟩)
  · intro r hr _
    let u := {x : Space | ‖x‖ ≤ R ∧ r/2 < ‖f x‖ ∧ ‖f x‖ ≤ r}
    have hm : MeasurableSet u := (measurableSet_le continuous_norm.measurable
      measurable_const).inter ((measurableSet_lt measurable_const hc.norm.measurable).inter
      (measurableSet_le hc.norm.measurable measurable_const))
    have hv : volume u ≤ ENNReal.ofReal (8*R*r^2) :=
      (measure_mono (fun _ hx => ⟨hx.1, hx.2.2⟩ : u ⊆ {x | ‖x‖ ≤ R ∧ ‖f x‖ ≤ r})).trans (htube r hr.le)
    have hc' : Continuous (fun z : PairPhase => ‖f z.1‖) := hc.norm.comp continuous_fst
    rw [show 32*B*H*π*R*r = 8*R*r^2 * (2*(B/(r/2))*(H*π)) by field_simp; ring]
    refine slice_bound (hs.inter ((measurableSet_lt measurable_const hc'.measurable).inter
      (measurableSet_le hc'.measurable measurable_const))) hm (by positivity) (by positivity)
      hv (fun x p hh => ⟨(h x p hh.1).1, hh.2⟩) ?_
    intro x hx
    have hne := norm_pos_iff.mp (lt_trans (by positivity) hx.2.1)
    refine energy_slab (norm_normalize_eq_one_iff.mpr hne) (t x) hH (by positivity) _ ?_
    intro p hp
    obtain ⟨_,hb,h1,h2⟩ := h x p hp.1
    refine ⟨?_,h1,h2⟩
    rw [NormedSpace.normalize, real_inner_smul_left, inv_mul_eq_div, abs_div, abs_norm]
    gcongr
    exact hx.2.1.le

/-- Position cutoff R and product bound B on separation times momentum.
For R of order W⁻² and B of order W⁻¹ the bound is of order W⁻⁵. -/
theorem binary_volume {H R B : ℝ} (hH : 0 ≤ H) (hR : 0 < R) (hB : 0 ≤ B)
    (s : Set PairPhase) (hs : MeasurableSet s) (t : Space → ℝ)
    (h : ∀ x p, (x,p) ∈ s → ‖x‖ ≤ R ∧ ‖x‖*‖p‖ ≤ B ∧
        t x ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ t x + H) :
    volume s ≤ ENNReal.ofReal (64 * B * H * π * R^2) := by
  refine weighted_window id continuous_id (fun _ => le_rfl) hH hR hB ?_ s hs t ?_
  · intro r hr
    rcases le_total r R with hrR|hRr
    · refine (volume_bounded hr _ (fun x hx => hx.2)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [show 8*r^3 = 8*r*r^2 by ring]
      gcongr
    · refine (volume_bounded hR.le _ (fun x hx => hx.1)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [show 8*R^3 = 8*R*R^2 by ring]
      gcongr
  · intro x p hh
    obtain ⟨hx,hp,he⟩ := h x p hh
    exact ⟨hx,by simpa [Real.norm_eq_abs] using
      (norm_inner_le_norm (𝕜 := ℝ) x p).trans hp, he⟩

/-- If the binary spin projected onto a unit axis is at most B, one can use
this B in place of the full product of radius and momentum. -/
theorem binary_projected_volume {e : Space} (he : ‖e‖ = 1) {H R B : ℝ}
    (hH : 0 ≤ H) (hR : 0 < R) (hB : 0 ≤ B)
    (s : Set PairPhase) (hs : MeasurableSet s) (t : Space → ℝ)
    (h : ∀ x p, (x,p) ∈ s → ‖x‖ ≤ R ∧ |⟪e,spin x p⟫| ≤ B ∧
        t x ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ t x + H) :
    volume s ≤ ENNReal.ofReal (64 * B * H * π * R^2) := by
  refine weighted_window (spin e) (continuous_spin_const e)
    (fun x => by simpa [he] using norm_spin_le e x) hH hR hB ?_ s hs t ?_
  · intro r hr
    have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
    rw [show 8*R*r^2 = 8*r*r*R by ring]
    simpa [he] using volume_spin_tube he0 0 hR.le hr
      {x | ‖x‖ ≤ R ∧ ‖spin e x‖ ≤ r}
      (fun p hp => ⟨hp.1, by simpa using hp.2⟩)
  · intro x p hh
    rw [spin_inner_rotate]
    exact h x p hh

end

/-!
## Momentum and displacement windows of a third particle

The angular restriction can be integrated first over velocity, including
the slow regime, or first over position when the velocity has to aim at a
specified exterior object.
-/

section

open NormedSpace

lemma volume_messenger {D U B : ℝ} (hD : 0 < D) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (s : Set PairPhase) (hs : MeasurableSet s)
    (hh : ∀ y p, (y,p) ∈ s → D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ D ∧ ‖p‖ ≤ U ∧ ‖spin y p‖ ≤ B) :
    volume s ≤ ENNReal.ofReal (256*D*U*B^2) := by
  let t := {y : Space | D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ D}
  have hm : MeasurableSet t := (measurableSet_le measurable_const
    continuous_norm.measurable).inter (measurableSet_le continuous_norm.measurable measurable_const)
  rw [show 256*D*U*B^2 = 8*D^3 * (8*(B/(D/2))*(B/(D/2))*U) by field_simp; ring]
  refine slice_bound hs hm (by positivity) (by positivity)
    (volume_bounded hD.le t (fun _ h => h.2))
    (fun y p h => ⟨(hh y p h).1,(hh y p h).2.1⟩) ?_
  intro y hy
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hy.1)
  refine (volume_spin_tube hn 0 hU hB _ (fun p h =>
    ⟨(hh y p h).2.2.1,by simpa using (hh y p h).2.2.2⟩)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  gcongr <;> exact hy.1

/-- Aiming forces the momentum p to a tube about an affine line in direction e.
For each such momentum the spin restriction cuts down the displacement y. -/
lemma volume_aimed {D U B J : ℝ} {e : Space} (he : ‖e‖ = 1) (a : Space)
    (hD : 0 ≤ D) (hU : 0 < U) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (s : Set PairPhase) (hs : MeasurableSet s)
    (hh : ∀ y p, (y,p) ∈ s → ‖y‖ ≤ D ∧ U/2 ≤ ‖p‖ ∧ ‖p‖ ≤ U ∧
      ‖spin e p - a‖ ≤ J ∧ ‖spin y p‖ ≤ B) :
    volume s ≤ ENNReal.ofReal (256*D*B^2*J^2/U) := by
  let t := {p : Space | U/2 ≤ ‖p‖ ∧ ‖p‖ ≤ U ∧ ‖spin e p - a‖ ≤ J}
  have hm : MeasurableSet t := (measurableSet_le measurable_const
    continuous_norm.measurable).inter ((measurableSet_le continuous_norm.measurable
      measurable_const).inter (measurableSet_le
        (((continuous_spin_const e).sub continuous_const).norm.measurable) measurable_const))
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hv : volume t ≤ ENNReal.ofReal (8*J*J*U) := by
    simpa [he] using volume_spin_tube he0 a hU.le hJ t (fun p hp => hp.2)
  have hp : MeasurePreserving (Prod.swap : PairPhase → PairPhase) :=
    Measure.measurePreserving_swap
  rw [← hp.measure_preimage hs.nullMeasurableSet, show 256*D*B^2*J^2/U =
    8*J*J*U * (8*(B/(U/2))*(B/(U/2))*D) by field_simp; ring]
  refine slice_bound (hs.preimage measurable_swap) hm (by positivity) (by positivity)
    hv (fun p y h => ⟨(hh y p h).2.1,(hh y p h).2.2.1,(hh y p h).2.2.2.1⟩) ?_
  intro p hpt
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hpt.1)
  refine (volume_spin_tube hn 0 hD hB _ (fun y h =>
    ⟨(hh y p h).1,by rw [sub_zero, spin_swap, norm_neg]; exact (hh y p h).2.2.2.2⟩)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  gcongr <;> exact hpt.1

/-- Convert a near intersection in the backward linear approximation to the
single measurable tube test used above. -/
lemma aim_of_flight {X u p : Space} (hX : X ≠ 0) {lam τ E : ℝ} (hlam : lam ≠ 0)
    (ht : 0 < τ) (h : ‖X - τ • (u + lam • p)‖ ≤ E) :
    ‖spin (normalize X) p - spin (normalize X) ((-lam⁻¹) • u)‖ ≤ E / (τ * |lam|) := by
  let e := normalize X
  have hz : spin e X = 0 := by
    unfold e NormedSpace.normalize
    rw [spin_smul_left]
    have : spin X X = 0 := by unfold spin; rw [cross_self]; rfl
    rw [this, smul_zero]
  have hu : ‖e‖ = 1 := norm_normalize_eq_one_iff.mpr hX
  have hs : ‖spin e (X - τ • (u + lam • p))‖ ≤ E :=
    (norm_spin_le _ _).trans (by rwa [hu, one_mul])
  have heq : u + lam • p = lam • (p - (-lam⁻¹) • u) := by
    rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hlam, neg_smul, one_smul,
      sub_neg_eq_add, add_comm]
  rw [heq, spin_sub, hz, zero_sub, norm_neg, spin_smul_right, spin_smul_right,
    spin_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos ht, ← mul_assoc] at hs
  exact (le_div_iff₀' (by positivity)).mpr hs

end

/-!
## Two exterior Jacobi vectors and angular momentum

The first pair may have a separate restriction on its angular momentum.
The bound is uniform in the offset, which may contain the spin of a triple.
-/

section

open NormedSpace

abbrev Exterior := Space × ((Space × Space) × Space)

private lemma outer_slice {V H B Q : ℝ} (hV : 0 ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hQ : 0 < Q) (a : Space) {y : Space} (hy : y ≠ 0)
    (s : Set ((Space × Space) × Space)) (hs : MeasurableSet s)
    (ht : ∀ x p z, ((x,p),z) ∈ s → ‖x‖ ≤ Q ∧ ‖p‖ ≤ V ∧ ‖z‖ ≤ V ∧
      ‖spin x p‖ ≤ B ∧ ‖spin x p + spin y z - a‖ ≤ H) :
    volume s ≤ ENNReal.ofReal ((1024*V*H*B*Q) * (8*(H/‖y‖)*(H/‖y‖)*V)) := by
  let e := normalize y
  have he : ‖e‖ = 1 := norm_normalize_eq_one_iff.mpr hy
  let t := {u : Space × Space | ‖u.1‖ ≤ Q ∧ ‖u.2‖ ≤ V ∧
    |⟪e,spin u.1 u.2⟫ - ⟪e,a⟫| ≤ H ∧ ‖spin u.1 u.2‖ ≤ B}
  have hm : MeasurableSet t := by
    have hctr : Continuous (fun u : Space × Space => |⟪e,spin u.1 u.2⟫ - ⟪e,a⟫|) :=
      ((continuous_const.inner continuous_spin).sub continuous_const).abs
    exact (measurableSet_le continuous_fst.norm.measurable measurable_const).inter
      ((measurableSet_le continuous_snd.norm.measurable measurable_const).inter
        ((measurableSet_le hctr.measurable measurable_const).inter
          (measurableSet_le continuous_spin.norm.measurable measurable_const)))
  refine slice_bound hs hm (by positivity) (by positivity)
    (projected_spin_volume he ⟪e,a⟫ hV hH hB hQ t hm (fun _ _ h => h)) ?_ ?_
  · rintro ⟨x,p⟩ z h
    obtain ⟨hx,hp,_,hb,htot⟩ := ht _ _ _ h
    refine ⟨hx,hp,?_,hb⟩
    have hu := (inner_bound he _).trans htot
    have hzero : ⟪e,spin y z⟫ = 0 := by
      simp [e, NormedSpace.normalize, real_inner_smul_left]
    rwa [inner_sub_right, inner_add_right, hzero, add_zero] at hu
  · rintro ⟨x,p⟩ _
    refine volume_spin_tube hy (a - spin x p) hV hH _ ?_
    intro z h
    obtain ⟨_,_,hz,_,htot⟩ := ht x p z h
    exact ⟨hz, by rwa [show spin y z - (a - spin x p) = spin x p + spin y z - a by abel]⟩

/-- Volume for bounded positions and momenta with two angular restrictions.
In particular, setting the common position cutoff to V gives an upper bound
proportional to V⁴ B H³. -/
theorem exterior_spin_volume {V H B Q R : ℝ} (hV : 0 ≤ V) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hQ : 0 < Q) (hR : 0 < R) (a : Space) (s : Set Exterior) (hs : MeasurableSet s)
    (ht : ∀ y x p z, (y,(x,p),z) ∈ s → ‖y‖ ≤ R ∧ ‖x‖ ≤ Q ∧ ‖p‖ ≤ V ∧ ‖z‖ ≤ V ∧
      ‖spin x p‖ ≤ B ∧ ‖spin x p + spin y z - a‖ ≤ H) :
    volume s ≤ ENNReal.ofReal (524288 * V^2 * H^3 * B * Q * R) := by
  rw [show 524288*V^2*H^3*B*Q*R = 262144*V^2*H^3*B*Q*R*2 by ring]
  apply measure_dyadic (fun a => ‖a.1‖) hR (by positivity)
  · rintro ⟨y,⟨x,p⟩,z⟩ h
    exact ⟨norm_nonneg _, (ht _ _ _ _ h).1⟩
  · exact zero_product (measure_singleton (0 : Space))
      (fun y _ h => mem_singleton_iff.mpr (norm_eq_zero.mp h.2))
  · intro r hr _
    let t := {y : Space | r/2 < ‖y‖ ∧ ‖y‖ ≤ r}
    have hm : MeasurableSet t := (measurableSet_lt measurable_const
      continuous_norm.measurable).inter (measurableSet_le continuous_norm.measurable measurable_const)
    have hc : Continuous (fun a : Exterior => ‖a.1‖) := continuous_fst.norm
    rw [show 262144*V^2*H^3*B*Q*r =
        8*r^3 * ((1024*V*H*B*Q)*(8*(H/(r/2))*(H/(r/2))*V)) by field_simp; ring]
    have hm' : MeasurableSet {a ∈ s | r/2 < ‖a.1‖ ∧ ‖a.1‖ ≤ r} :=
      hs.inter ((measurableSet_lt measurable_const hc.measurable).inter
        (measurableSet_le hc.measurable measurable_const))
    refine slice_bound hm' hm (by positivity) (by positivity)
      (volume_bounded hr.le t (fun _ h => h.2)) (fun _ _ h => h.2) ?_
    intro y hy
    refine (outer_slice hV hH hB hQ a (norm_pos_iff.mp (lt_trans (by positivity) hy.1)) _
      (hm'.preimage (measurable_const.prodMk measurable_id))
      (fun x p z h => (ht y x p z h.1).2)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr <;> exact hy.1.le

end

/-!
## Internal volume of an incoming triple

The total spin restriction implies both a tube condition for the third
particle and a projected binary spin condition. Only the energy window
depends on the binary position once the third particle is fixed.
-/

section

open NormedSpace Real

abbrev Interior := PairPhase × PairPhase

/-- All four bounds refer to actual phase coordinates. The endpoint t of
the energy window can include external potentials. -/
def internalWindow (R M L H : ℝ) (t : Space → ℝ) (y p x z : Space) : Prop :=
  ‖x‖ ≤ R ∧ ‖x‖ * ‖z‖ ≤ M ∧ ‖spin x z + spin y p‖ ≤ L ∧
  t x ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ t x + H

lemma internalWindow.third {R M L H : ℝ} {t : Space → ℝ} {y p x z : Space}
    (h : internalWindow R M L H t y p x z) : ‖spin y p‖ ≤ L + M := by
  calc
    ‖spin y p‖ = ‖(spin x z + spin y p) - spin x z‖ := by rw [add_sub_cancel_left]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h.2.2.1 ((norm_spin_le _ _).trans h.2.1))

lemma internalWindow.projection {R M L H : ℝ} {t : Space → ℝ} {y p x z : Space}
    (h : internalWindow R M L H t y p x z) (hy : y ≠ 0) :
    |⟪normalize y, spin x z⟫| ≤ L := by
  have ht := (inner_bound (norm_normalize_eq_one_iff.mpr hy) _).trans h.2.2.1
  have he : ⟪normalize y,spin y p⟫ = 0 := by
    simp [NormedSpace.normalize, real_inner_smul_left]
  rwa [inner_add_right, he, add_zero] at ht

lemma inner_fiber {R M L H : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hH : 0 ≤ H) {y p : Space} (hy : y ≠ 0)
    (s : Set PairPhase) (hs : MeasurableSet s) (t : Space → ℝ)
    (ht : ∀ x z, (x,z) ∈ s → internalWindow R M L H t y p x z) :
    volume s ≤ ENNReal.ofReal (64 * min M L * H * π * R^2) := by
  rcases le_total M L with h|h
  · rw [min_eq_left h]
    exact binary_volume hH hR hM s hs t fun x z hz =>
      ⟨(ht x z hz).1,(ht x z hz).2.1,(ht x z hz).2.2.2⟩
  · rw [min_eq_right h]
    exact binary_projected_volume (norm_normalize_eq_one_iff.mpr hy) hH hR hL s hs t
      fun x z hz => ⟨(ht x z hz).1,(ht x z hz).projection hy,(ht x z hz).2.2.2⟩

lemma triple_volume {R M L H D U : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hH : 0 ≤ H) (hD : 0 < D) (hU : 0 ≤ U) (s : Set Interior) (hs : MeasurableSet s)
    (t : Space → Space → Space → ℝ)
    (ht : ∀ y p x z, ((y,p),x,z) ∈ s → D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ D ∧ ‖p‖ ≤ U ∧
      internalWindow R M L H (t y p) y p x z) :
    volume s ≤ ENNReal.ofReal (256*D*U*(L+M)^2 * (64 * min M L * H * π * R^2)) := by
  let u := {a : PairPhase | D/2 ≤ ‖a.1‖ ∧ ‖a.1‖ ≤ D ∧ ‖a.2‖ ≤ U ∧
    ‖spin a.1 a.2‖ ≤ L + M}
  have hm : MeasurableSet u := (measurableSet_le measurable_const
    continuous_fst.norm.measurable).inter ((measurableSet_le continuous_fst.norm.measurable
      measurable_const).inter ((measurableSet_le continuous_snd.norm.measurable
        measurable_const).inter (measurableSet_le continuous_spin.norm.measurable measurable_const)))
  refine slice_bound hs hm (by positivity) (by positivity)
    (volume_messenger hD hU (add_nonneg hL hM) _ hm (fun _ _ h => h)) ?_ ?_
  · rintro ⟨y,p⟩ ⟨x,z⟩ hz
    obtain ⟨h0,h1,h2,h3⟩ := ht y p x z hz
    exact ⟨h0,h1,h2,h3.third⟩
  · rintro ⟨y,p⟩ hp
    have hy := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hp.1)
    exact inner_fiber hR hM hL hH hy _ (hs.preimage (measurable_const.prodMk measurable_id))
      (t y p) (fun x z h => (ht y p x z h).2.2.2)

lemma aimed_triple_volume {R M L H D U J : ℝ} {e : Space} (he : ‖e‖ = 1)
    (a : Space) (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hU : 0 < U) (hJ : 0 ≤ J)
    (s : Set Interior) (hs : MeasurableSet s) (t : Space → Space → Space → ℝ)
    (ht : ∀ y p x z, ((y,p),x,z) ∈ s → y ≠ 0 ∧ ‖y‖ ≤ D ∧ U/2 ≤ ‖p‖ ∧ ‖p‖ ≤ U ∧
      ‖spin e p - a‖ ≤ J ∧ internalWindow R M L H (t y p) y p x z) :
    volume s ≤ ENNReal.ofReal (256*D*(L+M)^2*J^2/U * (64 * min M L * H * π * R^2)) := by
  let u := {b : PairPhase | b.1 ≠ 0 ∧ ‖b.1‖ ≤ D ∧ U/2 ≤ ‖b.2‖ ∧ ‖b.2‖ ≤ U ∧
    ‖spin e b.2 - a‖ ≤ J ∧ ‖spin b.1 b.2‖ ≤ L + M}
  have hj : Continuous (fun b : PairPhase => ‖spin e b.2 - a‖) :=
    (((continuous_spin_const e).comp continuous_snd).sub continuous_const).norm
  have hm : MeasurableSet u := ((measurableSet_eq_fun measurable_fst measurable_const).compl).inter
    ((measurableSet_le continuous_fst.norm.measurable measurable_const).inter
    ((measurableSet_le measurable_const continuous_snd.norm.measurable).inter
    ((measurableSet_le continuous_snd.norm.measurable measurable_const).inter
    ((measurableSet_le hj.measurable measurable_const).inter
    (measurableSet_le continuous_spin.norm.measurable measurable_const)))))
  refine slice_bound hs hm (by positivity) (by positivity)
    (volume_aimed he a hD hU (add_nonneg hL hM) hJ _ hm (fun _ _ h => h.2)) ?_ ?_
  · rintro ⟨y,p⟩ ⟨x,z⟩ hz
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ht y p x z hz
    exact ⟨h0,h1,h2,h3,h4,h5.third⟩
  · rintro ⟨y,p⟩ hp
    exact inner_fiber hR hM hL hH hp.1 _ (hs.preimage (measurable_const.prodMk measurable_id))
      (t y p) (fun x z h => (ht y p x z h).2.2.2.2.2)

end

/-!
## Incoming 24-dimensional volume estimates

The exterior variables are integrated last. In the case of backward
aiming, the line in momentum space may depend on all exterior variables.
It must be common to the entire interior fiber.
-/

section

open Real

set_option synthInstance.maxSize 512

abbrev Phase := Exterior × Interior

def outerSpin (o : Exterior) : Space :=
  spin o.2.1.1 o.2.1.2 + spin o.1 o.2.2

def outerWindow (V Q R B H : ℝ) (a : Space) (o : Exterior) : Prop :=
  ‖o.1‖ ≤ R ∧ ‖o.2.1.1‖ ≤ Q ∧ ‖o.2.1.2‖ ≤ V ∧ ‖o.2.2‖ ≤ V ∧
  ‖spin o.2.1.1 o.2.1.2‖ ≤ B ∧ ‖outerSpin o - a‖ ≤ H

lemma measurable_outer (V Q R B H : ℝ) (a : Space) :
    MeasurableSet {o | outerWindow V Q R B H a o} := by
  have hc : Continuous (outerSpin) :=
    (continuous_spin.comp continuous_snd.fst).add
      (continuous_spin.comp (continuous_fst.prodMk continuous_snd.snd))
  exact (measurableSet_le continuous_fst.norm.measurable measurable_const).inter
    ((measurableSet_le continuous_snd.fst.fst.norm.measurable measurable_const).inter
    ((measurableSet_le continuous_snd.fst.snd.norm.measurable measurable_const).inter
    ((measurableSet_le continuous_snd.snd.norm.measurable measurable_const).inter
    ((measurableSet_le (continuous_spin.comp continuous_snd.fst).norm.measurable
      measurable_const).inter (measurableSet_le (hc.sub continuous_const).norm.measurable
        measurable_const)))))

lemma spin_tolerance {o : Exterior} {y p x z : Space} {L H : ℝ}
    (htot : ‖outerSpin o + (spin x z + spin y p)‖ ≤ H)
    (hi : ‖spin x z + spin y p‖ ≤ L) : ‖outerSpin o - 0‖ ≤ H + L := by
  rw [sub_zero]
  simpa using (norm_sub_le (outerSpin o + (spin x z + spin y p)) (spin x z + spin y p)).trans
    (add_le_add htot hi)

lemma exterior_slice {V Q R B H G : ℝ} (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hG : 0 ≤ G) (a : Space)
    {A : Type*} [MeasureSpace A] [SFinite (volume : Measure A)]
    {s : Set (Exterior × A)} (hs : MeasurableSet s)
    (ho : ∀ o i, (o,i) ∈ s → outerWindow V Q R B H a o)
    (hi : ∀ o, volume (Prod.mk o ⁻¹' s) ≤ ENNReal.ofReal G) :
    volume s ≤ ENNReal.ofReal (524288 * V^2 * H^3 * B * Q * R * G) := by
  have hm := measurable_outer V Q R B H a
  exact slice_bound hs hm (by positivity) hG
    (exterior_spin_volume hV hH hB hQ hR a _ hm (fun _ _ _ _ h => h)) ho (fun o _ => hi o)

/-- This covers the exterior-distance slab, the bounded-speed unit slab
and the unit slab with small angular momentum of the two singles. -/
theorem incoming_volume {V Q R B H r M L E D U : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L) (hE : 0 ≤ E) (hD : 0 < D) (hU : 0 ≤ U)
    {s : Set Phase} (hs : MeasurableSet s)
    (t : Exterior → Space → Space → Space → ℝ)
    (ho : ∀ o i, (o,i) ∈ s → outerWindow V Q R B H 0 o)
    (hi : ∀ o y p x z, (o,(y,p),x,z) ∈ s → D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ D ∧ ‖p‖ ≤ U ∧
      internalWindow r M L E (t o y p) y p x z) :
    volume s ≤ ENNReal.ofReal (524288 * V^2 * H^3 * B * Q * R *
      (256*D*U*(L+M)^2 * (64 * min M L * E * π * r^2))) := by
  exact exterior_slice hV hQ hR hB hH (by positivity) 0 hs ho fun o =>
    triple_volume hr hM hL hE hD hU _ (hs.preimage (measurable_const.prodMk measurable_id))
      (t o) (hi o)

/-- On the other part of the unit slab, restrict the messenger momentum
to a tube of radius J prescribed by the exterior variables. -/
theorem aimed_incoming_volume {V Q R H r M L E D U J : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hU : 0 < U) (hJ : 0 ≤ J) {s : Set Phase} (hs : MeasurableSet s)
    (t : Exterior → Space → Space → Space → ℝ)
    (ho : ∀ o i, (o,i) ∈ s → outerWindow V Q R (Q*V) H 0 o)
    (hi : ∀ o, ∃ e a : Space, ‖e‖ = 1 ∧ ∀ y p x z, (o,(y,p),x,z) ∈ s →
      y ≠ 0 ∧ ‖y‖ ≤ D ∧ U/2 ≤ ‖p‖ ∧ ‖p‖ ≤ U ∧ ‖spin e p - a‖ ≤ J ∧
      internalWindow r M L E (t o y p) y p x z) :
    volume s ≤ ENNReal.ofReal (524288 * V^3 * H^3 * Q^2 * R *
      (256*D*(L+M)^2*J^2/U * (64 * min M L * E * π * r^2))) := by
  rw [show 524288 * V^3 * H^3 * Q^2 * R = 524288 * V^2 * H^3 * (Q*V) * Q * R by ring]
  apply exterior_slice hV hQ hR (by positivity) hH (by positivity) 0 hs ho
  intro o
  obtain ⟨e,a,he,ha⟩ := hi o
  exact aimed_triple_volume he a hr hM hL hE hD hU hJ _
    (hs.preimage (measurable_const.prodMk measurable_id)) (t o) ha

end

/-!
## Direct occupation windows

Keep the messenger displacement and momentum fixed while integrating the
exterior coordinates. In particular the angular shift in this step can be
arbitrarily large. Integrate the binary momentum at fixed position first.
-/

section

open Real
set_option synthInstance.maxSize 512

abbrev DirectPhase := PairPhase × (Exterior × PairPhase)

lemma direct_tolerance {o : Exterior} {y p x z : Space} {M H : ℝ}
    (htot : ‖outerSpin o + (spin x z + spin y p)‖ ≤ H)
    (hi : ‖x‖ * ‖z‖ ≤ M) : ‖outerSpin o - (-spin y p)‖ ≤ H + M := by
  rw [show outerSpin o - (-spin y p) = (outerSpin o + (spin x z + spin y p)) - spin x z by abel]
  exact (norm_sub_le _ _).trans (add_le_add htot ((norm_spin_le _ _).trans hi))

def directFactor (V Q R H r M E : ℝ) : ℝ :=
  524288 * V^3 * H^3 * Q^2 * R * (64 * M * E * π * r^2)

def directWindow (V Q R H r M E : ℝ) (t : Exterior → Space → ℝ)
    (y p : Space) (o : Exterior) (x z : Space) : Prop :=
  outerWindow V Q R (Q*V) H (-spin y p) o ∧
  ‖x‖ ≤ r ∧ ‖x‖*‖z‖ ≤ M ∧ t o x ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ t o x + E

/-- Uniform in the spin shift and the center of the binary energy shell. -/
theorem direct_volume {V Q R H r M E D U : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hM : 0 ≤ M) (hE : 0 ≤ E) (hD : 0 ≤ D) (hU : 0 ≤ U)
    {s : Set DirectPhase} (hs : MeasurableSet s)
    (t : Space → Space → Exterior → Space → ℝ)
    (ht : ∀ y p o x z, ((y,p),o,x,z) ∈ s → ‖y‖ ≤ D ∧ ‖p‖ ≤ U ∧
      directWindow V Q R H r M E (t y p) y p o x z) :
    volume s ≤ ENNReal.ofReal (64 * D^3 * U^3 * directFactor V Q R H r M E) := by
  let u := {y : Space | ‖y‖ ≤ D} ×ˢ {p : Space | ‖p‖ ≤ U}
  have hm : MeasurableSet u := (measurableSet_le continuous_norm.measurable measurable_const).prod
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hv : volume u ≤ ENNReal.ofReal (64 * D^3 * U^3) := by
    unfold u
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      show 64 * D^3 * U^3 = 8*D^3 * (8*U^3) by ring, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (volume_bounded hD _ (fun _ h => h)) (volume_bounded hU _ (fun _ h => h))
  unfold directFactor
  refine slice_bound hs hm (by positivity) (by positivity) hv ?_ ?_
  · rintro ⟨y,p⟩ ⟨o,x,z⟩ h
    exact ⟨(ht _ _ _ _ _ h).1,(ht _ _ _ _ _ h).2.1⟩
  · rintro ⟨y,p⟩ _
    rw [show 524288 * V^3 * H^3 * Q^2 * R = 524288 * V^2 * H^3 * (Q*V) * Q * R by ring]
    have hs' := hs.preimage (measurable_const (a := (y,p)) |>.prodMk measurable_id)
    refine exterior_slice hV hQ hR (by positivity) hH (by positivity) (-spin y p) hs' ?_ ?_
    · rintro o ⟨x,z⟩ h
      exact (ht y p o x z h).2.2.1
    · intro o
      exact binary_volume hE hr hM _ (hs'.preimage (measurable_const.prodMk measurable_id))
        (t y p o) (fun x z h => (ht y p o x z h).2.2.2)

end

/-!
## Weighted volume with two tight binaries

The hard binary carries the energy shell. For the other binary the relative
speed can be arbitrarily large, so it is included in the volume integral.
The variables (y,p) now describe this second binary.
-/

section

open Real
set_option synthInstance.maxSize 512

lemma shell_speed {v C r d u : ℝ} (hc : 0 ≤ C) (hr : 0 < r)
    (hd : r/2 < d) (hdv : v^2 * d ≤ C) (hdu : u^2 * d ≤ C) :
    v + u ≤ √(8*C/r) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ hr]
  have h1 := mul_le_mul_of_nonneg_left hd.le (sq_nonneg v)
  have h2 := mul_le_mul_of_nonneg_left hd.le (sq_nonneg u)
  nlinarith only [h1,h2,hdv,hdu,mul_nonneg (sq_nonneg (v-u)) hr.le]

/-- At separation at most C/v², the factor multiplying the direct
exterior-binary volume is at most 8192 C³/v³. -/
theorem double_binary_volume {V Q R H r M E v C : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hM : 0 ≤ M) (hE : 0 ≤ E) (hv : 0 < v) (hc : 0 < C)
    {s : Set DirectPhase} (hs : MeasurableSet s)
    (t : Space → Space → Exterior → Space → ℝ)
    (ht : ∀ y p o x z, ((y,p),o,x,z) ∈ s → 0 < ‖y‖ ∧ v^2 * ‖y‖ ≤ C ∧ ‖p‖^2 * ‖y‖ ≤ C ∧
      directWindow V Q R H r M E (t y p) y p o x z) :
    (∫⁻ a in s, ENNReal.ofReal (1 + ‖a.1.2‖/v)) ≤
      ENNReal.ofReal (8192 * C^3 / v^3 * directFactor V Q R H r M E) := by
  let F := directFactor V Q R H r M E
  have hF : 0 ≤ F := by unfold F directFactor; positivity
  let g (a : DirectPhase) := ENNReal.ofReal (1 + ‖a.1.2‖/v)
  change (∫⁻ a in s, g a) ≤ ENNReal.ofReal (8192 * C^3 / v^3 * F)
  rw [← withDensity_apply _ hs, show 8192*C^3/v^3*F = (4096*C^2/v*F)*(C/v^2)*2 by
    field_simp; ring]
  apply measure_dyadic (fun a => ‖a.1.1‖) (by positivity) (by positivity)
  · rintro ⟨⟨y,p⟩,o,x,z⟩ h
    exact ⟨norm_nonneg _, (le_div_iff₀' (by positivity)).mpr (ht y p o x z h).2.1⟩
  · have hempty : {a ∈ s | ‖a.1.1‖ = 0} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨⟨y,p⟩,o,x,z⟩ h
      exact (ht y p o x z h.1).1.ne' h.2
    rw [hempty, measure_empty]
  · intro d hd _
    let u := {a ∈ s | d/2 < ‖a.1.1‖ ∧ ‖a.1.1‖ ≤ d}
    have hm : MeasurableSet u := hs.inter ((measurableSet_lt measurable_const
      continuous_fst.fst.norm.measurable).inter (measurableSet_le
        continuous_fst.fst.norm.measurable measurable_const))
    let P := √(8*C/d)
    have hP : 0 ≤ P := by unfold P; positivity
    have bound : ∀ a ∈ u, v + ‖a.1.2‖ ≤ P := by
      rintro ⟨⟨y,p⟩,o,x,z⟩ h
      obtain ⟨_,h1,h2,_⟩ := ht y p o x z h.1
      exact shell_speed hc.le hd h.2.1 h1 h2
    have hu : volume u ≤ ENNReal.ofReal (64 * d^3 * P^3 * F) := by
      apply direct_volume hV hQ hR hH hr hM hE hd.le hP hm t
      intro y p o x z h
      exact ⟨h.2.2,(le_add_of_nonneg_left hv.le).trans (bound ((y,p),o,x,z) h),(ht y p o x z h.1).2.2.2⟩
    rw [withDensity_apply _ hm]
    refine le_trans (b := ∫⁻ _ in u, ENNReal.ofReal (P/v)) (setLIntegral_mono' hm ?_) ?_
    · intro a h
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_self hv.ne', ← add_div]
      exact div_le_div_of_nonneg_right (bound a h) hv.le
    · rw [setLIntegral_const]
      refine (mul_le_mul_right hu _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have he : P^2 = 8*C/d := Real.sq_sqrt (by positivity)
      rw [show P/v * (64 * d^3 * P^3 * F) = (64 * d^3 / v * F)*(P^2)^2 by ring, he]
      exact le_of_eq (by field_simp; ring)

end

/-!
## Discarding the bounded center-of-mass factor

The constant from changing coordinates depends only on the chosen
linear equivalence. In particular it is independent of every scale
and every phase test.
-/

section

namespace PhaseChange

set_option synthInstance.maxSize 512

scoped instance productHaar {X Y : Type*} [AddGroup X] [AddGroup Y]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasureSpace X] [MeasureSpace Y]
    [MeasurableAdd₂ X] [MeasurableAdd₂ Y] [SFinite (volume : Measure Y)]
    [Measure.IsAddHaarMeasure (volume : Measure X)] [Measure.IsAddHaarMeasure (volume : Measure Y)] :
    Measure.IsAddHaarMeasure (volume : Measure (X × Y)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A] [Measure.IsAddHaarMeasure (volume : Measure A)]

def jacobian (e : E ≃ₗ[ℝ] PairPhase × A) : ENNReal :=
  (Measure.addHaarScalarFactor (volume.map e) volume : NNReal)

lemma jacobian_finite (e : E ≃ₗ[ℝ] PairPhase × A) : jacobian e ≠ ⊤ :=
  ENNReal.coe_ne_top

end PhaseChange

end

end TruthMines.FiveBody
