module

public import TruthMines.Results.StationaryOrbitCharging.Statement
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-! # Rigidity or a common lower bound for three covector squares -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle IsManifold
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StationaryOrbitCharging

/-- The two positive kinetic terms in dimension three have a common null direction. -/
private theorem twoKer {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (dim : Module.finrank ℝ W = 3) (a b : W →L[ℝ] ℝ) :
    ∃ v, v ≠ 0 ∧ a v = 0 ∧ b v = 0 := by
  let f := a.toLinearMap.prod b.toLinearMap
  have hn : ¬ Function.Injective f := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    rw [dim, Module.finrank_prod, Module.finrank_self] at hh
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,eq,ne⟩ := hn
  exact ⟨x-y,sub_ne_zero.mpr ne,by rw [map_sub, sub_eq_zero]; exact congrArg Prod.fst eq,
    by rw [map_sub,sub_eq_zero]; exact congrArg Prod.snd eq⟩

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "T" => TangentSpace I₀

/-- Use the ordinary Fermat theorem in a smooth chart. -/
private theorem maxRate {u : M → ℝ} {p : M} (hm : IsLocalMax u p)
    (v : T p) : mvfderiv I₀ u p v = 0 := by
  let e := chartAt E p
  have he : e ∈ maximalAtlas I₀ ∞ M := chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source E p
  have lim : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [e.left_inv hp] using (e.continuousAt_symm (e.map_source hp)).tendsto
  have hm' : IsLocalMax (fun y => u (e.symm y)) (e p) := by
    change ∀ᶠ y in 𝓝 (e p), u (e.symm y) ≤ u (e.symm (e p))
    rw [e.left_inv hp]
    exact lim.eventually hm
  let z := mvfderiv I₀ e p v
  have ev : AtlasChart.field e z p = v :=
    (AtlasChart.deriv_invertible e he hp).injective (AtlasChart.push_field e he z hp)
  rw [← ev, show mvfderiv I₀ u p (AtlasChart.field e z p) = _ from
    AtlasChart.rate e he hp u z, hm'.fderiv_eq_zero]
  rfl

/-- A strict logarithmic gap somewhere yields an interior point where
the square of the second differential dominates that of the first.
The cutoff avoids any regular-value requirement on the level k. -/
private theorem rise {s t : M → ℝ}
    (hs : MDifferentiable I₀ 𝓘(ℝ,ℝ) s) (ht : MDifferentiable I₀ 𝓘(ℝ,ℝ) t)
    (hc : ∀ k, IsCompact {p | s p ≤ k}) {q : M} {k : ℝ} (hk : s q < k) (hq : s q < t q) :
    ∃ p, s p < k ∧ s p < t p ∧ ∀ v : T p, (mvfderiv I₀ s p v)^2 ≤ (mvfderiv I₀ t p v)^2 := by
  let u : M → ℝ := (t - s) * ((fun _ => k) - s)
  have hu : Continuous u := (ht.continuous.sub hs.continuous).mul
    (continuous_const.sub hs.continuous)
  obtain ⟨p,hp,hm⟩ := (hc k).exists_isMaxOn ⟨q,hk.le⟩ hu.continuousOn
  have pos : 0 < (t p - s p) * (k - s p) :=
    (show 0 < u q from mul_pos (sub_pos.mpr hq) (sub_pos.mpr hk)).trans_le (hm hk.le)
  have pos1 := pos_of_mul_pos_left pos (sub_nonneg.mpr (show s p ≤ k from hp))
  have pos2 := pos_of_mul_pos_right pos pos1.le
  have max : IsLocalMax u p := hm.isLocalMax (Filter.mem_of_superset
    (hs.continuous.continuousAt.eventually (gt_mem_nhds (sub_pos.mp pos2)))
    (fun y (h : s y < k) => show s y ≤ k from h.le))
  refine ⟨p,sub_pos.mp pos2,sub_pos.mp pos1,?_⟩
  intro v
  have h := maxRate max v
  unfold u at h
  rw [mvfderiv_mul ((ht p).sub (hs p)) (mdifferentiableAt_const.sub (hs p)),
    mvfderiv_sub (ht p) (hs p), mvfderiv_sub mdifferentiableAt_const (hs p),
    mvfderiv_const] at h
  simp only [add_apply,smul_apply,smul_eq_mul,sub_apply,neg_apply,zero_sub,Pi.sub_apply] at h
  set x := mvfderiv I₀ s p v
  set y := mvfderiv I₀ t p v
  apply le_of_mul_le_mul_left _ pos2
  nlinarith only [congrArg (fun z => z * (x+x)) h,
    mul_nonneg pos1.le (sq_nonneg x),mul_nonneg pos2.le (sq_nonneg (y-x))]


local notation "Metric" => PseudoRiemannianMetric I₀ M

private theorem sqPos {p : M} (g : Metric)
    (pos : ∀ v : T p, v ≠ 0 → 0 < g.form p v v)
    (a : T p →L[ℝ] ℝ) (ha : a ≠ 0) : 0 < g.metricTrace p (square a) := by
  let u := (g.musical p).symm a.toLinearMap
  have hu : u ≠ 0 := by
    intro h
    have eq : a.toLinearMap = 0 := by
      rw [← (g.musical p).apply_symm_apply a.toLinearMap,
        show (g.musical p).symm a.toLinearMap = 0 from h, map_zero]
    exact ha (ContinuousLinearMap.ext (fun x => DFunLike.congr_fun eq x))
  have he (v : T p) : g.form p u v = a v :=
    DFunLike.congr_fun ((g.musical p).apply_symm_apply a.toLinearMap) v
  let b := Module.finBasis ℝ (T p)
  rw [g.metricTrace_in_basis p b]
  have hb (i) : a ((g.musical p).symm (b.coord i)) = b.repr u i := by
    rw [← he, g.symmetric p]
    exact DFunLike.congr_fun ((g.musical p).apply_symm_apply (b.coord i)) u
  apply lt_of_lt_of_eq (pos u hu)
  rw [he]
  calc
    _ = a (∑ i, b.repr u i • b i) := congrArg a (b.sum_repr u).symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      change a (_ • _) = a (b i) * a _
      rw [map_smul,smul_eq_mul,hb,mul_comm]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem squareZero (p : M) : square (0 : T p →L[ℝ] ℝ) = 0 := by
  ext
  simp [square]

private theorem sqNonneg {p : M} (g : Metric)
    (pos : ∀ v : T p, v ≠ 0 → 0 < g.form p v v) (a : T p →L[ℝ] ℝ) :
    0 ≤ g.metricTrace p (square a) := by
  by_cases ha : a = 0
  · rw [ha,squareZero p,map_zero]
  · exact (sqPos g pos a ha).le

end

public theorem charging : Claim.charging := by
  intro E M _ _ _ _ _ _ _ _ g D hd hD s t hs ht W₀ W A B dim _ pos hc seed target
  obtain ⟨r₀,l₀⟩ := seed
  obtain ⟨r,l⟩ := target
  simp only [Pi.zero_apply,zero_apply,zero_mul,sub_zero] at r₀
  constructor
  · intro q
    by_contra! h
    obtain ⟨v,hv,h₀,h₁⟩ := twoKer (W := TangentSpace 𝓘(ℝ,E) q) dim (mvfderiv 𝓘(ℝ,E) t q) (W q)
    have he := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr h) (pos q v hv)
    have e := r q v v
    rw [h₀,h₁] at e
    nlinarith only [e,r₀ q v v,he,sq_nonneg (mvfderiv 𝓘(ℝ,E) s q v),sq_nonneg (W₀ q v),
      sq_nonneg (A q v),sq_nonneg (B q v)]
  by_cases eq : s = t
  · -- Equal potentials force the trace of the Maxwell square sum to vanish.
    left
    subst t
    have e (p : M) : square (W p) =
        square (W₀ p) + square (A p) + square (B p) := by
      ext v w
      change W p v * W p w = W₀ p v * W₀ p w + A p v * A p w + B p v * B p w
      linarith only [r₀ p v w,r p v w]
    have tr (p : M) :
        g.metricTrace p (square (A p)) + g.metricTrace p (square (B p)) = 0 := by
      have h := l₀ p
      rw [Pi.zero_apply, squareZero p,
        map_zero] at h
      have h' := l p
      rw [h,e,map_add,map_add] at h'
      linarith only [h']
    have az : A = 0 := by
      funext p
      by_contra hn
      have h := add_pos_of_pos_of_nonneg (sqPos g (pos p) (A p) hn) (sqNonneg g (pos p) (B p))
      exact h.ne (tr p).symm
    have bz : B = 0 := by
      funext p
      by_contra hn
      have h := add_pos_of_nonneg_of_pos (sqNonneg g (pos p) (A p)) (sqPos g (pos p) (B p) hn)
      exact h.ne (tr p).symm
    refine ⟨rfl,az,bz,fun p => ?_⟩
    rw [e,az,bz,Pi.zero_apply,squareZero p]
    ext v w
    simp only [add_apply,zero_apply,add_zero]
  · -- Localize at the specified gap threshold c.
    right
    refine ⟨eq,?_⟩
    intro q k c hk _ hq
    have hs' := hs.mdifferentiable (by simp)
    have ht' := ht.mdifferentiable (by simp)
    have htc : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (t - fun _ => c) :=
      ht'.sub mdifferentiable_const
    obtain ⟨p,hp,hg,hv⟩ := rise (t := t - fun _ => c) hs' htc hc hk
      (by change s q < t q - c; linarith)
    refine ⟨p,hp,?_,?_⟩
    · change s p < t p - c at hg
      linarith
    intro v
    have hz := hv v
    rw [mvfderiv_sub (g' := fun _ => c) (ht' p) mdifferentiableAt_const,mvfderiv_const,sub_zero] at hz
    nlinarith only [r₀ p v v,r p v v,hz,sq_nonneg (W p v)]

end TruthMines.Results.StationaryOrbitCharging
