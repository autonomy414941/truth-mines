module

public import TruthMines.Results.ErgoregionNullLifetime.Advance
public import TruthMines.Results.ErgoregionNullLifetime.Cut

/-! Maximize the clock rate in the compact family of evolved phases
over the spatial cut. A forward step and a time translation contradict
maximality if every launch has the claimed endpoint. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ m : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (leaf : NullLeaf G.toPseudoRiemannianMetric D hs T N S)
  {k : TangentSpace 𝓘(ℝ,E) p} (dim : Module.finrank ℝ E = 4)
  (lower : ∀ p ∈ closure S, m ≤ G.form p (T p) (T p))
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)
variable {c : ℝ} (pos : 0 < c) (bound : ∀ p ∈ minima G.toPseudoRiemannianMetric T S m,
    c ≤ rate D T τ Λ m p)
  (inv : ∀ r, MapsTo (Φ r) (closure S) (closure S))

private theorem time_shift {c a d t : ℝ} (hc : 0 < c) (hd : 0 < d)
    (ha : 1 + c*d ≤ a) (ht : t ∈ Icc (-(1/c)) 0) :
    (t-d)/a ∈ Icc (-(1/c)) 0 := by
  have ap : 0 < a := by linarith only [ha,mul_pos hc hd]
  refine ⟨(le_div_iff₀ ap).mpr ?_,div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (ht.2.trans hd.le)) ap.le⟩
  have eq : -(1/c) * (1 + c*d) = -(1/c) - d := by field_simp; ring
  exact (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr (by positivity))).trans
    (eq.le.trans (sub_le_sub ht.1 le_rfl))

include split met ht hT hk leaf dim lower ein pos bound inv in
theorem Stationary.incomplete (ne : (minima g₀ T S m).Nonempty)
    (compact : IsCompact (cut τ (minima g₀ T S m))) :
    ∃ p ∈ cut τ (minima g₀ T S m), along D T T p ≠ 0 ∧
      -(1/c) ∉ geodesicTimeDomain D hs (launch D T p) := by
  by_contra! all
  let F := maximalGeodesicFlow D hs
  let J := Icc (-(1/c)) 0
  let K := launch D T '' cut τ (minima g₀ T S m)
  let f := fun z : ℝ × TM => F.flow z.1 z.2
  let C := f '' (J ×ˢ K)
  have cont : Continuous (launch D T) := (acceleration_smooth hs hT).continuous
  have dom : J ×ˢ K ⊆ F.domain := by
    rintro ⟨t,u⟩ ⟨ht,hu⟩
    change t ∈ geodesicTimeDomain D hs u
    by_cases z : u.2 = 0
    · obtain ⟨p,v⟩ := u
      change v = 0 at z
      subst v
      exact (zero_phase_fixed D hs p t).1
    obtain ⟨p,hp,rfl⟩ := hu
    exact (geodesicTimeDomain_interval D hs _).out (all p hp z)
      (geodesicTimeDomain_zero D hs _) ht
  have cc : IsCompact C := (isCompact_Icc.prod (compact.image cont)).image_of_continuousOn
    (F.smooth.continuousOn.mono dom)
  obtain ⟨q,hq,nq⟩ := nonzero_launch split met ht hT hk leaf dim lower ein pos bound ne
  let v := launch D T (Φ (-τ q) q)
  have hv : v ∈ K := ⟨_,split.return_minimum inv hq,rfl⟩
  have nz : 0 < speed τ v :=
    (split.positive_speed met ht hT hk leaf lower hq nq).trans_eq
      (split.speed_shift met ht hT (hs := hs) _ q).symm
  have incl : v ∈ C := ⟨(0,v),⟨⟨neg_nonpos.mpr (by positivity),le_rfl⟩,hv⟩,F.initial v⟩
  obtain ⟨w,⟨⟨t,u⟩,⟨jt,hu⟩,rfl⟩,maximal⟩ :=
    cc.exists_isMaxOn ⟨_,incl⟩ split.speed_continuous.continuousOn
  have top : 0 < speed τ (F.flow t u) := nz.trans_le (maximal incl)
  have nu : u.2 ≠ 0 := by
    intro z
    obtain ⟨p,v⟩ := u
    change v = 0 at z
    subst v
    rw [show F.flow t (TotalSpace.mk' E p (0 : TangentSpace I₀ p)) = _
      from (zero_phase_fixed D hs p t).2] at top
    simp [speed] at top
  have dt : (t,u) ∈ F.domain := dom (show (t,u) ∈ J ×ˢ K from ⟨jt,hu⟩)
  obtain ⟨p,hp,rfl⟩ := hu
  let u := launch D T p
  obtain ⟨k,nk,inc⟩ := exists_incident (N := N) (fun x hx => (leaf x hx).1) hp.1.1
  obtain ⟨r,hr⟩ := normal_acceleration met ht hT hk leaf lower hp.1 inc nk
  have ib : Incident N S p (along D T T p) := hr.symm ▸ inc.smul r
  obtain ⟨d,hd,dp,a,ha,x,hx,_,eq⟩ := advance split met ht hT hk leaf dim lower ein pos bound
    hp.1 (along D T T p) nu ib zero_le_one (one_smul ℝ _).symm
  have gt : 1 < a := by linarith only [ha,mul_pos pos dp]
  -- Rewind the amplified launch to the old maximizing event. Its affine
  -- time is still in J even if the maximum was at the negative endpoint.
  let s := (t-d)/a
  have ts : d + a*s = t := by
    dsimp [s]
    rw [mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans gt))]
    ring
  have back : (a*s,F.flow d u) ∈ F.domain :=
    (F.add_domain hd).mpr (by rw [ts]; exact dt)
  have scaled : s ∈ geodesicTimeDomain D hs (launch D T x) ∧
      F.flow s (launch D T x) = scaleVector a (F.flow t u) := by
    rw [eq]
    have sc := rescale_forward D hs a (F.flow d u) (t := s) back
    exact ⟨sc.1,sc.2.trans (congrArg (scaleVector a)
      ((F.add_value hd back).symm.trans (congrArg (fun r => F.flow r u) ts)))⟩
  let y := Φ (-τ x) x
  have mem : F.flow s (launch D T y) ∈ C :=
    ⟨(s,launch D T y),⟨time_shift pos dp ha jt,⟨y,split.return_minimum inv hx,rfl⟩⟩,rfl⟩
  have ceiling : speed τ (F.flow s (launch D T y)) ≤ speed τ (F.flow t u) := maximal mem
  have tr : speed τ (F.flow s (launch D T y)) = speed τ (F.flow s (launch D T x)) :=
    split.transport met ht hT _ _ hs scaled.1
  have sc : speed τ (scaleVector a (F.flow t u)) = a * speed τ (F.flow t u) := by
    let z := F.flow t u
    have sm : mvfderiv I₀ τ z.1 (a • z.2) = a * mvfderiv I₀ τ z.1 z.2 :=
      (mvfderiv I₀ τ z.1).map_smul a z.2
    change |mvfderiv I₀ τ z.1 (a • z.2)| = a * |mvfderiv I₀ τ z.1 z.2|
    rw [sm,abs_mul,abs_of_pos (zero_lt_one.trans gt)]
  rw [tr,scaled.2,sc] at ceiling
  exact (lt_mul_of_one_lt_left top gt).not_ge ceiling

end TruthMines.Results.ErgoregionNullLifetime
