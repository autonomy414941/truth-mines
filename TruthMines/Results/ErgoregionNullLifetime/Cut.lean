module

public import TruthMines.Results.ErgoregionNullLifetime.Growth
public import TruthMines.Core.Geometry.Lorentzian.CausalChartCone

/-! A compact spatial cut gives a global minimum and a compact
family of launches there. The witnesses may later travel off the cut. -/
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
  (inv : ∀ r, MapsTo (Φ r) (closure S) (closure S))

def cut (τ : M → ℝ) (S : Set M) : Set M := {x ∈ S | τ x = 0}

include split in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem on_cut (p : M) : τ (Φ (-τ p) p) = 0 := by
  rw [split.2.2.2.1,add_neg_cancel]

include split inv in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem Stationary.return_minimum (hp : p ∈ minima g₀ T S m) :
    Φ (-τ p) p ∈ cut τ (minima g₀ T S m) :=
  ⟨⟨inv _ hp.1,(split.norm _ _).trans hp.2⟩,on_cut split _⟩

include split inv hT leaf in
theorem Stationary.cut_minimum (ne : S.Nonempty) (compact : IsCompact (cut τ (closure S))) :
    ∃ m : ℝ, 0 ≤ m ∧ (∀ x ∈ closure S, m ≤ G.form x (T x) (T x)) ∧
      (cut τ (minima g₀ T S m)).Nonempty ∧ IsCompact (cut τ (minima g₀ T S m)) := by
  let X := fun p => G.form p (T p) (T p)
  have cx : Continuous X := G.toPseudoRiemannianMetric.continuous_pair continuous_id
    (v := T) (w := T) hT.continuous hT.continuous
  obtain ⟨x,hx⟩ := ne
  have a : (cut τ (closure S)).Nonempty :=
    ⟨Φ (-τ x) x, inv _ (subset_closure hx), on_cut split x⟩
  obtain ⟨p,hp,hmin⟩ := compact.exists_isMinOn a cx.continuousOn
  obtain ⟨k,nk,inc⟩ := exists_incident (N := N) (fun x hx => (leaf x hx).1) hp.1
  have nn : 0 ≤ X p := (tangent_cone G nk (inc.null leaf) _ (inc.orth hT leaf)).1
  refine ⟨X p,nn,?_,⟨p,⟨hp.1,rfl⟩,hp.2⟩,?_⟩
  · intro q hq
    rw [← split.norm (-τ q) q]
    exact hmin (show Φ (-τ q) q ∈ cut τ (closure S) from ⟨inv _ hq,on_cut split q⟩)
  · exact compact.of_isClosed_subset
      ((isClosed_closure.inter (isClosed_eq cx continuous_const)).inter
        (isClosed_eq split.1.continuous continuous_const)) (fun _ h => ⟨h.1.1,h.2⟩)

include split met ht hT hs in
theorem Stationary.speed_shift (r : ℝ) (p : M) :
    speed τ (launch D T (Φ r p)) = speed τ (launch D T p) := by
  have eq := split.transport met ht hT r p hs (geodesicTimeDomain_zero D hs (launch D T p))
  rwa [(maximalGeodesicFlow D hs).initial,(maximalGeodesicFlow D hs).initial] at eq

variable (lower : ∀ x ∈ closure S, m ≤ G.form x (T x) (T x))

include split leaf met ht hT hk lower in
theorem Stationary.positive_speed (hp : p ∈ minima g₀ T S m) (nz : along D T T p ≠ 0) :
    0 < speed τ (launch D T p) := by
  obtain ⟨k,nk,inc⟩ := exists_incident (N := N) (fun x hx => (leaf x hx).1) hp.1
  obtain ⟨r,hr⟩ := normal_acceleration met ht hT hk leaf lower hp inc nk
  have null : G.form p (along D T T p) (along D T T p) = 0 := by
    simp only [hr,map_smul,smul_apply,inc.null leaf,smul_zero]
  exact abs_pos.mpr (fun h => (split.2.1 _ _ nz h).ne' null)

include split leaf met ht hT hk inv lower in
theorem Stationary.uniform_rate (hΛ : 0 < Λ) (nn : 0 ≤ m)
    (ne : (cut τ (minima g₀ T S m)).Nonempty) (compact : IsCompact (cut τ (minima g₀ T S m))) :
    (∃ p ∈ cut τ (minima g₀ T S m), m = 0 ∧ along D T T p = 0) ∨
      ∃ c : ℝ, 0 < c ∧ (0 < m → c = Λ*m/2) ∧
        ∀ p ∈ minima g₀ T S m, c ≤ rate D T τ Λ m p := by
  by_cases pos : 0 < m
  · exact .inr ⟨Λ*m/2,by positivity,fun _ => rfl,fun _ _ => by simp [rate,pos]⟩
  let f := fun p => speed τ (launch D T p) ^ 2
  have cont : Continuous (launch D T) := (acceleration_smooth hs hT).continuous
  have cf : Continuous f := (split.speed_continuous.comp cont).pow 2
  obtain ⟨p,hp,lo⟩ := compact.exists_isMinOn ne cf.continuousOn
  by_cases z : along D T T p = 0
  · exact .inl ⟨p,hp,le_antisymm (le_of_not_gt pos) nn,z⟩
  have cp := split.positive_speed met ht hT hk leaf lower hp.1 z
  refine .inr ⟨f p,sq_pos_of_pos cp,fun h => (pos h).elim,?_⟩
  intro x hx
  have h : f p ≤ f (Φ (-τ x) x) := lo (split.return_minimum inv hx)
  rw [rate,ite_eq_right pos]
  exact h.trans_eq (congrArg (fun a : ℝ => a^2) (split.speed_shift met ht hT (hs := hs) _ x))

end TruthMines.Results.ErgoregionNullLifetime
