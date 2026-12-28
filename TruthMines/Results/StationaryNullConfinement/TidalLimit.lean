module

public import TruthMines.Results.StationaryNullConfinement.CurvatureLimit
public import TruthMines.Results.StationaryNullConfinement.Optics

/-! A chronological clock selects the unique limiting normal at a zero of X.
An eigenvalue is recovered by evaluating its eigenvector with the same clock. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}
  {Λ : ℝ}
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (met : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (hk : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ)
  (dim : Module.finrank ℝ E = 4)
  (ein : ∀ x, ricciTensor D hs ht x = Λ • G.form x)

section

variable {p : M} {x : ℕ → M} {k : (i : ℕ) → TangentSpace 𝓘(ℝ,E) (x i)}
  {v : TangentSpace 𝓘(ℝ,E) p}

include split hT in
omit [CompleteSpace E] [T2Space M] in
theorem normal_limit (base : Tendsto x atTop (𝓝 p)) (zero : normT g₀ T p = 0)
    (h : ∀ i, mvfderiv I₀ τ (x i) (k i) = 1 ∧ G.form (x i) (k i) (k i) = 0 ∧
      G.form (x i) (T (x i)) (k i) = 0) :
    Over x p k (T p) := by
  let z := fun i => TotalSpace.mk' E (x i) (k i)
  apply tendsto_of_subseq_tendsto
  intro φ tφ
  obtain ⟨y,ψ,_,ty⟩ := phase_subsequence split (u := z ∘ φ) (base.comp tφ)
    (a := 1) (b := 0) (fun n => (h _).1) (fun n => (h _).2.1)
  let w := TotalSpace.mk' E p y
  have a : clock τ w = 1 := tendsto_nhds_unique
    ((clock_continuous split).continuousAt.tendsto.comp ty)
    (tendsto_const_nhds.congr (fun n => (h (φ (ψ n))).1.symm))
  have b : G.form p y y = 0 := tendsto_nhds_unique
    ((square_continuous g₀).continuousAt.tendsto.comp ty)
    (tendsto_const_nhds.congr (fun n => (h (φ (ψ n))).2.1.symm))
  have cont : Continuous (fun u : TM => G.form u.1 (T u.1) u.2) :=
    G.toPseudoRiemannianMetric.continuous_pair (continuous_proj E _) (v := fun u : TM => T u.1)
      (w := fun u => u.2) (hT.continuous.comp (continuous_proj E _)) continuous_id
  have c : G.form p (T p) y = 0 := tendsto_nhds_unique (cont.continuousAt.tendsto.comp ty)
    (tendsto_const_nhds.congr (fun n => (h (φ (ψ n))).2.2.symm))
  have nt : T p ≠ 0 := by
    intro e
    have tt := clock_unit split p
    rw [e,map_zero] at tt
    exact zero_ne_one tt
  obtain ⟨r,eq⟩ := (tangent_cone G nt zero y c).2 b
  change mvfderiv I₀ τ p y = 1 at a
  rw [eq,map_smul,smul_eq_mul,clock_unit split,mul_one] at a
  have val : y = T p := eq.trans (by rw [a,one_smul])
  rw [val] at ty
  exact ⟨ψ,ty⟩

include split in
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem preserve_line {y : (n : ℕ) → TangentSpace 𝓘(ℝ,E) (x n)}
    (ck : Over x p k (T p)) (cy : Over x p y v)
    (unit : ∀ n, mvfderiv I₀ τ (x n) (k n) = 1)
    {b : ℕ → ℝ} (line : ∀ n, y n = b n • k n) :
    Tendsto b atTop (𝓝 (mvfderiv I₀ τ p v)) ∧ v = mvfderiv I₀ τ p v • T p := by
  have lim : Tendsto b atTop (𝓝 (mvfderiv I₀ τ p v)) := by
    apply ((clock_continuous split).continuousAt.tendsto.comp cy).congr
    intro n
    change mvfderiv I₀ τ (x n) (y n) = b n
    rw [line,map_smul,unit,smul_eq_mul,mul_one]
  have t := ck.smul lim
  have yy : Over x p y (mvfderiv I₀ τ p v • T p) := (funext line).symm ▸ t
  exact ⟨lim,TotalSpace.mk_inj.mp (tendsto_nhds_unique cy yy)⟩

include split hs hT in
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem normal_boost (ck : Over x p k (T p))
    (unit : ∀ n, mvfderiv I₀ τ (x n) (k n) = 1)
    (line : ∀ n, ∃ r : ℝ, D T (x n) (k n) = r • k n) :
    D T p (T p) = mvfderiv I₀ τ p (D T p (T p)) • T p := by
  choose b eq using line
  have act : Over x p (fun n => D T (x n) (k n)) (D T p (T p)) :=
    (action_smooth (hs := hs) hT).continuous.continuousAt.tendsto.comp ck
  exact (preserve_line split ck act unit eq).2

end

/-! At a putative closure zero the normal Jacobi coefficient has a unique
limit, even across varying leaves and different scales of their normals. -/

section

variable {z : TangentBundle 𝓘(ℝ,E) M} {K : Set M} {u : ℕ → TangentBundle 𝓘(ℝ,E) M}

/-- The limiting eigenvalue is computed at T itself, even when the
expression defining normalRate has zero denominator. -/
def polar (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (T : Field) (τ : M → ℝ) (z : TM) :=
  mvfderiv I₀ τ z.1 (curvatureTensor D hs ht z.1 (T z.1) z.2 z.2)

include split met ht hT hk dim ein in
theorem tidal_limit (h : ∀ n, Confined g₀ D hs T τ Φ K (u n))
    (tu : Tendsto u atTop (𝓝 z)) (zero : normT g₀ T z.1 = 0) :
    Tendsto (fun n => normalRate g₀ D hs ht T Λ (u n)) atTop (𝓝 (polar D hs ht T τ z)) ∧
      curvatureTensor D hs ht z.1 (T z.1) z.2 z.2 = polar D hs ht T τ z • T z.1 := by
  have exists_k (n) : ∃ k : TangentSpace I₀ (u n).1,
      (mvfderiv I₀ τ (u n).1 k = 1 ∧ G.form (u n).1 k k = 0 ∧
        G.form (u n).1 (T (u n).1) k = 0) ∧
      curvatureTensor D hs ht (u n).1 k (u n).2 (u n).2 =
        normalRate g₀ D hs ht T Λ (u n) • k := by
    obtain ⟨N,S,l,pl,_,_,ps,sc⟩ := h n
    exact ⟨normal N τ (u n).1,normal_spec split l sc.1,
      normal_line met ht hT hk l dim ein ps pl sc⟩
  choose k spec line using exists_k
  have vel : Over (fun n => (u n).1) z.1 (fun n => (u n).2) z.2 := tu
  have ck := normal_limit split hT vel.base zero spec
  exact preserve_line split ck (curvature_limit D hs ht ck vel vel) (fun n => (spec n).1) line

include split met ht hT hk dim ein in
theorem tidal_near (K : Set M) (zero : normT g₀ T z.1 = 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y in 𝓝 z, Confined g₀ D hs T τ Φ K y →
      normalRate g₀ D hs ht T Λ y < polar D hs ht T τ z + δ := by
  let _ : FirstCountableTopology (TangentBundle I₀ M) := first_countable (E × E) _
  by_contra hn
  have bad : z ∈ closure {y | Confined g₀ D hs T τ Φ K y ∧
      ¬normalRate g₀ D hs ht T Λ y < polar D hs ht T τ z + δ} := by
    rw [mem_closure_iff_frequently]
    intro bad
    apply hn
    filter_upwards [bad] with y hy cy
    exact Classical.byContradiction fun hlt => hy ⟨cy,hlt⟩
  obtain ⟨x,hx,tx⟩ := mem_closure_iff_seq_limit.mp bad
  have t := (tidal_limit split met ht hT hk dim ein (K := K)
    (fun n => (hx n).1) tx zero).1
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd))).exists
  exact (hx n).2 hn

end

end TruthMines.Results.StationaryNullConfinement
