module

public import TruthMines.Core.Geometry.Lorentzian.CausalChartCone
public import TruthMines.Results.StationaryNullConfinement.Statement
public import TruthMines.Results.StationaryNullConfinement.KillingRay
public import TruthMines.Results.ErgoregionNullLifetime.Leaves

/-! The quantities evaluated on the original screen and the quantities
that continue smoothly to zero norm. -/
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

variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {S : Set M} {p : M}
  {hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W}

variable {G : LorentzianMetric 𝓘(ℝ,E) M} {τ : M → ℝ} {Φ : ℝ → M ≃ₜ M}
  (split : Stationary G T τ Φ)
local notation "g₀" => G.toPseudoRiemannianMetric
variable (hT : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)))
  (leaf : NullLeaf G.toPseudoRiemannianMetric D hs T N S)
  (inv : ∀ r, MapsTo (Φ r) S S)
  (dim : Module.finrank ℝ E = 4)
  (pos : ∀ x ∈ S, 0 < G.form x (T x) (T x))
  (planes : TangentPlanes G.toPseudoRiemannianMetric D hs N S Φ)

/-- The signed clock speed. -/
def clock (τ : M → ℝ) (z : TM) := mvfderiv I₀ τ z.1 z.2

def square (g : PseudoRiemannianMetric I₀ M) (z : TM) := g.form z.1 z.2 z.2

def normT (g : PseudoRiemannianMetric I₀ M) (T : Field) (p : M) :=
  g.form p (T p) (T p)

/-- Logarithmic derivative of the spacelike length of T. -/
def logRate (g : PseudoRiemannianMetric I₀ M) (D : Conn) (T : Field) (z : TM) :=
  -g.form z.1 (along D T T z.1) z.2 / normT g T z.1

/-- The null-line Jacobi coefficient, expressed in terms of the
complementary screen curvature where T is spacelike. -/
def normalRate (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (T : Field) (Λ : ℝ) (z : TM) :=
  (Λ - g.form z.1 (curvatureTensor D hs ht z.1 z.2 (T z.1) (T z.1)) z.2 /
    normT g T z.1) / 2

/-- A smooth substitute for the logarithmic derivative of T when T
itself degenerates to the null normal. -/
def pivot (D : Conn) (T : Field) (τ : M → ℝ) (z : TM) := clock τ (action D T z)

def drift (g : PseudoRiemannianMetric I₀ M) (D : Conn) (T : Field)
    (τ : M → ℝ) (z : TM) :=
  logRate g D T z + 2 * pivot D T τ z

def Screen (g : PseudoRiemannianMetric I₀ M) (T N : Field) (S : Set M) (z : TM) : Prop :=
  z.1 ∈ S ∧ g.form z.1 (N z.1) z.2 = 0 ∧ g.form z.1 (T z.1) z.2 = 0 ∧
    g.form z.1 z.2 z.2 = 1

/-- The normalized normal is independent of the sign and scale of N. -/
def normal (N : Field) (τ : M → ℝ) (p : M) : TangentSpace I₀ p :=
  (mvfderiv I₀ τ p (N p))⁻¹ • N p

include split in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem clock_unit (p : M) : mvfderiv I₀ τ p (T p) = 1 := by
  obtain ⟨st,_,_,tr,z,_,sm,vel⟩ := split
  let γ := fun s => Φ s p
  have h := chart_curve_hasDerivAt (st _) (sm p 0)
  have eq : τ ∘ γ = fun t => τ p + t := funext fun t => tr _ p
  have d : HasDerivAt (τ ∘ γ) 1 0 := by
    rw [eq]
    exact (hasDerivAt_id' (0 : ℝ)).const_add _
  have e := h.unique d
  rw [vel] at e
  exact (congrArg (fun x => mvfderiv I₀ τ x (T x)) (z p).symm).trans e

include split leaf in
theorem normal_spec (hp : p ∈ S) :
    mvfderiv I₀ τ p (normal N τ p) = 1 ∧
    G.form p (normal N τ p) (normal N τ p) = 0 ∧
    G.form p (T p) (normal N τ p) = 0 := by
  have nn : mvfderiv I₀ τ p (N p) ≠ 0 :=
    fun h => (split.2.1 _ _ (leaf _ hp).1 h).ne' (leaf _ hp).2.1
  simp only [normal,map_smul,smul_apply,smul_eq_mul,inv_mul_cancel₀ nn,
    (leaf p hp).2.1,(leaf p hp).2.2.1,mul_zero,and_self]

include split in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem clock_continuous : Continuous (clock (E := E) τ) :=
  (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ,ℝ)).continuous.comp
    (split.1.contMDiff_tangentMap (m := ∞) (by simp)).continuous

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem square_continuous (g : PseudoRiemannianMetric I₀ M) :
    Continuous (square g) :=
  g.continuous_pair (continuous_proj E _) (v := fun z : TM => z.2)
    (w := fun z => z.2) continuous_id continuous_id

include hT in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem normT_continuous (g : PseudoRiemannianMetric I₀ M) :
    Continuous (normT g T) :=
  g.continuous_pair continuous_id (v := T) (w := T) hT.continuous hT.continuous

include split hs hT in
omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem pivot_continuous : Continuous (pivot D T τ) :=
  (clock_continuous split).comp (action_smooth (hs := hs) hT).continuous

/-! The family of confined phases and the horizontal normalization.
This is a union of lifts, so intersections between distinct leaves are harmless. -/

/-- Each phase belongs to some invariant leaf in the given compact strip.
Normals are never identified across distinct leaves. -/
def Confined (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (T : Field) (τ : M → ℝ) (Φ : ℝ → M ≃ₜ M) (K : Set M) (z : TM) :=
  ∃ (N : Field) (S : Set M), NullLeaf g D hs T N S ∧ TangentPlanes g D hs N S Φ ∧
    (∀ r, MapsTo (Φ r) S S) ∧ {p ∈ S | τ p = 0} ⊆ K ∧ (∀ x ∈ S, 0 < normT g T x) ∧
    Screen g T N S z

def launches (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (T : Field) (τ : M → ℝ) (Φ : ℝ → M ≃ₜ M) (K : Set M) : Set TM :=
  {z | Confined g D hs T τ Φ K z ∧ τ z.1 = 0 ∧ clock τ z = 0}

def horizontal (N : Field) (τ : M → ℝ) (z : TM) : TM :=
  TotalSpace.mk' E z.1 (z.2 - clock τ z • normal N τ z.1)

variable {K : Set M} {z : TangentBundle 𝓘(ℝ,E) M}

theorem Confined.positive (h : Confined g D hs T τ Φ K z) : 0 < normT g T z.1 := by
  obtain ⟨_,_,_,_,_,_,positive,sc⟩ := h
  exact positive _ sc.1

theorem launch_base (h : z ∈ launches g D hs T τ Φ K) : z.1 ∈ K := by
  obtain ⟨_,_,_,_,_,sub,_,sc⟩ := h.1
  exact sub ⟨sc.1,h.2.1⟩

theorem Confined.unit (h : Confined g D hs T τ Φ K z) : square g z = 1 := by
  obtain ⟨_,_,_,_,_,_,_,sc⟩ := h
  exact sc.2.2.2

include split leaf in
theorem adjust (sc : Screen g₀ T N S z) :
    Screen g₀ T N S (horizontal N τ z) ∧ clock τ (horizontal N τ z) = 0 := by
  obtain ⟨mem,ne,te,unit⟩ := sc
  obtain ⟨cl,nn,tn⟩ := normal_spec split leaf mem
  have en : G.form z.1 z.2 (normal N τ z.1) = 0 := by
    rw [G.symmetric]
    simp only [normal,map_smul,smul_apply,ne,smul_zero]
  have nN : G.form z.1 (N z.1) (normal N τ z.1) = 0 := by
    simp only [normal,map_smul,(leaf _ mem).2.1,smul_zero]
  refine ⟨⟨mem,?_,?_,?_⟩,?_⟩
  · change G.form z.1 (N z.1) (z.2 - clock τ z • normal N τ z.1) = 0
    rw [map_sub,map_smul,nN,smul_zero,ne,sub_zero]
  · change G.form z.1 (T z.1) (z.2 - clock τ z • normal N τ z.1) = 0
    rw [map_sub,map_smul,tn,smul_zero,te,sub_zero]
  · change G.form z.1 (z.2 - clock τ z • normal N τ z.1) (z.2 - clock τ z • normal N τ z.1) = 1
    simp only [map_sub,sub_apply,map_smul,smul_apply,unit,en,
      G.symmetric z.1 (normal N τ z.1) z.2,nn,smul_zero,sub_zero]
  · change mvfderiv I₀ τ z.1 (z.2 - clock τ z • normal N τ z.1) = 0
    rw [map_sub,map_smul,cl,smul_eq_mul,mul_one]
    exact sub_self _

include split dim leaf planes inv pos in
theorem launch_over (sub : {q ∈ S | τ q = 0} ⊆ K) (hp : p ∈ S) (zero : τ p = 0) :
    ∃ z ∈ launches g₀ D hs T τ Φ K, z.1 = p := by
  obtain ⟨b,fr⟩ := screen_at G dim (leaf _ hp).1 (leaf _ hp).2.1
    (show G.form p (N p) (T p) = 0 by rw [G.symmetric]; exact (leaf _ hp).2.2.1) (pos p hp)
  let u := TotalSpace.mk' E p (b 3)
  have scr : Screen g₀ T N S u := by
    refine ⟨hp,?_,?_,?_⟩
    · change G.form p (N p) (b 3) = 0
      rw [← fr.1,fr.pair]
      rfl
    · change G.form p (T p) (b 3) = 0
      rw [← fr.2.1,fr.pair]
      rfl
    · exact fr.pair 3 3
  obtain ⟨sc,cl⟩ := adjust split leaf scr
  exact ⟨horizontal N τ u,⟨⟨N,S,leaf,planes,inv,sub,pos,sc⟩,zero,cl⟩,rfl⟩

end TruthMines.Results.StationaryNullConfinement
