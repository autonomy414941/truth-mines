module

public import TruthMines.Results.RotatingPoleMatching.Statement
import TruthMines.Results.RotatingPoleMatching.Comparison
import TruthMines.Results.RotatingPoleMatching.Linear

/-! A stationary field with a rotating zero fixes a unique axial direction
even for germs defined only on the punctured side of the comparison. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian KillingTransport
namespace TruthMines.Results.RotatingPoleMatching
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
variable {g : PseudoRiemannianMetric 𝓘(ℝ,E) M}
  {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
  {T K : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M} {U : Set M}
  (hreg : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
  (hg : g.Compatible D) (ht : D.torsion = 0)

include hg ht in
private theorem weight_kernel (hU : IsOpen U) (hT : CentralizesOn g D T T U)
    (c : OpenPartialHomeomorph M E) (b : Module.Basis (Fin 4) ℝ E)
    {q : M} (hq : q ∈ U) (hn : firstJetCoeff c b D T 1 0 q ≠ 0)
    (determine : ∀ K : Field, CentralizesOn g D T K U →
      firstJetCoeff c b D K 1 0 q = 0 → firstJetCoeff c b D K 3 2 q = 0 →
      ∀ x ∈ U, K x = 0)
    (K : Field) (hK : CentralizesOn g D T K U) :
    weight D T c b q K = 0 ↔ ∃ a : ℝ, ∀ x ∈ U, K x = a • T x := by
  let f := fun K : Field => firstJetCoeff c b D K 1 0 q
  let l := fun K : Field => firstJetCoeff c b D K 3 2 q
  change f T ≠ 0 at hn
  constructor
  · intro h
    let a := f K / f T
    have u : f K = a * f T := (div_mul_cancel₀ _ hn).symm
    have v : l K = a * l T := by
      apply mul_left_cancel₀ hn
      change f T * l K - l T * f K = 0 at h
      rw [sub_eq_zero.mp h,u]
      ring
    have e := determine _ (combine hg ht hU hK hT 1 (-a))
      (by rw [measure_add hU c b hK hT 1 (-a) hq]; change 1 * f K + -a * f T = 0; rw [u]; ring)
      (by rw [measure_add hU c b hK hT 1 (-a) hq]; change 1 * l K + -a * l T = 0; rw [v]; ring)
    refine ⟨a,fun x hx => sub_eq_zero.mp ?_⟩
    simpa only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,one_smul,neg_smul,sub_eq_add_neg] using e x hx
  · rintro ⟨a,ha⟩
    exact weight_parallel hU c b hq hK hT a ha

include hreg hg ht in
private theorem collar (hT : CMDiff ∞ (T% T)) (hk : g.IsIntrinsicKillingOn T univ)
    {p : M} {c : OpenPartialHomeomorph M E} {b : Module.Basis (Fin 4) ℝ E}
    (pole : RotatingZero g D T p c b) :
    ∃ V ∈ 𝓝 p, ∀ U : Set M, IsOpen U → IsPreconnected U → ∀ q ∈ U ∩ V,
    ∀ K : Field, CentralizesOn g D T K U →
      (weight D T c b q K = 0 ↔ ∃ a : ℝ, ∀ x ∈ U, K x = a • T x) := by
  obtain ⟨tz,k,w,hc,hp,hk',hw,met,gen⟩ := pole
  have hd : ∀ z, Kernel (dataAt hreg ht c b g T p) z → z = 0 := by
    have e : (fun i => coeff c b T i p) = 0 := by funext i; simp [coeff,tz]
    unfold dataAt
    rw [met,gen,e]
    exact at_pole hk' hw _
  have hn : firstJetCoeff c b D T 1 0 p ≠ 0 := by
    have e : firstJetCoeff c b D T 1 0 p = k := congrFun (congrFun gen 1) 0
    exact e.symm ▸ hk'
  have hnear := (firstJetCoeff_smooth c b hc D hreg T hT.contMDiffOn hp 1 0).continuousAt.eventually_ne hn
  have hobs := (continuous_data hreg ht c b hc g hT hp).eventually (stable hd)
  refine ⟨_, Filter.inter_mem (c.open_source.mem_nhds hp) (Filter.inter_mem hnear hobs), ?_⟩
  rintro U hU hcon q ⟨hq,hq',hnq,ho⟩
  have st : CentralizesOn g D T T U :=
    ⟨hT.contMDiffOn,⟨fun x _ => hk.1 x (mem_univ x),fun x _ => hk.2 x (mem_univ x)⟩,fun _ _ => rfl⟩
  apply weight_kernel hg ht hU st c b hq hnq
  intro K hK a d
  have h := in_kernel hreg hg ht c b hc hU hK hT hk hq hq' a d
  exact propagate hreg hg ht hU hcon hK hq (observed_zero c b hc D hq' (ho _ h))

include hg ht in
private theorem calibrate (hU : IsOpen U)
    (m n : Field → ℝ)
    (ker : ∀ Z : Field, CentralizesOn g D T Z U → (m Z = 0 ↔ n Z = 0))
    (sub : ∀ Z Y : Field, CentralizesOn g D T Z U → CentralizesOn g D T Y U →
      ∀ r : ℝ, m ((1 : ℝ) • Z + (-r) • Y) = m Z - r * m Y)
    (sub' : ∀ Z Y : Field, CentralizesOn g D T Z U → CentralizesOn g D T Y U →
      ∀ r : ℝ, n ((1 : ℝ) • Z + (-r) • Y) = n Z - r * n Y) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ Z : Field, CentralizesOn g D T Z U → n Z = s * m Z := by
  by_cases ex : ∃ Y : Field, CentralizesOn g D T Y U ∧ m Y ≠ 0
  · obtain ⟨Y,hY,hy⟩ := ex
    have ny := mt (ker Y hY).mpr hy
    refine ⟨n Y / m Y,div_ne_zero ny hy,?_⟩
    intro Z hZ
    let r := m Z / m Y
    have e : m ((1 : ℝ) • Z + (-r) • Y) = 0 := by
      rw [sub Z Y hZ hY,show r * m Y = m Z from div_mul_cancel₀ _ hy,sub_self]
    have a := (ker _ (combine hg ht hU hZ hY 1 (-r))).mp e
    rw [sub' Z Y hZ hY] at a
    rw [sub_eq_zero.mp a]
    dsimp only [r]
    ring
  · refine ⟨1,one_ne_zero,?_⟩
    intro Z hZ
    have h : m Z = 0 := Classical.byContradiction fun hn => ex ⟨Z,hZ,hn⟩
    rw [(ker Z hZ).mp h,h,mul_zero]

include hg ht in
private theorem transfer (hU : IsOpen U)
    (m n : Field → ℝ)
    (left : ∀ Z : Field, CentralizesOn g D T Z U →
      (m Z = 0 ↔ ∃ a : ℝ, ∀ x ∈ U, Z x = a • T x))
    (right : ∀ Z : Field, CentralizesOn g D T Z U →
      (n Z = 0 ↔ ∃ a : ℝ, ∀ x ∈ U, Z x = a • T x))
    (sub : ∀ Z Y : Field, CentralizesOn g D T Z U → CentralizesOn g D T Y U →
      ∀ r : ℝ, m ((1 : ℝ) • Z + (-r) • Y) = m Z - r * m Y)
    (sub' : ∀ Z Y : Field, CentralizesOn g D T Z U → CentralizesOn g D T Y U →
      ∀ r : ℝ, n ((1 : ℝ) • Z + (-r) • Y) = n Z - r * n Y) :
    Transfer g D T U m n := by
  obtain ⟨s,hs,eq⟩ := calibrate hg ht hU m n
    (fun Z hZ => (left Z hZ).trans (right Z hZ).symm) sub sub'
  refine ⟨s,hs,fun Z hZ => ⟨eq Z hZ,left Z hZ,?_⟩⟩
  intro Y hY axis nz
  obtain ⟨x,hx,zero,neg,pos⟩ := axis
  have hm : m Z ≠ 0 := by
    intro hz
    obtain ⟨a,ha⟩ := (left Z hZ).mp hz
    have z := no_drift (L := Z) neg (by rw [zero,map_zero]) (ha x hx)
    obtain ⟨y,hy,ne⟩ := nz
    exact ne (by rw [ha y hy,z,zero_smul])
  have hn : n Z ≠ 0 := by rw [eq Z hZ]; exact mul_ne_zero hs hm
  let r := n Y / n Z
  have e : n ((1 : ℝ) • Y + (-r) • Z) = 0 := by
    rw [sub' Y Z hY hZ,show r * n Z = n Y from div_mul_cancel₀ _ hn,sub_self]
  obtain ⟨a,ha⟩ := (right _ (combine hg ht hU hY hZ 1 (-r))).mp e
  have z := no_drift (L := Y) (a := a) neg pos (by simpa [zero,Pi.neg_apply] using ha x hx)
  refine ⟨hm,fun y hy => sub_eq_zero.mp ?_⟩
  simpa only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,one_smul,neg_smul,sub_eq_add_neg,
    z,zero_smul,r] using ha y hy

public theorem matching : Claim.matching := by
  intro E M _ _ _ _ _ _ _ g D T p r c d b e hreg hg ht hT hk start finish
  obtain ⟨V,hV,hb⟩ := collar hreg hg ht hT hk start
  obtain ⟨W,hW,he⟩ := collar hreg hg ht hT hk finish
  refine ⟨V,hV,W,hW,?_⟩
  intro U hU hcon q hq z hz
  exact transfer hg ht hU _ _ (hb U hU hcon q hq) (he U hU hcon z hz)
    (fun _ _ => weight_sub hU c b hq.1) (fun _ _ => weight_sub hU d e hz.1)

end TruthMines.Results.RotatingPoleMatching
