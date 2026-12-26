module

public import TruthMines.Results.ErgoregionNullLifetime.Frame
import Mathlib.Tactic.FinCases

/-! Pointwise Lorentzian linear algebra, including the possibly null
stationary field. Only the ambient dimension and index are needed. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
local notation "V" => TangentSpace I₀ p

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem tangent_cone (G : LorentzianMetric I₀ M) {k : V} (nk : k ≠ 0)
    (null : G.form p k k = 0) (v : V) (orth : G.form p k v = 0) :
    0 ≤ G.form p v v ∧ (G.form p v v = 0 → ∃ a : ℝ, v = a • k) := by
  obtain ⟨t,_,pos⟩ := G.index_one p
  have nt : G.form p t k ≠ 0 := fun e => (pos k e nk).ne' null
  let a := G.form p t v / G.form p t k
  have ort : G.form p t (v - a • k) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nt,sub_self]
  have eq : G.form p (v - a • k) (v - a • k) = G.form p v v := by
    simp only [map_sub,sub_apply,map_smul,smul_apply,G.symmetric p v k,
      orth,null,smul_zero,sub_zero]
  by_cases z : v - a • k = 0
  · refine ⟨?_,fun _ => ⟨a,sub_eq_zero.mp z⟩⟩
    rw [← eq,z]; simp
  have gt : 0 < G.form p v v := eq ▸ pos _ ort z
  exact ⟨gt.le,fun e => (gt.ne' e).elim⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem dual_timelike (G : LorentzianMetric I₀ M) {k : V} (nk : k ≠ 0)
    (null : G.form p k k = 0) :
    ∃ v : V, G.form p v v < 0 ∧ G.form p k v = 1 := by
  obtain ⟨t,ht,pos⟩ := G.index_one p
  have nt : G.form p k t ≠ 0 := fun e => (pos k ((G.symmetric _ _ _).trans e) nk).ne' null
  refine ⟨(G.form p k t)⁻¹ • t,?_,?_⟩
  · simp only [map_smul,smul_apply,smul_eq_mul,ht]
    nlinarith [sq_pos_of_ne_zero (inv_ne_zero nt)]
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nt]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
theorem normal_of_tests {k w : V} (nk : k ≠ 0)
    (test : ∀ v : V, g.form p k v = 0 → g.form p w v = 0) :
    ∃ r : ℝ, w = r • k := by
  obtain ⟨t,ht⟩ : ∃ t, g.form p k t ≠ 0 := by
    by_contra! h
    exact nk (g.eq_of_form_eq (by intro v; rw [h,map_zero,zero_apply]))
  refine ⟨g.form p w t / g.form p k t,g.eq_of_form_eq ?_⟩
  intro v
  have h := test (v - (g.form p k v / g.form p k t) • t)
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self])
  rw [map_sub,map_smul,smul_eq_mul] at h
  rw [map_smul,smul_apply,smul_eq_mul]
  rw [sub_eq_zero.mp h]
  ring

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
private theorem null_partner (G : LorentzianMetric I₀ M) {k t : V} (nk : k ≠ 0)
    (null : G.form p k k = 0) (orth : G.form p k t = 0) (pt : 0 < G.form p t t) :
    ∃ n : V, G.form p k n = 1 ∧ G.form p n n = 0 ∧ G.form p n t = 0 := by
  obtain ⟨v,_,kv⟩ := dual_timelike G nk null
  let w := v - (G.form p t v / G.form p t t) • t
  have kw : G.form p k w = 1 := by simp [w,kv,orth]
  have tw : G.form p t w = 0 := by
    dsimp only [w]
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ pt.ne',sub_self]
  refine ⟨w - (G.form p w w / 2) • k,?_,?_,?_⟩
  · simp [kw,null]
  · simp only [map_sub,sub_apply,map_smul,smul_apply,G.symmetric p w k,kw,null,smul_eq_mul]
    ring
  · rw [G.symmetric]
    simp only [map_sub,map_smul,tw,G.symmetric p t k,orth,smul_zero,sub_zero]

omit [CompleteSpace E] [T2Space M] in
private theorem unit_screen (G : LorentzianMetric I₀ M) (dim : Module.finrank ℝ E = 4)
    {k n t : V} (nk : k ≠ 0) (null : G.form p k k = 0) (kn : G.form p k n = 1) :
    ∃ e : V, G.form p k e = 0 ∧ G.form p n e = 0 ∧ G.form p t e = 0 ∧ G.form p e e = 1 := by
  let J : V →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi (fun i : Fin 3 => (G.form p (![k,n,t] i)).toLinearMap)
  have lt : Module.finrank ℝ (Fin 3 → ℝ) < Module.finrank ℝ V := by
    rw [Module.finrank_pi,Fintype.card_fin]
    exact lt_of_lt_of_eq (by decide : 3 < 4) dim.symm
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := J) lt)
  have h : J v = 0 := hv
  have kv : G.form p k v = 0 := congrFun h 0
  have nv' : G.form p n v = 0 := congrFun h 1
  have tv : G.form p t v = 0 := congrFun h 2
  have pos : 0 < G.form p v v := by
    obtain ⟨le,eq⟩ := tangent_cone G nk null v kv
    refine le.lt_of_ne fun e => ?_
    obtain ⟨r,rfl⟩ := eq e.symm
    rw [map_smul,smul_eq_mul,G.symmetric p n k,kn,mul_one] at nv'
    exact nv (by rw [nv',zero_smul])
  refine ⟨(Real.sqrt (G.form p v v))⁻¹ • v,by simp [kv],by simp [nv'],by simp [tv],?_⟩
  simp only [map_smul,smul_apply,smul_eq_mul,← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt pos.le,
    inv_mul_cancel₀ pos.ne']

omit [CompleteSpace E] [T2Space M] in
theorem screen_at (G : LorentzianMetric I₀ M) (dim : Module.finrank ℝ E = 4)
    {k t : V} (nk : k ≠ 0) (null : G.form p k k = 0) (orth : G.form p k t = 0)
    (pt : 0 < G.form p t t) : ∃ b, Adapted G.toPseudoRiemannianMetric p k t b := by
  obtain ⟨n,kn,nn,nt⟩ := null_partner G nk null orth pt
  obtain ⟨e,ke,ne,te,ee⟩ := unit_screen G dim (t := t) nk null kn
  let f : Fin 4 → V := ![k,n,t,e]
  have gram (i j : Fin 4) : G.form p (f i) (f j) =
      ![![0,1,0,0], ![1,0,0,0], ![0,0,G.form p t t,0], ![0,0,0,1]] i j := by
    fin_cases i <;> fin_cases j <;> simp [f,null,kn,orth,ke,nn,nt,ne,te,ee,
      G.symmetric p n k,G.symmetric p t k,G.symmetric p t n,
      G.symmetric p e k,G.symmetric p e n,G.symmetric p e t]
  have li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a h i
    have eq (j) := congrArg (G.form p (f j)) h
    fin_cases i
    · simpa [Fin.sum_univ_four,gram] using eq 1
    · simpa [Fin.sum_univ_four,gram] using eq 0
    · simpa [Fin.sum_univ_four,gram,pt.ne'] using eq 2
    · simpa [Fin.sum_univ_four,gram] using eq 3
  have card : Fintype.card (Fin 4) = Module.finrank ℝ V := (Fintype.card_fin 4).trans dim.symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank li card,?_⟩
  unfold Adapted
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact ⟨rfl,rfl,pt,funext fun i => funext (gram i)⟩

end TruthMines.Results.ErgoregionNullLifetime
