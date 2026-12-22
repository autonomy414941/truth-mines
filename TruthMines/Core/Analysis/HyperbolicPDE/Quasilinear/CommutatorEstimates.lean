module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.CoefficientEstimates
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Differentiated symmetric transport: the coefficient commutator loses no derivative -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Function Finset Set
open scoped ContDiff
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear

variable {E V W:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Subtract the frozen coefficient before applying Leibniz: the undifferentiated coefficient
cancels. -/
theorem transport_commutator_bound (k:ℕ) (A:E→V→L[ℝ]W) (u:E→V)
    (a:ContDiff ℝ k A) (b:ContDiff ℝ k u) (x:E) :
    ‖iteratedFDeriv ℝ k (fun y=>A y (u y)) x-(A x).compContinuousMultilinearMap
      (iteratedFDeriv ℝ k u x)‖ ≤
      ∑i∈(range (k+1)).erase 0,(k.choose i:ℝ)*‖iteratedFDeriv ℝ i A x‖*
        ‖iteratedFDeriv ℝ (k-i) u x‖ := by
  classical
  let B:=A-(fun _=>A x)
  have smooth : ContDiff ℝ k B := a.sub contDiff_const
  let F:=fun y=>B y (u y)
  have eqF:F=(fun y=>A y (u y))-(A x) ∘ u := by funext y; rfl
  have first:ContDiff ℝ k (fun y=>A y (u y)):=a.clm_apply b
  have second:ContDiff ℝ k ((A x) ∘ u):=(A x).contDiff.comp b
  have eq:iteratedFDeriv ℝ k F x=iteratedFDeriv ℝ k (fun y=>A y (u y)) x-
      (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ k u x) := by
    rw [eqF,iteratedFDeriv_sub_apply first.contDiffAt
        second.contDiffAt,
      (A x).iteratedFDeriv_comp_left b.contDiffAt le_rfl]
  rw [←eq]
  have bound:=norm_iteratedFDeriv_clm_apply (n:=k) smooth b x le_rfl
  apply bound.trans
  let g:=fun i:ℕ=>(k.choose i:ℝ)*‖iteratedFDeriv ℝ i B x‖*‖iteratedFDeriv ℝ (k-i) u x‖
  change (∑i∈range (k+1),g i)≤_
  have g0:g 0=0:=by simp only [g,norm_iteratedFDeriv_zero];simp [B]
  rw [←sum_erase_add _ _ (show 0∈range (k+1) by simp),g0,add_zero]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  have ne:i≠0:=(mem_erase.1 hi).1
  have ile:i≤k:=Nat.lt_succ_iff.1 (mem_range.1 (mem_erase.1 hi).2)
  have eqi:iteratedFDeriv ℝ i B x=iteratedFDeriv ℝ i A x := by
    rw [show B=A-(fun _=>A x) from rfl,
      iteratedFDeriv_sub_apply (a.contDiffAt.of_le (by exact_mod_cast ile)) contDiffAt_const,
      iteratedFDeriv_const_of_ne ne];simp
  simp only [g,eqi]

section PhysicalOperator
open Filter MeasureTheory
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "volX" => (volume:Measure X)

/-- Taking a frame jet of a directional derivative appends that direction to the word. -/
theorem differentiated_frameJet (b:Fin 3→X) (j:Fin 3) (q:ℕ) (f:X→V) (cf:ContDiff ℝ (q+1:ℕ) f)
    (x:X) (a:Fin q→Fin 3) :
    frameJet b (fun y=>fderiv ℝ f y (b j)) x a=frameJet b f x (Fin.snoc a j) := by
  let T:(X→L[ℝ]V)→L[ℝ]V:=ContinuousLinearMap.apply ℝ V (b j)
  have fd:ContDiff ℝ q (fderiv ℝ f):=(contDiff_succ_iff_fderiv.mp cf).2.2
  unfold frameJet
  change iteratedFDeriv ℝ q (T ∘ fderiv ℝ f) x _=_
  rw [T.iteratedFDeriv_comp_left fd.contDiffAt le_rfl]
  rw [iteratedFDeriv_succ_apply_right]
  have init:Fin.init (fun i=>b ((Fin.snoc a j : Fin (q+1)→Fin 3) i))=(fun i=>b (a i)):=by funext i;simp [Fin.init]
  rw [init]
  simp [T,Fin.snoc_last]
/-- The differentiated transport commutator on a spatial gradient is controlled by energy at order
`k`, not `k+1`. -/
theorem quasilinear_transport_remainder {K:Set X} (ck:IsCompact K) (b:OrthonormalBasis (Fin 3) ℝ X)
    (k l:ℕ) (lk:l≤k) (split:k≤2*l) (T D B:ℝ) (b0:0≤B) :
    ∃C:ℝ,0≤C ∧ ∀(t:ℝ),|t|≤T→∀(f:X→V) (g:((ℝ×X)×V)→V→L[ℝ]W),
      ContDiff ℝ (k+1:ℕ) f→ContDiff ℝ k g→
      PhaseSymbolBound K t f g k D→
      FrameBoundOn K b f l B→∀E:ℝ,0≤E→
      FrameEnergyBoundOn K b f k E→
      ∀d:Fin 3, let A:=g ∘ coefficientPhase t f
                let v:=fun y=>fderiv ℝ f y (b d)
                (∫x in K,‖iteratedFDeriv ℝ k (fun y=>A y (v y)) x-
                    (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ k v x)‖^2 ∂volX)≤C*(1+E) := by
  classical
  obtain ⟨L,l0,lo⟩:=coefficient_phase_low (V:=V) (W:=V→L[ℝ]W) ck b l T D B
  obtain ⟨C,c0,hi⟩:=phase_operator_tame (V:=V) (W:=V→L[ℝ]W) ck b k l (by omega) T D B
  let n:=fun q:ℕ=>(Fintype.card (Fin q→Fin 3):ℝ)
  let N:=∑i:Fin (k+1),n i.val
  have cap(q:ℕ)(hq:q≤k):n q≤N:=
    single_le_sum (s:=univ) (f:=fun i:Fin (k+1)=>n i.val) (fun _ _=>Nat.cast_nonneg _)
      (mem_univ (⟨q,Nat.lt_succ_of_le hq⟩:Fin (k+1)))
  let P:=max L (N*B)
  let M:=max C N
  let I:=(range (k+1)).erase 0
  let Z:=(∑i∈I,(k.choose i:ℝ))*(P*M)
  obtain ⟨K',k0,integ⟩:=integrated_tame_jet (V:=V) ck b k Z
  refine ⟨K',k0,fun t ht f g sf sg out low E e0 high d=>?_⟩
  let A:=g ∘ coefficientPhase t f
  let v:=fun x=>fderiv ℝ f x (b d)
  have fk:ContDiff ℝ k f:=sf.of_le (by exact_mod_cast Nat.le_succ k)
  have sa:ContDiff ℝ k A:=sg.comp ((contDiff_const.prodMk contDiff_id).prodMk fk)
  have sv:ContDiff ℝ k v:=((contDiff_succ_iff_fderiv.mp sf).2.2).clm_apply contDiff_const
  have Lbound:=lo t ht f g (fk.of_le (by exact_mod_cast lk)) (sg.of_le (by exact_mod_cast lk))
    (fun x hx j hj=>out x hx j (hj.trans lk)) low
  let q:=fun x=>‖iteratedFDeriv ℝ k (fun y=>A y (v y)) x-
    (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ k v x)‖
  have cv:Continuous (iteratedFDeriv ℝ k v):=sv.continuous_iteratedFDeriv le_rfl
  have ca:Continuous (fun x=>(A x).compContinuousMultilinearMap (iteratedFDeriv ℝ k v x)):=
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _:Fin k=>X) V W).continuous.comp sa.continuous).clm_apply cv
  have cq:Continuous q:=(((sa.clm_apply sv).continuous_iteratedFDeriv le_rfl).sub ca).norm
  apply integ f q fk cq (fun _=>norm_nonneg _) _ E e0 high
  intro x hx H h1 all
  have h0:=zero_le_one.trans h1
  have vcap(j:ℕ)(hj:j<k) {r:ℝ} (r0:0≤r)(rbd:∀a:Fin (j+1)→Fin 3,‖frameJet b f x a‖≤r):
      ‖iteratedFDeriv ℝ j v x‖≤N*r:=by
    have regular:ContDiff ℝ (j+1:ℕ) f:=sf.of_le (by exact_mod_cast Nat.succ_le_succ hj.le)
    apply (operator_bound_of_frame b _ (M:=r) (fun a=>?_)).trans (mul_le_mul_of_nonneg_right (cap j hj.le) r0)
    change ‖frameJet b v x a‖≤r
    rw [show frameJet b v x a=frameJet b f x (Fin.snoc a d) from differentiated_frameJet b d j f regular x a]
    exact rbd _
  have m0:0≤M:=c0.trans (le_max_left _ _)
  have p0:0≤P:=l0.trans (le_max_left _ _)
  apply (transport_commutator_bound k A v sa sv x).trans
  have term(i:ℕ)(ii:i∈I):‖iteratedFDeriv ℝ i A x‖*‖iteratedFDeriv ℝ (k-i) v x‖≤(P*M)*H:=by
    have ne:i≠0:=(mem_erase.1 ii).1
    have ik:i≤k:=Nat.lt_succ_iff.1 (mem_range.1 (mem_erase.1 ii).2)
    have sk:k-i<k:=by omega
    by_cases il:i≤l
    · have a:‖iteratedFDeriv ℝ i A x‖≤P:=(Lbound i il x hx).trans (le_max_left _ _)
      have u:‖iteratedFDeriv ℝ (k-i) v x‖≤M*H:=(vcap (k-i) sk h0 (all _ (by omega))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
      exact (mul_le_mul a u (norm_nonneg _) p0).trans_eq (mul_assoc _ _ _).symm
    · have a:‖iteratedFDeriv ℝ i A x‖≤M*H:=(hi t ht f g fk sg out low i ik x hx H h1
        (fun z hz=>all z (hz.trans ik))).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
      have u:‖iteratedFDeriv ℝ (k-i) v x‖≤P:=(vcap (k-i) sk b0 (low x hx _ (by omega))).trans (le_max_right _ _)
      exact (mul_le_mul a u (norm_nonneg _) (mul_nonneg m0 h0)).trans_eq (by ring)
  calc
    _ ≤ ∑i∈I,(k.choose i:ℝ)*((P*M)*H):=sum_le_sum (fun i h=>by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left (term i h) (Nat.cast_nonneg _))
    _ = Z*H:=by rw [←sum_mul];dsimp only [Z];ring

/-- Where the coefficient is constant on a neighborhood, its differentiated commutator vanishes. -/
theorem exact_commutator_off_compact {K:Set X} (ck:IsCompact K) (k:ℕ)
    (A:X→V→L[ℝ]W) (a:V→L[ℝ]W) (v:X→V) (cv:ContDiff ℝ k v)
    (off:∀x∉K,A x=a) : ∀x∉K,iteratedFDeriv ℝ k (fun y=>A y (v y)) x-
      (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ k v x)=0 := by
  intro x hx
  have outside:Kᶜ∈nhds x:=ck.isClosed.isOpen_compl.mem_nhds hx
  have localE:(fun y=>A y (v y))=ᶠ[nhds x] a ∘ v:=by
    filter_upwards [outside] with y hy
    rw [off y hy];rfl
  rw [(localE.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds,
    a.iteratedFDeriv_comp_left cv.contDiffAt le_rfl,off x hx,sub_self]

end PhysicalOperator

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
