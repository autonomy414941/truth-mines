module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Friedrichs
public import Mathlib.Topology.MetricSpace.Cauchy

/-! # Uniform strong convergence on a common slab from the native Bessel estimates -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory TemperedDistribution
open scoped BesselPotentialSpace SchwartzMap
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Friedrichs
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem adjacent_interpolation (s h:ℝ) (hh:0<h)
    (lo:H^{s}(E,V)) (mid:H^{s+1}(E,V)) (hi:H^{(s+1)+1}(E,V))
    (l:lo.toDistr=mid.toDistr) (r:hi.toDistr=mid.toDistr) :
    ‖mid‖≤ h/2*‖hi‖+(1+(2*h)⁻¹)*‖lo‖ := by
  obtain ⟨L,G,_,g⟩:=resolvent_regularization (E:=E) (V:=V) s h hh
  obtain ⟨U,_,R,v⟩:=resolvent_regularization (E:=E) (V:=V) ((s+1)+1) h hh
  obtain ⟨lD,_,_,gD,gb,_,_⟩:=g lo
  obtain ⟨uD,_,_,_,_,rD,rb⟩:=v hi
  have err : ∃ z:H^{s+1}(E,V), z.toDistr=hi.toDistr-fourierMultiplierCLM V (resolventSymbol h) hi.toDistr
      ∧ ‖z‖≤h/2*‖hi‖ := by
    have er : ∃ z:H^{((s+1)+1)-1}(E,V), z.toDistr=hi.toDistr-fourierMultiplierCLM V (resolventSymbol h) hi.toDistr
        ∧ ‖z‖≤h/2*‖hi‖ := ⟨R hi,by rw [rD,uD],rb⟩
    let ErrAt := fun t:ℝ=>∃ z:H^{t}(E,V), z.toDistr=hi.toDistr-fourierMultiplierCLM V (resolventSymbol h) hi.toDistr
      ∧ ‖z‖≤h/2*‖hi‖
    exact (congrArg ErrAt (show ((s+1)+1)-1=s+1 by ring)).mp er
  obtain ⟨z,ze,zb⟩:=err
  have eq : z+G lo=mid := by
    apply BesselPotentialSpace.ext
    change z.toDistr+(G lo).toDistr=mid.toDistr
    rw [ze,gD,lD,r,l,sub_add_cancel]
  rw [←eq]
  exact (norm_add_le _ _).trans (add_le_add zb gb)

private def Ehrling (s t:ℝ) : Prop := ∀ ε:ℝ,0<ε→∃ C:ℝ,0<C ∧
    ∀ (lo:H^{s}(E,V)) (mid:H^{t}(E,V)) (hi:H^{t+1}(E,V)),
      lo.toDistr=mid.toDistr→hi.toDistr=mid.toDistr→ ‖mid‖≤ε*‖hi‖+C*‖lo‖

/-- Genuine quantitative interpolation inequality on the full native real-order Bessel
scale, with an arbitrary positive coefficient on the top norm. All norms are of the
same specified tempered distribution. No compact embedding on the global slice is used. -/
theorem small_top_order (s:ℝ) (k:ℕ) : ∀ ε:ℝ,0<ε→∃ C:ℝ,0<C ∧
    ∀ (lo:H^{s}(E,V)) (mid:H^{s+(k:ℝ)}(E,V)) (hi:H^{s+(k:ℝ)+1}(E,V)),
      lo.toDistr=mid.toDistr→hi.toDistr=mid.toDistr→ ‖mid‖≤ε*‖hi‖+C*‖lo‖ := by
  change Ehrling (E:=E) (V:=V) s (s+(k:ℝ))
  induction k with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    intro ε he
    refine ⟨1,by norm_num,fun lo mid hi hl _=>?_⟩
    have e:=BesselPotentialSpace.ext hl
    rw [e,one_mul]
    linarith [mul_nonneg he.le (norm_nonneg hi)]
  | succ k ih =>
    rw [Nat.cast_succ,←add_assoc]
    intro ε he
    let P:=1+(2*ε)⁻¹
    have ppos : 0<P := by dsimp [P]; positivity
    obtain ⟨C,c0,prev⟩:=ih ((2*P)⁻¹) (by positivity)
    refine ⟨2*P*C,by positivity,fun lo mid hi l r=>?_⟩
    have md := mid.memSobolev_toDistr.mono (show s+(k:ℝ)≤s+(k:ℝ)+1 by linarith)
    let w:=md.toBesselPotentialSpace
    have we : w.toDistr=mid.toDistr := md.toBesselPotentialSpace_toDistr
    have a:=adjacent_interpolation (s+(k:ℝ)) ε he w mid hi we r
    change ‖mid‖≤ ε/2*‖hi‖+P*‖w‖ at a
    have v:=prev lo w mid (l.trans we.symm) we.symm
    have sc:=mul_le_mul_of_nonneg_left v ppos.le
    have cancel : P*(2*P)⁻¹=1/2 := by field_simp
    rw [mul_add,←mul_assoc P _ ‖mid‖,cancel] at sc
    linarith

/-- Uniform Cauchy convergence at every finite intermediate order follows on precisely the
same parameter set from low-order Cauchy convergence and the one-higher uniform bound.
In particular no compactness or support hypothesis at spatial infinity is required. -/
theorem uniformCauchy_intermediate {T:Type*} (S:Set T) (s:ℝ) (k:ℕ)
    (lo:ℕ→T→H^{s}(E,V)) (mid:ℕ→T→H^{s+(k:ℝ)}(E,V))
    (hi:ℕ→T→H^{s+(k:ℝ)+1}(E,V)) (B:ℝ) (b0:0≤B)
    (bound:∀ n x,x∈S→‖hi n x‖≤B)
    (l:∀ n x,x∈S→(lo n x).toDistr=(mid n x).toDistr)
    (r:∀ n x,x∈S→(hi n x).toDistr=(mid n x).toDistr)
    (h:UniformCauchySeqOn lo atTop S) : UniformCauchySeqOn mid atTop S := by
  rw [Metric.uniformCauchySeqOn_iff] at h ⊢
  intro ε he
  let δ:=ε/(4*(B+1))
  have d0 : 0<δ := by dsimp [δ]; positivity
  obtain ⟨C,c0,interp⟩:=small_top_order (E:=E) (V:=V) s k δ d0
  obtain ⟨N,hN⟩:=h (ε/(2*C)) (by positivity)
  refine ⟨N,fun i iN j jN x hx=>?_⟩
  have ec := interp (lo i x-lo j x) (mid i x-mid j x) (hi i x-hi j x)
    (by change (lo i x).toDistr-(lo j x).toDistr=(mid i x).toDistr-(mid j x).toDistr; rw [l i x hx,l j x hx])
    (by change (hi i x).toDistr-(hi j x).toDistr=(mid i x).toDistr-(mid j x).toDistr; rw [r i x hx,r j x hx])
  have b : ‖hi i x-hi j x‖≤2*B :=
    (norm_sub_le _ _).trans ((add_le_add (bound i x hx) (bound j x hx)).trans_eq (by ring))
  have d := mul_le_mul_of_nonneg_left b d0.le
  have low := hN i iN j jN x hx
  rw [dist_eq_norm] at low ⊢
  have lo2 := (lt_div_iff₀ (show 0<2*C by positivity)).1 low
  have cancel : δ*(4*(B+1))=ε := by dsimp [δ]; field_simp
  nlinarith

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Friedrichs
