module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Friedrichs
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SobolevProducts
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Real physical realization of the regularized hyperbolic system -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory TemperedDistribution
open scoped BesselPotentialSpace SchwartzMap InnerProductSpace LineDeriv
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.RealRegularization

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (volume:Measure X)
local notation "RC" => Lp ℝ 2 μ
local notation "CC" => Lp ℂ 2 μ

def embed : RC→L[ℝ]CC := Complex.ofRealCLM.compLpL 2 μ
def takeReal : CC→L[ℝ]RC := Complex.reCLM.compLpL 2 μ
def pointProjection : ℂ→L[ℝ]ℂ := Complex.ofRealCLM.comp Complex.reCLM

private theorem projectComp (u:CC) : pointProjection.compLpL 2 μ u=embed (takeReal u) := by
  apply Lp.ext
  filter_upwards [pointProjection.coeFn_compLpL u,Complex.ofRealCLM.coeFn_compLpL (takeReal u),
    Complex.reCLM.coeFn_compLpL u] with x hp he hr
  change (pointProjection.compLpL 2 μ u) x=(Complex.ofRealCLM.compLpL 2 μ (takeReal u)) x
  rw [hp,he]
  change ((u x).re:ℂ)=((Complex.reCLM.compLpL 2 μ u x):ℂ)
  rw [hr]
  rfl

private theorem take_embed (u:RC) : takeReal (embed u)=u := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (embed u),Complex.ofRealCLM.coeFn_compLpL u] with x hr he
  change (Complex.reCLM.compLpL 2 μ (embed u)) x=u x
  rw [hr]
  change ((Complex.ofRealCLM.compLpL 2 μ u) x).re=u x
  rw [he]
  rfl

private theorem embed_contract (u:RC) : ‖embed u‖≤‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL u] with x h
  change ‖(Complex.ofRealCLM.compLpL 2 μ u) x‖≤‖u x‖
  rw [h]
  exact (Complex.norm_real (u x)).le

private theorem take_contract (u:CC) : ‖takeReal u‖≤‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Complex.reCLM.coeFn_compLpL u] with x h
  change ‖(Complex.reCLM.compLpL 2 μ u) x‖≤‖u x‖
  rw [h]
  exact Complex.abs_re_le_norm _

private theorem real_pair (u:CC) (v:RC) : ⟪takeReal u,v⟫_ℝ=(⟪u,embed v⟫_ℂ).re := by
  rw [L2.inner_def,L2.inner_def]
  change _=RCLike.re (∫x,⟪u x,embed v x⟫_ℂ ∂μ)
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) u (embed v))]
  apply integral_congr_ae
  filter_upwards [Complex.reCLM.coeFn_compLpL u,Complex.ofRealCLM.coeFn_compLpL v] with x hu hv
  change ⟪(Complex.reCLM.compLpL 2 μ u) x,v x⟫_ℝ=RCLike.re ⟪u x,(Complex.ofRealCLM.compLpL 2 μ v) x⟫_ℂ
  rw [hu,hv]
  simp [RCLike.inner_apply]

/-- Canonical native-to-physical L² realization, independent of the regularization scale. -/
def physical (k:ℕ) : H^{(k:ℝ)}(X)→L[ℂ]CC :=
  (Sobolev.integerAction k pointProjection).1

/-- Pointwise real-part projection on the native integer-order Sobolev space. -/
def project (k:ℕ) : H^{(k:ℝ)}(X)→L[ℝ]H^{(k:ℝ)}(X) :=
  (Sobolev.integerAction k pointProjection).2

theorem physical_toDistr (k:ℕ) (u:H^{(k:ℝ)}(X)) : (physical k u : 𝓢'(X,ℂ))=u.toDistr :=
  (Sobolev.integer_real_linear_action k pointProjection).choose_spec.choose_spec.1 u

theorem physical_project (k:ℕ) (u:H^{(k:ℝ)}(X)) :
    physical k (project k u)=embed (takeReal (physical k u)) :=
  ((Sobolev.integer_real_linear_action k pointProjection).choose_spec.choose_spec.2 u).trans
    (projectComp _)

private theorem gainExists (k:ℕ) (h:ℝ) (hh:0<h) :
    ∃ L:H^{(k:ℝ)}(X)→L[ℂ]H^{((k+1:ℕ):ℝ)}(X),∀u,
      (L u).toDistr=fourierMultiplierCLM ℂ (Friedrichs.resolventSymbol h) u.toDistr ∧
      ‖L u‖≤(1+(2*h)⁻¹)*‖u‖ := by
  let Ret := fun t:ℝ=>∃L:H^{(k:ℝ)}(X)→L[ℂ]H^{t}(X),∀u,
    (L u).toDistr=fourierMultiplierCLM ℂ (Friedrichs.resolventSymbol h) u.toDistr ∧
    ‖L u‖≤(1+(2*h)⁻¹)*‖u‖
  obtain ⟨_,L,_,spec⟩:=Friedrichs.resolvent_regularization (E:=X) (V:=ℂ) (k:ℝ) h hh
  have sl : Ret ((k:ℝ)+1):=⟨L,fun u=>⟨(spec u).2.2.2.1.trans (spec u).1,(spec u).2.2.2.2.1⟩⟩
  exact (congrArg Ret (Nat.cast_succ (R:=ℝ) k).symm).mp sl

private theorem errorExists (k:ℕ) (h:ℝ) (hh:0<h) :
    ∃ R:H^{((k+1:ℕ):ℝ)}(X)→L[ℂ]H^{(k:ℝ)}(X),∀u,
      (R u).toDistr=u.toDistr-fourierMultiplierCLM ℂ (Friedrichs.resolventSymbol h) u.toDistr ∧
      ‖R u‖≤h/2*‖u‖ := by
  let Ret := fun t:ℝ=>∃R:H^{((k+1:ℕ):ℝ)}(X)→L[ℂ]H^{t}(X),∀u,
    (R u).toDistr=u.toDistr-fourierMultiplierCLM ℂ (Friedrichs.resolventSymbol h) u.toDistr ∧
    ‖R u‖≤h/2*‖u‖
  obtain ⟨_,_,R,spec⟩:=Friedrichs.resolvent_regularization (E:=X) (V:=ℂ) ((k+1:ℕ):ℝ) h hh
  have sl : Ret (((k+1:ℕ):ℝ)-1):=⟨R,fun u=>⟨by rw [(spec u).2.2.2.2.2.1,(spec u).1],(spec u).2.2.2.2.2.2⟩⟩
  have order : ((k+1:ℕ):ℝ)-1=(k:ℝ) := by rw [Nat.cast_succ,add_sub_cancel_right]
  exact (congrArg Ret order).mp sl

private theorem phys_injective : Function.Injective (Lp.toTemperedDistributionCLM ℂ μ 2):=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

set_option maxHeartbeats 600000 in
/-- One self-adjoint contraction on real physical L², with compatible genuine real
Sobolev lifts on every integer order, a one-derivative gain and order-h error after a
one-derivative loss. The same lifts commute with actual weak spatial derivatives. -/
theorem real_friedrichs_scale (h:ℝ) (hh:0<h) :
    ∃ (J:RC→L[ℝ]RC) (G:∀k:ℕ,H^{(k:ℝ)}(X)→L[ℝ]H^{((k+1:ℕ):ℝ)}(X)),
      (∀u,‖J u‖≤‖u‖ ∧ ∀v,⟪J u,v⟫_ℝ=⟪u,J v⟫_ℝ) ∧
      (∀k u,physical (k+1) (G k u)=embed (J (takeReal (physical k u))) ∧
          ‖G k u‖≤‖project (k+1)‖*(1+(2*h)⁻¹)*‖project k‖*‖u‖) ∧
      (∀k:ℕ,∃ Z:H^{((k+1:ℕ):ℝ)}(X)→L[ℝ]H^{(k:ℝ)}(X),∀u,
        physical k (Z u)=embed (takeReal (physical (k+1) u)-J (takeReal (physical (k+1) u))) ∧
        ‖Z u‖≤‖project k‖*(h/2)*‖project (k+1)‖*‖u‖) ∧
      ∀ (k:ℕ) (v:X),∃D:H^{((k+1:ℕ):ℝ)}(X)→L[ℂ]H^{(k:ℝ)}(X),
        (∀u,(D u).toDistr=∂_{v} u.toDistr) ∧
        ∀u,∂_{v} (G (k+1) u).toDistr=(G k (D u)).toDistr := by
  obtain ⟨J0,j0⟩:=Friedrichs.physical_resolvent (E:=X) (V:=ℂ) h hh
  let J:RC→L[ℝ]RC:=takeReal.comp ((J0.restrictScalars ℝ).comp embed)
  have showJ (u:RC): J u=takeReal (J0 (embed u)):=rfl
  let L:=fun k=>(gainExists k h hh).choose
  have act (k:ℕ) := (gainExists k h hh).choose_spec
  let G:=fun k=>(project (k+1)).comp (((L k).restrictScalars ℝ).comp (project k))
  have g (k:ℕ) (u:H^{(k:ℝ)}(X)) : G k u=project (k+1) (L k (project k u)):=rfl
  refine ⟨J,G,(fun u=>⟨?_,fun v=>?_⟩),(fun k u=>⟨?_,?_⟩),?_,?_⟩
  · exact (take_contract _).trans ((j0 _).2.1.trans (embed_contract u))
  · rw [showJ,real_pair,showJ,real_inner_comm (takeReal _),real_pair,(j0 _).2.2 _]
    exact inner_re_symm (𝕜:=ℂ) (embed u) (J0 (embed v))
  · have eq (w:H^{(k:ℝ)}(X)): physical (k+1) (L k w)=J0 (physical k w) := by
      apply phys_injective
      change ((physical (k+1) (L k w)):𝓢'(X,ℂ))=((J0 (physical k w)):𝓢'(X,ℂ))
      rw [physical_toDistr,(act k w).1,(j0 _).1,physical_toDistr]
    rw [g,physical_project,eq,physical_project,showJ]
  · calc
      ‖G k u‖ ≤ ‖project (k+1)‖ * ‖L k (project k u)‖ := (project (k+1)).le_opNorm _
      _ ≤ ‖project (k+1)‖*((1+(2*h)⁻¹)*‖project k u‖) :=
        mul_le_mul_of_nonneg_left (act k _).2 (norm_nonneg _)
      _ ≤ ‖project (k+1)‖*((1+(2*h)⁻¹)*(‖project k‖*‖u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((project k).le_opNorm _) (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  · intro k
    obtain ⟨R,ract⟩:=errorExists k h hh
    let Z:=(project k).comp ((R.restrictScalars ℝ).comp (project (k+1)))
    refine ⟨Z,fun w=>⟨?_,?_⟩⟩
    · have eq (u:H^{((k+1:ℕ):ℝ)}(X)): physical k (R u)=physical (k+1) u-J0 (physical (k+1) u) := by
        apply phys_injective
        rw [map_sub]
        change ((physical k (R u)):𝓢'(X,ℂ))=((physical (k+1) u):𝓢'(X,ℂ))-((J0 (physical (k+1) u)):𝓢'(X,ℂ))
        rw [physical_toDistr,(ract u).1,(j0 _).1,physical_toDistr]
      change physical k (project k (R (project (k+1) w)))=_
      rw [physical_project,eq,physical_project,map_sub,take_embed,showJ]
    · calc
        ‖Z w‖ ≤ ‖project k‖*‖R (project (k+1) w)‖ := (project k).le_opNorm _
        _ ≤ ‖project k‖*((h/2)*‖project (k+1) w‖) := mul_le_mul_of_nonneg_left (ract _).2 (norm_nonneg _)
        _ ≤ ‖project k‖*((h/2)*(‖project (k+1)‖*‖w‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((project (k+1)).le_opNorm _) (by positivity))
            (norm_nonneg _)
        _ = _ := by ring
  · intro k v
    obtain ⟨D,d,dc⟩:=Sobolev.integerAction_first_derivative k v
    obtain ⟨H,e,ec⟩:=Sobolev.integerAction_first_derivative (k+1) v
    refine ⟨D,d,fun u=>?_⟩
    have p0 (w:H^{((k+1:ℕ):ℝ)}(X)) : D (project (k+1) w)=project k (D w):=dc pointProjection w
    have p1 (w:H^{((k+1+1:ℕ):ℝ)}(X)) : H (project (k+1+1) w)=project (k+1) (H w):=ec pointProjection w
    have lm (w:H^{((k+1:ℕ):ℝ)}(X)) : H (L (k+1) w)=L k (D w) := by
      apply BesselPotentialSpace.ext
      rw [e,(act (k+1) _).1,(act k _).1,d,Friedrichs.resolvent_commutes_derivative]
    rw [←e,g,g,p1,lm,p0]

variable {ι:Type*} [Fintype ι]
local notation "VC" => Lp (EuclideanSpace ℝ ι) 2 μ

/-- The actual spatial L² coordinate, not a projection in frequency. -/
def coordinate (i:ι) : VC→L[ℝ]RC:=(EuclideanSpace.proj i).compLpL 2 μ
private def ei (i:ι) : ℝ→L[ℝ]EuclideanSpace ℝ ι :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun ι ℝ i)
private def insertCoordinate (i:ι):RC→L[ℝ]VC:=(ei i).compLpL 2 μ

private theorem coordinate_ae (i:ι) (u:VC): (coordinate i u:X→ℝ)=ᵐ[μ] fun x=>u x i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ ι→L[ℝ]ℝ).coeFn_compLpL u
private theorem insert_ae (i:ι) (u:RC): (insertCoordinate i u:X→EuclideanSpace ℝ ι)=ᵐ[μ]
    fun x=>u x • EuclideanSpace.basisFun ι ℝ i := (ei i).coeFn_compLpL u

private theorem extract_insert [DecidableEq ι] (i j:ι) (u:RC):
    coordinate i (insertCoordinate j u)=if j=i then u else 0 := by
  by_cases h:j=i
  · subst j
    simp only [↓reduceIte]
    apply Lp.ext
    filter_upwards [coordinate_ae i (insertCoordinate i u),insert_ae i u] with x c l
    rw [c,l]
    simp [EuclideanSpace.basisFun_apply]
  · simp only [h,↓reduceIte]
    apply Lp.ext
    filter_upwards [coordinate_ae i (insertCoordinate j u),insert_ae j u,
      Lp.coeFn_zero ℝ 2 μ] with x c l z
    rw [c,l,z]
    simp [EuclideanSpace.basisFun_apply,Ne.symm h]

private theorem coordinate_ext {u v:VC} (h:∀i:ι,coordinate i u=coordinate i v):u=v := by
  have eq (i:ι):(fun x=>u x i)=ᵐ[μ] fun x=>v x i := by
    calc
      (fun x=>u x i) =ᵐ[μ] (coordinate i u:X→ℝ) := (coordinate_ae _ _).symm
      _ =ᵐ[μ] _ := by rw [h]; exact coordinate_ae _ _
  apply Lp.ext
  filter_upwards [eventually_all.2 eq] with x hx
  ext i
  exact hx i

private theorem insert_pair (i:ι) (u:RC) (v:VC):
    ⟪insertCoordinate i u,v⟫_ℝ=⟪u,coordinate i v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [insert_ae i u,coordinate_ae i v] with x a b
  rw [a,b,real_inner_smul_left,EuclideanSpace.basisFun_inner,RCLike.inner_apply]
  simp [mul_comm]

/-- A real self-adjoint L² contraction lifts to actual Euclidean-vector-valued L² with
exactly the original action on each physical coordinate. This supplies the smoothing
operator for the coupled symmetric system, with no factor depending on its dimension. -/
theorem real_finite_system_contraction (J:RC→L[ℝ]RC)
    (hc:∀u,‖J u‖≤‖u‖) (sym:∀u v,⟪J u,v⟫_ℝ=⟪u,J v⟫_ℝ) :
    ∃T:VC→L[ℝ]VC, (∀u i,coordinate i (T u)=J (coordinate i u)) ∧
      (∀u,‖T u‖≤‖u‖) ∧ ∀u v,⟪T u,v⟫_ℝ=⟪u,T v⟫_ℝ := by
  classical
  let T:VC→L[ℝ]VC:=∑i:ι,(insertCoordinate i).comp (J.comp (coordinate i))
  have ev (u:VC) : T u=∑i:ι,insertCoordinate i (J (coordinate i u)) := by simp [T]
  have coord (u:VC) (i:ι) : coordinate i (T u)=J (coordinate i u) := by
    rw [ev,map_sum]
    simp [extract_insert]
  have recon (u:VC): (∑i:ι,insertCoordinate i (coordinate i u))=u := by
    apply coordinate_ext
    intro j
    rw [map_sum]
    simp [extract_insert]
  have sq (u:VC): ‖u‖^2=∑i:ι,‖coordinate i u‖^2 := by
    calc
      _ = ⟪u,u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪∑i:ι,insertCoordinate i (coordinate i u),u⟫_ℝ := congrArg (fun z:VC=>⟪z,u⟫_ℝ) (recon u).symm
      _ = _ := by simp only [sum_inner,insert_pair,real_inner_self_eq_norm_sq]
  refine ⟨T,coord,fun u=>?_,fun u v=>?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq,sq]
    apply Finset.sum_le_sum
    intro i _
    rw [coord]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hc _)
  · have pair (a b:VC): ⟪T a,b⟫_ℝ=∑i,⟪J (coordinate i a),coordinate i b⟫_ℝ := by
      rw [ev,sum_inner]
      simp only [insert_pair]
    rw [pair,real_inner_comm (T v) u,pair]
    apply Finset.sum_congr rfl
    intro i _
    exact (sym _ _).trans (real_inner_comm _ _)


/-- Repeated use of one fixed physical smoothing operator. The zeroth power is the
identity, on the same L² space even when the number of iterations varies. -/
def repeated {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (J:H→L[ℝ]H) :
    ℕ→H→L[ℝ]H
  | 0 => ContinuousLinearMap.id ℝ H
  | n+1 => J.comp (repeated J n)

private theorem repeated_laws {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J:H→L[ℝ]H) (hc:∀u,‖J u‖≤‖u‖) (sym:∀u v,⟪J u,v⟫_ℝ=⟪u,J v⟫_ℝ) (n:ℕ) :
    (∀u,‖repeated J n u‖≤‖u‖) ∧ (∀u v,⟪repeated J n u,v⟫_ℝ=⟪u,repeated J n v⟫_ℝ) ∧
      (∀u,‖u-repeated J n u‖≤(n:ℝ)*‖u-J u‖) ∧ ∀u,repeated J n (J u)=J (repeated J n u) := by
  induction n with
  | zero => simp [repeated]
  | succ n ih =>
    obtain ⟨c,s,e,comm⟩:=ih
    have ev (u:H):repeated J (n+1) u=J (repeated J n u):=rfl
    refine ⟨fun u=>(hc _).trans (c u),fun u v=>?_,fun u=>?_,fun u=>?_⟩
    · rw [ev,ev,sym,s,comm]
    · rw [ev]
      have eq : u-J (repeated J n u)=(u-J u)+J (u-repeated J n u):=by rw [map_sub]; abel
      calc
        _ = ‖(u-J u)+J (u-repeated J n u)‖:=congrArg norm eq
        _ ≤ ‖u-J u‖+‖J (u-repeated J n u)‖:=norm_add_le _ _
        _ ≤ ‖u-J u‖+(n:ℝ)*‖u-J u‖:=add_le_add_right ((hc _).trans (e u)) _
        _ = ((n+1:ℕ):ℝ)*‖u-J u‖:=by push_cast; ring
    · rw [ev,ev,comm]

private def liftRealZero : RC→L[ℝ]H^{((0:ℕ):ℝ)}(X) :=
  (((BesselPotentialSpace.toLpₗᵢ X ℂ ((0:ℕ):ℝ) 2).symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ).comp embed

private theorem physical_liftRealZero (u:RC):physical 0 (liftRealZero u)=embed u := by
  let S:=BesselPotentialSpace.toLpₗᵢ X ℂ ((0:ℕ):ℝ) 2
  have eq (v:H^{((0:ℕ):ℝ)}(X)) : (S v:𝓢'(X,ℂ))=v.toDistr := by
    change (((BesselPotentialSpace.toLpₗᵢ X ℂ ((0:ℕ):ℝ) 2) v:CC):𝓢'(X,ℂ))=v.toDistr
    have eb : besselPotential X ℂ ((0:ℕ):ℝ)=ContinuousLinearMap.id ℂ _ := by
      rw [Nat.cast_zero,besselPotential_zero]
    rw [BesselPotentialSpace.toLpₗᵢ_apply,←v.bessel_toDistr_eq_toLp,eb]
    rfl
  apply phys_injective
  change (physical 0 (liftRealZero u):𝓢'(X,ℂ))=(embed u:𝓢'(X,ℂ))
  rw [physical_toDistr,←eq]
  change ((S (S.symm (embed u))):𝓢'(X,ℂ))=(embed u:𝓢'(X,ℂ))
  rw [S.apply_symm_apply]

private def repeatGain (G:∀k:ℕ,H^{(k:ℝ)}(X)→L[ℝ]H^{((k+1:ℕ):ℝ)}(X)) :
    (n:ℕ)→RC→L[ℝ]H^{(n:ℝ)}(X)
  | 0 => liftRealZero
  | n+1 => (G n).comp (repeatGain G n)

set_option maxHeartbeats 550000 in
/-- Powers of the same real Friedrichs regularizer send arbitrary physical L² data into
successively higher *native* Sobolev orders. All powers remain self-adjoint contractions.
For native H¹ input the L² error is O(nh), with one constant independent of h and n:
one may choose nh tending to zero while the available differentiability tends to infinity. -/
theorem real_friedrichs_powers :
    ∃K:ℝ,0≤K ∧ ∀h:ℝ,0<h→∃ (J:RC→L[ℝ]RC) (L:∀n:ℕ,RC→L[ℝ]H^{(n:ℝ)}(X)),
      (∀n u,physical n (L n u)=embed (repeated J n u)) ∧
      (∀n u,‖repeated J n u‖≤‖u‖ ∧ ∀v,⟪repeated J n u,v⟫_ℝ=⟪u,repeated J n v⟫_ℝ) ∧
      ∀n (u:H^{((1:ℕ):ℝ)}(X)), ‖takeReal (physical 1 u)-repeated J n (takeReal (physical 1 u))‖≤
        (n:ℝ)*h*K*‖u‖ := by
  let K:=‖physical 0‖*‖project 0‖*‖project 1‖/2
  refine ⟨K,by dsimp [K];positivity,fun h hh=>?_⟩
  obtain ⟨J,G,j,g,z,_⟩:=real_friedrichs_scale h hh
  have laws (n:ℕ):=repeated_laws J (fun w=>(j w).1) (fun w=>(j w).2) n
  refine ⟨J,repeatGain G,?_,fun n u=>⟨(laws n).1 u,(laws n).2.1 u⟩,fun n u=>?_⟩
  · intro n
    induction n with
    | zero => intro u; exact physical_liftRealZero u
    | succ n ih =>
      intro u
      change physical (n+1) (G n (repeatGain G n u))=embed (J (repeated J n u))
      rw [(g _ _).1,ih,take_embed]
  · obtain ⟨Z,z0⟩:=z 0
    let a:=takeReal (physical 1 u)
    have isom (y:RC):‖embed y‖=‖y‖:=le_antisymm (embed_contract _) (by simpa only [take_embed] using take_contract (embed y))
    have recZ : physical 0 (Z u)=embed (a-J a):=(z0 u).1
    have one : ‖a-J a‖≤h*K*‖u‖ := calc
      _ = ‖physical 0 (Z u)‖:=by rw [recZ,isom]
      _ ≤ ‖physical 0‖*‖Z u‖:=(physical 0).le_opNorm _
      _ ≤ ‖physical 0‖*(‖project 0‖*(h/2)*‖project 1‖*‖u‖):=
        mul_le_mul_of_nonneg_left (z0 u).2 (norm_nonneg _)
      _ = _:=by dsimp only [K];ring
    exact ((laws n).2.2.1 a).trans ((mul_le_mul_of_nonneg_left one (Nat.cast_nonneg n)).trans_eq (by ring))


end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.RealRegularization
