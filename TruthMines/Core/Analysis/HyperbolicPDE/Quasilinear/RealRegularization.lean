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

/-- Complexification of a real physical L² field preserves the exact norm. -/
theorem norm_embed (u:RC):‖embed u‖=‖u‖:=le_antisymm (embed_contract _) (by
  have h:=take_contract (embed u)
  simpa only [take_embed] using h)

private theorem real_pair (u:CC) (v:RC) : ⟪takeReal u,v⟫_ℝ=(⟪u,embed v⟫_ℂ).re := by
  rw [L2.inner_def,L2.inner_def]
  change _=RCLike.re (∫x,⟪u x,embed v x⟫_ℂ ∂μ)
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) u (embed v))]
  apply integral_congr_ae
  filter_upwards [Complex.reCLM.coeFn_compLpL u,Complex.ofRealCLM.coeFn_compLpL v] with x hu hv
  change ⟪(Complex.reCLM.compLpL 2 μ u) x,v x⟫_ℝ=RCLike.re ⟪u x,(Complex.ofRealCLM.compLpL 2 μ v) x⟫_ℂ
  rw [hu,hv]
  simp [RCLike.inner_apply]

/-- Integer-order scalar Sobolev space on the actual Euclidean slice. -/
abbrev Native (k:ℕ) := H^{(k:ℝ)}(X)

/-- Canonical native-to-physical L² realization, independent of the regularization scale. -/
def physical (k:ℕ) : Native k→L[ℂ]CC :=
  (Sobolev.integerAction k pointProjection).1

/-- Pointwise real-part projection on the native integer-order Sobolev space. -/
def project (k:ℕ) : Native k→L[ℝ]Native k :=
  (Sobolev.integerAction k pointProjection).2

theorem physical_toDistr (k:ℕ) (u:Native k) : (physical k u : 𝓢'(X,ℂ))=u.toDistr :=
  (Sobolev.integer_real_linear_action k pointProjection).choose_spec.choose_spec.1 u

theorem physical_project (k:ℕ) (u:Native k) :
    physical k (project k u)=embed (takeReal (physical k u)) :=
  ((Sobolev.integer_real_linear_action k pointProjection).choose_spec.choose_spec.2 u).trans
    (projectComp _)

private theorem gainExists (k:ℕ) (h:ℝ) (hh:0<h) :
    ∃ L:Native k→L[ℂ]Native (k+1),∀u,
      (L u).toDistr=fourierMultiplierCLM ℂ (Friedrichs.resolventSymbol h) u.toDistr := by
  let P:=fun t:ℝ=>∃L:Native k→L[ℂ]H^{t}(X),∀u,
    (L u).toDistr=fourierMultiplierCLM ℂ (Friedrichs.resolventSymbol h) u.toDistr
  obtain ⟨_,L,_,hs⟩:=Friedrichs.resolvent_regularization (E:=X) (V:=ℂ) (k:ℝ) h hh
  have e:P ((k:ℝ)+1):=⟨L,fun u=>(hs u).2.2.2.1.trans (hs u).1⟩
  exact (congrArg P (Nat.cast_succ (R:=ℝ) k).symm).mp e

private theorem errorExists (k:ℕ) (h:ℝ) (hh:0<h) :
    ∃ R:Native (k+1)→L[ℂ]Native k,∀u,
      (R u).toDistr=u.toDistr-fourierMultiplierCLM ℂ (Friedrichs.resolventSymbol h) u.toDistr ∧
      ‖R u‖≤h/2*‖u‖ := by
  let Ret := fun t:ℝ=>∃R:Native (k+1)→L[ℂ]H^{t}(X),∀u,
    (R u).toDistr=u.toDistr-fourierMultiplierCLM ℂ (Friedrichs.resolventSymbol h) u.toDistr ∧
    ‖R u‖≤h/2*‖u‖
  obtain ⟨_,_,R,spec⟩:=Friedrichs.resolvent_regularization (E:=X) (V:=ℂ) ((k+1:ℕ):ℝ) h hh
  have sl : Ret (((k+1:ℕ):ℝ)-1):=⟨R,fun u=>⟨by rw [(spec u).2.2.2.2.2.1,(spec u).1],(spec u).2.2.2.2.2.2⟩⟩
  have order : ((k+1:ℕ):ℝ)-1=(k:ℝ) := by rw [Nat.cast_succ,add_sub_cancel_right]
  exact (congrArg Ret order).mp sl

theorem phys_injective : Function.Injective (Lp.toTemperedDistributionCLM ℂ μ 2):=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

set_option maxHeartbeats 600000 in
/-- Real physical resolvent with native gain at every integer order, O(h) error after losing one
derivative, and weak commutation. -/
theorem real_friedrichs_scale (h:ℝ) (hh:0<h) :
    ∃ (J:RC→L[ℝ]RC) (G:∀k:ℕ,Native k→L[ℝ]Native (k+1)),
      (∀u,‖J u‖≤‖u‖ ∧ ∀v,⟪J u,v⟫_ℝ=⟪u,J v⟫_ℝ) ∧
      (∀k u,physical (k+1) (G k u)=embed (J (takeReal (physical k u)))) ∧
      (∀k:ℕ,∃ Z:Native (k+1)→L[ℝ]Native k,∀u,
        physical k (Z u)=embed (takeReal (physical (k+1) u)-J (takeReal (physical (k+1) u))) ∧
        ‖Z u‖≤‖project k‖*(h/2)*‖project (k+1)‖*‖u‖) ∧
      ∀ (k:ℕ) (v:X),∃D:Native (k+1)→L[ℂ]Native k,
        (∀u,(D u).toDistr=∂_{v} u.toDistr) ∧
        ∀u,∂_{v} (G (k+1) u).toDistr=(G k (D u)).toDistr := by
  obtain ⟨J0,j0⟩:=Friedrichs.physical_resolvent (E:=X) (V:=ℂ) h hh
  let J:RC→L[ℝ]RC:=takeReal.comp ((J0.restrictScalars ℝ).comp embed)
  have showJ (u:RC): J u=takeReal (J0 (embed u)):=rfl
  let L:=fun k=>(gainExists k h hh).choose
  have act (k:ℕ) := (gainExists k h hh).choose_spec
  let G:=fun k=>(project (k+1)).comp (((L k).restrictScalars ℝ).comp (project k))
  have g (k:ℕ) (u:Native k) : G k u=project (k+1) (L k (project k u)):=rfl
  refine ⟨J,G,(fun u=>⟨?_,fun v=>?_⟩),(fun k u=>?_),?_,?_⟩
  · exact (take_contract _).trans ((j0 _).2.1.trans (embed_contract u))
  · rw [showJ,real_pair,showJ,real_inner_comm (takeReal _),real_pair,(j0 _).2.2 _]
    exact inner_re_symm (𝕜:=ℂ) (embed u) (J0 (embed v))
  · have eq (w:Native k): physical (k+1) (L k w)=J0 (physical k w) := by
      apply phys_injective
      change ((physical (k+1) (L k w)):𝓢'(X,ℂ))=((J0 (physical k w)):𝓢'(X,ℂ))
      rw [physical_toDistr,act k w,(j0 _).1,physical_toDistr]
    rw [g,physical_project,eq,physical_project,showJ]
  · intro k
    obtain ⟨R,ract⟩:=errorExists k h hh
    let Z:=(project k).comp ((R.restrictScalars ℝ).comp (project (k+1)))
    refine ⟨Z,fun w=>⟨?_,?_⟩⟩
    · have eq (u:Native (k+1)): physical k (R u)=physical (k+1) u-J0 (physical (k+1) u) := by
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
    have p0 (w:Native (k+1)) : D (project (k+1) w)=project k (D w):=dc pointProjection w
    have p1 (w:Native (k+1+1)) : H (project (k+1+1) w)=project (k+1) (H w):=ec pointProjection w
    have lm (w:Native (k+1)) : H (L (k+1) w)=L k (D w) := by
      apply BesselPotentialSpace.ext
      rw [e,act (k+1) _,act k _,d,Friedrichs.resolvent_commutes_derivative]
    rw [←e,g,g,p1,lm,p0]

variable {ι:Type*} [Fintype ι]
local notation "VC" => Lp (EuclideanSpace ℝ ι) 2 μ

/-- The actual spatial L² coordinate, not a projection in frequency. -/
def coordinate (i:ι) : VC→L[ℝ]RC:=(EuclideanSpace.proj i).compLpL 2 μ
/-- Complex L² coordinate and its underlying tempered distribution. -/
abbrev coordL2 (i:ι) (u:VC):CC:=embed (coordinate i u)
abbrev coordDistr (i:ι) (u:VC):𝓢'(X,ℂ):=(coordL2 i u:𝓢'(X,ℂ))

/-- A vector of native lifts represents this actual real state in every coordinate. -/
abbrev IsNativeLift {n:ℕ} (w:ι→Native n) (u:VC):Prop:=∀i,physical n (w i)=coordL2 i u

/-- Commutation on the graph of an actual first weak derivative of the physical state. -/
abbrev CommutesWeak (S:VC→L[ℝ]VC):Prop:=
  ∀(u v:VC) (i:ι) (d:X) (w:Native 1),physical 1 w=coordL2 i u→
    ∂_{d} (coordDistr i u)=coordDistr i v→∂_{d} (coordDistr i (S u))=coordDistr i (S v)

/-- Insert a real scalar along a member of the physical orthonormal frame. -/
def ei (i:ι) : ℝ→L[ℝ]EuclideanSpace ℝ ι :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun ι ℝ i)
/-- Bounded physical L² component insertion. -/
def insertCoordinate (i:ι):RC→L[ℝ]VC:=(ei i).compLpL 2 μ

private theorem coordinate_ae (i:ι) (u:VC): (coordinate i u:X→ℝ)=ᵐ[μ] fun x=>u x i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ ι→L[ℝ]ℝ).coeFn_compLpL u
/-- The complexified L² coordinate equals the pointwise real coordinate almost everywhere. -/
theorem embed_coordinate_ae (i:ι) (u:VC):(coordL2 i u:X→ℂ)=ᵐ[μ] fun x=>(u x i:ℂ):=by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (coordinate i u),coordinate_ae i u] with x e r
  change (coordL2 i u) x=((coordinate i u) x:ℂ) at e
  rw [e,r]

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

/-- The complexified coordinate distributions separate real vector-valued L² states. -/
theorem eq_of_coordinate_distributions (u v:VC)
    (h:∀i,(coordDistr i u)=(coordDistr i v)) : u=v := by
  apply coordinate_ext
  intro i
  have eq:coordL2 i u=coordL2 i v:=phys_injective (h i)
  simpa only [take_embed] using congrArg takeReal eq

/-- Assemble the scalar physical L² coordinates as a single vector-valued L² field. -/
def assembleCoordinates : (ι→RC)→L[ℝ]VC:=∑i:ι,(insertCoordinate i).comp (ContinuousLinearMap.proj i)

theorem assembleCoordinates_apply (v:ι→RC) (i:ι):coordinate i (assembleCoordinates v)=v i:=by
  classical
  have h:assembleCoordinates v=∑j:ι,insertCoordinate j (v j):=by simp [assembleCoordinates]
  rw [h,map_sum];simp [extract_insert]

/-- Apply a fixed native derivative and reconstruct the real vector field by a continuous linear
map. -/
def assembleNative {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (D:H→L[ℝ]CC) :
    (ι→H)→L[ℝ]VC:=assembleCoordinates.comp (ContinuousLinearMap.pi fun i:ι=>takeReal.comp (D.comp (ContinuousLinearMap.proj i)))

theorem assembleNative_coordinate {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (D:H→L[ℝ]CC)
    (v:ι→H) (i:ι):coordinate i (assembleNative D v)=takeReal (D (v i)):=assembleCoordinates_apply _ _

theorem assembleNative_ae {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (D:H→L[ℝ]CC)
    (v:ι→H) (f:X→EuclideanSpace ℝ ι)
    (rep:∀i,⇑(D (v i))=ᵐ[μ] fun x=>(f x i:ℂ)) :
    ⇑(assembleNative D v)=ᵐ[μ] f := by
  have co (i:ι):(fun x=>assembleNative D v x i)=ᵐ[μ] fun x=>f x i:=by
    calc
      _ =ᵐ[μ] ⇑(coordinate i (assembleNative D v)):=(coordinate_ae _ _).symm
      _ =ᵐ[μ] _:=by
        rw [assembleNative_coordinate]
        filter_upwards [Complex.reCLM.coeFn_compLpL (D (v i)),rep i] with x tr rr
        change (takeReal (D (v i))) x=((D (v i)) x).re at tr
        rw [tr,rr,Complex.ofReal_re]
  filter_upwards [eventually_all.2 co] with x hx
  ext i
  exact hx i

private theorem insert_pair (i:ι) (u:RC) (v:VC):
    ⟪insertCoordinate i u,v⟫_ℝ=⟪u,coordinate i v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [insert_ae i u,coordinate_ae i v] with x a b
  rw [a,b,real_inner_smul_left,EuclideanSpace.basisFun_inner,RCLike.inner_apply]
  simp [mul_comm]

/-- The squared physical real vector L² norm is exactly the sum of the squared coordinate L² norms. -/
theorem coordinate_norm_sq (u:VC): ‖u‖^2=∑i:ι,‖coordinate i u‖^2 := by
  classical
  have recon (u:VC): (∑i:ι,insertCoordinate i (coordinate i u))=u := by
    apply coordinate_ext
    intro j
    rw [map_sum]
    simp [extract_insert]
  calc
    _ = ⟪u,u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪∑i:ι,insertCoordinate i (coordinate i u),u⟫_ℝ := congrArg (fun z:VC=>⟪z,u⟫_ℝ) (recon u).symm
    _ = _ := by simp only [sum_inner,insert_pair,real_inner_self_eq_norm_sq]

/-- Coordinatewise lifting preserves both self-adjointness and the physical L² contraction
constant. -/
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
  refine ⟨T,coord,fun u=>?_,fun u v=>?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [coordinate_norm_sq,coordinate_norm_sq]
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

/-- Powers of one physical regularizer, including the identity at order zero. -/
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

/-- Native zero-order Sobolev realization of a real physical L² field. -/
def liftRealZero : RC→L[ℝ]Native 0 :=
  (((BesselPotentialSpace.toLpₗᵢ X ℂ ((0:ℕ):ℝ) 2).symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ).comp embed

/-- This zero-order realization represents the original physical field. -/
theorem physical_liftRealZero (u:RC):physical 0 (liftRealZero u)=embed u := by
  let S:=BesselPotentialSpace.toLpₗᵢ X ℂ ((0:ℕ):ℝ) 2
  have eq (v:Native 0) : (S v:𝓢'(X,ℂ))=v.toDistr := by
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

private def repeatGain (G:∀k:ℕ,Native k→L[ℝ]Native (k+1)) :
    (n:ℕ)→RC→L[ℝ]Native n
  | 0 => liftRealZero
  | n+1 => (G n).comp (repeatGain G n)

/-- Commutation with weak first derivatives propagates through every power of the regularizer. -/
private theorem commute_real_powers (J:RC→L[ℝ]RC)
    (G:∀k:ℕ,Native k→L[ℝ]Native (k+1))
    (g:∀k u,physical (k+1) (G k u)=embed (J (takeReal (physical k u))))
    (comm:∀e:X,∃D:Native 1→L[ℂ]Native 0,
      (∀u,(D u).toDistr=∂_{e} u.toDistr) ∧
        ∀u,∂_{e} (G 1 u).toDistr=(G 0 (D u)).toDistr)
    (n:ℕ) (e:X) (a b:RC) (w:Native 1) (hw:physical 1 w=embed a)
    (hb:∂_{e} (embed a:𝓢'(X,ℂ))=(embed b:𝓢'(X,ℂ))) :
    ∂_{e} (embed (repeated J n a):𝓢'(X,ℂ))=(embed (repeated J n b):𝓢'(X,ℂ)) := by
  obtain ⟨D,der,step⟩:=comm e
  have once (x y:RC) (v:Native 1) (hv:physical 1 v=embed x)
      (hy:∂_{e} (embed x:𝓢'(X,ℂ))=(embed y:𝓢'(X,ℂ))) :
      ∂_{e} (embed (J x):𝓢'(X,ℂ))=(embed (J y):𝓢'(X,ℂ)) := by
    have vval:v.toDistr=(embed x:𝓢'(X,ℂ)):=by rw [←physical_toDistr,hv]
    have dy:physical 0 (D v)=embed y := by
      apply phys_injective
      change (physical 0 (D v):𝓢'(X,ℂ))=(embed y:𝓢'(X,ℂ))
      rw [physical_toDistr,der,vval,hy]
    have left:(G 1 v).toDistr=(embed (J x):𝓢'(X,ℂ)):=by
      rw [←physical_toDistr,g,hv,take_embed]
    have right:(G 0 (D v)).toDistr=(embed (J y):𝓢'(X,ℂ)):=by
      rw [←physical_toDistr,g,dy,take_embed]
    rw [←left,step,right]
  have all (m:ℕ):∃v:Native 1,physical 1 v=embed (repeated J m a) ∧
      ∂_{e} (embed (repeated J m a):𝓢'(X,ℂ))=(embed (repeated J m b):𝓢'(X,ℂ)) := by
    induction m with
    | zero => exact ⟨w,hw,hb⟩
    | succ m ih =>
      obtain ⟨v,hv,hy⟩:=ih
      refine ⟨G 0 (liftRealZero (repeated J m a)),?_,once _ _ v hv hy⟩
      rw [g,physical_liftRealZero,take_embed]
      rfl
  exact (all n).choose_spec.2

set_option maxHeartbeats 550000 in
/-- The nth power is a self-adjoint contraction L² → L² with a native Hⁿ lift and O(nh) physical
L² error on H¹. -/
theorem real_friedrichs_powers :
    ∃K:ℝ,0≤K ∧ ∀h:ℝ,0<h→∃ (J:RC→L[ℝ]RC) (L:∀n:ℕ,RC→L[ℝ]Native n),
      (∀n u,physical n (L n u)=embed (repeated J n u)) ∧
      (∀n u,‖repeated J n u‖≤‖u‖ ∧ ∀v,⟪repeated J n u,v⟫_ℝ=⟪u,repeated J n v⟫_ℝ) ∧
      (∀n (u:Native 1), ‖takeReal (physical 1 u)-repeated J n (takeReal (physical 1 u))‖≤
        (n:ℝ)*h*K*‖u‖) ∧
      ∀ (n:ℕ) (e:X) (a b:RC) (w:Native 1),physical 1 w=embed a→
        ∂_{e} (embed a:𝓢'(X,ℂ))=(embed b:𝓢'(X,ℂ))→
        ∂_{e} (embed (repeated J n a):𝓢'(X,ℂ))=(embed (repeated J n b):𝓢'(X,ℂ)) := by
  let K:=‖physical 0‖*‖project 0‖*‖project 1‖/2
  refine ⟨K,by dsimp [K];positivity,fun h hh=>?_⟩
  obtain ⟨J,G,j,g,z,comm⟩:=real_friedrichs_scale h hh
  have laws (n:ℕ):=repeated_laws J (fun w=>(j w).1) (fun w=>(j w).2) n
  refine ⟨J,repeatGain G,?_,fun n u=>⟨(laws n).1 u,(laws n).2.1 u⟩,(fun n u=>?_),
    commute_real_powers J G g (fun e=>comm 0 e)⟩
  · intro n
    induction n with
    | zero => intro u; exact physical_liftRealZero u
    | succ n ih =>
      intro u
      change physical (n+1) (G n (repeatGain G n u))=embed (J (repeated J n u))
      rw [g,ih,take_embed]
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

open Function
open scoped ENNReal BoundedContinuousFunction ContDiff

/-- Equal tempered distributions have the same physical representative, even in different Lᵖ
spaces. -/
private theorem physical_ae_of_distribution {p q:ℝ≥0∞} [hp:Fact (1≤p)] [hq:Fact (1≤q)]
    (f:Lp ℂ p μ) (g:Lp ℂ q μ) (eq:(f:𝓢'(X,ℂ))=(g:𝓢'(X,ℂ))) : (f:X→ℂ)=ᵐ[μ] g := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp f).locallyIntegrable hp.out)
    ((Lp.memLp g).locallyIntegrable hq.out)
  intro φ diff supp
  have cs : HasCompactSupport (Complex.ofRealCLM ∘ φ):=supp.comp_left rfl
  have ds : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ):=Complex.ofRealCLM.contDiff.comp diff
  let ψ:=cs.toSchwartzMap ds
  have q:=congrArg (fun T:𝓢'(X,ℂ)=>T ψ) eq
  simpa [Lp.toTemperedDistribution_apply,ψ] using q

/-- A supercritical integer-order Sobolev state has a bounded continuous representative of its
physical L² class. -/
theorem physical_bounded_representative (k:ℕ) (hk:2≤k) :
    ∃U:Native k→L[ℂ](X→ᵇℂ),∀u,⇑(physical k u)=ᵐ[μ] U u := by
  have h:(Module.finrank ℝ X:ℝ)<2*(k:ℝ):=by
    rw [show Module.finrank ℝ X=3 by simp []]
    exact_mod_cast (show 3<2*k by omega)
  obtain ⟨U,r⟩:=Sobolev.supercritical_continuous_physical h
  refine ⟨U,fun u=>?_⟩
  have same:=physical_ae_of_distribution (physical k u) (Sobolev.boundedToEssSup (U u))
    ((physical_toDistr _ _).trans (r _).symm)
  have ae : ⇑(Sobolev.boundedToEssSup (U u))=ᵐ[(volume:Measure X)] U u :=
    (U u).memLp_top.coeFn_toLp
  exact same.trans ae

private theorem fixed_of_real_physical (k:ℕ) {w:Native k} {z:RC}
    (hz:physical k w=embed z) : project k w=w := by
  apply BesselPotentialSpace.ext
  rw [←physical_toDistr k (project k w),←physical_toDistr k w,physical_project,hz,take_embed]

/-- The native gain gives a physical directional derivative and a joint supremum bound for the
smoothed value and derivative. -/
theorem smoothed_first_jet (k:ℕ) (hk:2≤k) (e:X)
    (S:RC→L[ℝ]RC) (L:RC→L[ℝ]Native (k+1))
    (hl:∀u,physical (k+1) (L u)=embed (S u)) :
    ∃(D:RC→L[ℝ]RC) (B:ℝ),0≤B ∧ ∀u,
      (embed (D u):𝓢'(X,ℂ))=∂_{e} (embed (S u):𝓢'(X,ℂ)) ∧
      ∀ᵐx ∂μ,‖S u x‖≤B*‖u‖ ∧ ‖D u x‖≤B*‖u‖ := by
  obtain ⟨q,d,comm⟩:=Sobolev.integerAction_first_derivative k e
  let Z:RC→L[ℝ]Native k:=(q.restrictScalars ℝ).comp L
  let D:RC→L[ℝ]RC:=takeReal.comp (((physical k).restrictScalars ℝ).comp Z)
  have hu (u:RC):project (k+1) (L u)=L u:=fixed_of_real_physical _ (hl u)
  have hz (u:RC):project k (Z u)=Z u:=by
    change (Sobolev.integerAction k pointProjection).2 (q (L u))=q (L u)
    rw [←comm pointProjection,show (Sobolev.integerAction (k+1) pointProjection).2 (L u)=L u from hu _]
  have hd (u:RC):embed (D u)=physical k (Z u) := by
    change embed (takeReal (physical k (Z u)))=physical k (Z u)
    rw [←physical_project,hz]
  obtain ⟨U,ur⟩:=physical_bounded_representative (k+1) (by omega)
  obtain ⟨V,vr⟩:=physical_bounded_representative k hk
  let B:=‖U‖*‖L‖+‖V‖*‖Z‖
  have bu:‖U‖*‖L‖≤B:=le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have bv:‖V‖*‖Z‖≤B:=le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨D,B,by dsimp only [B];positivity,fun u=>⟨?_,?_⟩⟩
  · rw [hd,physical_toDistr]
    change (q (L u)).toDistr=_
    rw [d,←hl u,physical_toDistr]
  · have su : (embed (S u):X→ℂ)=ᵐ[μ] U (L u):=(hl u) ▸ ur (L u)
    have sd : (embed (D u):X→ℂ)=ᵐ[μ] V (Z u):=(hd u).symm ▸ vr (Z u)
    filter_upwards [su,sd,Complex.ofRealCLM.coeFn_compLpL (S u),Complex.ofRealCLM.coeFn_compLpL (D u)] with x sy sz ry rz
    have ny:‖S u x‖=‖U (L u) x‖ := by
      change embed (S u) x=Complex.ofReal (S u x) at ry
      rw [←sy,ry,Complex.norm_real]
    have nz:‖D u x‖=‖V (Z u) x‖ := by
      change embed (D u) x=Complex.ofReal (D u x) at rz
      rw [←sz,rz,Complex.norm_real]
    constructor
    · rw [ny]
      calc
        _ ≤ ‖U (L u)‖:=(U (L u)).norm_coe_le_norm x
        _ ≤ ‖U‖*(‖L‖*‖u‖):=(U.le_opNorm _).trans (mul_le_mul_of_nonneg_left (L.le_opNorm u) (norm_nonneg _))
        _ ≤ B*‖u‖:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right bu (norm_nonneg _)
    · rw [nz]
      calc
        _ ≤ ‖V (Z u)‖:=(V (Z u)).norm_coe_le_norm x
        _ ≤ ‖V‖*(‖Z‖*‖u‖):=(V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Z.le_opNorm u) (norm_nonneg _))
        _ ≤ B*‖u‖:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right bv (norm_nonneg _)

open scoped NNReal

/-- Assemble all physical derivative slots and sum their pointwise bounds. -/
private theorem assemble_jets {H η:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype η]
    (A:η→H→L[ℝ]RC) (c:η→ℝ) (bound:∀i u,∀ᵐx ∂μ,‖A i u x‖≤c i*‖u‖) :
    ∃T:H→L[ℝ]Lp (EuclideanSpace ℝ η) 2 μ,
      (∀u i,coordinate i (T u)=A i u) ∧ ∀u,∀ᵐx ∂μ,‖T u x‖≤(∑i,c i)*‖u‖ := by
  classical
  let T:H→L[ℝ]Lp (EuclideanSpace ℝ η) 2 μ:=∑i:η,(insertCoordinate i).comp (A i)
  have val (u:H):T u=∑i:η,insertCoordinate i (A i u):=by simp [T]
  have coord (u:H) (i:η):coordinate i (T u)=A i u:=by rw [val,map_sum];simp [extract_insert]
  refine ⟨T,coord,fun u=>?_⟩
  have eq (i:η):(fun x=>(T u x) i)=ᵐ[μ] A i u := (coordinate_ae i (T u)).symm.trans (by rw [coord])
  filter_upwards [eventually_all.2 eq,eventually_all.2 (fun i=>bound i u)] with x hx cx
  have point (w:EuclideanSpace ℝ η):‖w‖≤∑i,‖w i‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))).mp
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _=>norm_nonneg _)
  calc
    _ ≤ ∑i,‖(T u x) i‖:=point _
    _ ≤ ∑i,c i*‖u‖:=Finset.sum_le_sum (fun i _=>by rw [hx];exact cx i)
    _ = _:=by rw [Finset.sum_mul]

/-- A physical self-adjoint contraction, its bounded first jet, native gain and H¹-to-L² error on
the same operator. -/
structure FriedrichsFrame (frame:Fin 3→X) (s:ℕ) (ε:ℝ) where
  state : VC→L[ℝ]VC
  jet : VC→L[ℝ]Lp (EuclideanSpace ℝ (Option (Fin 3)×ι)) 2 μ
  gain : RC→L[ℝ]Native s
  symmetricContraction : ∀u,‖state u‖≤‖u‖ ∧ ∀v,⟪state u,v⟫_ℝ=⟪u,state v⟫_ℝ
  physical_gain : ∀u i,physical s (gain (coordinate i u))=coordL2 i (state u)
  value_jet : ∀u i,coordinate (none,i) (jet u)=coordinate i (state u)
  derivative_jet : ∀u j i,(coordDistr (some j,i) (jet u))=
    ∂_{frame j} (coordDistr i (state u))
  error_le : ∀u i (w:Native 1),physical 1 w=coordL2 i u→
    ‖coordinate i u-coordinate i (state u)‖≤ε*‖w‖
  commutes_weak : CommutesWeak state

set_option maxHeartbeats 750000 in
/-- Construct a coupled Friedrichs frame from powers of the real resolvent. Its packed value and
three weak derivatives have a uniform spatial bound on each L² ball. -/
theorem coupled_friedrichs_jet :
    ∃K:ℝ,0≤K ∧ ∀ (k:ℕ),2≤k→∀h:ℝ,0<h→∀e:Fin 3→X,
    ∃ (R:FriedrichsFrame (ι:=ι) e (k+1) (((k+1:ℕ):ℝ)*h*K)) (C:ℝ≥0),
      ∀u,∀ᵐx ∂μ,‖R.jet u x‖≤(C:ℝ)*‖u‖ := by
  classical
  obtain ⟨K,k0,power⟩:=real_friedrichs_powers
  refine ⟨K,k0,fun k hk h hh e=>?_⟩
  obtain ⟨J,L,rep,sym,err,weak⟩:=power h hh
  let S:=repeated J (k+1)
  obtain ⟨T,tc,tcon,ts⟩:=real_finite_system_contraction (ι:=ι) S (fun u=>(sym _ u).1) (fun u=>(sym _ u).2)
  choose D B b0 der using (fun j:Fin 3=>smoothed_first_jet k hk (e j) S (L (k+1)) (rep (k+1)))
  let slopes:Option (Fin 3)→RC→L[ℝ]RC := fun q=>q.elim S D
  let c:Option (Fin 3)→ℝ:=fun q=>q.elim (B 0) B
  have cb (q:Option (Fin 3)):0≤c q:=by cases q <;> apply b0
  have sbd (q:Option (Fin 3)) (a:RC):∀ᵐx ∂μ,‖slopes q a x‖≤c q*‖a‖ := by
    cases q with
    | none => filter_upwards [(der 0 a).2] with x hx using hx.1
    | some j => filter_upwards [(der j a).2] with x hx using hx.2
  let A:=fun p:Option (Fin 3)×ι=>(slopes p.1).comp (coordinate p.2)
  let bnd:=fun p:Option (Fin 3)×ι=>c p.1*‖coordinate p.2‖
  have bound (p:Option (Fin 3)×ι) (u:VC):∀ᵐx ∂μ,‖A p u x‖≤bnd p*‖u‖ := by
    filter_upwards [sbd p.1 (coordinate p.2 u)] with x hx
    exact hx.trans ((mul_le_mul_of_nonneg_left ((coordinate p.2).le_opNorm u) (cb _)).trans_eq
      (mul_assoc _ _ _).symm)
  obtain ⟨E,ev,supE⟩:=assemble_jets A bnd bound
  let C:ℝ≥0:=⟨∑p,bnd p,Finset.sum_nonneg (fun p _=>mul_nonneg (cb _) (norm_nonneg _))⟩
  refine ⟨⟨T,E,L (k+1),fun u=>⟨tcon u,ts u⟩,(fun u i=>?_),(fun u i=>?_),
    (fun u j i=>?_),(fun u i w hw=>?_),(fun u v i a w hw hv=>?_)⟩,C,supE⟩
  · rw [coordL2,tc];exact rep _ _
  · exact (ev u (none,i)).trans (tc u i).symm
  · simp only [coordDistr,coordL2,ev,tc];exact (der j (coordinate i u)).1
  · rw [tc]
    have bound:=err (k+1) w
    rw [hw,take_embed] at bound
    exact bound
  · simp only [coordDistr,coordL2,tc];exact weak (k+1) a _ _ w hw hv

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.RealRegularization
