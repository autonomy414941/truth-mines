module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalFamily
/-! # The genuine triangular integral underlying real Givental propagation

Flatten the rank recursion by product Lebesgue measure. The dependence on
all spectral parameters is exponential-linear in the successive row sums. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

@[reducible] def GiventalPath : ℕ→Type
  | 0=>Fin 0→ℝ
  | n+1=>(Fin n→ℝ)×GiventalPath n

instance pathMeasure : (n:ℕ)→MeasureSpace (GiventalPath n)
  | 0=>inferInstanceAs (MeasureSpace (Fin 0→ℝ))
  | n+1=>@MeasureTheory.Measure.prod.measureSpace (Fin n→ℝ) (GiventalPath n) inferInstance (pathMeasure n)

instance pathSigmaFinite (n:ℕ):SigmaFinite (volume:Measure (GiventalPath n)):=by
  induction n with
  | zero=>change SigmaFinite (volume:Measure (Fin 0→ℝ));infer_instance
  | succ n ih=>
    change SigmaFinite ((volume:Measure (Fin n→ℝ)).prod (volume:Measure (GiventalPath n)));infer_instance

def pathWeight : (n:ℕ)→(Fin n→ℝ)→GiventalPath n→ℝ
  | 0,_,_=>1
  | n+1,x,p=>(2:ℝ)^n*Real.exp (-Real.pi*rankEnergy x p.1)*pathWeight n p.1 p.2

def pathTrace : (n:ℕ)→(Fin n→ℝ)→GiventalPath n→(Fin n→ℝ)
  | 0,_,_=>Fin.elim0
  | n+1,x,p=>Fin.cons ((∑i,x i)-(∑i,p.1 i)) (pathTrace n p.1 p.2)

theorem pathWeight_pos (n:ℕ)(x:Fin n→ℝ)(p:GiventalPath n):0<pathWeight n x p:=by
  induction n with
  | zero=>exact zero_lt_one
  | succ n ih=>exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (ih _ _)

theorem measurable_pathWeight (n:ℕ):
    Measurable (fun z:(Fin n→ℝ)×GiventalPath n=>pathWeight n z.1 z.2):=by
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>
    change Measurable (fun z:(Fin (n+1)→ℝ)×((Fin n→ℝ)×GiventalPath n)=>
      (2:ℝ)^n*Real.exp (-Real.pi*rankEnergy z.1 z.2.1)*pathWeight n z.2.1 z.2.2)
    apply Measurable.mul _ (ih.comp measurable_snd)
    unfold rankEnergy logEdge;fun_prop

theorem measurable_pathTrace (n:ℕ)(i:Fin n):
    Measurable (fun z:(Fin n→ℝ)×GiventalPath n=>pathTrace n z.1 z.2 i):=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · change Measurable (fun z:(Fin (n+1)→ℝ)×((Fin n→ℝ)×GiventalPath n)=>
        (∑i,z.1 i)-(∑i,z.2.1 i))
      fun_prop
    · change Measurable (fun z:(Fin (n+1)→ℝ)×((Fin n→ℝ)×GiventalPath n)=>pathTrace n z.2.1 z.2.2 j)
      exact (ih j).comp measurable_snd

def pathMass {n:ℕ}(v:Fin n→ℝ)(x:Fin n→ℝ)(p:GiventalPath n):ℝ:=
  pathWeight n x p*Real.exp (∑i:Fin n,pathTrace n x p i*v i)

def pathSection {n:ℕ}(a:Fin n→ℂ)(x:Fin n→ℝ)(p:GiventalPath n):ℂ:=
  (pathWeight n x p:ℂ)*Complex.exp (∑i:Fin n,(pathTrace n x p i:ℂ)*a i)

theorem measurable_pathMass {n:ℕ}(v x:Fin n→ℝ):Measurable (pathMass v x):=by
  have h:Measurable (fun p:GiventalPath n=>(x,p)):=measurable_const.prodMk measurable_id
  exact ((measurable_pathWeight n).comp h).mul (Real.continuous_exp.measurable.comp
    (Finset.measurable_fun_sum _ (fun i _=>((measurable_pathTrace n i).comp h).mul_const _)))

theorem measurable_pathSection {n:ℕ}(a:Fin n→ℂ)(x:Fin n→ℝ):Measurable (pathSection a x):=by
  have h:Measurable (fun p:GiventalPath n=>(x,p)):=measurable_const.prodMk measurable_id
  exact (Complex.continuous_ofReal.measurable.comp ((measurable_pathWeight n).comp h)).mul
    (Complex.continuous_exp.measurable.comp (Finset.measurable_fun_sum _ (fun i _=>
      (Complex.continuous_ofReal.measurable.comp ((measurable_pathTrace n i).comp h)).mul_const _)))

theorem pathSection_norm {n:ℕ}(a:Fin n→ℂ)(x:Fin n→ℝ)(p:GiventalPath n):
    ‖pathSection a x p‖=pathMass (fun i=>(a i).re) x p:=by
  simp only [pathSection,pathMass,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (pathWeight_pos n x p),Complex.norm_exp,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem pathMass_coe {n:ℕ}(v x:Fin n→ℝ)(p:GiventalPath n):
    (pathMass v x p:ℂ)=pathSection (fun i=>(v i:ℂ)) x p:=by
  simp only [pathSection,pathMass,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_sum]

theorem pathSection_step {n:ℕ}(a:Fin (n+1)→ℂ)(x:Fin (n+1)→ℝ)(y:Fin n→ℝ)(p:GiventalPath n):
    pathSection a x (y,p)=rankTodaKernel (a 0) x y*pathSection (fun i=>a i.succ) y p:=by
  unfold pathSection
  change (((2:ℝ)^n*Real.exp (-Real.pi*rankEnergy x y)*pathWeight n y p:ℝ):ℂ)*
    Complex.exp (∑i:Fin (n+1),((Fin.cons (α:=fun _:Fin (n+1)=>ℝ) ((∑j,x j)-(∑j,y j)) (pathTrace n y p) i:ℝ):ℂ)*a i)=_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.exp_add]
  unfold rankTodaKernel;ring

theorem pathMass_nonneg {n:ℕ}(v x:Fin n→ℝ)(p:GiventalPath n):0≤pathMass v x p:=
  mul_nonneg (pathWeight_pos n x p).le (Real.exp_pos _).le

/-- Every real exponential tilt of the triangular measure has finite mass;
its normalization is the actual recursively defined real Givental integral. -/
theorem pathMass_integral (n:ℕ)(v x:Fin n→ℝ):
    Integrable (pathMass v x) ∧ ((∫p,pathMass v x p:ℝ):ℂ)=radialGivental n (fun i=>(v i:ℂ)) x:=by
  induction n with
  | zero =>
    change Integrable (fun p:Fin 0→ℝ=>(1:ℝ)*Real.exp (∑i:Fin 0,Fin.elim0 i*v i)) ∧ _
    have vol:=Measure.volume_pi_eq_dirac (0:Fin 0→ℝ)
    simp [vol,pathMass,pathWeight,radialGivental,Measure.real]
  | succ n ih =>
    let a:=fun i:Fin (n+1)=>(v i:ℂ)
    let b:=fun i:Fin n=>v i.succ
    let M:=pathMass v x
    let K:=rankTodaKernel (a 0) x
    have S (y:Fin n→ℝ)(p:GiventalPath n):M (y,p)=‖K y‖*pathMass b y p:=by
      calc
        M (y,p)=‖pathSection a x (y,p)‖:=(pathSection_norm (n:=n+1) a x (y,p)).symm
        _=_:=by rw [pathSection_step a x y p,norm_mul,pathSection_norm];rfl
    have normG (y:Fin n→ℝ):‖radialGivental n (fun i=>(b i:ℂ)) y‖=∫p,pathMass b y p:=by
      rw [←(ih b y).2,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (pathMass_nonneg b y))]
    have outer:Integrable (fun y:Fin n→ℝ=>‖K y‖*(∫p,pathMass b y p)):=by
      apply (radialGivental_rank_integrable a x).norm.congr
      filter_upwards with y
      rw [norm_mul,←normG]
    have hi:Integrable M:=by
      change Integrable (fun q:(Fin n→ℝ)×GiventalPath n=>M q)
      apply (integrable_prod_iff (measurable_pathMass v x).aestronglyMeasurable).mpr
      constructor
      · exact Filter.Eventually.of_forall (fun y=>((ih b y).1.const_mul ‖K y‖).congr
          (Filter.Eventually.of_forall (fun p=>(S y p).symm)))
      · apply outer.congr;filter_upwards with y
        rw [←integral_const_mul]
        apply integral_congr_ae;filter_upwards with p
        change ‖K y‖*pathMass b y p=‖M (y,p)‖
        rw [S,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pathMass_nonneg _ _ _))]
    refine ⟨hi,?_⟩
    let R:=pathSection a x
    have e (p:GiventalPath (n+1)):(M p:ℂ)=R p:=pathMass_coe v x p
    have hr:Integrable R:=hi.ofReal.congr (Filter.Eventually.of_forall e)
    change ((∫p,M p:ℝ):ℂ)=_
    rw [←integral_complex_ofReal];simp_rw [e]
    change (∫q:(Fin n→ℝ)×GiventalPath n,R q ∂(volume:Measure (Fin n→ℝ)).prod volume)=_
    rw [integral_prod R hr]
    apply integral_congr_ae;filter_upwards with y
    change (∫p:GiventalPath n,pathSection a x (y,p))=_
    simp_rw [pathSection_step];rw [integral_const_mul,←(ih b y).2,←integral_complex_ofReal]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall (fun p=>(pathMass_coe b y p).symm))

theorem pathSection_integrable {n:ℕ}(a:Fin n→ℂ)(x:Fin n→ℝ):Integrable (pathSection a x):=
  (pathMass_integral n (fun i=>(a i).re) x).1.mono' (measurable_pathSection a x).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p=>(pathSection_norm a x p).le))

/-- The full triangular integral is an absolutely convergent representation
for every complex spectral tuple, not just for real tilts. -/
theorem pathSection_integral (n:ℕ)(a:Fin n→ℂ)(x:Fin n→ℝ):
    Integrable (pathSection a x) ∧ (∫p,pathSection a x p)=radialGivental n a x:=by
  refine ⟨pathSection_integrable a x,?_⟩
  induction n with
  | zero =>
    change (∫p:Fin 0→ℝ,(1:ℂ)*Complex.exp (∑i:Fin 0,(Fin.elim0 i:ℂ)*a i))=1
    rw [Measure.volume_pi_eq_dirac (0:Fin 0→ℝ)];simp
  | succ n ih =>
    change (∫q:(Fin n→ℝ)×GiventalPath n,pathSection a x q ∂(volume:Measure (Fin n→ℝ)).prod volume)=_
    rw [integral_prod _ (pathSection_integrable a x)]
    apply integral_congr_ae;filter_upwards with y
    simp_rw [pathSection_step,integral_const_mul]
    rw [ih (fun j=>a j.succ) y]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.pathSection_integral
