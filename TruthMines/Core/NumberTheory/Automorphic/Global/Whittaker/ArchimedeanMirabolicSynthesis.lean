/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanSmoothRowSynthesis
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanRowChart
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.ArchCoordinates
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicUnipotent
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicCompactTests
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Common Archimedean mirabolic Whittaker synthesis

Induct on rank using native row coordinates and exact column Fourier inversion.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set Filter Topology NumberField Function
open scoped Classical ContDiff Matrix Matrix.Norms.Operator FourierTransform SchwartzMap Pointwise
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] (w : InfinitePlace K)
local notation "Fv" => Place.Completion (Place.inf w)
local notation "ψ" => Place.psi (Place.inf w)
variable {R B Y : Type*}
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable (ρ : Rˣ→*(B→L[ℂ]B))
variable (hρ : ∀ z,Continuous fun a=>ρ a z) (hnorm : ∀ a z,‖ρ a z‖=‖z‖)
variable (L : B→L[ℂ] Y)

/-- The arithmetic last-row character is the covariance of column translation. -/
private theorem eval_levi_column {m : ℕ} (i : AffineGLMap (m+2) Fv R)
    (hL : ∀ u : Gn.N (m+2) Fv,∀ z,L (ρ (i.action u.val) z)=ψ (globalSimpleRootSum u) • L z)
    (A : Gn (m+1) Fv) (d : Fin (m+1)→Fv) (z : B) :
    L (ρ (i.levi.action A) (ρ (i.column (Multiplicative.ofAdd d)) z)) =
      ψ (∑ j,lastMatrixRow A j*d j) • L (ρ (i.levi.action A) z) := by
  change L (ρ (i.action (mirabolicLevi (m+1) Fv A).val)
    (ρ (i.action (mirabolicColumn (m+1) Fv (Multiplicative.ofAdd d)).val) z))=_
  rw [←ContinuousLinearMap.mul_apply,←map_mul,←map_mul]
  change L (ρ (i.action ((mirabolicLevi (m+1) Fv A)*
    (mirabolicColumn (m+1) Fv (Multiplicative.ofAdd d))).val) z)=_
  rw [mirabolicLevi_mul_mirabolicColumn]
  change L (ρ (i.action ((mirabolicColumn (m+1) Fv (Multiplicative.ofAdd (A.val *ᵥ d))).val*
    (mirabolicLevi (m+1) Fv A).val)) z)=_
  rw [map_mul,map_mul,ContinuousLinearMap.mul_apply]
  change L (ρ (i.action (mirabolicColumnUnipotent (m+1) Fv
      (Multiplicative.ofAdd (A.val *ᵥ d))).val)
    (ρ (i.levi.action A) z))=_
  rw [hL,globalSimpleRootSum_mirabolicColumn]
  rfl

/-- A property preserved by the actual compact row-section/Fourier
synthesis. The restriction on column units records the subgroup in which
polynomial operator bounds must hold. -/
def RowSynthesisStable (Q : B→Prop) (M U : Rˣ→Prop) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : B) (_ : Q x)
    (φ : EuclideanSpace ℝ ι→ℂ),ContDiff ℝ ∞ φ→HasCompactSupport φ→
    ∀ (o : Set (EuclideanSpace ℝ ι)),IsOpen o→tsupport φ⊆o→
    ∀ (b : EuclideanSpace ℝ ι→Rˣ),ContDiffOn ℝ ∞ (fun y=>(b y:R)) o→(∀ y,M (b y))→
    ∀ (W : 𝓢(EuclideanSpace ℝ ι,B)),(∀ y,W y=φ y • ρ (b y) x)→
    ∀ (col : EuclideanSpace ℝ ι→Rˣ),Continuous col→(∀ u,U (col u))→
    ∀ (C : ℝ),0≤C→(∀ u,‖(col u:R)‖≤C*(1+‖u‖))→
      (∀ u,‖(((col u)⁻¹:Rˣ):R)‖≤C*(1+‖u‖))→
    Q (rowFourierSynthesis (fun u=>ρ (col u)) W)

include hρ hnorm in
set_option maxHeartbeats 1500000 in
/-- A common Levi test normalized at one, retaining smoothness in the entire ambient unit group. -/
theorem exists_archimedean_mirabolic_test_with
    (Q : B→Prop) (M U : Rˣ→Prop) (hQ : RowSynthesisStable ρ Q M U)
    (n : ℕ) (i : AffineGLMap (n+1) Fv R)
    (hM : ∀ a,M (i.action a))
    (hU : ∀ u : Gn.N (n+1) Fv,U (i.action u.val))
    (hL : ∀ u : Gn.N (n+1) Fv,∀ z,L (ρ (i.action u.val) z)=ψ (globalSimpleRootSum u) • L z)
    (x : B) (hx : SmoothUnitVector ρ x) (hxQ : Q x) :
    ∃ f : Gn n Fv→ℂ,f 1=1 ∧ HasCompactSupportModulo (Gn.N n Fv).subtype f ∧
      ∃ y : B,SmoothUnitVector ρ y ∧ Q y ∧
        ∀ A,L (ρ (i.levi.action A) y)=f A • L x := by
  induction n with
  | zero =>
    have h (A : Gn 0 Fv) : A=1 := by apply Units.ext; ext j k; exact Fin.elim0 j
    refine ⟨fun _=>1,rfl,⟨{1},isCompact_singleton,fun A _=>⟨1,1,by simp,by simp [h A]⟩⟩,
      x,hx,hxQ,fun A=>?_⟩
    rw [h A]
    simp
  | succ m ih =>
    have hLl (u : Gn.N (m+1) Fv) (z : B) :
        L (ρ (i.levi.action u.val) z)=ψ (globalSimpleRootSum u) • L z := by
      change L (ρ (i.action (mirabolicLeviUnipotent (m+1) Fv u).val) z)=_
      rw [hL,globalSimpleRootSum_mirabolicLevi]
    have hUl (u : Gn.N (m+1) Fv) : U (i.levi.action u.val) :=
      hU (mirabolicLeviUnipotent (m+1) Fv u)
    have hMl (a : Gn (m+1) Fv) : M (i.levi.action a) :=
      hM (mirabolicLevi (m+1) Fv a).val
    obtain ⟨f₀,hf₀,hf₀c,y₀,hy₀,hy₀Q,hrec⟩ := ih i.levi hMl hUl hLl
    let C := localArchRowCoordinates w (Fin (m+1))
    let V := EuclideanSpace ℝ C.index
    let e := C.e
    let d := C.d
    let row₁ := lastMatrixRow (1:Gn (m+1) Fv)
    let o : Set V := {y | e.symm y (Fin.last m) ≠ 0}
    have ho : IsOpen o := isOpen_ne_fun ((continuous_apply _).comp e.symm.continuous) continuous_const
    have hr₁ : row₁ (Fin.last m)=1 := by simp [row₁,lastMatrixRow,Matrix.one_apply]
    have h₁ : e row₁∈o := by
      change e.symm (e row₁) (Fin.last m)≠0
      rw [e.symm_apply_apply,hr₁]
      exact one_ne_zero
    obtain ⟨τ,hτo,hτc,hτd,_,hτ1⟩ := exists_contDiff_tsupport_subset (n:=⊤) (ho.mem_nhds h₁)
    let φ (y : V) : ℂ := τ y
    have hφd : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hτd
    have hφs : tsupport φ=tsupport τ := by
      change closure (Function.support φ)=closure (Function.support τ)
      apply congrArg closure
      ext y
      simp [φ,Function.mem_support]
    have hφc : HasCompactSupport φ := by rw [HasCompactSupport,hφs]; exact hτc
    have hφo : tsupport φ⊆o := by rw [hφs]; exact hτo
    have hφ1 : φ (e row₁)=1 := by simp [φ,hτ1]
    let S (y : V) := lastPivotRowSection m (e.symm y)
    let b (y : V) := i.levi.action (S y)⁻¹
    have hb : ContDiffOn ℝ ∞ (fun y=>(b y:R)) o := by
      have hval : (fun y=>(b y:R))=(fun y=>i.levi.linear ((S y)⁻¹).val+i.levi.offset) :=
        funext fun y=>i.levi.val_eq _
      rw [hval]
      exact ((i.levi.linear.contDiff.comp_contDiffOn
        ((contDiffOn_lastPivotRowSection_inv_val (F:=Fv) m).comp
         e.symm.contDiff.contDiffOn (fun _ h=>h))).add contDiffOn_const)
    obtain ⟨W,hW,hWval⟩ := exists_smoothCompactOrbitFamily ρ y₀ hy₀ φ hφd hφc ho hφo b hb
    let col (u : V) := i.column (Multiplicative.ofAdd (d u))
    obtain ⟨hc,C₀,hC₀,hCg⟩ := i.column_growth d
    let y := rowFourierSynthesis (fun u=>ρ (col u)) W
    have hcolU (u : V) : U (col u) :=
      hU (mirabolicColumnUnipotent (m+1) Fv (Multiplicative.ofAdd (d u)))
    have hbM (u : V) : M (b u) := hM (mirabolicLevi (m+1) Fv ((S u)⁻¹)).val
    have hyQ : Q y := hQ C.index y₀ hy₀Q φ hφd hφc o ho hφo b hb hbM W hWval
      col hc hcolU C₀ hC₀ (fun u=>(hCg u).1) (fun u=>(hCg u).2)
    have hy : SmoothUnitVector ρ y :=
      smoothUnitVector_rowFourierSynthesis ρ hρ hnorm col hc C₀ hC₀
        (fun u=>(hCg u).1) (fun u=>(hCg u).2) W hW
    let ev (A : Gn (m+1) Fv) := L.comp (ρ (i.levi.action A))
    have hev (A : Gn (m+1) Fv) : ev A y=ev A (W (e (lastMatrixRow A))) := by
      apply rowFourierSynthesis_evaluate _ (fun z=>(hρ z).comp hc)
        (fun u z=>hnorm _ _) (ev A) (e (lastMatrixRow A))
      intro u z
      change L (ρ (i.levi.action A) (ρ (col u) z))=_
      rw [eval_levi_column w ρ L i hL,C.pairing]
      rfl
    have hleft (A : Gn (m+1) Fv) :
        ev A y = φ (e (lastMatrixRow A)) •
          L (ρ (i.levi.action (A*(S (e (lastMatrixRow A)))⁻¹)) y₀) := by
      rw [hev,hWval]
      change L (ρ (i.levi.action A) (φ _ • ρ (b _) y₀))=_
      rw [map_smul,map_smul,map_mul,map_mul,ContinuousLinearMap.mul_apply]
    have hLy : L y=L x := by
      have hS : S (e row₁)=1 := by
        change lastPivotRowSection m (e.symm (e row₁))=1
        rw [e.symm_apply_apply,lastPivotRowSection_identity]
      have h₀ := hrec (1:Gn m Fv)
      rw [hf₀,one_smul,map_one,map_one,ContinuousLinearMap.one_apply] at h₀
      have h := hleft (1:Gn (m+1) Fv)
      change ev 1 y=φ (e row₁) • L (ρ (i.levi.action (1*(S (e row₁))⁻¹)) y₀) at h
      rw [hφ1,hS,inv_one,mul_one,one_smul,map_one,map_one,ContinuousLinearMap.one_apply] at h
      change L (ρ (i.levi.action 1) y)=L y₀ at h
      rwa [map_one,map_one,ContinuousLinearMap.one_apply,h₀] at h
    obtain ⟨D,hD,hDcov⟩ := hf₀c
    let E : Set (Gn (m+1) Fv) :=
      ((fun g : Gn m Fv=>(mirabolicLevi m Fv g).val) '' D) * (S '' tsupport φ)
    have hSc : ContinuousOn S o := by
      apply Units.isOpenEmbedding_val.isEmbedding.continuousOn_iff.mpr
      exact ((contDiffOn_lastPivotRowSection_val (F:=Fv) m).comp
        e.symm.contDiff.contDiffOn (fun _ h=>h)).continuousOn
    have hE : IsCompact E := (hD.image (continuous_subtype_val.comp continuous_mirabolicLevi)).mul
      (hφc.image_of_continuousOn (hSc.mono hφo))
    have hscalar (A : Gn (m+1) Fv) : ∃ c : ℂ,ev A y=c • L x ∧
      (c≠0→∃ u : Gn.N (m+1) Fv,∃ z∈E,A=u.val*z) := by
      by_cases hp : lastMatrixRow A (Fin.last m)≠0
      · have hSrow : lastMatrixRow (S (e (lastMatrixRow A)))=lastMatrixRow A := by
          change lastMatrixRow (lastPivotRowSection m (e.symm (e (lastMatrixRow A))))=_
          rw [e.symm_apply_apply]
          exact lastPivotRowSection_row hp
        let p : mirabolicSubgroup (m+1) Fv := ⟨A*(S (e (lastMatrixRow A)))⁻¹,
          (lastMatrixRow_eq_iff_mul_inv _ _).mp hSrow.symm⟩
        obtain ⟨c,hc'⟩ := mirabolic_eq_column_mul_levi p
        have hpc : i.levi.action p.val =
            i.levi.action (mirabolicColumnUnipotent m Fv (Multiplicative.ofAdd c)).val *
            i.levi.levi.action (mirabolicTopLeft p) := by
          change i.levi.action p.val = i.levi.action (mirabolicColumn m Fv (Multiplicative.ofAdd c)).val *
            i.levi.action (mirabolicLevi m Fv (mirabolicTopLeft p)).val
          rw [←map_mul]
          exact congrArg (fun q : mirabolicSubgroup (m+1) Fv=>i.levi.action q.val) hc'
        refine ⟨φ (e (lastMatrixRow A)) * ψ (globalSimpleRootSum
          (mirabolicColumnUnipotent m Fv (Multiplicative.ofAdd c))) * f₀ (mirabolicTopLeft p),?_,?_⟩
        · rw [hleft]
          change φ _ • L (ρ (i.levi.action p.val) y₀)=_
          rw [hpc,map_mul,ContinuousLinearMap.mul_apply,hLl,hrec,mul_smul,mul_smul]
        · intro hn
          have hφn : φ (e (lastMatrixRow A))≠0 := fun he=>hn (by simp [he])
          have hf₀n : f₀ (mirabolicTopLeft p)≠0 := fun he=>hn (by simp [he])
          obtain ⟨u,z,hz,he⟩ := hDcov _ hf₀n
          let u' := mirabolicColumnUnipotent m Fv (Multiplicative.ofAdd c)*
            mirabolicLeviUnipotent m Fv u
          refine ⟨u',(mirabolicLevi m Fv z).val*S (e (lastMatrixRow A)),
            Set.mul_mem_mul ⟨z,hz,rfl⟩ ⟨_,subset_closure hφn,rfl⟩,?_⟩
          have hpval : p.val=(mirabolicColumnUnipotent m Fv (Multiplicative.ofAdd c)).val*
            (mirabolicLevi m Fv (mirabolicTopLeft p)).val := congrArg Subtype.val hc'
          have hprod : p.val*S (e (lastMatrixRow A))=A := by
            change (A*(S (e (lastMatrixRow A)))⁻¹)*S (e (lastMatrixRow A))=A
            group
          calc
            A = p.val*S (e (lastMatrixRow A)) := hprod.symm
            _ = _ := by
              rw [hpval,he,map_mul,Subgroup.coe_mul]
              change _=( (mirabolicColumnUnipotent m Fv (Multiplicative.ofAdd c)).val*
                (mirabolicLevi m Fv u.val).val)*((mirabolicLevi m Fv z).val*S (e (lastMatrixRow A)))
              group <;> rfl
      · have h0 : φ (e (lastMatrixRow A))=0 := by
          apply notMem_support.mp
          intro hs
          apply hp
          have ho' := hφo (subset_closure hs)
          change e.symm (e (lastMatrixRow A)) (Fin.last m)≠0 at ho'
          rwa [e.symm_apply_apply] at ho'
        refine ⟨0,?_,fun hn=> (hn rfl).elim⟩
        rw [hleft,h0,zero_smul,zero_smul]
    choose f hf hfC using hscalar
    let f' (A : Gn (m+1) Fv) := if A=1 then 1 else f A
    refine ⟨f',by simp [f'],⟨E∪{1},hE.union isCompact_singleton,?_⟩,y,hy,hyQ,fun A=>?_⟩
    · intro A hA
      by_cases ha : A=1
      · subst A
        exact ⟨1,1,Set.mem_union_right E (by simp),by simp⟩
      · obtain ⟨u,z,hz,haz⟩ := hfC A (by simpa [f',ha] using hA)
        exact ⟨u,z,Set.mem_union_left _ hz,haz⟩
    · by_cases hA : A=1
      · subst A
        simp [f',hLy]
      · simpa [f',hA,ev] using hf A

include hρ hnorm in
/-- The original isometric synthesis, with no additional vector property. -/
theorem exists_archimedean_mirabolic_test (n : ℕ) (i : AffineGLMap (n+1) Fv R)
    (hL : ∀ u : Gn.N (n+1) Fv,∀ z,L (ρ (i.action u.val) z)=ψ (globalSimpleRootSum u) • L z)
    (x : B) (hx : SmoothUnitVector ρ x) :
    ∃ f : Gn n Fv→ℂ,f 1=1 ∧ ∃ y : B,SmoothUnitVector ρ y ∧
      ∀ A,L (ρ (i.levi.action A) y)=f A • L x := by
  have hQ : RowSynthesisStable ρ (fun _=>True) (fun _=>True) (fun _=>True) := by
    intro ι inst x hx φ hφ hφc o ho hφo b hb hbM W hW col hc hU C hC hCb hCi
    trivial
  obtain ⟨f,hf,_,y,hy,_,he⟩ := exists_archimedean_mirabolic_test_with
    w ρ hρ hnorm L (fun _=>True) (fun _=>True) (fun _=>True) hQ n i (fun _=>trivial) (fun _=>trivial) hL x hx trivial
  exact ⟨f,hf,y,hy,he⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
