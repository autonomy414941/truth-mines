module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PhysicalRodProfiles
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Chiral
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FrameReduction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Boundary and first-derivative estimates from ordinary Lipschitz traces -/
@[expose] public section
noncomputable section
open Complex Set Filter
open scoped Topology NNReal
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

private theorem horizontal_dist (p : ℝ×ℝ) (x : ℝ) :
    dist (equivRealProdCLM.symm p) (equivRealProdCLM.symm (x,p.2))=|p.1-x| := by
  rw [dist_eq_norm]
  have h : equivRealProdCLM.symm p-equivRealProdCLM.symm (x,p.2)=((p.1-x:ℝ):ℂ) := by
    apply Complex.ext
    · change p.1-x=p.1-x;rfl
    · change p.2-p.2=0;ring
  rw [h,Complex.norm_real,Real.norm_eq_abs]

private theorem vertical_dist (p : ℝ×ℝ) (y : ℝ) :
    dist (equivRealProdCLM.symm p) (equivRealProdCLM.symm (p.1,y))=|p.2-y| := by
  rw [dist_eq_norm]
  have h : equivRealProdCLM.symm p-equivRealProdCLM.symm (p.1,y)=((p.2-y:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> rfl
  rw [h,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

/-- A comparison with the nearest side gives a *single* constant valid
even at a corner. The Lipschitz constant also bounds the first chiral
derivatives wherever the extension agrees with the interior solution. -/
theorem HasRodTrace.bounds {a b c d : ℝ} {f : ℂ→ℂ} (h:HasRodTrace f a b c d) :
    ∃K:ℝ,0≤K ∧ ∀p∈Ioo a b ×ˢ Ioo c d,
      let z:=equivRealProdCLM.symm p
      ‖f z‖≤K*min (min (p.1-a) (b-p.1)) (min (p.2-c) (d-p.2)) ∧
      ∀s:ℂ,‖s‖=1 → ‖FourCurrent.d s f z‖≤K := by
  obtain ⟨K,F,lip,agree,edge⟩:=h
  refine ⟨K,K.property,?_⟩
  intro p hp z
  have ab:=hp.1.1.trans hp.1.2;have cd:=hp.2.1.trans hp.2.2
  let S:=equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d)
  let Ω:=equivRealProdCLM ⁻¹' (Ioo a b ×ˢ Ioo c d)
  have op:IsOpen Ω:=(isOpen_Ioo.prod isOpen_Ioo).preimage equivRealProdCLM.continuous
  have sub:Ω⊆S:=preimage_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have iz:z∈Ω:=by
    change equivRealProdCLM (equivRealProdCLM.symm p)∈Ioo a b ×ˢ Ioo c d
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have ft : f=ᶠ[𝓝 z] F := by
    filter_upwards [op.mem_nhds iz] with w hw
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using (agree (equivRealProdCLM w) hw).symm
  have value (q:ℝ×ℝ) (iq:q∈Icc a b ×ˢ Icc c d) (bd:q.1=a ∨ q.1=b ∨ q.2=c ∨ q.2=d) :
      ‖f z‖≤K*dist z (equivRealProdCLM.symm q) := by
    have jt:equivRealProdCLM.symm q∈S:=by
      change equivRealProdCLM (equivRealProdCLM.symm q)∈Icc a b ×ˢ Icc c d; rwa [ContinuousLinearEquiv.apply_symm_apply]
    have v:=lip.dist_le_mul z (sub iz) _ jt
    rw [edge q iq bd,dist_zero_right,←ft.eq_of_nhds] at v
    exact v
  have distribute (v w:ℝ) : (K:ℝ)*min v w=min ((K:ℝ)*v) ((K:ℝ)*w):=
    mul_min_of_nonneg v w K.property
  constructor
  · simp only [distribute]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · simpa only [z,horizontal_dist,abs_of_nonneg (sub_nonneg.mpr hp.1.1.le)] using
        value (a,p.2) ⟨⟨le_rfl,ab.le⟩,hp.2.1.le,hp.2.2.le⟩ (Or.inl rfl)
    · simpa only [z,horizontal_dist,abs_of_nonpos (sub_nonpos.mpr hp.1.2.le),neg_sub] using
        value (b,p.2) ⟨⟨ab.le,le_rfl⟩,hp.2.1.le,hp.2.2.le⟩ (Or.inr (Or.inl rfl))
    · simpa only [z,vertical_dist,abs_of_nonneg (sub_nonneg.mpr hp.2.1.le)] using
        value (p.1,c) ⟨⟨hp.1.1.le,hp.1.2.le⟩,le_rfl,cd.le⟩ (Or.inr (Or.inr (Or.inl rfl)))
    · simpa only [z,vertical_dist,abs_of_nonpos (sub_nonpos.mpr hp.2.2.le),neg_sub] using
        value (p.1,d) ⟨⟨hp.1.1.le,hp.1.2.le⟩,cd.le,le_rfl⟩ (Or.inr (Or.inr (Or.inr rfl)))
  · intro s hs
    let L:=fderiv ℝ F z
    have lk:‖L‖≤K:=norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (op.mem_nhds iz) sub) lip
    have r:‖L 1‖≤K:=by simpa using (L.le_opNorm (1:ℂ)).trans (mul_le_mul_of_nonneg_right lk (norm_nonneg _))
    have i:‖L I‖≤K:=by simpa using (L.le_opNorm I).trans (mul_le_mul_of_nonneg_right lk (norm_nonneg _))
    rw [FourCurrent.d,ft.fderiv_eq,norm_div]
    have hd:‖(2:ℂ)‖=2:=by norm_num
    rw [hd,div_le_iff₀ (by norm_num : 0<(2:ℝ))]
    have h0:=norm_add_le (L 1) (s*L I)
    rw [norm_mul,hs,one_mul] at h0
    linarith
open FourCurrent

theorem TubeBoundary.toBounds {b:OrbitFrame} {Λ N a x c y:ℝ} (hn:0≤N)
    (regular:∀p∈Ioo a x ×ˢ Ioo c y,
      let z:=equivRealProdCLM.symm p
      0<b.U z ∧ 0<b.V z ∧ b.Regular z ∧ b.Equations Λ z)
    (edge:TubeBoundary b N a x c y) : ∃M:ℝ, 0≤M ∧ CollarBounds b M a x c y := by
  rcases edge with rates | ⟨ht,bd⟩
  · exact ⟨N,hn,rates⟩
  obtain ⟨tr,ur⟩:=ht.elim id HasRodProfiles.toTraces
  obtain ⟨K,_,kt⟩:=tr.bounds
  obtain ⟨J,_,ju⟩:=ur.bounds
  let M:=max N (max K J)
  have nm:N≤M:=le_max_left _ _
  have km:K≤M:=(le_max_left _ _).trans (le_max_right _ _)
  have jm:J≤M:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,hn.trans nm,?_⟩
  intro p ip z t
  have dt:0≤t:=le_min (le_min (sub_nonneg.mpr ip.1.1.le) (sub_nonneg.mpr ip.1.2.le))
    (le_min (sub_nonneg.mpr ip.2.1.le) (sub_nonneg.mpr ip.2.2.le))
  obtain ⟨ww,aa,cc⟩:=bd p ip
  obtain ⟨tt,pp⟩:=kt p ip
  obtain ⟨uu,qq⟩:=ju p ip
  obtain ⟨pu,pv,r,e⟩:=regular p ip
  have jet:=OrbitFrame.toJet r (mul_pos pu pv) e
  have pd:d (-I) b.T z=b.P z:=jet.tp
  have qd:d I b.Udefect z=b.Q z:=jet.uq
  refine ⟨ww.trans nm,?_,?_,tt.trans (mul_le_mul_of_nonneg_right km dt),
    uu.trans (mul_le_mul_of_nonneg_right jm dt),aa.trans nm,cc.trans nm⟩
  · rw [←pd]; exact (pp (-I) (by simp)).trans km
  · rw [←qd]; exact (qq I Complex.norm_I).trans jm

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
