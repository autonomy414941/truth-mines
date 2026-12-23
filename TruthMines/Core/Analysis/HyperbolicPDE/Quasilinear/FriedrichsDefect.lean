module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.UniformFriedrichs

/-! # Physical smoothing defects in quasilinear Friedrichs approximation -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Function Finset Set MeasureTheory TemperedDistribution
open scoped ContDiff SchwartzMap BesselPotentialSpace LineDeriv InnerProductSpace NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open RealRegularization
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "volX" => (volume:Measure X)
variable {ι:Type*} [Fintype ι]
local notation "Val" => EuclideanSpace ℝ ι
local notation "Piv" => Lp Val 2 volX
/-- A complete physical C^k/L² graph lifts canonically to the native Sobolev
space with a quantitative squared-norm bound. The constant is independent of
the system's number of components: complexification and coordinate summation
are exact Hilbert isometries. -/
theorem native_energy_cap_of_physical_jets (b:OrthonormalBasis (Fin 3) ℝ X) (k:ℕ):
    ∃C:ℝ,0≤C ∧ ∀(u:Piv) (f:X→Val),ContDiff ℝ k f→⇑u=ᵐ[volX] f→
      (∀q≤k,∀a:Fin q→Fin 3,MemLp (fun x=>frameJet b f x a) 2 volX)→
      ∃h:ι→H^{(k:ℝ)}(X),(∀i,physical k (h i)=embed (coordinate i u)) ∧
        (∑i,‖h i‖^2)≤C*(∑α:FrameIndex 3 k,∫x,‖frameJet b f x α.2‖^2 ∂volX) := by
  classical
  obtain ⟨D,der,⟨C,A,c0,_,norms⟩,_⟩:=native_ordered_physical_graph b k
  let n:ℝ:=Fintype.card (FrameIndex 3 k)
  have nn:0≤n:=Nat.cast_nonneg _
  refine ⟨C^2*n,mul_nonneg (sq_nonneg _) nn,fun u f sf rep jets=>?_⟩
  obtain ⟨Z,_,zr,high,weak⟩:=classical_system_native_graph b k u f sf rep jets
  choose h hp using high
  let zz:=fun α:FrameIndex 3 k=>Z α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2
  have hz(α:FrameIndex 3 k):⇑(zz α)=ᵐ[volX] fun x=>frameJet b f x α.2:=zr _ _ _
  have same(α:FrameIndex 3 k)(i:ι):D α (h i)=embed (coordinate i (zz α)):=by
    apply phys_injective
    change (D α (h i):𝓢'(X,ℂ))=(embed (coordinate i (zz α)):𝓢'(X,ℂ))
    rw [der,←physical_toDistr k (h i),hp];exact (weak _ _ _ i).symm
  have each(i:ι):‖h i‖^2≤C^2*n*∑α,‖D α (h i)‖^2:=by
    have q:(∑α,‖D α (h i)‖)^2≤n*(∑α,‖D α (h i)‖^2):=by
      simpa only [n,card_univ] using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun α=>‖D α (h i)‖))
    have t:=pow_le_pow_left₀ (norm_nonneg _) ((norms (h i)).1) 2
    rw [mul_pow] at t
    exact t.trans ((mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have bound:=sum_le_sum (s:=univ) (fun i _=>each i)
  rw [←mul_sum,sum_comm] at bound
  have eq(α:FrameIndex 3 k):(∑i:ι,‖D α (h i)‖^2)=‖zz α‖^2:=by
    simp only [same,norm_embed];exact (coordinate_norm_sq _).symm
  simp_rw [eq] at bound
  refine ⟨h,hp,?_⟩
  change _ ≤ _ * frameEnergy b f k
  rwa [←(physical_total_energy_eq b k u f rep zz hz).2]

/-- The weak smoothing defect from the constructed scalar family gives a
quantitative full-vector L² defect from the first *physical* Sobolev energy;
no bound on an auxiliary high-order lifting operator enters. -/
theorem smoothing_defect_by_first_energy (b:OrthonormalBasis (Fin 3) ℝ X):
    ∃C:ℝ,0≤C ∧ ∀(S:Piv→L[ℝ]Piv) (ε:ℝ),0≤ε→
      (∀u i (z:H^{((1:ℕ):ℝ)}(X)),physical 1 z=embed (coordinate i u)→
        ‖coordinate i u-coordinate i (S u)‖≤ε*‖z‖)→
      ∀(u:Piv) (f:X→Val),ContDiff ℝ 1 f→⇑u=ᵐ[volX] f→
        (∀q≤1,∀a:Fin q→Fin 3,MemLp (fun x=>frameJet b f x a) 2 volX)→
        ‖u-S u‖^2≤ε^2*C*(∑α:FrameIndex 3 1,∫x,‖frameJet b f x α.2‖^2 ∂volX) := by
  obtain ⟨C,c0,lift⟩:=native_energy_cap_of_physical_jets (ι:=ι) b 1
  refine ⟨C,c0,fun S ε e0 approx u f sf rf jets=>?_⟩
  obtain ⟨h,r,bound⟩:=lift u f sf rf jets
  calc
    ‖u-S u‖^2 = ∑i,‖coordinate i u-coordinate i (S u)‖^2:=by rw [coordinate_norm_sq];simp only [map_sub]
    _ ≤ ∑i,ε^2*‖h i‖^2:=sum_le_sum fun i _=>by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (approx u i (h i) (r i)) 2
    _ = ε^2*∑i,‖h i‖^2:=by rw [mul_sum]
    _ ≤ _:= (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm
theorem frameEnergy_nonneg (b:Fin 3→X) (f:X→Val) (k:ℕ):0≤frameEnergy b f k:=
  sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _

/-- Each particular ordered derivative in the frame is a nonnegative summand
of the same physical energy. No regularity or compact support is assumed here. -/
theorem frame_word_energy_le (b:Fin 3→X) (f:X→Val) {q k:ℕ} (qk:q≤k) (a:Fin q→Fin 3):
    (∫x,‖frameJet b f x a‖^2 ∂volX)≤frameEnergy b f k:=by
  let r:FrameIndex 3 k:=⟨⟨q,Nat.lt_succ_of_le qk⟩,a⟩
  apply single_le_sum (s:=univ) (f:=fun α:FrameIndex 3 k=>∫x,‖frameJet b f x α.2‖^2 ∂volX)
    (fun α _=>integral_nonneg fun _=>sq_nonneg _) (mem_univ r)

/-- An H² bound on the state controls the H¹ physical graphs of the state
and each of its three actual derivatives, uniformly on the spatial slice. -/
theorem lower_first_graph_energies (b:Fin 3→X) (k:ℕ) (hk:2≤k) (f:X→Val) (sf:ContDiff ℝ 2 f) :
    let C:ℝ:=Fintype.card (FrameIndex 3 1)
    frameEnergy b f 1≤C*frameEnergy b f k ∧
      ∀d:Fin 3,frameEnergy b (fun x=>fderiv ℝ f x (b d)) 1≤C*frameEnergy b f k := by
  classical
  have q1(α:FrameIndex 3 1):α.1.val≤1:=Nat.le_of_lt_succ α.1.isLt
  have agg (g:X→Val) (small:∀α:FrameIndex 3 1,(∫x,‖frameJet b g x α.2‖^2 ∂volX)≤frameEnergy b f k):
      frameEnergy b g 1≤(Fintype.card (FrameIndex 3 1):ℝ)*frameEnergy b f k:=by
    simpa only [frameEnergy,sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>small i)
  refine ⟨agg f (fun α=>frame_word_energy_le b f (by have:=q1 α;omega) α.2),fun d=>agg _ (fun α=>?_)⟩
  have q:α.1.val+1≤2:=by have:=q1 α;omega
  have sj:ContDiff ℝ (α.1.val+1:ℕ) f:=sf.of_le (by exact_mod_cast q)
  have e:(fun x=>frameJet b (fun y=>fderiv ℝ f y (b d)) x α.2)=
      (fun x=>frameJet b f x (Fin.snoc α.2 d)):=funext (fun x=>differentiated_frameJet b d _ f sj x α.2)
  simp_rw [show ∀x,frameJet b (fun y=>fderiv ℝ f y (b d)) x α.2=
      frameJet b f x (Fin.snoc α.2 d) from congrFun e]
  exact frame_word_energy_le b f (q.trans hk) _

/-- The physical values *and each genuine gradient* of a smoothed state differ
by O(ε) in L², from the same input Sobolev energy. In particular, no norm of
the regularizer acting into a high auxiliary space is needed in a Cauchy
estimate for two different smoothing parameters. -/
theorem first_jet_smoothing_defect (b:OrthonormalBasis (Fin 3) ℝ X):
    ∃C:ℝ,0≤C ∧ ∀k:ℕ,2≤k→∀(S:Piv→L[ℝ]Piv) (ε:ℝ),0≤ε→
    (∀z,‖S z‖≤‖z‖)→
    (∀(u v:Piv) (i:ι) (e:X) (w:H^{((1:ℕ):ℝ)}(X)),physical 1 w=embed (coordinate i u)→
      ∂_{e} (embed (coordinate i u):𝓢'(X,ℂ))=(embed (coordinate i v):𝓢'(X,ℂ))→
      ∂_{e} (embed (coordinate i (S u)):𝓢'(X,ℂ))=(embed (coordinate i (S v)):𝓢'(X,ℂ)))→
    (∀u i (w:H^{((1:ℕ):ℝ)}(X)),physical 1 w=embed (coordinate i u)→
      ‖coordinate i u-coordinate i (S u)‖≤ε*‖w‖)→
    ∀(u:Piv) (f g:X→Val),ContDiff ℝ 2 f→ContDiff ℝ 1 g→⇑u=ᵐ[volX] f→⇑(S u)=ᵐ[volX] g→
      (∀j≤2,∀a:Fin j→Fin 3,MemLp (fun x=>frameJet b f x a) 2 volX)→
      (∀j≤1,∀a:Fin j→Fin 3,MemLp (fun x=>frameJet b g x a) 2 volX)→
      ‖u-S u‖^2≤ε^2*C*frameEnergy b f k ∧
      ∃v:Fin 3→Piv,∀d,⇑(v d)=ᵐ[volX] (fun x=>fderiv ℝ f x (b d)) ∧
        ⇑(S (v d))=ᵐ[volX] (fun x=>fderiv ℝ g x (b d)) ∧ ‖v d-S (v d)‖^2≤ε^2*C*frameEnergy b f k := by
  classical
  obtain ⟨C,c0,defect⟩:=smoothing_defect_by_first_energy (ι:=ι) b
  let n:ℝ:=Fintype.card (FrameIndex 3 1)
  have n0:0≤n:=Nat.cast_nonneg _
  refine ⟨C*n,mul_nonneg c0 n0,fun k hk S ε e0 con comm approx u f g sf sg rep rep' mf mg=>?_⟩
  have low:=lower_first_graph_energies b k hk f sf
  let dF:=fun (i:Fin 3) x=>fderiv ℝ f x (b i)
  have sf':ContDiff ℝ 1 f:=sf.of_le (by norm_num)
  have sub:∀j≤1,∀a:Fin j→Fin 3,MemLp (fun x=>frameJet b f x a) 2 volX:=fun j hj=>mf j (by omega)
  have c:=regularized_ordered_jets_contract b 1 S con comm u f g sf' sg rep rep' sub mg
  have dm (d:Fin 3):MemLp (dF d) 2 volX:=by
    simpa only [dF,frameJet,iteratedFDeriv_one_apply] using mf 1 (by decide) (fun _:Fin 1=>d)
  let v:=fun d=>(dm d).toLp (dF d)
  have vr(d:Fin 3):⇑(v d)=ᵐ[volX] dF d:=(dm d).coeFn_toLp
  have move (x y:ℝ) (h:x≤ε^2*C*y) (m:y≤n*frameEnergy b f k):x≤ε^2*(C*n)*frameEnergy b f k:=by
    calc x≤ε^2*C*y:=h
         _ ≤ ε^2*C*(n*frameEnergy b f k):=mul_le_mul_of_nonneg_left m (mul_nonneg (sq_nonneg _) c0)
         _ = _:=by ring
  refine ⟨move _ _ (defect S ε e0 approx u f sf' rep sub) low.1,v,fun d=>⟨vr d,?_,?_⟩⟩
  · have h:⇑(v d)=ᵐ[volX] fun x=>frameJet b f x (fun _:Fin 1=>d):=by
      simpa only [dF,frameJet,iteratedFDeriv_one_apply] using vr d
    simpa only [frameJet,iteratedFDeriv_one_apply] using (c 1 le_rfl (fun _:Fin 1=>d) (v d) h).1
  · have sd:ContDiff ℝ 1 (dF d):=((contDiff_succ_iff_fderiv.mp sf).2.2).clm_apply contDiff_const
    have jm(q:ℕ)(hq:q≤1)(a:Fin q→Fin 3):MemLp (fun x=>frameJet b (dF d) x a) 2 volX:=by
      have p:q+1≤2:=by omega
      have sj:ContDiff ℝ (q+1:ℕ) f:=sf.of_le (by exact_mod_cast p)
      have eq:(fun x=>frameJet b (dF d) x a)=(fun x=>frameJet b f x (Fin.snoc a d)):=funext fun x=>
        differentiated_frameJet b d _ f sj x a
      rw [eq];exact mf _ p _
    exact move _ _ (defect S ε e0 approx (v d) (dF d) sd (vr d) jm) (low.2 d)
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
