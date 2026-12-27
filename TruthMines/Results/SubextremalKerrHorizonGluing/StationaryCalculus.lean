module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineRadiusVariation

/-! Calculus of first-order stationary families on an open part of a null cylinder. -/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

structure ZeroVariation (U : Set Vec4) (n : ℕ) (F : Family) : Prop where
  smooth : ∀ z∈U,AtSmooth (n+1:ℕ) F z
  zero : ∀ z∈U,variation F z=0

namespace ZeroVariation

variable {U V : Set Vec4} {n m : ℕ} {F G : Family}

lemma low (h : ZeroVariation U n F) (hm : m≤n) : ZeroVariation U m F :=
  ⟨fun z hz=>(h.smooth z hz).lower (by exact_mod_cast Nat.succ_le_succ hm),h.zero⟩

lemma restrict (h : ZeroVariation U n F) (hV : V⊆U) : ZeroVariation V n F :=
  ⟨fun z hz=>h.smooth z (hV hz),fun z hz=>h.zero z (hV hz)⟩

lemma const (a : ℝ) : ZeroVariation U n (fun _ _=>a) :=
  ⟨fun _ _=>AtSmooth.const a,fun _ _=>variation_const a⟩

lemma static {f : Vec4→ℝ} (h : ∀ z∈U,ContDiffAt ℝ (n+1:ℕ) f z) :
    ZeroVariation U n (fun _=>f) := by
  have hs (z : Vec4) (hz : z∈U) : AtSmooth (n+1:ℕ) (fun _=>f) z :=
    (h z hz).comp (0,z) contDiff_snd.contDiffAt
  exact ⟨hs,fun z hz=>variation_fixed ((hs z hz).lower (by norm_num)) _ (Eventually.of_forall fun _=>rfl)⟩

lemma plus (h : ZeroVariation U n F) (k : ZeroVariation U n G) :
    ZeroVariation U n (fun x z=>F x z+G x z) :=
  ⟨fun z hz=>(h.smooth z hz).plus (k.smooth z hz),fun z hz=>by
    rw [variation_plus ((h.smooth z hz).lower (by norm_num)) ((k.smooth z hz).lower (by norm_num)),
      h.zero z hz,k.zero z hz,zero_add]⟩

lemma minus (h : ZeroVariation U n F) (k : ZeroVariation U n G) :
    ZeroVariation U n (fun x z=>F x z-G x z) :=
  ⟨fun z hz=>(h.smooth z hz).minus (k.smooth z hz),fun z hz=>by
    rw [variation_minus ((h.smooth z hz).lower (by norm_num)) ((k.smooth z hz).lower (by norm_num)),
      h.zero z hz,k.zero z hz,sub_self]⟩

lemma times (h : ZeroVariation U n F) (k : ZeroVariation U n G) :
    ZeroVariation U n (fun x z=>F x z*G x z) :=
  ⟨fun z hz=>(h.smooth z hz).times (k.smooth z hz),fun z hz=>by
    rw [variation_times ((h.smooth z hz).lower (by norm_num)) ((k.smooth z hz).lower (by norm_num)),
      h.zero z hz,k.zero z hz,zero_mul,mul_zero,zero_add]⟩

lemma scale (h : ZeroVariation U n F) (a : ℝ) : ZeroVariation U n (fun x z=>a*F x z) := (const a).times h

lemma neg (h : ZeroVariation U n F) : ZeroVariation U n (fun x z=>-F x z) := by
  simpa only [neg_one_mul] using h.scale (-1)

lemma quotient (h : ZeroVariation U n F) (k : ZeroVariation U n G) (hn : ∀ z∈U,G 0 z≠0) :
    ZeroVariation U n (fun x z=>F x z/G x z) :=
  ⟨fun z hz=>(h.smooth z hz).quotient (k.smooth z hz) (hn z hz),fun z hz=>by
    rw [variation_quotient ((h.smooth z hz).lower (by norm_num)) ((k.smooth z hz).lower (by norm_num)) (hn z hz),
      h.zero z hz,k.zero z hz,zero_mul,mul_zero,sub_self,zero_div]⟩

lemma inverse (k : ZeroVariation U n G) (hn : ∀ z∈U,G 0 z≠0) :
    ZeroVariation U n (fun x z=>(G x z)⁻¹) := by
  simpa [one_div] using (const 1).quotient k hn

lemma pow (h : ZeroVariation U n F) (d : ℕ) : ZeroVariation U n (fun x z=>F x z^d) := by
  induction d with
  | zero => simpa using (const (U:=U) (n:=n) 1)
  | succ d ih => simpa [pow_succ] using ih.times h

lemma exp (h : ZeroVariation U n F) :
    ZeroVariation U n (fun x z=>Real.exp (F x z)) := by
  have hs (z : Vec4) (hz : z∈U) : AtSmooth (n+1:ℕ) (fun x p=>Real.exp (F x p)) z :=
    (h.smooth z hz).exp
  refine ⟨hs,fun z hz=>?_⟩
  have he := (variation_spec ((h.smooth z hz).lower (by norm_num : (1:WithTop ℕ∞)≤(n+1:ℕ))).pointDiff).exp
  have h0 := (variation_spec ((hs z hz).lower (by norm_num : (1:WithTop ℕ∞)≤(n+1:ℕ))).pointDiff).unique he
  simpa [h.zero z hz] using h0

lemma pd_closed (ho : IsOpen U) (h : ZeroVariation U (n+1) F) (i : Fin 4) :
    ZeroVariation U n (pd i F) := by
  refine ⟨fun z hz=>(h.smooth z hz).partialDeriv (m:=n+1) i,fun z hz=>?_⟩
  have he : variation F=ᶠ[𝓝 z] fun _=>0 := by filter_upwards [ho.mem_nhds hz] with w hw using h.zero w hw
  rw [variation_partial i ((h.smooth z hz).lower (by exact_mod_cast (by omega : 2≤n+1+1))),pderiv4_eq_of_eventuallyEq he,
    pderiv4_const]

lemma project (h : ZeroVariation U n F) (hm : MapsTo projH4 U U) :
    ZeroVariation U n (fun t z=>F t (projH4 z)) := by
  have hs (z : Vec4) (hz : z∈U) : AtSmooth (n+1:ℕ) (fun x z=>F x (projH4 z)) z :=
    (h.smooth (projH4 z) (hm hz)).comp (0,z) (contDiffAt_fst.prodMk (contDiff_projH4.comp contDiff_snd).contDiffAt)
  refine ⟨hs,fun z hz=>?_⟩
  exact ((variation_spec ((hs z hz).lower (by norm_num : (1:WithTop ℕ∞)≤(n+1:ℕ))).pointDiff).unique
    (variation_spec ((h.smooth (projH4 z) (hm hz)).lower (by norm_num : (1:WithTop ℕ∞)≤(n+1:ℕ))).pointDiff)).trans
    (h.zero _ (hm hz))

lemma sum {ι : Type} (T : Finset ι) {F : ι→Family} (h : ∀ i∈T,ZeroVariation U n (F i)) :
    ZeroVariation U n (fun x z=>∑ i∈T,F i x z) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (const (U:=U) (n:=n) 0)
  | @insert i T hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih fun j hj=>h j (mem_insert_of_mem hj))

lemma prod {ι : Type} (T : Finset ι) {F : ι→Family} (h : ∀ i∈T,ZeroVariation U n (F i)) :
    ZeroVariation U n (fun x z=>∏ i∈T,F i x z) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (const (U:=U) (n:=n) 1)
  | @insert i T hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).times (ih fun j hj=>h j (mem_insert_of_mem hj))

variable {g : ℝ→Sym2Field4}

lemma determinant (hg : ∀ i j,ZeroVariation U n (fun t z=>g t z i j)) :
    ZeroVariation U n (fun t z=>(g t z).det) := by
  have he : (fun t z=>(g t z).det)=fun t z=>∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ:ℝ)*(g t z (σ 0) 0*g t z (σ 1) 1*g t z (σ 2) 2*g t z (σ 3) 3) := by
    funext t z
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _=>?_
    simp [Fin.prod_univ_four,Int.cast_smul_eq_zsmul,zsmul_eq_mul]
  rw [he]
  exact sum Finset.univ fun σ _=>((((hg (σ 0) 0).times (hg (σ 1) 1)).times (hg (σ 2) 2)).times
    (hg (σ 3) 3)).scale _

lemma invMatrix (hg : ∀ i j,ZeroVariation U n (fun t z=>g t z i j))
    (hdet : ∀ z∈U,(g 0 z).det≠0) (i j : Fin 4) :
    ZeroVariation U n (fun t z=>(g t z)⁻¹ i j) := by
  have he : (fun t z=>(g t z)⁻¹ i j)=fun t z=>((g t z).det)⁻¹*((g t z).updateRow j (Pi.single i 1)).det := by
    funext t z; simp [Matrix.inv_def,Matrix.adjugate_apply]
  rw [he]
  apply (determinant hg |>.inverse hdet).times
  apply determinant
  intro r s
  by_cases hr : r=j
  · subst r; simpa only [Matrix.updateRow_self] using (const (U:=U) (n:=n) ((Pi.single i (1:ℝ) : Fin 4→ℝ) s))
  · simpa only [Matrix.updateRow_ne hr] using hg r s

lemma christoffel (ho : IsOpen U) (hg : ∀ i j,ZeroVariation U (n+1) (fun t z=>g t z i j))
    (hdet : ∀ z∈U,(g 0 z).det≠0) (σ μ ν : Fin 4) :
    ZeroVariation U n (fun t z=>christoffel4 (g t) z σ μ ν) := by
  unfold christoffel4
  apply scale _ (1/2)
  apply sum Finset.univ
  intro ρ hρ
  exact (invMatrix (fun i j=>(hg i j).low (by omega)) hdet σ ρ).times
    ((((hg ν ρ).pd_closed ho μ).plus ((hg μ ρ).pd_closed ho ν)).minus ((hg μ ν).pd_closed ho ρ))

lemma ricci (ho : IsOpen U) (hg : ∀ i j,ZeroVariation U (n+2) (fun t z=>g t z i j))
    (hdet : ∀ z∈U,(g 0 z).det≠0) (μ ν : Fin 4) :
    ZeroVariation U n (fun t z=>ricci4 (g t) z μ ν) := by
  have hC (σ μ ν : Fin 4) : ZeroVariation U (n+1) (fun t z=>christoffel4 (g t) z σ μ ν) :=
    christoffel ho hg hdet σ μ ν
  have hC' (σ μ ν : Fin 4) : ZeroVariation U n (fun t z=>christoffel4 (g t) z σ μ ν) :=
    (hC σ μ ν).low (by omega)
  unfold ricci4 riemann4
  apply sum Finset.univ
  intro σ hσ
  exact (((hC σ ν μ).pd_closed ho σ).minus ((hC σ σ μ).pd_closed ho ν)).plus
    (sum Finset.univ (fun lam _=>((hC' σ σ lam).times (hC' lam ν μ)).minus
      ((hC' σ ν lam).times (hC' lam σ μ))))

end ZeroVariation
end TruthMines.SubextremalKerrHorizonGluing.Pulse
