/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.PoissonCancellation
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.RootDecay
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.ScaleFourier

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Matrix Set MeasureTheory NumberField
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

def chamberDelta (s : Fin (r+1)→ℝ) : ℝ :=
  ∏ α : PositiveRoot r, Real.exp (rootExponent s α)

theorem chamberDelta_pos (s : Fin (r+1)→ℝ) : 0<chamberDelta s :=
  Finset.prod_pos fun _ _=>Real.exp_pos _

def rootScale (s : Fin (r+1)→ℝ) : PositiveRoot r→Idele K :=
  fun α=>moduleCenter K (-rootExponent s α)

theorem rootScale_module (s : Fin (r+1)→ℝ) :
    (∏ α,Idele.moduleCharacter (rootScale (K:=K) s α))⁻¹=chamberDelta s := by
  rw [←Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro α _
  rw [rootScale,moduleCenter_module,Real.exp_neg,inv_inv]

theorem rootScale_dual (s : Fin (r+1)→ℝ) (Y : PositiveRoot r→K) :
    coordinateScale (fun α=>(rootScale s α)⁻¹) (diagVec _ K Y)=scaledDualRoot s Y := by
  funext α
  change Idele.toAdele ((moduleCenter K (-rootExponent s α))⁻¹) * _ = _
  rw [moduleCenter_neg,inv_inv]
  rfl

theorem siegelDiagonal_inv_eq (s : Fin (r+1)→ℝ) :
    (siegelDiagonal s : AdelicGL (r+1) K)⁻¹ = siegelDiagonal (fun i=>-s i) := by
  unfold siegelDiagonal ideleDiag
  rw [←map_inv]
  congr 1
  funext i
  rw [Pi.inv_apply,←map_inv,←moduleCenter_neg]

/-- Actual diagonal conjugation on upper-unitriangular matrix entries. -/
theorem siegelDiagonal_conj_coords (s : Fin (r+1)→ℝ) (x : PositiveRoot r→Adele K) :
    (siegelDiagonal s : AdelicGL (r+1) K)⁻¹ *
      (grpOfCoords (Pattern.full (r+1)) x).val * siegelDiagonal s =
      (grpOfCoords (Pattern.full (r+1)) (coordinateScale (rootScale s) x)).val := by
  let b : Fin (r+1)→(Adele K)ˣ := fun i=>Idele.unitsEquiv (moduleCenter K (-s i))
  have h : (siegelDiagonal s : AdelicGL (r+1) K)⁻¹ = Gn.diag b := siegelDiagonal_inv_eq s
  have hi : (siegelDiagonal s : AdelicGL (r+1) K) = (Gn.diag b)⁻¹ := by rw [←h,inv_inv]
  rw [h,hi]
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [Gn.diag_conj]
  by_cases hij : i<j
  · rw [grpOfCoords_apply_of_lt (Pattern.full (r+1)) x hij,
      grpOfCoords_apply_of_lt (Pattern.full (r+1)) _ hij]
    change (b i/b j).val*x ⟨(i,j),hij⟩ = Idele.toAdele (moduleCenter K (-(s i-s j)))*_
    congr 1
    change (Idele.unitsEquiv (moduleCenter K (-s i)) /
      Idele.unitsEquiv (moduleCenter K (-s j))).val=_
    rw [←map_div,div_eq_mul_inv,←moduleCenter_neg,neg_neg,←moduleCenter_add]
    rw [show -s i+s j=-(s i-s j) by ring]
    rfl
  · rw [(grpOfCoords (Pattern.full (r+1)) x).property hij,
      (grpOfCoords (Pattern.full (r+1)) (coordinateScale (rootScale s) x)).property hij]
    by_cases h : i=j
    · subst j
      simp
    · rw [Matrix.one_apply_ne h,mul_zero]

def coordinateScaleHomeomorph (t : PositiveRoot r→Idele K) :
    (PositiveRoot r→Adele K) ≃ₜ (PositiveRoot r→Adele K) where
  toEquiv := ⟨coordinateScale t,coordinateScale (fun i=>(t i)⁻¹),coordinateScale_inv t,
    fun x=>by simpa using coordinateScale_inv (fun i=>(t i)⁻¹) x⟩
  continuous_toFun := continuous_coordinateScale t
  continuous_invFun := continuous_coordinateScale _

/-- The conjugation by the true diagonal, represented on the actual full
upper-unitriangular group. -/
def chamberConjugation (s : Fin (r+1)→ℝ) :
    (Pattern.full (r+1)).grp (Adele K) ≃ₜ (Pattern.full (r+1)).grp (Adele K) :=
  ((homeomorphCoords (Pattern.full (r+1)) K).trans
    (coordinateScaleHomeomorph (rootScale s))).trans
      (homeomorphCoords (Pattern.full (r+1)) K).symm

theorem chamberConjugation_val (s : Fin (r+1)→ℝ)
    (v : (Pattern.full (r+1)).grp (Adele K)) :
    (chamberConjugation s v).val =
      (siegelDiagonal s : AdelicGL (r+1) K)⁻¹*v.val*siegelDiagonal s := by
  obtain ⟨x,rfl⟩ := (equivCoords (Pattern.full (r+1)) (Adele K)).symm.surjective v
  change (grpOfCoords (Pattern.full (r+1)) (coordinateScale (rootScale s)
    ((equivCoords (Pattern.full (r+1)) (Adele K))
      ((equivCoords (Pattern.full (r+1)) (Adele K)).symm x)))).val=_
  rw [(equivCoords (Pattern.full (r+1)) (Adele K)).apply_symm_apply]
  exact (siegelDiagonal_conj_coords s x).symm

omit [NumberField K] in
theorem radical_crossesCut (k : Fin r) (Y : PositiveRoot r→K) :
    (∃ i : Index (maximalParabolicPattern (r+1) (k.val+1)),
      Y (radicalRootSubtype (maximalParabolicBlockFn (r+1) (k.val+1))
        (isProperParabolicBlockFn_maximal (by omega) (by omega)).1 i).val≠0) ↔
      CrossesCut k Y := by
  constructor
  · rintro ⟨i,hi⟩
    let q := (radicalRootSubtype (maximalParabolicBlockFn (r+1) (k.val+1))
      (isProperParabolicBlockFn_maximal (by omega) (by omega)).1 i).val
    have h := (maximalParabolicPattern_lt i.val.1 i.val.2).1 i.property
    refine ⟨q,?_,?_,hi⟩
    · change i.val.1.val ≤ k.val
      omega
    · change k.val+1 ≤ i.val.2.val
      exact h.2
  · rintro ⟨α,ha,hb,hne⟩
    have h₁ : α.val.1.val < k.val+1 := by
      change α.val.1.val≤k.val at ha
      omega
    have h₂ : k.val+1 ≤ α.val.2.val := hb
    exact ⟨⟨α.val,(maximalParabolicPattern_lt _ _).2 ⟨h₁,h₂⟩⟩,hne⟩

/-- The pointwise corrected unipotent kernel is exactly the true scaled
dual-root lattice series times the Borel modular Jacobian. -/
theorem correctedKernel_scaled_series
    {F : (Pattern.full (r+1)).grp (Adele K)→ℂ}
    (hF : Continuous F) (hs : HasCompactSupport F)
    (s : Fin (r+1)→ℝ) (k : Fin r)
    (hSB : (fun x=>F (chamberConjugation s (grpOfCoords (Pattern.full (r+1)) x)))∈
      SchwartzBruhat (PositiveRoot r) K) :
    let b := maximalParabolicBlockFn (r+1) (k.val+1)
    let hb := (isProperParabolicBlockFn_maximal (by omega) (by omega)).1
    let G : (Pattern.full (r+1)).grp (Adele K)→ℂ := F ∘ chamberConjugation s
    unipotentPeriod (Pattern.full (r+1)) G 1-radicalPeriodAverage b hb G 1 =
      (chamberDelta s:ℂ)*∑' Y : PositiveRoot r→K,
        if CrossesCut k Y then
          vecFourier (PositiveRoot r) K (fun x=>F (grpOfCoords (Pattern.full (r+1)) x))
            (scaledDualRoot s Y) else 0 := by
  intro b hb G
  have hG : Continuous G := hF.comp (chamberConjugation s).continuous
  have hGs : HasCompactSupport G := hs.comp_homeomorph (chamberConjugation s)
  have hf : Continuous (fun x=>F (grpOfCoords (Pattern.full (r+1)) x)) :=
    hF.comp (homeomorphCoords (Pattern.full (r+1)) K).symm.continuous
  have hSB' : (fun x=>G (grpOfCoords (Pattern.full (r+1)) x*1)) ∈
      SchwartzBruhat (PositiveRoot r) K := by simpa [G,Function.comp_def] using hSB
  rw [unipotentPeriod_sub_radicalAverage b hb hG hGs 1 hSB']
  rw [←tsum_mul_left]
  apply tsum_congr
  intro Y
  have hcond : (∃ i : Index (Pattern.ofLT b),Y (radicalRootSubtype b hb i).val≠0) ↔
      CrossesCut k Y := radical_crossesCut (K:=K) k Y
  have he : (fun x=>G (grpOfCoords (Pattern.full (r+1)) x*1)) =
      (fun x=>F (grpOfCoords (Pattern.full (r+1)) (coordinateScale (rootScale s) x))) := by
    funext x
    rw [mul_one]
    let e := homeomorphCoords (Pattern.full (r+1)) K
    change F (e.symm (coordinateScale (rootScale s) (e (e.symm x)))) =
      F (e.symm (coordinateScale (rootScale s) x))
    rw [e.apply_symm_apply]
  rw [he,vecFourier_coordinateScale hf,rootScale_module,rootScale_dual]
  by_cases h : CrossesCut k Y
  · simp only [ite_eq_left h,ite_eq_left (hcond.mpr h)]
  · simp only [ite_eq_right h,ite_eq_right (fun h' => h (hcond.mp h')),mul_zero]


/-- The whole modular Jacobian of the Borel is bounded by a fixed
power of the complete simple-root product, uniformly in a chamber. -/
theorem chamberDelta_le_beta {r : ℕ} (c : ℝ) (s : Fin (r+1)→ℝ)
    (hch : ∀ i j : Fin (r+1),i.val+1=j.val → c≤s i-s j) :
    chamberDelta s ≤
      Real.exp (2*((r+1:ℕ):ℝ)*max 0 (-c)) ^ (Fintype.card (PositiveRoot r)) *
        chamberBeta s ^ (Fintype.card (PositiveRoot r)) := by
  let A : ℝ := (r+1:ℕ)*max 0 (-c)
  have hrev : ∀ i j : Fin (r+1),i≤j → s j-s i ≤ A := by
    intro i j hij
    exact chamber_reverse_bound s c (max 0 (-c)) (le_max_left _ _) (le_max_right _ _) hch hij
  have hβ : chamberBeta s=Real.exp (s 0-s (Fin.last r)) := by
    rw [chamberBeta,←Real.exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib]
    have h₁ := Fin.sum_univ_castSucc s
    have h₂ := Fin.sum_univ_succ s
    linarith
  calc
    chamberDelta s ≤ ∏ _ : PositiveRoot r,Real.exp (2*A)*chamberBeta s := by
      unfold chamberDelta
      apply Finset.prod_le_prod₀ (fun _ _=>(Real.exp_pos _).le)
      intro α _
      rw [hβ,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [rootExponent]
      linarith [hrev 0 α.val.1 (Fin.zero_le _),hrev α.val.2 (Fin.last r) (Fin.le_last _)]
    _ = _ := by
      rw [Finset.prod_const,mul_pow,Finset.card_univ]
      unfold A
      congr 3
      ring

theorem correctedKernel_rapid_bound {r m : ℕ} (c C : ℝ) (hC : 0≤C)
    (S : Set ((PositiveRoot r→Adele K)→ℂ))
    (hS : ∀ f∈S,∀ z,(∏ α : PositiveRoot r,(z α).height^(r*m+3))*‖f z‖≤C) :
    ∃ E≥0,∀ (F : (Pattern.full (r+1)).grp (Adele K)→ℂ),
      Continuous F → HasCompactSupport F →
      vecFourier (PositiveRoot r) K (fun x=>F (grpOfCoords (Pattern.full (r+1)) x))∈S →
      ∀ s : Fin (r+1)→ℝ,
      (∀ i j : Fin (r+1),i.val+1=j.val → c≤s i-s j) →
      (fun x=>F (chamberConjugation s (grpOfCoords (Pattern.full (r+1)) x)))∈
        SchwartzBruhat (PositiveRoot r) K →
      ∀ k : Fin r, IsMaxGap s k →
      let b := maximalParabolicBlockFn (r+1) (k.val+1)
      let hb := (isProperParabolicBlockFn_maximal (by omega) (by omega)).1
      let G : (Pattern.full (r+1)).grp (Adele K)→ℂ := F ∘ chamberConjugation s
      ‖unipotentPeriod (Pattern.full (r+1)) G 1-radicalPeriodAverage b hb G 1‖
        ≤ chamberDelta s*E*(chamberBeta s^m)⁻¹ := by
  obtain ⟨E,hE,h⟩ := dualRoot_latticeSum_decay (r:=r) (m:=m) c C hC S hS
  refine ⟨E,hE,?_⟩
  intro F hF hs hmem s hch hSB k hk b hb G
  rw [correctedKernel_scaled_series hF hs s k hSB,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (chamberDelta_pos s)]
  have hdec := (h _ hmem s hch k hk).2
  exact (mul_le_mul_of_nonneg_left hdec (chamberDelta_pos s).le).trans_eq (by ring)


end TruthMines.Core.NumberTheory.Automorphic.Global
end
end
