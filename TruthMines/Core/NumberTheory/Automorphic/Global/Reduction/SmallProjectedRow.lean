/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.RowModule
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.AdditivePigeonhole
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.ProjectionNormalization

/-! # Uniform shortening of a small projected adelic row -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Set Filter Topology
open scoped Classical RestrictedProduct
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem exists_maxRowIdele_snoc {x : Fin (n+1)→Adele K} {t : Idele K}
    (ht : IsMaxRowIdele x t) (w : Adele K) :
    ∃ u : Idele K, IsMaxRowIdele (Fin.snoc x w) u := by
  apply exists_maxRowIdele
  · intro v
    obtain ⟨i,hi⟩ := (ht v).2
    exact ⟨i.castSucc,by
      rw [Fin.snoc_castSucc]
      exact norm_pos_iff.mp (hi.symm ▸ norm_pos_iff.mpr (t v).ne_zero)⟩
  · filter_upwards [t.eventually_norm_eq,w.eventually_norm_le] with v hv hw
    constructor
    · intro i
      induction i using Fin.lastCases
      · simpa using hw
      · simpa [hv] using (ht v).1 _
    · obtain ⟨i,hi⟩ := (ht v).2
      exact ⟨i.castSucc,by simpa [hv] using hi⟩

private theorem center_inv_eq (s : ℝ) :
    (moduleCenter K s)⁻¹=moduleCenter K (-s) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← moduleCenter_add,neg_add_cancel,moduleCenter_zero]

private theorem snoc_smul (a : Adele K) (x : Fin (n+1)→Adele K) (w : Adele K) :
    a • Fin.snoc x w=Fin.snoc (a • x) (a*w) := by
  funext i
  induction i using Fin.lastCases <;> simp [Pi.smul_apply,smul_eq_mul]

/-- Given any prescribed small positive row module, all sufficiently
small projected rows can be lifted to it by a bounded positive integer,
a nonzero principal scalar and a rational adjustment in the final
coordinate. The compact normalizer and additive quotient recurrence
are independent of the input row and the extra coordinate. -/
theorem exists_shortened_projectedRow (ε : ℝ) (hε : 0<ε) :
    ∃ c : ℝ,0<c ∧ ∀ (x : Fin (n+1)→Adele K) (t : Idele K) (w : Adele K),
      IsMaxRowIdele x t → rowModule x≤c →
      ∃ (m : ℕ) (a : Kˣ) (b : K),0<m ∧
        rowModule (Fin.snoc (((m:Adele K)*Idele.toAdele (Idele.diag a)) • x)
          ((m:Adele K)*Idele.toAdele (Idele.diag a)*w+algebraMap K (Adele K) b))≤ε := by
  obtain ⟨C,hC,hrep⟩ := exists_compact_moduleRepresentatives K
  let W : Set (Adele K) := {z | z.height≤1}
  have hW : IsCompact W := Adele.isCompact_height_le 1
  let V : Set (Fin (n+1)→Adele K) := univ.pi fun _=>W
  have hV : IsCompact V := isCompact_univ_pi fun _=>hW
  let E := (fun p : Idele K×(Fin (n+1)→Adele K)=>Idele.toAdele p.1 • p.2) '' (C×ˢV)
  have hE : IsCompact E := (hC.prod hV).image
    ((Idele.continuous_toAdele.comp continuous_fst).smul continuous_snd)
  let L := (fun p : Adele K×(Fin (n+1)→Adele K)=>p.1 • p.2) '' (W×ˢE)
  have hL : IsCompact L := (hW.prod hE).image (continuous_fst.smul continuous_snd)
  obtain ⟨U,hU,hU0⟩ := exists_compact_mem_nhds (0:Adele K)
  let F := (fun p : (Fin (n+1)→Adele K)×Adele K=> (Fin.snoc p.1 p.2 : Fin (n+2)→Adele K)) '' (L×ˢU)
  have hF : IsCompact F := (hL.prod hU).image (by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases
    · simpa only [Fin.snoc_last] using (continuous_snd :
        Continuous (fun p : (Fin (n+1)→Adele K)×Adele K=>p.2))
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply _).comp continuous_fst)
  have hH : Continuous (fun x : Fin (n+2)→Adele K=>∏ i,(x i).height) :=
    continuous_finsetProd _ (fun i _=>Adele.continuous_height.comp (continuous_apply i))
  obtain ⟨B,hB⟩ := hF.bddAbove_image hH.continuousOn
  let D := max 1 B
  have hD : 0<D := zero_lt_one.trans_le (le_max_left _ _)
  let e := ε/D
  have he : 0<e := div_pos hε hD
  let z := moduleCenter K (Real.log e)
  let N := (fun y : Adele K=>Idele.toAdele z⁻¹*y) ⁻¹' U
  have hN : N∈𝓝 (0:Adele K) := by
    have hcont : Continuous (fun y : Adele K=>Idele.toAdele z⁻¹*y) :=
      continuous_const.mul continuous_id
    have hc : ContinuousAt (fun y : Adele K=>Idele.toAdele z⁻¹*y) (0:Adele K) :=
      hcont.continuousAt
    have hu0 : U∈𝓝 (Idele.toAdele z⁻¹*(0:Adele K)) := by simpa using hU0
    exact hc.preimage_mem_nhds hu0
  obtain ⟨M,hM,hrec⟩ := exists_small_principal_multiple N hN
  let c := e*Real.exp (-(Module.finrank ℚ K:ℝ)*M)
  have hc : 0<c := mul_pos he (Real.exp_pos _)
  refine ⟨c,hc,?_⟩
  intro x t w ht hx
  let s := Real.log (Idele.moduleCharacter t)
  obtain ⟨a,r,hr,ha⟩ := hrep t
  obtain ⟨m,hm,hmM,b,hb⟩ := hrec (Idele.toAdele (Idele.diag a)*w)
  let d := Idele.toAdele t⁻¹ • x
  have hd : d∈V := fun i _=>normalizedRow_height_le_one ht i
  have hE' : Idele.toAdele r • d∈E := ⟨(r,d),⟨hr,hd⟩,rfl⟩
  have hsm : s-Real.log e≤-(Module.finrank ℚ K:ℝ)*M := by
    have hs := Real.log_le_log (Idele.moduleCharacter_pos t)
      (show Idele.moduleCharacter t≤c from by simpa only [rowModule_eq_moduleCharacter ht] using hx)
    dsimp [c] at hs
    rw [Real.log_mul he.ne' (Real.exp_pos _).ne',Real.log_exp] at hs
    change Real.log (Idele.moduleCharacter t)-Real.log e≤_
    linarith
  let q := (m:Adele K)*Idele.toAdele (moduleCenter K (s-Real.log e))
  have hq : q∈W := small_moduleCenter_multiple_height_le_one m M hmM _ hsm
  have hL' : q • (Idele.toAdele r • d)∈L :=
    ⟨(q,Idele.toAdele r • d),⟨hq,hE'⟩,rfl⟩
  let y := ((m:Adele K)*Idele.toAdele (Idele.diag a)) • x
  let u := ((m:Adele K)*Idele.toAdele (Idele.diag a))*w+algebraMap K (Adele K) b
  have hu : Idele.toAdele z⁻¹*u∈U := by
    change (m:Adele K)*(Idele.toAdele (Idele.diag a)*w)+algebraMap K (Adele K) b∈N at hb
    change Idele.toAdele z⁻¹*u∈U
    unfold u
    rw [mul_assoc]
    exact hb
  have heq : Idele.toAdele z⁻¹ • y=q • (Idele.toAdele r • d) := by
    have ha' : Idele.diag a=moduleCenter K s*r*t⁻¹ := by
      change Idele.diag a*t=moduleCenter K s*r at ha
      rw [← ha,mul_inv_cancel_right]
    unfold y q d z
    rw [ha',center_inv_eq,show s-Real.log e=(-Real.log e)+s by ring,moduleCenter_add]
    simp only [map_mul,smul_smul]
    congr 1
    ac_rfl
  have hY : Idele.toAdele z⁻¹ • Fin.snoc y u∈F := by
    rw [snoc_smul,heq]
    exact ⟨(q • (Idele.toAdele r • d),Idele.toAdele z⁻¹*u),⟨hL',hu⟩,rfl⟩
  have hy : ∃ r : Idele K,IsMaxRowIdele y r := by
    let a' : Kˣ := Units.mk0 (m:K) (by exact_mod_cast Nat.ne_of_gt hm)*a
    have hsc : Idele.toAdele (Idele.diag a')=(m:Adele K)*Idele.toAdele (Idele.diag a) := by
      unfold a'
      rw [map_mul,map_mul]
      congr 1
      ext v
      change (algebraMap K v.Completion (m:K))=(m:v.Completion)
      simp
    exact ⟨Idele.diag a'*t,by simpa only [y,hsc] using ht.smul (Idele.diag a')⟩
  obtain ⟨r,hr'⟩ := hy
  obtain ⟨r',hr''⟩ := exists_maxRowIdele_snoc hr' u
  have hle := (rowModule_le_prod_height (hr''.smul z⁻¹)).trans (hB ⟨_,hY,rfl⟩)
  rw [rowModule_smul hr'',map_inv,show Idele.moduleCharacter z=e from
    (moduleCenter_module _).trans (Real.exp_log he)] at hle
  have hb' := (inv_mul_le_iff₀ he).mp (hle.trans (le_max_right 1 B))
  refine ⟨m,a,b,hm,?_⟩
  change rowModule (Fin.snoc y u)≤ε
  calc
    _ ≤ e*D := hb'
    _ = ε := div_mul_cancel₀ _ hD.ne'

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
