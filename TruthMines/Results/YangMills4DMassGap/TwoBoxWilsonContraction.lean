/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoBoxThermalContraction
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Transfer
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Top
import Mathlib.Tactic

/-! # Actual periodic Wilson boxes along the two-box doubling path

Spatial steps use the periodic Wilson partition function's exact
axis-doubling inequality and hypercubic permutation invariance.
The last temporal step uses the same native transfer spectrum on
the enlarged spatial box. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

def wilsonTop (N:ℕ)(S:Fin 3→ℕ)[∀ j,NeZero (S j)] {β:ℝ}(hβ:0≤β) :
    (transfer N S hβ).Index:=(transfer N S hβ).exists_top.choose

theorem wilsonTop_pos (N:ℕ)(S:Fin 3→ℕ)[∀ j,NeZero (S j)] {β:ℝ}(hβ:0≤β):
    0<(transfer N S hβ).value (wilsonTop N S hβ):=(transfer N S hβ).exists_top.choose_spec.1

theorem wilsonTop_max (N:ℕ)(S:Fin 3→ℕ)[∀ j,NeZero (S j)] {β:ℝ}(hβ:0≤β):
    ∀ j,(transfer N S hβ).value j≤(transfer N S hβ).value (wilsonTop N S hβ):=
  (transfer N S hβ).exists_top.choose_spec.2

def wilsonExcitedTail (N:ℕ)(S:Fin 3→ℕ)[∀ j,NeZero (S j)] {β:ℝ}(hβ:0≤β)(p:ℕ):ℝ:=
  (transfer N S hβ).excess p (wilsonTop N S hβ)

theorem wilsonExcitedTail_congr (N:ℕ){S S':Fin 3→ℕ}
    [∀ j,NeZero (S j)] [∀ j,NeZero (S' j)] {β:ℝ}(hβ:0≤β)(p:ℕ)(h:S=S'):
    wilsonExcitedTail N S hβ p=wilsonExcitedTail N S' hβ p:=by
  subst S'
  rfl

theorem wilsonExcitedTail_nonneg (N:ℕ)(S:Fin 3→ℕ)[∀ j,NeZero (S j)] {β:ℝ}(hβ:0≤β)
    {p:ℕ}(hp:0<p):0≤wilsonExcitedTail N S hβ p:=
  (transfer N S hβ).excess_nonneg (wilsonTop_pos N S hβ) hp

theorem wilsonExcitedTail_temporal (N:ℕ)(S:Fin 3→ℕ)[∀ j,NeZero (S j)] {β:ℝ}(hβ:0≤β)
    {p:ℕ}(hp:0<p):wilsonExcitedTail N S hβ (2*p)≤(wilsonExcitedTail N S hβ p)^2:=
  thermal_excess_double_le_sq _ (wilsonTop_pos N S hβ) hp

def twoBoxStage (p k:ℕ):Fin 3→ℕ:=fun j=>if j.val<k then 4*p else 2*p

instance twoBoxStage_neZero (p k:ℕ)[NeZero p](j:Fin 3):NeZero (twoBoxStage p k j):=by
  unfold twoBoxStage;split <;> infer_instance

instance twoBoxStage_cons_neZero (p k t:ℕ)[NeZero p][NeZero t] :
    ∀ j:Fin 4,NeZero ((Fin.cons t (twoBoxStage p k):Fin 4→ℕ) j):=by
  intro j
  refine Fin.cases ?_ (fun i=>?_) j
  · change NeZero t;infer_instance
  · change NeZero (twoBoxStage p k i);infer_instance

theorem twoBoxStage_zero (p:ℕ):twoBoxStage p 0=fun _=>2*p:=by funext j;simp [twoBoxStage]

theorem twoBoxStage_three (p:ℕ):twoBoxStage p 3=twoBoxStage (2*p) 0:=by
  funext j
  simp [twoBoxStage,j.isLt]
  omega

theorem twoBoxStage_update (p:ℕ)(k:Fin 3):
    twoBoxStage p (k.val+1)=Function.update (twoBoxStage p k.val) k (4*p):=by
  funext j
  by_cases h:j=k
  · subst j;simp [twoBoxStage]
  · have ht:j.val≠k.val:=fun e=>h (Fin.ext e)
    rw [Function.update_of_ne h]
    simp only [twoBoxStage]
    have he:j.val<k.val+1 ↔ j.val<k.val:=by omega
    simp only [he]

theorem twoBoxStage_same (p:ℕ)(k:Fin 3):twoBoxStage p k.val k=2*p:=by
  simp [twoBoxStage]

private theorem stage_cons_update (p t:ℕ)(k:Fin 3)(b:ℕ):
    (Fin.cons t (Function.update (twoBoxStage p k.val) k b):Fin 4→ℕ)=
      Function.update (Fin.cons t (twoBoxStage p k.val):Fin 4→ℕ) k.succ b:=by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
  · by_cases hi:i=k
    · subst i;simp
    · have h:i.succ≠k.succ:=fun eq=>hi (Fin.succ_injective _ eq)
      simp [Function.update_of_ne hi,Function.update_of_ne h]

private theorem stage_swap (p:ℕ)(k:Fin 3):
    Fin.cons (2*p) (twoBoxStage p (k.val+1)) =
      Fin.cons (4*p) (twoBoxStage p k.val) ∘ Equiv.swap 0 k.succ:=by
  funext j
  rw [twoBoxStage_update]
  refine Fin.cases ?_ (fun i=>?_) j
  · simp [Function.comp_apply,Equiv.swap_apply_left,twoBoxStage_same]
  · by_cases h:i=k
    · subst i;simp [Function.comp_apply,Equiv.swap_apply_right]
    · have hs:i.succ≠k.succ:=fun e=>h (Fin.succ_injective _ e)
      simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hs,
        Function.update_of_ne h]

theorem wilsonExcitedTail_stage (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β)(k:Fin 3)
    (hy:wilsonExcitedTail N (twoBoxStage p k.val) hβ p∈Icc (0:ℝ) (1/10)):
    wilsonExcitedTail N (twoBoxStage p (k.val+1)) hβ p≤
      twoBoxRoot (wilsonExcitedTail N (twoBoxStage p k.val) hβ p):=by
  have hp:0<p:=NeZero.pos p
  let L:Fin 4→ℕ:=Fin.cons p (twoBoxStage p k.val)
  let : ∀ j,NeZero (L j) := twoBoxStage_cons_neZero p k.val p
  have hl:L k.succ=2*p:=twoBoxStage_same p k
  have hZ0:=partitionFunction_update_two_mul_le_sq N L k.succ (2*p) hβ
  have hself:Function.update L k.succ (2*p)=L:=by rw [←hl,Function.update_eq_self]
  have hbig:Function.update L k.succ (2*(2*p))=Fin.cons p (twoBoxStage p (k.val+1)):=by
    rw [twoBoxStage_update,stage_cons_update]
    congr 1;omega
  rw [partitionFunction_congr hself β,partitionFunction_congr hbig β] at hZ0
  have hZ:(transfer N (twoBoxStage p (k.val+1)) hβ).Z p≤
      ((transfer N (twoBoxStage p k.val) hβ).Z p)^2:=by
    rw [Z_eq,Z_eq]
    exact hZ0
  have hZeq:(transfer N (twoBoxStage p (k.val+1)) hβ).Z (2*p)=
      (transfer N (twoBoxStage p k.val) hβ).Z (4*p):=by
    let : ∀ i:Fin 4,NeZero (((Fin.cons (4*p) (twoBoxStage p k.val):Fin 4→ℕ) ∘ Equiv.swap 0 k.succ) i) :=
      fun i=>twoBoxStage_cons_neZero p k.val (4*p) (Equiv.swap 0 k.succ i)
    rw [Z_eq,Z_eq,partitionFunction_congr (stage_swap p k) β,partitionFunction_comp_perm]
  exact thermal_spatial_excess_step _ _ (wilsonTop_pos N _ hβ) (wilsonTop_pos N _ hβ)
    (wilsonTop_max N _ hβ) hp hZ hZeq hy

def wilsonTwoBoxTail (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β):ℝ:=
  wilsonExcitedTail N (twoBoxStage p 0) hβ p

def wilsonTwoBoxAlpha (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β):ℝ:=
  thermalBoxAlpha (transfer N (twoBoxStage p 0) hβ) p

theorem wilsonTwoBoxAlpha_partition (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β):
    wilsonTwoBoxAlpha N p hβ=Real.log (
      partitionFunction N (Fin.cons p (twoBoxStage p 0)) β^2/
      partitionFunction N (Fin.cons (2*p) (twoBoxStage p 0)) β):=by
  simp only [wilsonTwoBoxAlpha,thermalBoxAlpha,Z_eq]

theorem wilsonTwoBoxTail_nonneg (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β):
    0≤wilsonTwoBoxTail N p hβ:=wilsonExcitedTail_nonneg N _ hβ (NeZero.pos p)

theorem wilsonTwoBoxAlpha_nonneg (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β):
    0≤wilsonTwoBoxAlpha N p hβ:=thermalBoxAlpha_nonneg _ (NeZero.pos p)

theorem wilsonTwoBoxAlpha_le (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β):
    wilsonTwoBoxAlpha N p hβ≤2*wilsonTwoBoxTail N p hβ:=
  thermal_alpha_le_two_tail _ (wilsonTop_pos N _ hβ) (NeZero.pos p)

theorem wilsonTwoBoxTail_seed (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β)
    (h:wilsonTwoBoxAlpha N p hβ≤(23/1000:ℝ)):
    wilsonTwoBoxTail N p hβ≤(11635/1000000:ℝ):=
  thermal_seed_excess_le _ (wilsonTop_pos N _ hβ) (wilsonTop_max N _ hβ) (NeZero.pos p) h

theorem wilsonTwoBoxTail_step (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β)
    (hy:wilsonTwoBoxTail N p hβ∈Icc (0:ℝ) (12/1000)):
    wilsonTwoBoxTail N (2*p) hβ≤twoBoxG (wilsonTwoBoxTail N p hβ):=by
  obtain ⟨h0,h1,h2⟩:=twoBoxRoot_three_domain hy
  let y:=wilsonTwoBoxTail N p hβ
  have hp:=NeZero.pos p
  have A:wilsonExcitedTail N (twoBoxStage p 1) hβ p≤twoBoxRoot y:=
    wilsonExcitedTail_stage N p hβ (0:Fin 3) h0
  have a0:=wilsonExcitedTail_nonneg N (twoBoxStage p 1) hβ hp
  have a1:wilsonExcitedTail N (twoBoxStage p 1) hβ p∈Icc (0:ℝ) (1/10):=
    ⟨a0,A.trans h1.2⟩
  have B0:wilsonExcitedTail N (twoBoxStage p 2) hβ p≤
      twoBoxRoot (wilsonExcitedTail N (twoBoxStage p 1) hβ p):=
    wilsonExcitedTail_stage N p hβ (1:Fin 3) a1
  have B:=B0.trans (twoBoxRoot_strictMono.monotoneOn a1 h1 A)
  have b0:=wilsonExcitedTail_nonneg N (twoBoxStage p 2) hβ hp
  have b1:wilsonExcitedTail N (twoBoxStage p 2) hβ p∈Icc (0:ℝ) (1/10):=
    ⟨b0,B.trans h2.2⟩
  have C0:wilsonExcitedTail N (twoBoxStage p 3) hβ p≤
      twoBoxRoot (wilsonExcitedTail N (twoBoxStage p 2) hβ p):=
    wilsonExcitedTail_stage N p hβ (2:Fin 3) b1
  have C:=C0.trans (twoBoxRoot_strictMono.monotoneOn b1 h2 B)
  have c0:=wilsonExcitedTail_nonneg N (twoBoxStage p 3) hβ hp
  have H:=wilsonExcitedTail_temporal N (twoBoxStage p 3) hβ hp
  have HH:=H.trans (pow_le_pow_left₀ c0 C 2)
  rw [wilsonExcitedTail_congr N hβ (2*p) (twoBoxStage_three p)] at HH
  exact HH

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end
