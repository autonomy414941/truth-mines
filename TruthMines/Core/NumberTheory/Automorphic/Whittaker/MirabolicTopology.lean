module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry

/-!
# Topology of the actual mirabolic block decomposition

The row charts and block maps use the matrix entry topology already proved
for the existing local general linear groups.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix Topology

variable {F : Type*} [Field F] [TopologicalSpace F] {n : ℕ}

theorem isClosed_mirabolic [T2Space F] :
    IsClosed (mirabolicSubgroup (n + 1) F : Set (GeneralLinearGroup (Fin (n + 1)) F)) := by
  have he : (mirabolicSubgroup (n + 1) F : Set (GeneralLinearGroup (Fin (n + 1)) F)) =
      {g | lastMatrixRow g = lastMatrixRow 1} :=
    Set.ext mem_mirabolicSubgroup_iff_lastMatrixRow
  rw [he]
  exact isClosed_eq continuous_lastMatrixRow continuous_const

variable [IsTopologicalRing F] [ContinuousInv₀ F]

theorem continuous_mirabolicBlock :
    Continuous (fun p : GeneralLinearGroup (Fin n) F × Matrix (Fin n) (Fin 1) F =>
      mirabolicBlock p.1 p.2) := by
  apply (generalLinearGroup_val_isEmbedding (F := F) (n + 1)).continuous_iff.2
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa only [Function.comp_apply, Function.comp_def, mirabolicBlock_entry₂₂] using
        (continuous_const (y := (1 : F)) :
          Continuous (fun _ : GeneralLinearGroup (Fin n) F × Matrix (Fin n) (Fin 1) F => (1 : F)))
    · simpa only [Function.comp_apply, Function.comp_def, mirabolicBlock_entry₂₁] using
        (continuous_const (y := (0 : F)) :
          Continuous (fun _ : GeneralLinearGroup (Fin n) F × Matrix (Fin n) (Fin 1) F => (0 : F)))
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · have h₁ : Continuous (fun p : GeneralLinearGroup (Fin n) F × Matrix (Fin n) (Fin 1) F =>
          p.2 i') := (continuous_apply i').comp continuous_snd
      have h₂ : Continuous (fun p : GeneralLinearGroup (Fin n) F × Matrix (Fin n) (Fin 1) F =>
          p.2 i' 0) := (continuous_apply 0).comp h₁
      simpa only [Function.comp_def, mirabolicBlock_entry₁₂] using h₂
    · have hv : Continuous (fun g : GeneralLinearGroup (Fin n) F =>
            (g.val : Matrix (Fin n) (Fin n) F)) := Units.continuous_val
      have h₁ : Continuous (fun p : GeneralLinearGroup (Fin n) F × Matrix (Fin n) (Fin 1) F =>
          p.1.val i') := (continuous_apply i').comp (hv.comp continuous_fst)
      have h₂ : Continuous (fun p : GeneralLinearGroup (Fin n) F × Matrix (Fin n) (Fin 1) F =>
          p.1.val i' j') := (continuous_apply j').comp h₁
      simpa only [Function.comp_def, mirabolicBlock_entry₁₁] using h₂

theorem continuous_mirabolicLevi : Continuous (mirabolicLevi n F) := by
  apply Continuous.subtype_mk
  exact (continuous_mirabolicBlock (n := n) (F := F)).comp
    (show Continuous (fun g : GeneralLinearGroup (Fin n) F =>
      (g, (0 : Matrix (Fin n) (Fin 1) F))) by fun_prop)

theorem continuous_mirabolicColumn : Continuous (mirabolicColumn n F) := by
  apply Continuous.subtype_mk
  have hb : Continuous (fun b : Multiplicative (Fin n → F) =>
      (Matrix.of fun i (_ : Fin 1) => b.toAdd i)) := by
    change Continuous (fun b : Fin n → F => (Matrix.of fun i (_ : Fin 1) => b i))
    exact continuous_pi fun i => continuous_pi fun _ => continuous_apply i
  have ha : Continuous (fun _ : Multiplicative (Fin n → F) =>
      (1 : GeneralLinearGroup (Fin n) F)) := continuous_const
  exact continuous_mirabolicBlock.comp (ha.prodMk hb)

theorem continuous_mirabolicTopLeft : Continuous (mirabolicTopLeft (n := n) (F := F)) := by
  apply (generalLinearGroup_val_isEmbedding (F := F) n).continuous_iff.2
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hv : Continuous (fun g : mirabolicSubgroup (n + 1) F =>
      (g.val.val : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) :=
    Units.continuous_val.comp continuous_subtype_val
  have h₁ : Continuous (fun g : mirabolicSubgroup (n + 1) F => g.val.val i.castSucc) :=
    (continuous_apply i.castSucc).comp hv
  have h₂ : Continuous (fun g : mirabolicSubgroup (n + 1) F => g.val.val i.castSucc j.castSucc) :=
    (continuous_apply j.castSucc).comp h₁
  simpa only [Function.comp_def, mirabolicTopLeft_val_entry] using h₂

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
