/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CommonLocalGasRetained
import Mathlib.Tactic

/-! # Exact finite continuation on the compatible two coarse boxes

The partition identities are inputs describing the actual RG steps and
their finite-volume errors. The two extensive normalizations cancel
exactly before telescoping. The last-scale input is a true common
rooted polymer representation, not an asserted small defect or a
claim that the RG produces such a representation. -/

@[expose] public noncomputable section
open Finset
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.CommonLocalGas
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

def rgDefect (Zs Zd : ℕ→ℝ) (j:ℕ) : ℝ :=
  2*Real.log (Zs j)-Real.log (Zd j)

def rgError (es ed:ℕ→ℝ) (j:ℕ) : ℝ := 2*es j-ed j

def shortVolume (L:ℕ) : ℝ := 8*(L:ℝ)^4
def doubleVolume (L:ℕ) : ℝ := 16*(L:ℝ)^4

theorem rg_step_identity (Zs Zd : ℕ→ℝ) (L:ℕ→ℕ)
    (c es ed : ℕ→ℝ) (j:ℕ)
    (hs0:0<Zs (j+1))(hd0:0<Zd (j+1))
    (hs:Zs j=Real.exp (c j*shortVolume (L j))*Zs (j+1)*Real.exp (es j))
    (hd:Zd j=Real.exp (c j*doubleVolume (L j))*Zd (j+1)*Real.exp (ed j)):
    rgDefect Zs Zd j=rgDefect Zs Zd (j+1)+rgError es ed j:=by
  unfold rgDefect rgError
  rw [hs,hd,Real.log_mul (by positivity : Real.exp (c j*shortVolume (L j))*Zs (j+1)≠0)
      (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' hs0.ne',Real.log_mul
      (by positivity : Real.exp (c j*doubleVolume (L j))*Zd (j+1)≠0) (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' hd0.ne']
  simp only [Real.log_exp]
  unfold shortVolume doubleVolume
  ring

theorem finite_rg_identity (Zs Zd : ℕ→ℝ) (L:ℕ→ℕ) (c es ed:ℕ→ℝ) (J:ℕ)
    (hZs:∀ j≤J,0<Zs j)(hZd:∀ j≤J,0<Zd j)
    (hs:∀ j<J,Zs j=Real.exp (c j*shortVolume (L j))*Zs (j+1)*Real.exp (es j))
    (hd:∀ j<J,Zd j=Real.exp (c j*doubleVolume (L j))*Zd (j+1)*Real.exp (ed j)):
    rgDefect Zs Zd 0=rgDefect Zs Zd J+∑ j∈range J,rgError es ed j:=by
  induction J with
  | zero=>simp
  | succ J ih=>
    have hprev := ih (fun j hj=>hZs j (by omega)) (fun j hj=>hZd j (by omega))
      (fun j hj=>hs j (by omega)) (fun j hj=>hd j (by omega))
    rw [sum_range_succ]
    calc
      _=rgDefect Zs Zd J+∑ j∈range J,rgError es ed j:=hprev
      _=rgDefect Zs Zd (J+1)+rgError es ed J+∑ j∈range J,rgError es ed j:=by
        rw [rg_step_identity Zs Zd L c es ed J (hZs _ le_rfl) (hZd _ le_rfl)
          (hs J (by omega)) (hd J (by omega))]
      _=_:=by ring

/-- Actual integer blocking compatibility gives the source's
finite product of blocking ratios, with no rounding of a torus side. -/
theorem rg_length_product (L ratio:ℕ→ℕ) (J:ℕ)
    (h:∀ j<J,L j=ratio j*L (j+1)):
    L 0=(∏ j∈range J,ratio j)*L J:=by
  induction J with
  | zero=>simp
  | succ J ih=>
    rw [prod_range_succ]
    have hprev:=ih (fun j hj=>h j (by omega))
    rw [hprev,h J (by omega)]
    ring

theorem finite_rg_budget (Zs Zd : ℕ→ℝ) (L:ℕ→ℕ) (c es ed:ℕ→ℝ) (J:ℕ)
    (hZs:∀ j≤J,0<Zs j)(hZd:∀ j≤J,0<Zd j)
    (hs:∀ j<J,Zs j=Real.exp (c j*shortVolume (L j))*Zs (j+1)*Real.exp (es j))
    (hd:∀ j<J,Zd j=Real.exp (c j*doubleVolume (L j))*Zd (j+1)*Real.exp (ed j))
    {D:ℝ}(hfinal:|rgDefect Zs Zd J|≤D):
    |rgDefect Zs Zd 0|≤D+∑ j∈range J,|rgError es ed j|:=by
  rw [finite_rg_identity Zs Zd L c es ed J hZs hZd hs hd]
  exact (abs_add_le _ _).trans (add_le_add hfinal (Finset.abs_sum_le_sum_abs _ _))

/-- The fixed terminal-scale true matched-gas estimate can be used
directly in the finite RG budget. -/
theorem finite_rg_common_local_budget
    (Zs Zd : ℕ→ℝ)(L ratio:ℕ→ℕ)(c es ed:ℕ→ℝ)(J:ℕ)
    [NeZero (L J)] {r q:ℝ}(hq:1<q)
    (hcompat:∀ j<J,L j=ratio j*L (j+1))
    (hZs:∀ j≤J,0<Zs j)(hZd:∀ j≤J,0<Zd j)
    (hs:∀ j<J,Zs j=Real.exp (c j*shortVolume (L j))*Zs (j+1)*Real.exp (es j))
    (hd:∀ j<J,Zd j=Real.exp (c j*doubleVolume (L j))*Zd (j+1)*Real.exp (ed j))
    (C:CoarseLocalPair (L J) r q (Zs J) (Zd J)):
    L 0=(∏ j∈range J,ratio j)*L J ∧
      rgDefect Zs Zd 0=rgDefect Zs Zd J+∑ j∈range J,rgError es ed j ∧
      |rgDefect Zs Zd 0|≤windingTailBound (L J) r q+∑ j∈range J,|rgError es ed j|:=
  ⟨rg_length_product L ratio J hcompat,
    finite_rg_identity Zs Zd L c es ed J hZs hZd hs hd,
    finite_rg_budget Zs Zd L c es ed J hZs hZd hs hd (C.retained_bound hq)⟩

theorem finite_rg_certifies_entry
    (Zs Zd : ℕ→ℝ)(L ratio:ℕ→ℕ)(c es ed:ℕ→ℝ)(J:ℕ)
    [NeZero (L J)] {r q:ℝ}(hq:1<q)
    (hcompat:∀ j<J,L j=ratio j*L (j+1))
    (hZs:∀ j≤J,0<Zs j)(hZd:∀ j≤J,0<Zd j)
    (hs:∀ j<J,Zs j=Real.exp (c j*shortVolume (L j))*Zs (j+1)*Real.exp (es j))
    (hd:∀ j<J,Zd j=Real.exp (c j*doubleVolume (L j))*Zd (j+1)*Real.exp (ed j))
    (C:CoarseLocalPair (L J) r q (Zs J) (Zd J))
    (hBudget:windingTailBound (L J) r q+∑ j∈range J,|rgError es ed j|<(3/50:ℝ)):
    rgDefect Zs Zd 0<(3/50:ℝ):=
  (le_abs_self _).trans_lt ((finite_rg_common_local_budget Zs Zd L ratio c es ed J hq hcompat
    hZs hZd hs hd C).2.2.trans_lt hBudget)

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
