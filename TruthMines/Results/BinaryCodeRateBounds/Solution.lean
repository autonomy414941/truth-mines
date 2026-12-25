module

public import TruthMines.Results.BinaryCodeRateBounds.Statement
import TruthMines.Results.BinaryCodeRateBounds.ComplexHornChannel

set_option autoImplicit false

namespace TruthMines.Results.BinaryCodeRateBounds

public theorem movingSubspaceHarmonicSubstochasticDichotomy :
    Claim.movingSubspaceHarmonicSubstochasticDichotomy :=
  fun _ _ _ hn hk hi =>
    ⟨movingTransition_conservative_iff_ground_harmonic hn hk hi,
      fun hk_pos => movingTransition_strictly_substochastic_of_pos_harmonic hn hk_pos hk hi⟩

public theorem blockIsometricHornToCqChannelEmbedding :
    Claim.blockIsometricHornToCqChannelEmbedding :=
  fun _ A B Ainv Binv htr hAc hAm hBc hBm =>
    ⟨blockChannel_output_symmetric A B,
      blockChannel_pgm_error_eq_half_sub_overlap A B Ainv Binv htr hAc hAm hBc hBm⟩

public theorem commutingHornChannelFirstMrrwBarrier :
    Claim.commutingHornChannelFirstMrrwBarrier :=
  fun _ a b _ ha hb htr hδp hδl hgam =>
    commuting_hornChannel_ge_firstMrrwRate a b ha hb htr hδp hδl hgam

public theorem classicalCommutingCqEliasBassalygoBarrier :
    Claim.classicalCommutingCqEliasBassalygoBarrier :=
  fun _ a b _ ha hb htra htrb hδp hδl hpe =>
    commuting_cq_holevo_ge_eliasBassalygoRate a b ha hb htra htrb hδp hδl hpe

public theorem unconditionalInfiniteStrictRealHornChannelHierarchy :
    Claim.unconditionalInfiniteStrictRealHornChannelHierarchy :=
  fun _ hδp hδl =>
    ⟨fun _ _ _ hmem hphi => hornChannel_global_minimizer_posDef hδp hδl hmem hphi,
      hornChannelExponent_strictAnti hδp hδl⟩

public theorem certifiedRankThreeHornChannelRecordOneFifth :
    Claim.certifiedRankThreeHornChannelRecordOneFifth :=
  ⟨complexHornChannelExponent_le_real 2 (by norm_num),
    hornChannel_rank_three_one_fifth_lt_record,
    firstMrrwRate_one_fifth_gt_benchmark⟩

public theorem finiteHornChannel_attainable_iff : Claim.finiteHornChannel_attainable_iff :=
  fun γ φ => finiteHornChannel_attainable_iff_aux γ φ

public theorem complexHornChannelExponent_lt_of_double_lt :
    Claim.complexHornChannelExponent_lt_of_double_lt :=
  fun {_ _} hrs _ hδ hlt => complexHornChannelExponent_lt_of_double_lt_aux hrs hδ hlt

public theorem exists_complexHornChannel_strict_step :
    Claim.exists_complexHornChannel_strict_step :=
  fun r _ hδ hlt => exists_complexHornChannel_strict_step_aux r hδ hlt

public theorem complexHornChannelExponent_eq_real : Claim.complexHornChannelExponent_eq_real :=
  fun hr δ => complexHornChannelExponent_eq_real_aux hr δ

public theorem exists_complexHornChannel_minimizer : Claim.exists_complexHornChannel_minimizer :=
  fun {_} hr _ hδ hlt => exists_complexHornChannel_minimizer_aux hr hδ hlt

public theorem complexHornChannel_minimizer_posDef : Claim.complexHornChannel_minimizer_posDef :=
  fun {_} hr _ hδ hlt {_ _} h hg hf => complexHornChannel_minimizer_posDef_aux hr hδ hlt h hg hf

public theorem complexHornChannelExponent_succ_lt : Claim.complexHornChannelExponent_succ_lt :=
  fun {_} hr _ hδ hlt => complexHornChannelExponent_succ_lt_aux hr hδ hlt

public theorem complexHornChannel_rank_three_one_fifth_lt_record :
    Claim.complexHornChannel_rank_three_one_fifth_lt_record :=
  complexHornChannel_rank_three_one_fifth_lt_record_aux

public theorem complexHornChannelStrictHierarchyConjecture_iff :
    Claim.complexHornChannelStrictHierarchyConjecture_iff :=
  complexHornChannelStrictHierarchyConjecture_iff_aux

end TruthMines.Results.BinaryCodeRateBounds
