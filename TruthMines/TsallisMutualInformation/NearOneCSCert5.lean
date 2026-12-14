module

public import TruthMines.TsallisMutualInformation.NearOneCSCheck

/-!
# Core-Only Kernel Certificate (`NearOneCS` Band 4)
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open TruthMines.Core.BooleanAnalysis.AsymmetricSplitting.BaseOrbit

private theorem mk_sh {bp} {l r : CSTree} {ha hb hd ta tb td : Nat}
    (hl : checkCSTree bp l (ha * 2) (ha + hb) (hd * 2) ta tb td = true)
    (hr : checkCSTree bp r (ha + hb) (hb * 2) (hd * 2) ta tb td = true) :
    checkCSTree bp (.sh l r) ha hb hd ta tb td = true := by
  unfold checkCSTree; rw [hl, hr]; rfl

private theorem mk_st {bp} {l r : CSTree} {ha hb hd ta tb td : Nat}
    (hl : checkCSTree bp l ha hb hd (ta * 2) (ta + tb) (td * 2) = true)
    (hr : checkCSTree bp r ha hb hd (ta + tb) (tb * 2) (td * 2) = true) :
    checkCSTree bp (.st l r) ha hb hd ta tb td = true := by
  unfold checkCSTree; rw [hl, hr]; rfl

private theorem certCS_4_0 :
    checkCSTree (csBandPreA ivArith 4) (.sh csSub_4_1 csSub_4_2) 0 1 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_4_1 :
    checkCSTree (csBandPreA ivArith 4) csSub_4_5 0 1 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_4_2 :
    checkCSTree (csBandPreA ivArith 4) (.sh csSub_4_6 csSub_4_7) 1 2 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_4_3 :
    checkCSTree (csBandPreA ivArith 4) csSub_4_8 1 2 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_4_4 :
    checkCSTree (csBandPreA ivArith 4) (.sh csSub_4_9 (.st (.sh (.st (.sh (.st (.sh (.lf 922073 862617) (.lf 916365 855387)) (.sh (.lf 915318 846638) (.lf 909162 838781))) (.st (.sh (.lf 912250 847376) (.lf 906308 840334)) (.sh (.lf 904759 830087) (.lf 898342 822463)))) (.sh (.st (.sh (.lf 908402 829526) (.lf 901792 821017)) (.sh (.lf 901313 811153) (.lf 894235 801958))) (.st (.sh (.lf 896908 811657) (.lf 890182 803346)) (.sh (.lf 888070 792884) (.lf 881849 782976))))) (.st (.sh (.st (.sh (.lf 900155 833277) (.lf 893768 826189)) (.sh (.lf 891701 814822) (.lf 884806 807172))) (.st (.lf 883669 815446) (.lf 873921 795603))) (.sh (.st (.lf 879400 791049) (.lf 870323 769806)) (.st (.lf 863978 774535) (.sh (.lf 861804 765005) .pr))))) (.sh (.st (.sh (.st (.sh (.lf 894089 791448) (.lf 886540 781567)) (.sh (.lf 886699 770289) (.lf 878681 759720))) (.st (.sh (.lf 878820 771833) (.lf 874165 763355)) (.sh (.lf 874726 760893) .pr))) (.sh (.st (.sh (.lf 879155 747539) (.lf 877029 754996)) (.sh (.lf 878479 745445) .pr)) .pr)) (.st (.sh (.st (.sh (.lf 870566 765181) .pr) .pr) .pr) .pr)))) 0 1 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_4_5 :
    checkCSTree (csBandPreA ivArith 4) (.sh (.st (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 950292 845756) (.lf 942391 829938)) (.sh (.lf 948729 837847) (.lf 940563 821108))) (.st (.sh (.lf 935572 816854) (.lf 929506 805592)) (.sh (.lf 933507 807332) (.lf 927300 795557)))) (.sh (.st (.sh (.lf 947159 829593) (.lf 938708 811901)) (.sh (.lf 945578 820996) (.lf 936834 802295))) (.st (.sh (.lf 931451 797409) (.lf 925023 785056)) (.sh (.lf 929350 787029) (.lf 922746 774054))))) (.st (.sh (.lf 920128 785597) (.lf 910044 768007)) (.sh (.lf 915138 763222) (.lf 904475 744127)))) (.sh (.st (.sh (.st (.sh (.lf 943975 812040) (.lf 934957 792246)) (.sh (.lf 942340 802677) (.lf 933032 781735))) (.st (.lf 923738 769109) (.lf 921475 757382))) (.sh (.st (.sh (.lf 940715 792923) (.lf 931100 770737)) (.lf 933868 770284)) (.lf 918055 738701))) (.st (.sh (.lf 910001 738666) (.lf 898769 717957)) (.sh (.lf 904733 711616) (.lf 892903 689072))))) (.st (.sh (.st (.sh (.lf 900508 752058) (.lf 891250 737219)) (.sh (.lf 894414 726963) (.lf 884674 711043))) (.st (.sh (.lf 882082 723127) (.lf 878790 730265)) (.sh (.lf 877444 705450) .pr))) (.sh (.st (.sh (.lf 888194 699453) (.lf 877950 682390)) (.sh (.lf 881806 669107) (.lf 873491 662170))) (.st (.sh (.lf 877444 705450) .pr) .pr)))) (.sh (.st (.sh (.st (.sh (.lf 931099 752983) (.lf 913351 711564)) (.sh (.lf 927313 727928) (.lf 908550 681535))) (.st (.sh (.lf 899325 681712) (.lf 886894 657064)) (.sh (.lf 893771 648395) (.lf 880716 621263)))) (.sh (.st (.sh (.lf 923433 700280) (.lf 903594 648007)) (.sh (.lf 919436 669607) (.lf 898472 610220))) (.st (.sh (.lf 888038 610929) (.lf 874327 580753)) (.sh (.lf 882117 568247) (.lf 867731 534139))))) (.st (.sh (.st (.sh (.lf 875251 635378) (.lf 873491 662170)) (.sh (.lf 868499 597538) .pr)) .pr) (.sh (.st (.sh (.lf 864883 575710) .pr) (.sh (.lf 864883 575710) .pr)) .pr)))) .pr) 0 1 2 31 40 40 = true := by
  decide +kernel

private theorem certCS_4_6 :
    checkCSTree (csBandPreA ivArith 4) (.sh (.st (.sh (.st (.sh (.st (.lf 869075 800814) (.sh (.lf 862268 783854) (.lf 853999 775921))) (.st (.sh (.lf 857103 789575) (.lf 848584 781922)) (.sh (.lf 845292 767890) (.lf 836097 759747)))) (.sh (.st (.sh (.lf 851470 762022) (.lf 845059 758467)) .pr) (.st (.sh (.lf 838517 755107) .pr) .pr))) (.st (.sh (.st (.sh (.lf 839555 774140) (.st (.lf 833377 771810) (.lf 832845 770928))) (.sh (.st (.lf 829686 757227) (.lf 829576 757066)) .pr)) .pr) .pr)) .pr) .pr) 1 2 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_4_7 :
    checkCSTree (csBandPreA ivArith 4) .pr 1 2 2 31 40 40 = true := by
  decide +kernel

theorem certCSTree4 : checkCSTree (csBandPreA ivArith 4) nearOneCSTree4 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh (mk_st certCS_4_0 certCS_4_1) (mk_st certCS_4_2 certCS_4_3)) (mk_sh (mk_st certCS_4_4 certCS_4_5) (mk_st certCS_4_6 certCS_4_7)))

end TruthMines.TsallisMutualInformation
end
