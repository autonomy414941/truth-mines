module

public import TruthMines.TsallisMutualInformation.NearOneCSCheck

/-!
# Core-Only Kernel Certificate (`NearOneCS` Band 3)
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

private theorem certCS_3_0 :
    checkCSTree (csBandPreA ivArith 3) (.sh (.st (.sh .pr (.st .pr (.sh .pr (.st .pr (.sh .pr (.st .pr (.sh (.st .pr (.lf 988290 985093)) (.st .pr (.lf 987906 984691))))))))) (.sh (.st (.sh (.st .pr (.sh .pr .pr)) (.st (.sh .pr .pr) (.sh (.st .pr (.sh (.st .pr (.sh .pr (.lf 988785 983942))) (.st (.sh .pr (.lf 988702 984105)) (.sh (.lf 988553 983733) (.lf 988176 983270))))) (.st (.sh (.st .pr (.sh .pr (.lf 988611 984229))) (.st (.sh .pr (.lf 988535 984366)) (.sh (.lf 988294 983859) (.lf 987971 983464)))) (.sh (.st (.sh (.lf 988381 983751) (.lf 988027 983323)) (.sh (.lf 987776 982785) (.lf 987408 982336))) (.st (.sh (.lf 987672 982882) (.lf 987332 982478)) (.sh (.lf 987026 981868) (.lf 986664 981422)))))))) csSub_3_0) csSub_3_1)) csSub_3_2) 0 1 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_3_1 :
    checkCSTree (csBandPreA ivArith 3) csSub_3_5 0 1 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_3_2 :
    checkCSTree (csBandPreA ivArith 3) (.sh csSub_3_6 csSub_3_7) 1 2 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_3_3 :
    checkCSTree (csBandPreA ivArith 3) csSub_3_8 1 2 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_3_4 :
    checkCSTree (csBandPreA ivArith 3) (.sh csSub_3_9 (.st (.sh (.st (.sh (.st (.sh (.lf 921659 864638) (.lf 915969 857394)) (.sh (.lf 914872 848871) (.lf 908712 840960))) (.st (.sh (.lf 911335 849513) (.lf 905350 842389)) (.sh (.lf 903265 832520) (.lf 897259 824669)))) (.sh (.st (.sh (.lf 907901 831946) (.lf 901276 823368)) (.sh (.lf 900748 813774) (.lf 893647 804506))) (.st (.sh (.lf 894597 814788) (.lf 888984 805733)) (.sh (.lf 886395 795343) (.lf 880551 785536))))) (.st (.sh (.st (.sh (.lf 899165 835233) (.lf 892761 828052)) (.sh (.lf 890604 816925) (.lf 883687 809148))) (.st (.sh (.lf 886074 820794) (.lf 879096 813450)) (.sh (.lf 876480 801323) (.lf 868942 793426)))) (.sh (.st (.sh (.lf 881850 797406) (.lf 874408 789050)) (.sh (.lf 872898 776601) (.lf 865050 767892))) (.st (.sh (.lf 866675 780654) (.lf 858583 772192)) (.sh (.lf 860424 767054) .pr))))) (.sh (.st (.sh (.st (.sh (.lf 893443 794285) (.lf 885875 784294)) (.sh (.lf 885981 773334) (.lf 877960 762655))) (.st (.sh (.lf 878150 774468) (.lf 872751 766078)) (.sh (.lf 874003 763608) .pr))) (.sh (.st (.sh (.lf 878373 750823) (.lf 876282 757965)) (.sh (.lf 877700 748754) .pr)) .pr)) (.st (.sh (.st (.sh (.lf 869177 767655) .pr) .pr) .pr) .pr)))) 0 1 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_3_5 :
    checkCSTree (csBandPreA ivArith 3) (.sh (.st (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 949766 851007) (.lf 941819 835044)) (.sh (.lf 948191 843366) (.lf 939968 826471))) (.st (.sh (.lf 934961 821833) (.lf 928872 810481)) (.sh (.lf 932884 812554) (.lf 926638 800666)))) (.sh (.st (.sh (.lf 946606 835367) (.lf 938116 817534)) (.sh (.lf 945016 827074) (.lf 936218 808189))) (.st (.sh (.lf 930800 802886) (.lf 924349 790393)) (.sh (.lf 928688 792755) (.lf 922021 779629))))) (.st (.sh (.st (.lf 920683 795634) (.lf 918191 785127)) (.lf 909306 772643)) (.sh (.lf 914379 768475) (.lf 903675 749159)))) (.sh (.st (.sh (.st (.sh (.lf 943380 818380) (.lf 934290 798405)) (.sh (.lf 941757 809349) (.lf 932358 788178))) (.st (.sh (.lf 926531 782149) (.lf 919700 768403)) (.sh (.lf 924360 771063) (.lf 917310 756601)))) (.sh (.st (.sh (.lf 940093 799880) (.lf 930392 777479)) (.sh (.lf 938404 790012) (.lf 928409 766271))) (.st (.lf 918423 751527) (.lf 916085 738903)))) (.st (.sh (.lf 909201 744408) (.lf 897904 723404)) (.sh (.lf 903868 717872) (.lf 891974 695008))))) (.st (.sh (.st (.sh (.lf 899714 756511) (.lf 890426 741482)) (.sh (.lf 893579 731780) (.lf 883780 715667))) (.st (.sh (.lf 881216 727222) (.lf 877958 733971)) (.sh (.lf 876518 709727) .pr))) (.sh (.st (.sh (.lf 887257 704647) (.lf 876974 687361)) (.sh (.lf 880806 674725) (.lf 872454 667358))) (.st (.sh (.lf 876518 709727) .pr) .pr)))) (.sh (.st (.sh (.st (.sh (.st (.lf 931327 766362) (.lf 929437 754766)) (.lf 912527 718782)) (.sh (.lf 926558 736294) (.lf 907651 689380))) (.st (.sh (.lf 898406 688515) (.lf 885873 663490)) (.sh (.lf 892773 655798) (.lf 879618 628232)))) (.sh (.st (.sh (.lf 922632 709430) (.lf 902618 656565)) (.sh (.lf 918599 679640) (.lf 897441 619624))) (.st (.sh (.lf 886965 619001) (.lf 873157 588324)) (.sh (.lf 880954 577061) (.lf 866451 542433))))) (.st (.sh (.st (.sh (.lf 874152 641445) (.lf 872454 667358)) (.sh (.lf 867316 604098) .pr)) .pr) (.sh (.st (.sh (.lf 863646 582560) .pr) (.sh (.lf 863646 582560) .pr)) .pr)))) .pr) 0 1 2 31 40 40 = true := by
  decide +kernel

private theorem certCS_3_6 :
    checkCSTree (csBandPreA ivArith 3) (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 871758 805999) (.lf 864076 798472)) (.sh (.lf 861051 785438) (.lf 852764 777367))) (.st (.sh (.lf 855981 790821) (.lf 847426 783029)) (.sh (.lf 844020 769186) (.lf 834807 760876)))) (.sh (.st (.sh (.lf 850121 763677) (.lf 843720 759961)) .pr) (.st (.sh (.lf 837157 756419) .pr) .pr))) (.st (.sh (.st (.sh (.lf 838375 775105) (.st (.lf 832235 772624) (.lf 831685 771754))) (.sh (.st (.lf 828403 758198) (.lf 828299 758031)) .pr)) .pr) .pr)) .pr) .pr) 1 2 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_3_7 :
    checkCSTree (csBandPreA ivArith 3) .pr 1 2 2 31 40 40 = true := by
  decide +kernel

theorem certCSTree3 : checkCSTree (csBandPreA ivArith 3) nearOneCSTree3 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh (mk_st certCS_3_0 certCS_3_1) (mk_st certCS_3_2 certCS_3_3)) (mk_sh (mk_st certCS_3_4 certCS_3_5) (mk_st certCS_3_6 certCS_3_7)))

end TruthMines.TsallisMutualInformation
end
