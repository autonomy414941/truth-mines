module

public import TruthMines.TsallisMutualInformation.NearOneCSCheck

/-!
# Core-Only Kernel Certificate (`NearOneCS` Band 2)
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

private theorem certCS_2_0 :
    checkCSTree (csBandPreA ivArith 2) csSub_2_3 0 1 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_2_1 :
    checkCSTree (csBandPreA ivArith 2) (.sh (.st csSub_2_5 (.sh csSub_2_6 (.st (.sh (.st (.sh (.st (.sh (.lf 963872 941767) (.lf 962025 939270)) (.sh (.lf 961801 937514) (.lf 959831 934846))) (.st (.sh (.lf 960192 936837) (.lf 958343 934399)) (.sh (.lf 957904 932242) (.lf 955957 929682)))) (.sh (.st (.sh (.lf 959657 933059) (.lf 957615 930242)) (.sh (.lf 957501 928424) (.lf 955328 925426))) (.st (.sh (.lf 955561 927470) (.lf 953517 924750)) (.sh (.lf 953177 922499) (.lf 951028 919585))))) (.st (.sh (.st (.sh (.lf 956512 932008) (.lf 954677 929655)) (.sh (.lf 954030 927151) (.lf 952080 924611))) (.st (.sh (.lf 952834 927302) (.lf 950980 924941)) (.sh (.lf 950134 922105) (.lf 948163 919614)))) (.sh (.st (.sh (.lf 951480 922048) (.lf 949449 919382)) (.sh (.lf 948892 916742) (.lf 946736 913908))) (.st (.lf 946349 915390) (.lf 943494 909686))))) (.sh (.st (.sh (.st (.sh (.lf 955276 923568) (.lf 952994 920389)) (.sh (.lf 953014 918509) (.lf 950643 915173))) (.st (.sh (.lf 950750 917300) (.lf 948485 914229)) (.sh (.lf 948275 911888) (.lf 945904 908654)))) (.sh (.st (.sh (.lf 950720 913236) (.lf 948230 909721)) (.sh (.lf 948380 907754) (.lf 945777 904024))) (.st (.sh (.lf 945746 906252) (.lf 943267 902837)) (.sh (.lf 943181 900375) (.lf 940602 896788))))) (.st (.sh (.st (.sh (.lf 946253 911222) (.lf 943982 908227)) (.sh (.lf 943561 905461) (.lf 941191 902305))) (.st (.lf 940591 903780) (.lf 937623 897613))) (.sh (.st (.lf 939584 897808) (.lf 936728 891486)) (.st (.lf 934608 891194) (.lf 931560 884556)))))))) csSub_2_7) 0 1 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_2_2 :
    checkCSTree (csBandPreA ivArith 2) (.sh csSub_2_8 csSub_2_9) 1 2 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_2_3 :
    checkCSTree (csBandPreA ivArith 2) csSub_2_10 1 2 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_2_4 :
    checkCSTree (csBandPreA ivArith 2) csSub_2_12 0 1 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_2_5 :
    checkCSTree (csBandPreA ivArith 2) (.sh (.st (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 949248 856346) (.lf 941259 840255)) (.sh (.lf 947657 848960) (.lf 939388 831950))) (.st (.sh (.lf 934352 826920) (.lf 928251 815466)) (.sh (.lf 932261 817892) (.lf 925973 805883)))) (.sh (.st (.sh (.lf 946068 841249) (.lf 937494 823237)) (.sh (.lf 944444 833207) (.lf 935589 814175))) (.st (.sh (.lf 930143 808453) (.lf 923657 795853)) (.sh (.lf 928016 798604) (.lf 921320 785360))))) (.st (.sh (.st (.sh (.lf 922658 805245) (.lf 917433 795857)) (.sh (.lf 920229 795184) (.lf 914818 785377))) (.st (.lf 909970 782855) (.lf 907162 771837))) (.sh (.st (.sh (.lf 917732 784663) (.lf 912191 774424)) (.sh (.lf 915239 773643) (.lf 909524 762958))) (.st (.lf 904320 760316) (.lf 901431 748242))))) (.sh (.st (.sh (.st (.sh (.lf 942797 824827) (.lf 933656 804682)) (.sh (.lf 941145 816083) (.lf 931696 794753))) (.st (.sh (.lf 925830 788277) (.lf 918950 774373)) (.sh (.lf 923639 777466) (.lf 916549 762835)))) (.sh (.st (.sh (.lf 939473 806955) (.lf 929716 784373)) (.sh (.lf 937766 797394) (.lf 927707 773500))) (.st (.sh (.lf 921394 766118) (.lf 914118 750764)) (.sh (.lf 919148 754234) (.lf 911647 738042))))) (.st (.sh (.st (.sh (.lf 912685 762096) (.lf 906824 750926)) (.lf 907056 744022)) (.lf 897036 729047)) (.sh (.st (.lf 904358 731039) (.lf 901636 717385)) (.lf 891026 701110))))) (.st (.sh (.st (.sh (.lf 898948 761094) (.lf 889589 745879)) (.sh (.lf 892713 736752) (.lf 882871 720422))) (.st (.sh (.lf 880364 731468) (.lf 877098 737798)) (.sh (.lf 875608 714188) .pr))) (.sh (.st (.sh (.lf 886349 710031) (.lf 875985 692473)) (.sh (.lf 879799 680537) (.lf 871416 672745))) (.st (.sh (.st (.lf 875608 714188) .pr) .pr) .pr)))) (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 936060 787444) (.lf 925651 762067)) (.lf 928729 762770)) (.st (.sh (.lf 916849 741716) (.lf 909154 724707)) (.lf 910462 719280))) (.sh (.st (.lf 926785 750953) (.lf 924821 738571)) (.lf 906745 697448))) (.st (.sh (.lf 897455 695501) (.lf 884869 670118)) (.sh (.lf 891767 663421) (.lf 878525 635439)))) (.sh (.st (.sh (.lf 921825 718793) (.lf 901673 665430)) (.sh (.lf 917764 689916) (.lf 896423 629314))) (.st (.sh (.lf 885889 627334) (.lf 871973 596190)) (.sh (.lf 879799 586210) (.lf 865173 551043))))) (.st (.sh (.st (.sh (.lf 873059 647727) (.st (.lf 871416 672745) .pr)) (.sh (.lf 866148 610929) .pr)) .pr) (.sh (.st (.sh (.lf 862423 589668) .pr) (.sh (.lf 862423 589668) .pr)) .pr)))) .pr) 0 1 2 31 40 40 = true := by
  decide +kernel

private theorem certCS_2_6 :
    checkCSTree (csBandPreA ivArith 2) (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 871357 807598) (.lf 863651 799979)) (.sh (.lf 860555 787129) (.lf 852260 778975))) (.st (.sh (.lf 855579 792255) (.lf 847011 784365)) (.sh (.lf 843545 770700) (.lf 834332 762286)))) (.sh (.st (.sh (.lf 849554 765461) (.lf 843151 761602)) .pr) (.st (.sh (.st (.lf 836624 757969) .pr) .pr) .pr))) (.st (.sh (.st (.sh (.lf 837954 776352) (.st (.lf 831843 773774) (.sh (.lf 830487 769709) .pr))) (.sh (.st (.lf 827919 759488) (.sh (.lf 826845 755542) .pr)) .pr)) .pr) .pr)) .pr) .pr) 1 2 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_2_7 :
    checkCSTree (csBandPreA ivArith 2) .pr 1 2 2 31 40 40 = true := by
  decide +kernel

theorem certCSTree2 : checkCSTree (csBandPreA ivArith 2) nearOneCSTree2 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh (mk_st certCS_2_0 certCS_2_1) (mk_st certCS_2_2 certCS_2_3)) (mk_sh (mk_st certCS_2_4 certCS_2_5) (mk_st certCS_2_6 certCS_2_7)))

end TruthMines.TsallisMutualInformation
end
