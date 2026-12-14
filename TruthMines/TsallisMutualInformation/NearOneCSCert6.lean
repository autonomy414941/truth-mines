module

public import TruthMines.TsallisMutualInformation.NearOneCSCheck

/-!
# Core-Only Kernel Certificate (`NearOneCS` Band 5)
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

private theorem certCS_5_0 :
    checkCSTree (csBandPreA ivArith 5) (.sh (.st (.sh .pr (.st .pr (.sh .pr (.st .pr (.sh .pr (.st .pr (.sh (.st .pr (.lf 988485 984215)) (.lf 988585 984214)))))))) (.sh csSub_5_0 (.st (.sh (.st (.sh (.st .pr (.sh (.st .pr (.sh .pr (.lf 988587 983543))) (.st (.sh .pr (.lf 988516 983673)) (.lf 988266 983222)))) (.st (.sh .pr (.st .pr (.lf 988503 984022))) (.sh (.st (.lf 988361 983594) (.lf 987676 982518)) (.st (.lf 987807 982941) (.lf 987092 981827))))) (.sh (.st (.sh (.st (.lf 988225 982898) (.lf 987593 981847)) (.st (.lf 987614 982171) (.lf 986931 981055))) (.sh (.st (.lf 986919 980740) (.lf 986262 979616)) (.st (.lf 986238 979911) (.lf 985507 978722)))) (.st (.sh (.st (.lf 986974 981417) (.lf 986262 980273)) (.lf 985981 980082)) (.sh (.lf 985169 978469) (.lf 984452 977616))))) (.st (.sh (.st (.sh (.st (.lf 988443 984149) (.lf 987976 983407)) (.lf 987812 983357)) (.sh (.lf 986872 981714) (.lf 986282 981045))) (.st (.sh (.lf 987489 982773) (.lf 987062 981928)) (.sh (.lf 985885 980396) (.lf 985403 979430)))) (.sh (.st (.sh (.lf 985340 979330) (.lf 984702 978579)) (.sh (.lf 983746 976774) (.lf 983025 975944))) (.st (.sh (.lf 984168 977823) (.lf 983740 976927)) (.sh (.lf 982350 975043) (.lf 981863 974011)))))) (.sh (.st (.sh (.st (.sh (.lf 985207 977839) (.lf 984424 976883)) (.sh (.lf 983786 975359) (.lf 982916 974294))) (.st (.sh (.lf 983633 975925) (.lf 982858 974980)) (.sh (.lf 982060 973245) (.lf 981191 972205)))) (.sh (.st (.sh (.lf 982282 972709) (.lf 981326 971535)) (.sh (.lf 980737 969904) (.lf 979714 968641))) (.st (.sh (.lf 980411 970388) (.lf 979456 969240)) (.sh (.lf 978679 967357) (.lf 977676 966114))))) (.st (.sh (.st (.sh (.lf 982077 974061) (.lf 981297 973128)) (.sh (.lf 980326 971170) (.lf 979467 970128))) (.st (.sh (.lf 980503 972190) (.lf 979956 971028)) (.sh (.lf 978594 969106) (.lf 978002 967969)))) (.sh (.st (.sh (.lf 978518 968105) (.lf 977597 966977)) (.sh (.lf 976664 964877) (.lf 975629 963621))) (.st (.sh (.lf 976640 965852) (.lf 975876 964551)) (.sh (.lf 974604 962399) (.lf 973768 961173))))))))) csSub_5_1) 0 1 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_5_1 :
    checkCSTree (csBandPreA ivArith 5) (.sh csSub_5_3 (.st (.sh (.st (.sh (.st (.sh (.st (.lf 970497 954901) (.lf 968101 950837)) (.st (.lf 968245 952202) (.lf 965761 947851))) (.sh (.st (.lf 965607 946528) (.lf 962874 941678)) (.lf 961896 940920))) (.st (.sh (.st (.lf 965894 949536) (.lf 963242 944959)) (.lf 962066 944467)) (.sh (.lf 959076 937666) (.lf 956195 934416)))) (.sh (.st (.sh (.lf 958975 934841) (.lf 956485 930900)) (.sh (.lf 953422 924900) (.lf 950819 919992))) (.st (.sh (.lf 953299 927194) (.lf 950000 923449)) (.sh (.lf 947224 915793) (.lf 943529 911570))))) (.st (.sh (.st (.sh (.lf 959436 941581) (.lf 956730 938681)) (.sh (.lf 953180 931101) (.lf 950041 927724))) (.st (.sh (.lf 953892 935690) (.lf 950898 932625)) (.sh (.lf 946774 924273) (.lf 943372 920761)))) (.sh (.st (.sh (.lf 946570 919671) (.lf 943024 915831)) (.sh (.lf 939677 907284) (.lf 935679 902958))) (.st (.sh (.lf 939328 911903) (.lf 935435 907910)) (.sh (.lf 931513 898540) (.lf 927160 894045)))))) (.sh (.st (.sh (.st (.sh (.lf 947351 913695) (.lf 944908 908158)) (.sh (.lf 941388 901695) (.lf 938774 895382))) (.st (.sh (.lf 940912 903449) (.lf 936779 898719)) (.sh (.lf 934351 890138) (.lf 929796 884887)))) (.sh (.st (.sh (.lf 935265 888615) (.lf 932417 881626)) (.sh (.lf 928947 874521) (.lf 925147 866574))) (.st (.sh (.lf 927570 875826) (.lf 922552 870019)) (.sh (.lf 920576 860492) (.lf 915113 854141))))) (.st (.sh (.st (.sh (.lf 932508 893930) (.lf 928048 889081)) (.sh (.lf 925068 879585) (.lf 920153 874227))) (.st (.sh (.lf 923410 884175) (.lf 918545 879168)) (.lf 912367 866062))) (.sh (.st (.sh (.lf 917371 864202) (.lf 911974 858309)) (.lf 906538 844543)) (.st (.lf 903458 849375) (.lf 894296 831592))))))) 0 1 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_5_2 :
    checkCSTree (csBandPreA ivArith 5) (.sh csSub_5_5 csSub_5_6) 1 2 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_5_3 :
    checkCSTree (csBandPreA ivArith 5) csSub_5_7 1 2 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_5_4 :
    checkCSTree (csBandPreA ivArith 5) (.sh csSub_5_8 (.st (.sh (.st (.sh (.st (.sh (.lf 922440 859379) (.lf 918001 852160)) (.sh (.lf 915757 843128) (.lf 910096 835557))) (.st (.sh (.lf 913367 844036) (.lf 907463 837141)) (.sh (.lf 906005 826449) (.lf 899610 818973)))) (.sh (.st (.sh (.lf 908909 825684) (.lf 902301 817257)) (.sh (.lf 901881 807009) (.lf 894830 797925))) (.st (.lf 895064 803649) (.lf 887134 783285)))) (.st (.sh (.st (.lf 898180 826737) (.lf 889623 807769)) (.st (.lf 884893 812712) (.lf 875312 792696))) (.sh (.st (.lf 880883 787588) (.lf 871964 766111)) (.st (.lf 865528 771468) (.sh (.lf 863437 761716) .pr))))) (.sh (.st (.sh (.st (.sh (.lf 894737 786978) (.lf 887202 777236)) (.lf 883453 760255)) (.st (.lf 879045 761561) (.sh (.lf 877186 755704) .pr))) (.sh (.st (.lf 878687 745850) (.sh (.lf 879316 740279) .pr)) .pr)) (.st (.sh (.st (.sh (.lf 872257 761280) .pr) .pr) .pr) .pr)))) 0 1 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_5_5 :
    checkCSTree (csBandPreA ivArith 5) (.sh (.st (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 950906 837830) (.lf 943057 822217)) (.sh (.lf 949375 829543) (.lf 941248 813027))) (.st (.sh (.lf 936268 809292) (.lf 930248 798223)) (.lf 931075 793451))) (.sh (.st (.sh (.lf 947816 820897) (.lf 939426 803454)) (.sh (.lf 946252 811902) (.lf 937582 793447))) (.st (.lf 928935 782878) (.lf 926763 771796)))) (.st (.sh (.lf 920936 778292) (.lf 910894 760945)) (.sh (.lf 916006 755251) (.lf 905389 736475)))) (.sh (.st (.sh (.st (.sh (.lf 944677 802526) (.lf 935728 783011)) (.lf 938257 781821)) (.lf 923466 754238)) (.sh (.lf 935602 765346) (.lf 918978 728829))) (.st (.sh (.lf 910944 730006) (.lf 899774 709664)) (.sh (.lf 905756 702245) (.lf 894013 680148))))) (.st (.sh (.st (.sh (.lf 901384 745225) (.lf 892167 730632)) (.sh (.lf 895396 719618) (.lf 885690 703994))) (.st (.sh (.lf 883045 716786) (.lf 879708 724488)) (.sh (.lf 878472 698824) .pr))) (.sh (.st (.sh (.lf 889255 691518) (.lf 879059 674806)) (.sh (.lf 882971 660585) (.lf 874663 654250))) (.st (.sh (.lf 878472 698824) .pr) .pr)))) (.sh (.st (.sh (.st (.sh (.lf 931959 741579) (.lf 914362 700856)) (.sh (.lf 928232 715498) (.lf 909626 669866))) (.st (.sh (.lf 900447 671572) (.lf 888091 647425)) (.sh (.lf 894979 637403) (.lf 882015 610868)))) (.sh (.st (.sh (.lf 924404 686746) (.lf 904754 635330)) (.sh (.lf 920481 654866) (.lf 899741 596420))) (.st (.sh (.lf 889357 599020) (.lf 875739 569498)) (.sh (.lf 883529 555271) (.lf 869258 521933))))) (.st (.sh (.st (.sh (.lf 876519 626219) (.lf 874663 654250)) (.sh (.lf 869885 587692) .pr)) .pr) (.sh (.st (.sh (.lf 866335 565489) .pr) (.sh (.lf 866335 565489) .pr)) .pr)))) .pr) 0 1 2 31 40 40 = true := by
  decide +kernel

private theorem certCS_5_6 :
    checkCSTree (csBandPreA ivArith 5) (.sh (.st (.sh (.st (.sh (.st (.lf 870345 798416) (.lf 859620 777358)) (.st (.sh (.lf 858411 787418) (.lf 849892 779955)) (.sh (.lf 846763 765633) (.lf 837580 757694)))) (.sh (.st (.sh (.lf 853061 759243) (.lf 846649 755913)) .pr) (.st (.sh (.lf 840086 752786) .pr) .pr))) (.st (.sh (.st (.sh (.lf 840863 772347) (.st (.lf 834657 770245) (.lf 834140 769357))) (.sh (.st (.lf 831123 755397) (.lf 831019 755230)) .pr)) .pr) .pr)) .pr) .pr) 1 2 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_5_7 :
    checkCSTree (csBandPreA ivArith 5) .pr 1 2 2 31 40 40 = true := by
  decide +kernel

theorem certCSTree5 : checkCSTree (csBandPreA ivArith 5) nearOneCSTree5 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh (mk_st certCS_5_0 certCS_5_1) (mk_st certCS_5_2 certCS_5_3)) (mk_sh (mk_st certCS_5_4 certCS_5_5) (mk_st certCS_5_6 certCS_5_7)))

end TruthMines.TsallisMutualInformation
end
