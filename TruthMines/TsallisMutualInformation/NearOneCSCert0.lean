module

public import TruthMines.TsallisMutualInformation.NearOneCSCheck

/-!
# Core-Only Kernel Certificates (`NearOneCS` Bands 0..0)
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


private theorem certCS_0_0 :
    checkCSTree (csBandPreA ivArith 0) (.sh (.st (.sh .pr (.st .pr (.sh .pr (.st .pr (.sh .pr (.st .pr (.sh (.st .pr (.sh (.lf 988171 985711) (.lf 988154 985736))) (.st .pr (.sh (.lf 988010 985592) (.lf 987778 985332)))))))))) (.sh (.st (.sh (.st .pr (.sh .pr .pr)) (.st (.sh .pr .pr) (.sh (.st .pr (.sh (.st .pr (.sh .pr (.st .pr (.sh .pr (.lf 988559 984897))))) (.st (.sh .pr (.lf 988566 985127)) (.sh (.st (.lf 988582 985039) (.lf 988292 984596)) (.lf 988034 984338))))) (.st (.sh (.st .pr (.sh .pr (.lf 988501 985223))) (.st (.sh .pr (.lf 988459 985321)) (.sh (.lf 988204 984875) (.lf 987862 984478)))) (.sh (.st (.sh (.lf 988285 984795) (.lf 987920 984366)) (.sh (.lf 987658 983886) (.lf 987292 983441))) (.st (.sh (.lf 987576 983948) (.lf 987219 983523)) (.sh (.lf 986915 982987) (.lf 986551 982541)))))))) csSub_0_0) (.st csSub_0_1 csSub_0_2))) (.st csSub_0_3 csSub_0_4)) 0 1 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_0_1 :
    checkCSTree (csBandPreA ivArith 0) (.sh (.st (.sh (.st csSub_0_5 csSub_0_6) csSub_0_7) (.sh csSub_0_8 (.st (.sh (.st (.sh (.st (.sh (.lf 963756 943812) (.lf 961901 941326)) (.sh (.lf 961653 939690) (.lf 959693 937042))) (.st (.sh (.lf 960056 938889) (.lf 958229 936485)) (.sh (.lf 957766 934445) (.lf 955830 931891)))) (.sh (.st (.sh (.lf 959516 935382) (.lf 957453 932567)) (.sh (.lf 957317 930893) (.lf 955161 927920))) (.st (.sh (.lf 955414 929828) (.lf 953390 927120)) (.sh (.lf 953015 924986) (.lf 950891 922121))))) (.st (.sh (.st (.sh (.lf 956426 934123) (.lf 954592 931751)) (.sh (.lf 953911 929379) (.lf 951989 926862))) (.st (.sh (.lf 952747 929409) (.lf 950895 927064)) (.sh (.lf 950032 924364) (.lf 948078 921884)))) (.sh (.st (.sh (.lf 951365 924420) (.lf 949324 921768)) (.sh (.lf 948753 919264) (.lf 946609 916436))) (.st (.sh (.lf 947280 919103) (.lf 945226 916484)) (.sh (.lf 944464 913642) (.lf 942296 910846)))))) (.sh (.st (.sh (.st (.sh (.lf 955089 926186) (.lf 952816 923036)) (.sh (.lf 952820 921310) (.lf 950445 917964))) (.st (.sh (.lf 950577 919956) (.lf 948323 916893)) (.sh (.lf 948083 914688) (.lf 945726 911470)))) (.sh (.st (.sh (.lf 950511 916192) (.lf 948016 912670)) (.sh (.lf 948148 910875) (.lf 945536 907153))) (.st (.sh (.lf 945547 909211) (.lf 943078 905804)) (.sh (.lf 942963 903515) (.lf 940389 899924))))) (.st (.sh (.st (.sh (.lf 946087 913871) (.lf 943843 910902)) (.sh (.lf 943371 908280) (.lf 941019 905127))) (.st (.sh (.lf 941589 907934) (.lf 939316 904979)) (.sh (.lf 938670 902005) (.lf 936268 898884)))) (.sh (.st (.sh (.lf 940622 902460) (.lf 938153 899122)) (.sh (.lf 937815 896379) (.lf 935242 892880))) (.st (.sh (.lf 935677 895828) (.lf 933182 892540)) (.sh (.lf 932648 889423) (.lf 930065 885967))))))))) csSub_0_9) 0 1 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_0_2 :
    checkCSTree (csBandPreA ivArith 0) csSub_0_13 1 2 2 4 13 40 = true := by
  decide +kernel

private theorem certCS_0_3 :
    checkCSTree (csBandPreA ivArith 0) csSub_0_14 1 2 2 13 22 40 = true := by
  decide +kernel

private theorem certCS_0_4 :
    checkCSTree (csBandPreA ivArith 0) (.sh (.st csSub_0_15 csSub_0_16) (.st (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 924132 875534) (.lf 921374 871947)) (.sh (.lf 920782 868272) (.lf 917897 864510))) (.st (.lf 917157 866572) (.lf 913523 858885))) (.sh (.st (.sh (.lf 917390 860729) (.lf 914392 856787)) (.sh (.lf 913950 852916) (.lf 910828 848794))) (.st (.lf 909842 850911) (.lf 906117 842662)))) (.st (.sh (.st (.lf 911451 859433) (.lf 907577 851425)) (.st (.lf 906294 851868) (.lf 902218 843509))) (.sh (.st (.lf 903660 843118) (.lf 899687 834533)) (.st (.lf 898085 834891) (.lf 893917 825947))))) (.sh (.st (.sh (.st (.sh (.lf 910447 844807) (.lf 907233 840508)) (.sh (.lf 906932 836412) (.lf 903592 831934))) (.st (.lf 902327 834119) (.lf 898504 825275))) (.sh (.st (.sh (.lf 903350 827679) (.lf 899887 823023)) (.sh (.lf 899737 818659) (.lf 896141 813813))) (.st (.lf 894626 816093) (.lf 890720 806615)))) (.st (.sh (.st (.lf 895661 825639) (.lf 891594 816440)) (.st (.lf 889693 816727) (.lf 885089 807190))) (.sh (.st (.lf 887477 806932) (.lf 883328 797079)) (.st (.lf 880420 797867) (.lf 875718 787613)))))) (.st (.sh (.st (.sh (.lf 898065 840441) (.lf 891655 833082)) (.sh (.lf 889311 822533) (.lf 882374 814566))) (.st (.sh (.lf 884950 825653) (.lf 877946 818105)) (.sh (.lf 875146 806514) (.lf 867611 798399)))) (.sh (.st (.sh (.lf 880366 803418) (.lf 872901 794830)) (.sh (.st (.lf 873522 788248) (.lf 868911 777733)) (.st (.lf 865688 779207) (.lf 863337 774059)))) (.st (.sh (.lf 865150 786188) (.lf 857039 777487)) (.sh (.st (.lf 858786 772806) .pr) .pr))))) (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 896056 809283) (.lf 892381 804261)) (.sh (.lf 892367 799578) (.lf 888558 794359))) (.st (.lf 886756 796777) (.lf 882756 786588))) (.sh (.st (.sh (.lf 888624 789486) (.lf 884688 784070)) (.sh (.lf 884848 779047) (.lf 880790 773421))) (.st (.lf 878709 776039) (.sh (.lf 876686 767869) (.lf 874497 767573))))) (.st (.sh (.st (.lf 879118 786902) (.lf 874887 776372)) (.st (.lf 871269 777101) (.lf 869875 773751))) (.sh (.st (.sh (.lf 873405 770055) .pr) .pr) .pr))) (.sh (.st (.sh (.st (.sh (.lf 881019 768191) (.lf 876836 762369)) (.sh (.lf 877152 756904) (.lf 876052 760124))) (.st (.sh (.lf 875391 764297) .pr) .pr)) (.sh (.st (.sh (.lf 876429 754773) .pr) .pr) .pr)) .pr)) (.st (.sh (.st (.sh (.st (.lf 867417 774278) .pr) .pr) .pr) .pr) .pr)))) 0 1 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_0_5 :
    checkCSTree (csBandPreA ivArith 0) (.sh (.st csSub_0_17 (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 935414 798608) (.lf 924960 773102)) (.sh (.lf 933659 788703) (.lf 922873 761641))) (.st (.sh (.lf 916083 752527) (.lf 908340 735293)) (.sh (.lf 913733 739882) (.lf 905756 721707)))) (.sh (.st (.sh (.lf 931882 778332) (.lf 920743 749598)) (.sh (.lf 930072 767447) (.lf 918591 736919))) (.st (.sh (.lf 911353 726597) (.lf 903161 707386)) (.sh (.lf 908921 712555) (.lf 900501 692242))))) (.st (.sh (.st (.sh (.lf 901305 720218) (.lf 894733 706591)) (.sh (.lf 898535 705848) (.lf 891803 691547))) (.st (.sh (.lf 888502 694026) (.lf 882476 682252)) (.sh (.lf 885396 678349) (.lf 879224 666022)))) (.sh (.st (.sh (.lf 895741 690678) (.lf 888827 675619)) (.lf 889291 666464)) (.st (.sh (.lf 882256 661764) (.lf 875919 648819)) (.lf 875799 637239))))) (.sh (.st (.sh (.st (.lf 922078 738872) (.lf 920030 725784)) (.st (.lf 902018 686538) (.lf 899403 670156))) (.sh (.lf 916906 704787) (.lf 895386 643613))) (.st (.sh (.lf 884796 639769) (.st (.lf 872462 618090) (.lf 869072 597621))) (.sh (.lf 878605 599826) (.lf 863868 563982))))) (.st (.sh (.st (.sh (.st (.sh (.lf 876616 671101) (.lf 870890 660478)) (.sh (.lf 873227 654367) (.lf 867348 643285))) (.st (.sh (.lf 868718 666334) .pr) .pr)) (.sh (.st (.sh (.lf 869767 636605) (.lf 864184 627158)) (.sh (.lf 866277 617745) (.lf 864184 627158))) .pr)) .pr) (.sh (.st (.sh (.st (.sh (.lf 862720 597575) (.lf 864184 627158)) (.sh (.lf 859083 575928) .pr)) .pr) (.sh (.st (.sh (.lf 857597 566637) .pr) (.sh (.lf 857597 566637) .pr)) .pr)) .pr)))) .pr) 0 1 2 31 40 40 = true := by
  decide +kernel

private theorem certCS_0_6 :
    checkCSTree (csBandPreA ivArith 0) (.sh (.st (.sh (.st (.sh (.st (.sh (.lf 870621 810477) (.lf 862938 802727)) (.sh (.lf 859695 790185) (.lf 851410 781879))) (.st (.sh (.lf 854854 794864) (.st (.lf 849477 792158) (.lf 843108 781445))) (.sh (.st (.lf 845745 778904) (.lf 839591 767886)) (.st (.lf 836688 770457) (.lf 830218 759171))))) (.sh (.st (.sh (.st (.lf 851371 774187) (.lf 848192 767991)) (.st (.lf 842601 765428) .pr)) .pr) (.st (.sh (.st (.lf 835676 760780) .pr) .pr) .pr))) (.st (.sh (.st (.sh (.st (.lf 840601 784113) (.lf 833888 773119)) (.st (.lf 831169 775883) (.sh (.lf 829777 771884) .pr))) (.sh (.st (.sh (.lf 829552 764028) (.lf 827970 765224)) (.sh (.lf 825993 757975) .pr)) .pr)) .pr) .pr)) .pr) .pr) 1 2 2 22 31 40 = true := by
  decide +kernel

private theorem certCS_0_7 :
    checkCSTree (csBandPreA ivArith 0) .pr 1 2 2 31 40 40 = true := by
  decide +kernel

theorem certCSTree0 : checkCSTree (csBandPreA ivArith 0) nearOneCSTree0 0 1 1 1 10 10 = true :=
  (mk_st (mk_sh (mk_st certCS_0_0 certCS_0_1) (mk_st certCS_0_2 certCS_0_3)) (mk_sh (mk_st certCS_0_4 certCS_0_5) (mk_st certCS_0_6 certCS_0_7)))

end TruthMines.TsallisMutualInformation
end
