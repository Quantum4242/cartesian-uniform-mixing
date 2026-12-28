import RationalPairCertificate

namespace ProductResonance
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-! Explicit rational Bernstein density certificates for the eleven resonant
positive cases. Discovery used linear programming; verification is exact
rational kernel computation and the common positivity/sampling lemma. -/
theorem cert_pp_3_1 : WeightedUAM .path .path 1 3 := by
  apply certified_rational_pair .path .path 1 3 2 10
    [1,(-2/3),(2/3),(-2/3),(-2/9),(-3134/27027),(-23/858),(10558/459459),(421/65637),(18412/8729721),(29/191862)] [(0,(3469/1247103)),(1,(246/17017)),(2,(100/27027)),(8,(2819/27027)),(9,(8702/459459))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


theorem cert_pp_3_2 : WeightedUAM .path .path 2 3 := by
  apply certified_rational_pair .path .path 2 3 2 13
    [1,0,(-2/3),(-2/3),(2/3),(4/9),(-295/3213),(-61532/305235),(-36409/2136645),(25292/522291),(1624949/108114237),(-396680/108114237),(-6676826/2702855925),(-3811186/11712375675)] [(0,(218/1391845)),(1,(1796/3276189)),(2,(8/223839)),(7,(7688/14553)),(8,(12314/6615)),(13,(107092/1673196525))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


theorem cert_pp_4_1 : WeightedUAM .path .path 1 4 := by
  apply certified_rational_pair .path .path 1 4 2 14
    [1,(-2/3),0,(2/3),(-2/3),(-2/9),(4601/29070),(-467/1615),(53/1615),(1579/334305),(-49/1938),(5522/557175),(-59558/21729825),(24626/65189475),(-1601/65189475)] [(0,(158/2607579)),(2,(280/22287)),(3,(3104/14535)),(4,(5/2907)),(12,(1/3519)),(13,(49184/21729825))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


theorem cert_pp_4_3 : WeightedUAM .path .path 3 4 := by
  apply certified_rational_pair .path .path 3 4 2 12
    [1,(6742/18941),0,(-2/3),(-2/3),(-6742/18941),(357896/2897973),(15086/170469),(229831/2897973),(1962892/55061487),(2969144/605676357),(1187684/819444483),(24094/819444483)] [(0,(842/3187041)),(2,(659/68913)),(3,(104540/965991)),(4,(1642/56823)),(10,(2450593/18353829)),(11,(9332/2452131))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


theorem cert_pe_3_1 : WeightedUAM .path .edge 1 3 := by
  apply certified_rational_pair .path .edge 1 3 2 4
    [1,(-2/3),(2/3),(-2/105),(1/105)] [(0,(31/210)),(1,(2/15)),(4,(13/210))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


theorem cert_pe_4_1 : WeightedUAM .path .edge 1 4 := by
  apply certified_rational_pair .path .edge 1 4 2 6
    [1,(-2/3),0,(2/3),(-3/7),(64/495),(-4/231)] [(0,(23/3465)),(1,(341/630)),(5,(19/630)),(6,(37/3465))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


theorem cert_pt_3_1 : WeightedUAM .path .triangle 1 3 := by
  apply certified_rational_pair .path .triangle 1 3 1 19
    [1,0,(-2/3),-1,(2/3),(2/3),(8033/132825),(-31106/82225),(-2198216/15540525),(1692914/15540525),(8020099/90135045),(-66614/16691675),(-13878094/517441925),(-7230507/1034883850),(1561451/472135950),(1995467/931395465),(1051759/7318107225),(-9515717/51226750575),(-20427697/344616322050),(-416905063/72024811308450)] [(0,(2436608/800275681205)),(1,(227968/11821557825)),(11,(27968/165165)),(12,(446976/253253)),(13,(27008/345345)),(19,(4672/6569608815))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


theorem cert_pt_4_1 : WeightedUAM .path .triangle 1 4 := by
  apply certified_rational_pair .path .triangle 1 4 2 13
    [1,(-2/3),-1,(4/3),(-13/102),(-863/1530),(11557/29070),(52/8075),(-2809/24225),(754/14535),(-157/133722),(-3919/668610),(31607/16715250),(-553/2785875)] [(3,(4496/24225)),(4,(832/765)),(5,(4/45)),(13,(316/8357625))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


theorem cert_pt_1_2 : WeightedUAM .path .triangle 2 1 := by
  apply certified_rational_pair .path .triangle 2 1 1 41
    [1,-1,0,1,(-2/3),(-1/3),(45198536/53687865),(-296331421/322127190),(2237401/16685235),(5921465261/26307053850),(-91446217136/223609957725),(30791199346/264266313675),(13963760613532/154067260872525),(-691715755872926/4159816043558175),(11330650716256/118851886958805),(11818446734/2906929450425),(-462610700828/11851327759425),(945728494/27885477081),(-190665540640/27969133512243),(-102012259774/18240739247115),(8516257680292/1112685094074015),(-97997898674/30991229035305),(277619638064/3135748901481315),(130403042989061/137972951665177860),(-62841560630053/99647131758184010),(2231505819409/11723191971551060),(424357659652/15104881963344635),(-391548757044923/6676357827798328670),(93804260214157/2991355130636913495),(-293283285210583/35436053086006513710),(-173249912215472/419326628184410412235),(12081608206581887/7547879307319387420230),(-50355230675681051/55099518943431528167679),(1131880949273035/3339364784450395646526),(-7645890604764176/81028704328575776717175),(8079687291567191/393567992453082344054850),(-322811047506133/91832531572385880279465),(1862958338746569/3979409701470054812110150),(-7396030654850532/157186683208067165078350925),(6359056191358279/1886240198496805980940211100),(-11758513030074611/76392728039120642228078549550),(22407482294969/6642845916445273237224221700)] [(0,(69059316023296/72478869107325087502920825)),(7,(42144366592/1266861067893421)),(8,(513114374144/1256056282666185)),(9,(60374355279872/14782816249840485)),(39,(25435064762368/50160626489118337967775)),(40,(198776455168/9237038444383097201525))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


theorem cert_pt_3_2 : WeightedUAM .path .triangle 2 3 := by
  apply certified_rational_pair .path .triangle 2 3 1 17
    [1,(49651/175089),0,-1,(-2/3),(-49651/175089),(180075968/841652823),(67075/175089),(261724336/1912847325),(49561079/1657801015),(-7262430784/223803137025),(-327939857/8952125481),(-44606706614/2163430324575),(-11970013037/2163430324575),(-20474403328/13413268012365),(-22892341456/67066340061825),(6522391/1012901245785),(-9077679271/2213189222040225)] [(0,(5738032/597352016745)),(1,(11627956736/67066340061825)),(6,(108810656/548904015)),(14,(1058315104/14920209135)),(15,(20770304/99850630365)),(16,(61206416/5158949235525))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


theorem cert_et_1_2 : WeightedUAM .edge .triangle 2 1 := by
  apply certified_rational_pair .edge .triangle 2 1 1 11
    [1,-1,0,1,(-72/91),(24/65),(7/1105),(-278/3315),(191/3705),(-331/20995),(71/25935),(-83/440895)] [(1,(424/20995)),(2,(736/3315)),(7,(4/455)),(11,(116/440895))]
  · decide +kernel
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel


end
end ProductResonance
#print axioms ProductResonance.cert_pp_3_1
#print axioms ProductResonance.cert_pp_3_2
#print axioms ProductResonance.cert_pp_4_1
#print axioms ProductResonance.cert_pp_4_3
#print axioms ProductResonance.cert_pe_3_1
#print axioms ProductResonance.cert_pe_4_1
#print axioms ProductResonance.cert_pt_3_1
#print axioms ProductResonance.cert_pt_4_1
#print axioms ProductResonance.cert_pt_1_2
#print axioms ProductResonance.cert_pt_3_2
#print axioms ProductResonance.cert_et_1_2
