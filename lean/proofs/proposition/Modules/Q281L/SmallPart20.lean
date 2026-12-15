import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart19

/-! Explicit plain cycles for lengths 569 to 588, part 20 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart20 : List SmallW := [
  { l := 569, y := 157, m := 289, w := 76689119196817018570009152742125380754768544770627600423834565269691105070027365048175, j := 0, a0 := 358 },
  { l := 570, y := 45, m := 163, w := 5458050938579086233251194777448719509958007193599, j := 0, a0 := 359 },
  { l := 571, y := 40, m := 265, w := 26582754066250194596301336045178868502627577159513885879850193862149544989097535, j := 0, a0 := 360 },
  { l := 572, y := 56, m := 278, w := 6160713047606637237454856233475262839675562526878821805659910686716012471594610678, j := 0, a0 := 360 },
  { l := 573, y := 54, m := 168, w := 173870168420825444630440969695304925179606047126939, j := 0, a0 := 361 },
  { l := 574, y := 126, m := 368, w := 252970119425291679467647079174931948117866358706771218796569000326727676061956463878626621502326630181677423567, j := 1, a0 := 362 },
  { l := 575, y := 36, m := 178, w := 56630720196604649663267849823108571070650346767359743, j := 0, a0 := 362 },
  { l := 576, y := 9, m := 157, w := 40564819207303340847894502572017, j := 0, a0 := 363 },
  { l := 577, y := 97, m := 309, w := 486874413213619161136806669499135089788117710248042742899910501476879744259514981384474586983, j := 1, a0 := 364 },
  { l := 578, y := 54, m := 173, w := 2793673804806630443581791674889632183736315831841499, j := 0, a0 := 364 },
  { l := 579, y := 131, m := 279, w := 11114635093549581548496706041529423537037102019210999969768034479958035262303280991, j := 0, a0 := 365 },
  { l := 580, y := 107, m := 295, w := 27243396113292747528687423162450067502881979704792747835456211782170639448257985085636547, j := 0, a0 := 365 },
  { l := 581, y := 11, m := 174, w := 5986310706507420888258158192113828170333247852215235, j := 0, a0 := 366 },
  { l := 582, y := 17, m := 177, w := 77822039184595918630048184840755259258883066682105715, j := 0, a0 := 367 },
  { l := 583, y := 95, m := 304, w := 8143884605522105665426798118658142897956831611574157927053760878257629600008411479329552255, j := 0, a0 := 367 },
  { l := 584, y := 10, m := 307, w := 98398306975775005478226883235632947951688457497000205903262219535828072913780829095068573423, j := 0, a0 := 368 },
  { l := 585, y := 104, m := 318, w := 233353116714904428312237918402446971065123046031504187642556078796004673971823387008196560008159, j := 1, a0 := 369 },
  { l := 586, y := 30, m := 182, w := 2632828652625573137228461496721937038242865660773269487, j := 0, a0 := 369 },
  { l := 587, y := 123, m := 298, w := 5827269803926923010898241017101378407386108143448096752149743261428238391602462584618775, j := 0, a0 := 370 },
  { l := 588, y := 126, m := 194, w := 6154334135629890440183213670569582147839060775102528740303, j := 0, a0 := 370 }
]

theorem smallPart20_c0 : ((smallPart20.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c1 : ((smallPart20.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c2 : ((smallPart20.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c3 : ((smallPart20.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c4 : ((smallPart20.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c5 : ((smallPart20.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c6 : ((smallPart20.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c7 : ((smallPart20.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c8 : ((smallPart20.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c9 : ((smallPart20.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c10 : ((smallPart20.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c11 : ((smallPart20.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c12 : ((smallPart20.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c13 : ((smallPart20.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c14 : ((smallPart20.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c15 : ((smallPart20.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c16 : ((smallPart20.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c17 : ((smallPart20.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c18 : ((smallPart20.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_c19 : ((smallPart20.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart20_ok : smallPart20.all smallOK = true := by
  have h20 : (smallPart20.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart20 smallOK 19 1 smallPart20_c19 h20
  have h18 := list_all_chunk smallPart20 smallOK 18 1 smallPart20_c18 h19
  have h17 := list_all_chunk smallPart20 smallOK 17 1 smallPart20_c17 h18
  have h16 := list_all_chunk smallPart20 smallOK 16 1 smallPart20_c16 h17
  have h15 := list_all_chunk smallPart20 smallOK 15 1 smallPart20_c15 h16
  have h14 := list_all_chunk smallPart20 smallOK 14 1 smallPart20_c14 h15
  have h13 := list_all_chunk smallPart20 smallOK 13 1 smallPart20_c13 h14
  have h12 := list_all_chunk smallPart20 smallOK 12 1 smallPart20_c12 h13
  have h11 := list_all_chunk smallPart20 smallOK 11 1 smallPart20_c11 h12
  have h10 := list_all_chunk smallPart20 smallOK 10 1 smallPart20_c10 h11
  have h9 := list_all_chunk smallPart20 smallOK 9 1 smallPart20_c9 h10
  have h8 := list_all_chunk smallPart20 smallOK 8 1 smallPart20_c8 h9
  have h7 := list_all_chunk smallPart20 smallOK 7 1 smallPart20_c7 h8
  have h6 := list_all_chunk smallPart20 smallOK 6 1 smallPart20_c6 h7
  have h5 := list_all_chunk smallPart20 smallOK 5 1 smallPart20_c5 h6
  have h4 := list_all_chunk smallPart20 smallOK 4 1 smallPart20_c4 h5
  have h3 := list_all_chunk smallPart20 smallOK 3 1 smallPart20_c3 h4
  have h2 := list_all_chunk smallPart20 smallOK 2 1 smallPart20_c2 h3
  have h1 := list_all_chunk smallPart20 smallOK 1 1 smallPart20_c1 h2
  have h0 := list_all_chunk smallPart20 smallOK 0 1 smallPart20_c0 h1
  simpa using h0

end Q281L
