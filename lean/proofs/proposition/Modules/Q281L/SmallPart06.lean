import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart05

/-! Explicit plain cycles for lengths 289 to 308, part 6 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart06 : List SmallW := [
  { l := 289, y := 8, m := 143, w := 5367250893380354987670995249710320589962717, j := 0, a0 := 182 },
  { l := 290, y := 37, m := 153, w := 1406994765342540942835981388941709646988082138, j := 0, a0 := 182 },
  { l := 291, y := 107, m := 70, w := 553815530487326638019, j := 0, a0 := 183 },
  { l := 292, y := 12, m := 147, w := 158456325028528675187087900398, j := 0, a0 := 184 },
  { l := 293, y := 25, m := 92, w := 2108082657953049320689167856, j := 0, a0 := 184 },
  { l := 294, y := 5, m := 60, w := 120957132112375771, j := 0, a0 := 185 },
  { l := 295, y := 23, m := 166, w := 649037107316853453566312041151869, j := 0, a0 := 186 },
  { l := 296, y := 36, m := 166, w := 41376799152088670421173100334092549572638703329023, j := 0, a0 := 186 },
  { l := 297, y := 11, m := 64, w := 3162471916008716127, j := 0, a0 := 187 },
  { l := 298, y := 23, m := 278, w := 217198601265681130529075344813167142367358480009783642404261051529095115560722597821, j := 1, a0 := 188 },
  { l := 299, y := 10, m := 176, w := 44952319297909912870812685917508871419577425982242423, j := 0, a0 := 188 },
  { l := 300, y := 12, m := 155, w := 21408715390589398532786939598799777419917000430, j := 0, a0 := 189 },
  { l := 301, y := 73, m := 118, w := 92725945008277812788242867660322740, j := 0, a0 := 189 },
  { l := 302, y := 20, m := 249, w := 353086832932799747792375429283388523422802694484377003010745060447651443711, j := 0, a0 := 190 },
  { l := 303, y := 10, m := 19, w := 65007, j := 0, a0 := 191 },
  { l := 304, y := 75, m := 177, w := 1285931939519136129761927734754492494327398553022509, j := 0, a0 := 191 },
  { l := 305, y := 47, m := 175, w := 18869078963659665468666001482585525214825877992374255, j := 0, a0 := 192 },
  { l := 306, y := 58, m := 156, w := 5070602400912917605986812820187, j := 0, a0 := 193 },
  { l := 307, y := 102, m := 167, w := 43564929869188314161639634505575338785683680526333, j := 0, a0 := 193 },
  { l := 308, y := 17, m := 194, w := 11228904502537933099448391762950257635810586360909596057339, j := 0, a0 := 194 }
]

theorem smallPart06_c0 : ((smallPart06.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c1 : ((smallPart06.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c2 : ((smallPart06.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c3 : ((smallPart06.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c4 : ((smallPart06.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c5 : ((smallPart06.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c6 : ((smallPart06.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c7 : ((smallPart06.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c8 : ((smallPart06.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c9 : ((smallPart06.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c10 : ((smallPart06.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c11 : ((smallPart06.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c12 : ((smallPart06.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c13 : ((smallPart06.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c14 : ((smallPart06.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c15 : ((smallPart06.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c16 : ((smallPart06.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c17 : ((smallPart06.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c18 : ((smallPart06.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_c19 : ((smallPart06.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart06_ok : smallPart06.all smallOK = true := by
  have h20 : (smallPart06.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart06 smallOK 19 1 smallPart06_c19 h20
  have h18 := list_all_chunk smallPart06 smallOK 18 1 smallPart06_c18 h19
  have h17 := list_all_chunk smallPart06 smallOK 17 1 smallPart06_c17 h18
  have h16 := list_all_chunk smallPart06 smallOK 16 1 smallPart06_c16 h17
  have h15 := list_all_chunk smallPart06 smallOK 15 1 smallPart06_c15 h16
  have h14 := list_all_chunk smallPart06 smallOK 14 1 smallPart06_c14 h15
  have h13 := list_all_chunk smallPart06 smallOK 13 1 smallPart06_c13 h14
  have h12 := list_all_chunk smallPart06 smallOK 12 1 smallPart06_c12 h13
  have h11 := list_all_chunk smallPart06 smallOK 11 1 smallPart06_c11 h12
  have h10 := list_all_chunk smallPart06 smallOK 10 1 smallPart06_c10 h11
  have h9 := list_all_chunk smallPart06 smallOK 9 1 smallPart06_c9 h10
  have h8 := list_all_chunk smallPart06 smallOK 8 1 smallPart06_c8 h9
  have h7 := list_all_chunk smallPart06 smallOK 7 1 smallPart06_c7 h8
  have h6 := list_all_chunk smallPart06 smallOK 6 1 smallPart06_c6 h7
  have h5 := list_all_chunk smallPart06 smallOK 5 1 smallPart06_c5 h6
  have h4 := list_all_chunk smallPart06 smallOK 4 1 smallPart06_c4 h5
  have h3 := list_all_chunk smallPart06 smallOK 3 1 smallPart06_c3 h4
  have h2 := list_all_chunk smallPart06 smallOK 2 1 smallPart06_c2 h3
  have h1 := list_all_chunk smallPart06 smallOK 1 1 smallPart06_c1 h2
  have h0 := list_all_chunk smallPart06 smallOK 0 1 smallPart06_c0 h1
  simpa using h0

end Q281L
